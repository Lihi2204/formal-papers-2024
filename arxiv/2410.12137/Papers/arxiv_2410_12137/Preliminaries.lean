module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Analytical Preliminaries for $\alpha$-Harmonic Functions

This module formalizes the cited analytical tools in Section 2 of Bo-Yong Long's paper
*Boundary behavior of $\alpha$-harmonic functions and their Riesz-Fejér inequalities*
(`arXiv:2410.12137`):

1. **Howard–Schep Schur test** (`schur_test_lintegral` and `schur_test_lp`, Lemma 2.1): $L^p$
   boundedness of positive integral operators from a single Schur test function $h$.
2. **Gauss hypergeometric monotonicity and unit-argument limits**
   (`ordinaryHypergeometric_monotoneOn_of_mul_nonneg`,
   `ordinaryHypergeometric_antitoneOn_of_mul_nonpos`, and
   `tendsto_ordinaryHypergeometric_one_of_neg_half`, Lemma 2.2 and eq. (2.1)).
3. **Subharmonicity from nonnegative Laplacian** (`subharmonicOn_of_contDiffOn_laplacian_nonneg`
   and `not_subharmonicOn_of_laplacian_neg_at`, Section 2.3 Conclusions).
4. **Biernacki–Krzyż power-series quotient monotonicity** (`powerSeries_div_strictMonoOn`,
   Lemma 2.5).

## Main declarations

* `Papers.arxiv_2410_12137.schur_test_lintegral`,
  `Papers.arxiv_2410_12137.schur_test_lp`: Schur's $L^p$ integral operator inequality.
* `Papers.arxiv_2410_12137.ordinaryHypergeometric_monotoneOn_of_mul_nonneg`,
  `Papers.arxiv_2410_12137.ordinaryHypergeometric_antitoneOn_of_mul_nonpos`: monotonicity of
  ${}_2F_1(a, b; c; x)$ on $[0, 1)$.
* `Papers.arxiv_2410_12137.hasSum_ordinaryHypergeometric_one_of_sub_pos`,
  `Papers.arxiv_2410_12137.tendsto_ordinaryHypergeometric_one_of_neg_half`: Gauss summation
  limit as $x \to 1^-$.
* `Papers.arxiv_2410_12137.subharmonicOn_of_contDiffOn_laplacian_nonneg`,
  `Papers.arxiv_2410_12137.not_subharmonicOn_of_laplacian_neg_at`: Laplacian characterization of
  subharmonicity for $C^2$ functions on open planar domains.
* `Papers.arxiv_2410_12137.powerSeries_div_strictMonoOn`: strict monotonicity of ratios of
  power series with monotone nonconstant coefficient ratios.

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 2.1: `schur_test_lintegral`, `schur_test_lp`.
* Section 2.2:
  `hasSum_ordinaryHypergeometric_one_of_sub_pos`,
  `tendsto_ordinaryHypergeometric_one_of_neg_half`,
  `ordinaryHypergeometric_monotoneOn_of_mul_nonneg`,
  `ordinaryHypergeometric_antitoneOn_of_mul_nonpos`.
* Section 2.3: `subharmonicOn_of_contDiffOn_laplacian_nonneg`,
  `not_subharmonicOn_of_laplacian_neg_at`.
* Section 2.5: `powerSeries_div_strictMonoOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_12137

open Complex Filter InnerProductSpace Metric MeasureTheory Real Set
open scoped ENNReal Nat Real Topology

/-! ### Section 2.1: Howard–Schep Schur test (Lemma 2.1) -/

/-- **Howard–Schep Schur test (`ℝ≥0∞` form, Lemma 2.1)**: let `(X, μ)` and `(Y, ν)` be
$\sigma$-finite measure spaces, `K : X → Y → ℝ≥0∞` a measurable kernel, `1 < p`, `A : ℝ≥0∞`,
and `h : Y → ℝ≥0∞` measurable with `0 < h y < ⊤` $\nu$-a.e. If
$$\int^-_X K(x, y) \left(\int^-_Y K(x, y') h(y') \, d\nu(y')\right)^{p - 1} d\mu(x)
  \le A \, h(y)^{p - 1}$$
for $\nu$-a.e. $y$, then for every measurable $f : Y → ℝ≥0∞$,
$$\int^-_X \left(\int^-_Y K(x, y) f(y) \, d\nu(y)\right)^p d\mu(x)
  \le A \int^-_Y f(y)^p \, d\nu(y).$$ -/
theorem schur_test_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {K : X → Y → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    {p : ℝ} (hp : 1 < p) {A : ℝ≥0∞}
    {h : Y → ℝ≥0∞} (hh_meas : Measurable h)
    (hh_pos : ∀ᵐ y ∂ν, 0 < h y) (hh_lt_top : ∀ᵐ y ∂ν, h y < ⊤)
    (hschur : ∀ᵐ y ∂ν,
      ∫⁻ x, K x y * (∫⁻ y', K x y' * h y' ∂ν) ^ (p - 1) ∂μ ≤ A * h y ^ (p - 1))
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, (∫⁻ y, K x y * f y ∂ν) ^ p ∂μ ≤ A * ∫⁻ y, f y ^ p ∂ν := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hpoint : ∀ x : X,
      (∫⁻ y, K x y * f y ∂ν) ^ p ≤
        (∫⁻ y, K x y * h y ^ (-(p - 1)) * f y ^ p ∂ν) * (∫⁻ y, K x y * h y ∂ν) ^ (p - 1) := by
    intro x
    have hKx : Measurable (K x) := hK.of_uncurry_left
    let F : Y → ℝ≥0∞ := fun y ↦ K x y ^ (1 / p) * h y ^ (-(p - 1) / p) * f y
    let G : Y → ℝ≥0∞ := fun y ↦ K x y ^ ((p - 1) / p) * h y ^ ((p - 1) / p)
    have hF_meas : Measurable F :=
      ((hKx.pow_const (1 / p)).mul (hh_meas.pow_const (-(p - 1) / p))).mul hf
    have hG_meas : Measurable G :=
      (hKx.pow_const ((p - 1) / p)).mul (hh_meas.pow_const ((p - 1) / p))
    have hae_eq : (fun y ↦ K x y * f y) =ᵐ[ν] F * G := by
      filter_upwards [hh_pos, hh_lt_top] with y hy0 hy_top
      dsimp only [F, G, Pi.mul_apply]
      have hK_pow : K x y ^ (1 / p) * K x y ^ ((p - 1) / p) = K x y := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        have hexp : 1 / p + (p - 1) / p = 1 := by field_simp [hp0.ne']; ring
        rw [hexp, ENNReal.rpow_one]
      have hh_pow : h y ^ (-(p - 1) / p) * h y ^ ((p - 1) / p) = 1 := by
        rw [← ENNReal.rpow_add _ _ hy0.ne' hy_top.ne]
        have hexp : -(p - 1) / p + (p - 1) / p = 0 := by ring
        rw [hexp, ENNReal.rpow_zero]
      calc
        K x y * f y = (K x y ^ (1 / p) * K x y ^ ((p - 1) / p)) *
            (h y ^ (-(p - 1) / p) * h y ^ ((p - 1) / p)) * f y := by
          rw [hK_pow, hh_pow, mul_one]
        _ = (K x y ^ (1 / p) * h y ^ (-(p - 1) / p) * f y) *
            (K x y ^ ((p - 1) / p) * h y ^ ((p - 1) / p)) := by
          ring
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hF_meas.aemeasurable
      hG_meas.aemeasurable
    rw [← lintegral_congr_ae hae_eq] at hholder
    have hrpow : (∫⁻ y, K x y * f y ∂ν) ^ p ≤
        ((∫⁻ y, F y ^ p ∂ν) ^ (1 / p) * (∫⁻ y, G y ^ q ∂ν) ^ (1 / q)) ^ p :=
      ENNReal.rpow_le_rpow hholder hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hrpow
    have h1p : (1 / p) * p = 1 := one_div_mul_cancel hp0.ne'
    have h1q : (1 / q) * p = p - 1 := by
      dsimp only [q]
      field_simp [hp0.ne', hp1.ne']
    rw [h1p, h1q, ENNReal.rpow_one] at hrpow
    have hFp : (fun y ↦ F y ^ p) = fun y ↦ K x y * h y ^ (-(p - 1)) * f y ^ p := by
      ext y
      dsimp only [F]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have ha1 : (1 / p) * p = 1 := one_div_mul_cancel hp0.ne'
      have ha2 : (-(p - 1) / p) * p = -(p - 1) := div_mul_cancel₀ _ hp0.ne'
      rw [ha1, ha2, ENNReal.rpow_one]
    have hGq : (fun y ↦ G y ^ q) = fun y ↦ K x y * h y := by
      ext y
      dsimp only [G]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have ha : ((p - 1) / p) * q = 1 := by
        dsimp only [q]
        field_simp [hp0.ne', hp1.ne']
      rw [ha, ENNReal.rpow_one, ENNReal.rpow_one]
    rw [hFp, hGq] at hrpow
    exact hrpow
  let Th : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, K x y * h y ∂ν
  have hTh_meas : Measurable Th :=
    (hK.mul (hh_meas.comp measurable_snd)).lintegral_prod_right'
  have hprod_meas :
      Measurable (fun z : X × Y ↦
        (K z.1 z.2 * h z.2 ^ (-(p - 1)) * f z.2 ^ p) * Th z.1 ^ (p - 1)) := by
    have h1 : Measurable (fun z : X × Y ↦ K z.1 z.2) := hK
    have h2 : Measurable (fun z : X × Y ↦ h z.2 ^ (-(p - 1))) :=
      (hh_meas.comp measurable_snd).pow_const _
    have h3 : Measurable (fun z : X × Y ↦ f z.2 ^ p) :=
      (hf.comp measurable_snd).pow_const _
    have h4 : Measurable (fun z : X × Y ↦ Th z.1 ^ (p - 1)) :=
      (hTh_meas.comp measurable_fst).pow_const _
    exact ((h1.mul h2).mul h3).mul h4
  calc
    ∫⁻ x, (∫⁻ y, K x y * f y ∂ν) ^ p ∂μ
      ≤ ∫⁻ x, (∫⁻ y, K x y * h y ^ (-(p - 1)) * f y ^ p ∂ν) * Th x ^ (p - 1) ∂μ :=
        lintegral_mono hpoint
    _ = ∫⁻ x, ∫⁻ y, (K x y * h y ^ (-(p - 1)) * f y ^ p) * Th x ^ (p - 1) ∂ν ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        let f1 : Y → ℝ≥0∞ := fun y ↦ K x y * h y ^ (-(p - 1)) * f y ^ p
        have hf1 : Measurable f1 :=
          ((hK.of_uncurry_left.mul (hh_meas.pow_const _)).mul (hf.pow_const _))
        exact (lintegral_mul_const (Th x ^ (p - 1)) hf1).symm
    _ = ∫⁻ y, ∫⁻ x, (K x y * h y ^ (-(p - 1)) * f y ^ p) * Th x ^ (p - 1) ∂μ ∂ν :=
        lintegral_lintegral_swap hprod_meas.aemeasurable
    _ = ∫⁻ y, h y ^ (-(p - 1)) * f y ^ p *
          (∫⁻ x, K x y * Th x ^ (p - 1) ∂μ) ∂ν := by
        refine lintegral_congr fun y ↦ ?_
        let g1 : X → ℝ≥0∞ := fun x ↦ K x y * Th x ^ (p - 1)
        have hg1 : Measurable g1 := hK.of_uncurry_right.mul (hTh_meas.pow_const _)
        have hrew : (fun x ↦ (K x y * h y ^ (-(p - 1)) * f y ^ p) * Th x ^ (p - 1)) =
            fun x ↦ (h y ^ (-(p - 1)) * f y ^ p) * g1 x := by
          ext x
          dsimp only [g1]
          ring
        rw [hrew, lintegral_const_mul _ hg1]
    _ ≤ ∫⁻ y, h y ^ (-(p - 1)) * f y ^ p * (A * h y ^ (p - 1)) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hschur] with y hy
        gcongr
    _ = ∫⁻ y, A * f y ^ p ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hh_pos, hh_lt_top] with y hy0 hy_top
        have hh_cancel : h y ^ (-(p - 1)) * h y ^ (p - 1) = 1 := by
          rw [← ENNReal.rpow_add _ _ hy0.ne' hy_top.ne]
          simp
        calc
          h y ^ (-(p - 1)) * f y ^ p * (A * h y ^ (p - 1))
            = A * (h y ^ (-(p - 1)) * h y ^ (p - 1)) * f y ^ p := by ring
          _ = A * f y ^ p := by rw [hh_cancel, mul_one]
    _ = A * ∫⁻ y, f y ^ p ∂ν := lintegral_const_mul _ (hf.pow_const p)

/-- **Howard–Schep Schur test (Bochner $L^p$ form, Lemma 2.1)**: if $K : X \times Y \to \mathbb{R}$
is nonnegative and measurable, $h : Y \to \mathbb{R}$ is measurable with $0 < h(y)$ $\nu$-a.e.,
and $T^*((Th)^{p-1}) \le A h^{p-1}$ $\nu$-a.e., then for any measurable $f : Y \to \mathbb{C}$ with
$y \mapsto K(x, y) f(y)$ Bochner-integrable for $\mu$-a.e. $x$,
$$\int^-_X \|Tf(x)\|_e^p \, d\mu(x) \le \mathrm{ofReal}(A) \int^-_Y \|f(y)\|_e^p \, d\nu(y).$$ -/
theorem schur_test_lp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {K : X → Y → ℝ} (hK_meas : Measurable (Function.uncurry K))
    (hK_nn : ∀ x y, 0 ≤ K x y)
    {p : ℝ} (hp : 1 < p) {A : ℝ}
    {h : Y → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ᵐ y ∂ν, 0 < h y)
    (hschur : ∀ᵐ y ∂ν,
      ∫⁻ x, ENNReal.ofReal (K x y) *
        (∫⁻ y', ENNReal.ofReal (K x y') * ENNReal.ofReal (h y') ∂ν) ^ (p - 1) ∂μ ≤
        ENNReal.ofReal A * ENNReal.ofReal (h y) ^ (p - 1))
    {f : Y → ℂ} (hf : Measurable f)
    (hint : ∀ᵐ x ∂μ, Integrable (fun y ↦ (K x y : ℂ) * f y) ν) :
    ∫⁻ x, ‖∫ y, (K x y : ℂ) * f y ∂ν‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal A * ∫⁻ y, ‖f y‖ₑ ^ p ∂ν := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hK_enn : Measurable (fun z : X × Y ↦ ENNReal.ofReal (K z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp hK_meas
  have hh_enn : Measurable (fun y ↦ ENNReal.ofReal (h y)) :=
    ENNReal.measurable_ofReal.comp hh_meas
  have hh_enn_pos : ∀ᵐ y ∂ν, 0 < ENNReal.ofReal (h y) := by
    filter_upwards [hh_pos] with y hy
    exact ENNReal.ofReal_pos.mpr hy
  have hh_enn_top : ∀ᵐ y ∂ν, ENNReal.ofReal (h y) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hf_enn : Measurable (fun y ↦ ‖f y‖ₑ) := hf.eNorm
  have hmain := schur_test_lintegral hK_enn hp hh_enn hh_enn_pos hh_enn_top hschur hf_enn
  refine (lintegral_mono_ae ?_).trans hmain
  filter_upwards [hint] with x hx
  refine ENNReal.rpow_le_rpow ?_ hp0.le
  calc
    ‖∫ y, (K x y : ℂ) * f y ∂ν‖ₑ
      ≤ ∫⁻ y, ‖(K x y : ℂ) * f y‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y, ENNReal.ofReal (K x y) * ‖f y‖ₑ ∂ν := by
        refine lintegral_congr fun y ↦ ?_
        rw [eNorm_mul]
        congr 1
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hK_nn x y)]

/-! ### Section 2.2: Gauss hypergeometric monotonicity and unit-argument limits -/

private lemma ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

private lemma gamma_add_nat_eq_ascPochhammer_mul {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + n) = (ascPochhammer ℝ n).eval x * Real.Gamma x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]
    ring

/-- **Lemma 2.2 (increasing case, Olofsson 2014)**: for $c > 0$, $a \le c$, $b \le c$, and
$ab \ge 0$, the Gauss hypergeometric function $x \mapsto {}_2F_1(a, b; c; x)$ is monotone
increasing on $[0, 1)$. -/
theorem ordinaryHypergeometric_monotoneOn_of_mul_nonneg {a b c : ℝ}
    (hc : 0 < c) (hac : a ≤ c) (hbc : b ≤ c) (hab : 0 ≤ a * b) :
    MonotoneOn (ordinaryHypergeometric a b c) (Ico (0 : ℝ) 1) := by
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by positivity
  have hcont : ContinuousOn (ordinaryHypergeometric a b c) (Ico (0 : ℝ) 1) := by
    intro x hx
    have hx_ball : x ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2
    exact (TauCeti.analyticOnNhd_ordinaryHypergeometric (𝔸 := ℝ) a b c x
      hx_ball).continuousAt.continuousWithinAt
  have hderiv_nn : ∀ x ∈ interior (Ico (0 : ℝ) 1),
      0 ≤ deriv (ordinaryHypergeometric a b c) x := by
    intro x hx
    rw [interior_Ico] at hx
    have hx_norm : ‖x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2
    have hx_abs : |x| < 1 := by rwa [Real.norm_eq_abs] at hx_norm
    rw [deriv_ordinaryHypergeometric a b hc_ne hx_norm]
    have hc1_ne : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by positivity
    rw [Real.ordinaryHypergeometric_euler_transform (a + 1) (b + 1) hc1_ne hx_abs]
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hseries_nn : 0 ≤ ordinaryHypergeometric ((c + 1) - (a + 1)) ((c + 1) - (b + 1))
        (c + 1) x := by
      rw [ordinaryHypergeometric_eq_tsum]
      refine tsum_nonneg fun n ↦ ?_
      simp only [smul_eq_mul]
      refine mul_nonneg ?_ (pow_nonneg hx.1.le n)
      have hpa : 0 ≤ (ascPochhammer ℝ n).eval ((c + 1) - (a + 1)) :=
        ascPochhammer_eval_nonneg (by linarith) n
      have hpb : 0 ≤ (ascPochhammer ℝ n).eval ((c + 1) - (b + 1)) :=
        ascPochhammer_eval_nonneg (by linarith) n
      have hpc : 0 ≤ (ascPochhammer ℝ n).eval (c + 1) :=
        ascPochhammer_eval_nonneg (by positivity) n
      have hn_inv : 0 ≤ ((n ! : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg (mul_nonneg hn_inv hpa) hpb) (inv_nonneg.mpr hpc)
    exact mul_nonneg (div_nonneg hab hc.le)
      (mul_nonneg (Real.rpow_nonneg h1x.le _) hseries_nn)
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont ?_ hderiv_nn
  intro x hx
  rw [interior_Ico] at hx
  have hx_norm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2
  exact (hasDerivAt_ordinaryHypergeometric a b hc_ne
    hx_norm).differentiableAt.differentiableWithinAt

/-- **Lemma 2.2 (decreasing case, Olofsson 2014)**: for $c > 0$, $a \le c$, $b \le c$, and
$ab \le 0$, the Gauss hypergeometric function $x \mapsto {}_2F_1(a, b; c; x)$ is monotone
decreasing on $[0, 1)$. -/
theorem ordinaryHypergeometric_antitoneOn_of_mul_nonpos {a b c : ℝ}
    (hc : 0 < c) (hac : a ≤ c) (hbc : b ≤ c) (hab : a * b ≤ 0) :
    AntitoneOn (ordinaryHypergeometric a b c) (Ico (0 : ℝ) 1) := by
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by positivity
  have hcont : ContinuousOn (ordinaryHypergeometric a b c) (Ico (0 : ℝ) 1) := by
    intro x hx
    have hx_ball : x ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2
    exact (TauCeti.analyticOnNhd_ordinaryHypergeometric (𝔸 := ℝ) a b c x
      hx_ball).continuousAt.continuousWithinAt
  have hderiv_np : ∀ x ∈ interior (Ico (0 : ℝ) 1),
      deriv (ordinaryHypergeometric a b c) x ≤ 0 := by
    intro x hx
    rw [interior_Ico] at hx
    have hx_norm : ‖x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2
    have hx_abs : |x| < 1 := by rwa [Real.norm_eq_abs] at hx_norm
    rw [deriv_ordinaryHypergeometric a b hc_ne hx_norm]
    have hc1_ne : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by positivity
    rw [Real.ordinaryHypergeometric_euler_transform (a + 1) (b + 1) hc1_ne hx_abs]
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hseries_nn : 0 ≤ ordinaryHypergeometric ((c + 1) - (a + 1)) ((c + 1) - (b + 1))
        (c + 1) x := by
      rw [ordinaryHypergeometric_eq_tsum]
      refine tsum_nonneg fun n ↦ ?_
      simp only [smul_eq_mul]
      refine mul_nonneg ?_ (pow_nonneg hx.1.le n)
      have hpa : 0 ≤ (ascPochhammer ℝ n).eval ((c + 1) - (a + 1)) :=
        ascPochhammer_eval_nonneg (by linarith) n
      have hpb : 0 ≤ (ascPochhammer ℝ n).eval ((c + 1) - (b + 1)) :=
        ascPochhammer_eval_nonneg (by linarith) n
      have hpc : 0 ≤ (ascPochhammer ℝ n).eval (c + 1) :=
        ascPochhammer_eval_nonneg (by positivity) n
      have hn_inv : 0 ≤ ((n ! : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg (mul_nonneg hn_inv hpa) hpb) (inv_nonneg.mpr hpc)
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hab hc.le)
      (mul_nonneg (Real.rpow_nonneg h1x.le _) hseries_nn)
  refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hcont ?_ hderiv_np
  intro x hx
  rw [interior_Ico] at hx
  have hx_norm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2
  exact (hasDerivAt_ordinaryHypergeometric a b hc_ne
    hx_norm).differentiableAt.differentiableWithinAt

/-- Bridge between the hypergeometric series coefficient `(a)_n (b)_n / ((c)_n n!)` and
the Gamma-function ratio `(Γ(c) / (Γ(a) * Γ(b))) * (Γ(a + n) * Γ(b + n) / (n! * Γ(c + n)))`
for positive parameters $a, b, c > 0$. -/
theorem ordinaryHypergeometricCoefficient_eq_gamma {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c n =
      (Real.Gamma c / (Real.Gamma a * Real.Gamma b)) *
        ((Real.Gamma (a + n) * Real.Gamma (b + n)) / ((n ! : ℝ) * Real.Gamma (c + n))) := by
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hGan : Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a :=
    gamma_add_nat_eq_ascPochhammer_mul ha n
  have hGbn : Real.Gamma (b + n) = (ascPochhammer ℝ n).eval b * Real.Gamma b :=
    gamma_add_nat_eq_ascPochhammer_mul hb n
  have hGcn : Real.Gamma (c + n) = (ascPochhammer ℝ n).eval c * Real.Gamma c :=
    gamma_add_nat_eq_ascPochhammer_mul hc n
  have hpc_ne : (ascPochhammer ℝ n).eval c ≠ 0 := (ascPochhammer_pos n c hc).ne'
  simp only [ordinaryHypergeometricCoefficient]
  rw [hGan, hGbn, hGcn]
  field_simp [hGa, hGb, hGc, hn_ne, hpc_ne]

/-- **Gauss's ${}_2F_1(a, b; c; 1)$ series identity for positive parameters**: for $a > 0$,
$b > 0$, and $a + b < c$,
$$\sum_{n=0}^\infty \frac{(a)_n (b)_n}{(c)_n n!}
  = \frac{\Gamma(c)\Gamma(c - a - b)}{\Gamma(c - a)\Gamma(c - b)}.$$ -/
theorem hasSum_ordinaryHypergeometricCoefficient_one_of_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b < c) :
    HasSum (ordinaryHypergeometricCoefficient a b c)
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) := by
  have hc : 0 < c := by linarith
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hs := (Real.hasSum_gaussHypergeom_one ha hb habc).mul_left
    (Real.Gamma c / (Real.Gamma a * Real.Gamma b))
  have hfun : (fun n : ℕ ↦ (Real.Gamma c / (Real.Gamma a * Real.Gamma b)) *
      ((Real.Gamma (a + n) * Real.Gamma (b + n)) / ((n ! : ℝ) * Real.Gamma (c + n)))) =
      ordinaryHypergeometricCoefficient a b c := by
    ext n
    exact (ordinaryHypergeometricCoefficient_eq_gamma ha hb hc n).symm
  rw [hfun] at hs
  have hval : (Real.Gamma c / (Real.Gamma a * Real.Gamma b)) *
      (Real.Gamma a * Real.Gamma b * Real.Gamma (c - a - b) /
        (Real.Gamma (c - a) * Real.Gamma (c - b))) =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
    field_simp [hGa, hGb, hGc]
  rwa [hval] at hs

/-- Symmetry of `ordinaryHypergeometricCoefficient` in its first two parameters. -/
private lemma ordinaryHypergeometricCoefficient_symm (a b c : ℝ) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c n = ordinaryHypergeometricCoefficient b a c n := by
  simp only [ordinaryHypergeometricCoefficient]
  ring

private lemma ascPochhammer_eval_ne_zero_of_add_ne_zero {x : ℝ}
    (hx : ∀ k : ℕ, x + k ≠ 0) (m : ℕ) :
    (ascPochhammer ℝ m).eval x ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (hx m)

/-- Contiguous coefficient recurrence shifting $a \mapsto a + 1$ at $x = 1$: for $a \ne 0$,
and $c + k \ne 0$ for all $k$:
$$t_k(a, b; c) = t_k(a + 1, b; c + 1) -
  \frac{b(c - a)}{c(c + 1)} \begin{cases} 0, & k = 0, \\
    t_{k-1}(a + 1, b + 1; c + 2), & k \ge 1. \end{cases}$$ -/
private lemma ordinaryHypergeometricCoefficient_contiguous_shift {a b c : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (k : ℕ) :
    ordinaryHypergeometricCoefficient a b c k =
      ordinaryHypergeometricCoefficient (a + 1) b (c + 1) k -
        (b * (c - a) / (c * (c + 1))) *
          Nat.casesOn k (0 : ℝ) fun m ↦
            ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 2) m := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : c + 1 ≠ 0 := by simpa using hc 1
  cases k with
  | zero =>
    simp [ordinaryHypergeometricCoefficient]
  | succ m =>
    have hpc_m : (ascPochhammer ℝ m).eval c ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero hc m
    have hpc1_m : (ascPochhammer ℝ m).eval (c + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero (fun j ↦ by
        have h1 : c + 1 + (j : ℝ) = c + ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1]
        exact hc (j + 1)) m
    have hpc2_m : (ascPochhammer ℝ m).eval (c + 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero (fun j ↦ by
        have h2 : c + 2 + (j : ℝ) = c + ((j + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [h2]
        exact hc (j + 2)) m
    have hm0_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have heval_succ_left : ∀ x : ℝ,
        (ascPochhammer ℝ (m + 1)).eval x = x * (ascPochhammer ℝ m).eval (x + 1) := by
      intro x
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have ha_m1 : (ascPochhammer ℝ (m + 1)).eval a =
        (ascPochhammer ℝ m).eval a * (a + (m : ℝ)) := ascPochhammer_succ_eval m a
    have ha1_m1 : (ascPochhammer ℝ (m + 1)).eval (a + 1) =
        (ascPochhammer ℝ m).eval (a + 1) * (a + 1 + (m : ℝ)) :=
      ascPochhammer_succ_eval m (a + 1)
    have ha_rel : a * (ascPochhammer ℝ m).eval (a + 1) =
        (ascPochhammer ℝ m).eval a * (a + (m : ℝ)) := by
      rw [← heval_succ_left a, ascPochhammer_succ_eval]
    have hb_m1 : (ascPochhammer ℝ (m + 1)).eval b =
        b * (ascPochhammer ℝ m).eval (b + 1) :=
      heval_succ_left b
    have hc_m1 : (ascPochhammer ℝ (m + 1)).eval c =
        (ascPochhammer ℝ m).eval c * (c + (m : ℝ)) := ascPochhammer_succ_eval m c
    have hc1_m1 : (ascPochhammer ℝ (m + 1)).eval (c + 1) =
        (ascPochhammer ℝ m).eval (c + 1) * (c + 1 + (m : ℝ)) :=
      ascPochhammer_succ_eval m (c + 1)
    have hc_rel : c * (ascPochhammer ℝ m).eval (c + 1) =
        (ascPochhammer ℝ m).eval c * (c + (m : ℝ)) := by
      rw [← heval_succ_left c, ascPochhammer_succ_eval]
    have hc1_rel : (c + 1) * (ascPochhammer ℝ m).eval (c + 2) =
        (ascPochhammer ℝ m).eval (c + 1) * (c + 1 + (m : ℝ)) := by
      have h1 := heval_succ_left (c + 1)
      rw [ascPochhammer_succ_eval] at h1
      rw [show c + 1 + 1 = c + 2 by ring] at h1
      exact h1.symm
    simp only [ordinaryHypergeometricCoefficient]
    rw [Nat.factorial_succ, Nat.cast_mul, ha_m1, ha1_m1, hb_m1, hc_m1, hc1_m1,
      ← ha_rel, ← hc_rel, ← hc1_rel]
    push_cast
    have hcm_ne : c + (m : ℝ) ≠ 0 := by simpa using hc m
    have hc1m_ne : c + 1 + (m : ℝ) ≠ 0 := by
      have h2 : c + 1 + (m : ℝ) = c + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h2]
      exact hc (m + 1)
    field_simp [hc0, hc1, hcm_ne, hc1m_ne, hpc_m, hpc1_m, hpc2_m, hm0_ne]
    linear_combination
      a * (ascPochhammer ℝ m).eval (a + 1) * b * (ascPochhammer ℝ m).eval (b + 1) * hc1_rel

/-- Auxiliary induction on `(ma, mb)` for Gauss's ${}_2F_1(a, b; c; 1)$ series identity
whenever $c > 0$, $c - a - b > 0$, $c - a > 0$, and $c - b > 0$. -/
private lemma hasSum_ordinaryHypergeometricCoefficient_one_aux :
    ∀ (ma mb : ℕ) {a b c : ℝ},
      0 < c → 0 < c - a - b → 0 < c - a → 0 < c - b →
      0 < a + ma → 0 < b + mb →
      HasSum (ordinaryHypergeometricCoefficient a b c)
        (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)))
  | 0, 0, a, b, c, hc, hcab, _, _, ha0, hb0 => by
    simp only [Nat.cast_zero, add_zero] at ha0 hb0
    exact hasSum_ordinaryHypergeometricCoefficient_one_of_pos ha0 hb0 (by linarith)
  | 0, mb + 1, a, b, c, hc, hcab, hca, hcb, ha0, hbm1 => by
    have hsymm := hasSum_ordinaryHypergeometricCoefficient_one_aux (mb + 1) 0
      (a := b) (b := a) (c := c) hc (by linarith) hcb hca hbm1 ha0
    have hfun : ordinaryHypergeometricCoefficient b a c = ordinaryHypergeometricCoefficient a b c :=
      funext (ordinaryHypergeometricCoefficient_symm b a c)
    rw [hfun] at hsymm
    have hval : Real.Gamma c * Real.Gamma (c - b - a) / (Real.Gamma (c - b) * Real.Gamma (c - a)) =
        Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
      congr 1
      · congr 2
        ring
      · ring
    rwa [hval] at hsymm
  | ma + 1, mb, a, b, c, hc, hcab, hca, hcb, ham1, hbm => by
    by_cases ha0 : a = 0
    · subst ha0
      have hcoeff : ordinaryHypergeometricCoefficient 0 b c = Pi.single 0 1 := by
        ext k
        cases k with
        | zero => simp [ordinaryHypergeometricCoefficient]
        | succ n =>
          have hp0 : (ascPochhammer ℝ (n + 1)).eval (0 : ℝ) = 0 :=
            ascPochhammer_ne_zero_eval_zero (S := ℝ) (Nat.succ_ne_zero n)
          simp [ordinaryHypergeometricCoefficient, hp0]
      have hGc_ne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
      have hGcb_ne : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos hcb).ne'
      rw [hcoeff]
      have hval : Real.Gamma c * Real.Gamma (c - 0 - b) /
          (Real.Gamma (c - 0) * Real.Gamma (c - b)) = 1 := by
        simp only [sub_zero]
        field_simp [hGc_ne, hGcb_ne]
      rw [hval]
      exact hasSum_single 0 fun k hk ↦ Pi.single_eq_of_ne hk 1
    · have ha1_ma : 0 < (a + 1) + ma := by
        have : (a + 1) + (ma : ℝ) = a + ((ma + 1 : ℕ) : ℝ) := by push_cast; ring
        linarith
      have h1 := hasSum_ordinaryHypergeometricCoefficient_one_aux ma mb
        (a := a + 1) (b := b) (c := c + 1)
        (by linarith) (by linarith) (by linarith) (by linarith) ha1_ma hbm
      have h2 : HasSum (ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 2))
          (Real.Gamma (c + 2) * Real.Gamma ((c + 2) - (a + 1) - (b + 1)) /
            (Real.Gamma ((c + 2) - (a + 1)) * Real.Gamma ((c + 2) - (b + 1)))) := by
        cases mb with
        | zero =>
          simp only [Nat.cast_zero, add_zero] at hbm
          exact hasSum_ordinaryHypergeometricCoefficient_one_aux ma 0
            (a := a + 1) (b := b + 1) (c := c + 2)
            (by linarith) (by linarith) (by linarith) (by linarith) ha1_ma (by
              simp only [Nat.cast_zero, add_zero]
              linarith)
        | succ k =>
          have hb1_k : 0 < (b + 1) + k := by
            have : (b + 1) + (k : ℝ) = b + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
            linarith
          exact hasSum_ordinaryHypergeometricCoefficient_one_aux ma k
            (a := a + 1) (b := b + 1) (c := c + 2)
            (by linarith) (by linarith) (by linarith) (by linarith) ha1_ma hb1_k
      let tail : ℕ → ℝ := fun k ↦ Nat.casesOn k (0 : ℝ) fun m ↦
        ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 2) m
      have htail : HasSum tail
          (Real.Gamma (c + 2) * Real.Gamma ((c + 2) - (a + 1) - (b + 1)) /
            (Real.Gamma ((c + 2) - (a + 1)) * Real.Gamma ((c + 2) - (b + 1)))) := by
        rw [← hasSum_nat_add_iff' 1]
        simp [tail, h2]
      have hcomb := h1.sub (htail.mul_left (b * (c - a) / (c * (c + 1))))
      have hfun : (fun k ↦ ordinaryHypergeometricCoefficient (a + 1) b (c + 1) k -
          (b * (c - a) / (c * (c + 1))) * tail k) =
          ordinaryHypergeometricCoefficient a b c := by
        ext k
        exact (ordinaryHypergeometricCoefficient_contiguous_shift
          (fun j ↦ by positivity) k).symm
      rw [hfun] at hcomb
      have hGc_ne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
      have hGca_ne : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos hca).ne'
      have hGcb_ne : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos hcb).ne'
      have hGc1_eq : Real.Gamma (c + 1) = c * Real.Gamma c := Real.Gamma_add_one hc.ne'
      have hGc2_eq : Real.Gamma (c + 2) = (c + 1) * (c * Real.Gamma c) := by
        rw [show c + 2 = (c + 1) + 1 by ring, Real.Gamma_add_one (by linarith), hGc1_eq]
      have hGca1_eq : Real.Gamma (c + 1 - a) = (c - a) * Real.Gamma (c - a) := by
        rw [show c + 1 - a = (c - a) + 1 by ring, Real.Gamma_add_one hca.ne']
      have hGcb1_eq : Real.Gamma (c + 1 - b) = (c - b) * Real.Gamma (c - b) := by
        rw [show c + 1 - b = (c - b) + 1 by ring, Real.Gamma_add_one hcb.ne']
      have harg1 : (c + 1) - (a + 1) - b = c - a - b := by ring
      have harg2 : (c + 1) - (a + 1) = c - a := by ring
      have harg4 : (c + 2) - (a + 1) - (b + 1) = c - a - b := by ring
      have harg5 : (c + 2) - (a + 1) = c + 1 - a := by ring
      have harg6 : (c + 2) - (b + 1) = c + 1 - b := by ring
      have hc1_ne : c + 1 ≠ 0 := by linarith
      have hval :
          Real.Gamma (c + 1) * Real.Gamma ((c + 1) - (a + 1) - b) /
              (Real.Gamma ((c + 1) - (a + 1)) * Real.Gamma ((c + 1) - b)) -
            b * (c - a) / (c * (c + 1)) *
              (Real.Gamma (c + 2) * Real.Gamma ((c + 2) - (a + 1) - (b + 1)) /
                (Real.Gamma ((c + 2) - (a + 1)) * Real.Gamma ((c + 2) - (b + 1)))) =
          Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
        rw [harg1, harg2, harg4, harg5, harg6, hGc1_eq, hGc2_eq, hGca1_eq, hGcb1_eq]
        field_simp [hc.ne', hc1_ne, hca.ne', hcb.ne', hGc_ne, hGca_ne, hGcb_ne]
      rwa [hval] at hcomb
termination_by ma mb => (ma + mb, mb)

/-- **Gauss's ${}_2F_1(a, b; c; 1)$ series identity for all real parameters with $c > 0$,
$c - a - b > 0$, $c - a > 0$, and $c - b > 0$**:
$$\sum_{n=0}^\infty \frac{(a)_n (b)_n}{(c)_n n!}
  = \frac{\Gamma(c)\Gamma(c - a - b)}{\Gamma(c - a)\Gamma(c - b)}.$$ -/
theorem hasSum_ordinaryHypergeometricCoefficient_one_of_sub_pos {a b c : ℝ}
    (hc : 0 < c) (hcab : 0 < c - a - b) (hca : 0 < c - a) (hcb : 0 < c - b) :
    HasSum (ordinaryHypergeometricCoefficient a b c)
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) := by
  obtain ⟨ma, hma⟩ := exists_nat_gt (-a)
  obtain ⟨mb, hmb⟩ := exists_nat_gt (-b)
  exact hasSum_ordinaryHypergeometricCoefficient_one_aux ma mb hc hcab hca hcb
    (by linarith) (by linarith)

/-- **Gauss's unit-argument limit (eq. (2.1))**: for any real $a, b, c$ with $c > 0$,
$c - a - b > 0$, $c - a > 0$, and $c - b > 0$,
$$\lim_{x \to 1^-} {}_2F_1(a, b; c; x)
  = \frac{\Gamma(c)\Gamma(c - a - b)}{\Gamma(c - a)\Gamma(c - b)}.$$ -/
theorem tendsto_ordinaryHypergeometric_one_of_sub_pos {a b c : ℝ}
    (hc : 0 < c) (hcab : 0 < c - a - b) (hca : 0 < c - a) (hcb : 0 < c - b) :
    Tendsto (ordinaryHypergeometric a b c) (𝓝[<] 1)
      (nhds (Real.Gamma c * Real.Gamma (c - a - b) /
        (Real.Gamma (c - a) * Real.Gamma (c - b)))) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (-a) (-b))
  have hm_a : 0 < a + m := by
    have : -a < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    linarith
  have hm_b : 0 < b + m := by
    have : -b < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
    linarith
  have hu_summ : Summable (fun n : ℕ ↦ |ordinaryHypergeometricCoefficient a b c n|) := by
    rw [← summable_nat_add_iff m]
    let sgn : ℝ := if 0 ≤ ordinaryHypergeometricCoefficient a b c m then 1 else -1
    have hsgn_abs : ∀ k : ℕ,
        |ordinaryHypergeometricCoefficient a b c (k + m)| =
          sgn * ordinaryHypergeometricCoefficient a b c (k + m) := by
      intro k
      induction k with
      | zero =>
        simp only [zero_add, sgn]
        split_ifs with h0
        · rw [abs_of_nonneg h0, one_mul]
        · rw [abs_of_neg (lt_of_not_ge h0), neg_one_mul]
      | succ k ih =>
        have hstep : ordinaryHypergeometricCoefficient a b c (k + 1 + m) =
            ((a + ((k + m : ℕ) : ℝ)) * (b + ((k + m : ℕ) : ℝ)) /
              ((c + ((k + m : ℕ) : ℝ)) * (((k + m : ℕ) : ℝ) + 1))) *
            ordinaryHypergeometricCoefficient a b c (k + m) := by
          have hk1 : k + 1 + m = (k + m) + 1 := by omega
          rw [hk1]
          simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval,
            Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have h1 : (((k + m : ℕ) : ℝ) + 1) ≠ 0 := by positivity
          have h2 : c + ((k + m : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2]
        have hfac_pos : 0 < (a + ((k + m : ℕ) : ℝ)) * (b + ((k + m : ℕ) : ℝ)) /
            ((c + ((k + m : ℕ) : ℝ)) * (((k + m : ℕ) : ℝ) + 1)) := by
          have ha' : 0 < a + ((k + m : ℕ) : ℝ) := by
            push_cast
            linarith [Nat.cast_nonneg (α := ℝ) k]
          have hb' : 0 < b + ((k + m : ℕ) : ℝ) := by
            push_cast
            linarith [Nat.cast_nonneg (α := ℝ) k]
          exact div_pos (mul_pos ha' hb') (by positivity)
        rw [hstep, abs_mul, abs_of_pos hfac_pos, ih]
        ring
    simp_rw [hsgn_abs]
    have hbase :=
      (hasSum_ordinaryHypergeometricCoefficient_one_of_sub_pos hc hcab hca hcb).summable
    exact (hbase.comp_injective (add_left_injective m)).mul_left sgn
  let f : ℕ → ℝ → ℝ := fun n x ↦ ordinaryHypergeometricCoefficient a b c n * x ^ n
  have hf_cont : ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, f n x) (Icc (0 : ℝ) 1) := by
    refine continuousOn_tsum (u := fun n ↦ |ordinaryHypergeometricCoefficient a b c n|)
      (fun n ↦ by fun_prop) hu_summ fun n x hx ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht := (hf_cont 1 h1).tendsto
  have hnhds : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 1 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
  have heq : (fun x : ℝ ↦ ∑' n : ℕ, f n x) =ᶠ[𝓝[<] 1] ordinaryHypergeometric a b c := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    rw [ordinaryHypergeometric_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp [f]
  have htsum_one : ∑' n : ℕ, f n 1 =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
    simpa [f] using
      (hasSum_ordinaryHypergeometricCoefficient_one_of_sub_pos hc hcab hca hcb).tsum_eq
  rw [htsum_one] at ht
  refine (ht.mono_left hnhds).congr' ?_
  filter_upwards [heq] with x hx
  rw [hx]

/-- Specialization of `tendsto_ordinaryHypergeometric_one_of_sub_pos` to
${}_2F_1(-\alpha/2, n - \alpha/2; n + 1; x)$ for $\alpha > -1$ and $n \in \mathbb{N}$:
$$\lim_{x \to 1^-} {}_2F_1\left(-\frac{\alpha}{2}, n - \frac{\alpha}{2}; n + 1; x\right)
  = \frac{\Gamma(n + 1)\Gamma(1 + \alpha)}{\Gamma(n + 1 + \alpha/2)\Gamma(1 + \alpha/2)}.$$ -/
theorem tendsto_ordinaryHypergeometric_one_of_neg_half {α : ℝ} (hα : -1 < α) (n : ℕ) :
    Tendsto (ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1)) (𝓝[<] 1)
      (nhds (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (1 + α) /
        (Real.Gamma ((n : ℝ) + 1 + α / 2) * Real.Gamma (1 + α / 2)))) := by
  have hc : 0 < (n : ℝ) + 1 := by positivity
  have hcab : 0 < ((n : ℝ) + 1) - (-(α / 2)) - ((n : ℝ) - α / 2) := by linarith
  have hca : 0 < ((n : ℝ) + 1) - (-(α / 2)) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcb : 0 < ((n : ℝ) + 1) - ((n : ℝ) - α / 2) := by linarith
  have ht := tendsto_ordinaryHypergeometric_one_of_sub_pos hc hcab hca hcb
  have h1 : ((n : ℝ) + 1) - (-(α / 2)) - ((n : ℝ) - α / 2) = 1 + α := by ring
  have h2 : ((n : ℝ) + 1) - (-(α / 2)) = (n : ℝ) + 1 + α / 2 := by ring
  have h3 : ((n : ℝ) + 1) - ((n : ℝ) - α / 2) = 1 + α / 2 := by ring
  rwa [h1, h2, h3] at ht

/-! ### Section 2.3: Subharmonicity from the Laplacian -/

/-- **Subharmonicity from nonnegative Laplacian (Section 2.3, Conclusion 2)**: if
$U \subseteq \mathbb{C}$ is open and $v : \mathbb{C} \to \mathbb{R}$ is $C^2$ on $U$ with
$\Delta v(z) \ge 0$ for all $z \in U$, then $v$ is subharmonic on $U$
(`TauCeti.SubharmonicOn v U`). -/
theorem subharmonicOn_of_contDiffOn_laplacian_nonneg {U : Set ℂ} (hU : IsOpen U)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 2 v U) (hΔ : ∀ z ∈ U, 0 ≤ Laplacian.laplacian v z) :
    TauCeti.SubharmonicOn v U := by
  refine ⟨hv.continuousOn, fun z hz ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hrU : closedBall z r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hεU
  exact TauCeti.le_setAverage_ball_of_laplacian_nonneg
    (hv.mono (ball_subset_closedBall.trans hrU)) (hv.continuousOn.mono hrU)
    (fun w hw ↦ hΔ w (hrU (ball_subset_closedBall hw))) hr.1

/-- **Failure of subharmonicity where the Laplacian is strictly negative**: if
$U \subseteq \mathbb{C}$ is open, $v : \mathbb{C} \to \mathbb{R}$ is $C^2$ on $U$, and
$\Delta v(z_0) < 0$ at some $z_0 \in U$, then $v$ is not subharmonic on $U$. -/
theorem not_subharmonicOn_of_laplacian_neg_at {U : Set ℂ} (hU : IsOpen U)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 2 v U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hΔ : Laplacian.laplacian v z₀ < 0) :
    ¬ TauCeti.SubharmonicOn v U := by
  intro hsub
  have hΔ_cont : ContinuousOn (Laplacian.laplacian v) U := hv.continuousOn_laplacian hU
  have hneg_nhds : ∀ᶠ z in 𝓝 z₀, Laplacian.laplacian v z < Laplacian.laplacian v z₀ / 2 :=
    (hΔ_cont.continuousAt (hU.mem_nhds hz₀)).eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hneg_nhds
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  let r₀ : ℝ := min (δ / 2) ε
  have hr₀ : 0 < r₀ := lt_min (half_pos hδ) hε
  have hfreq := hsub.frequently_le_setAverage z₀ hz₀
  obtain ⟨r, hr_le, hr_pos, hr_lt⟩ :=
    (hfreq.and_eventually (Ioo_mem_nhdsGT hr₀)).exists
  have hr_closed : closedBall z₀ r ⊆ U :=
    (closedBall_subset_closedBall (hr_lt.le.trans (min_le_right _ _))).trans hεU
  have hr_strict :
      ∀ w ∈ closedBall z₀ r, Laplacian.laplacian v w < Laplacian.laplacian v z₀ / 2 := by
    intro w hw
    apply hδ_ball w
    rw [Metric.mem_ball]
    have hr_lt_δ : r < δ :=
      lt_of_lt_of_le hr_lt ((min_le_left (δ / 2) ε).trans (half_lt_self hδ).le)
    exact (Metric.mem_closedBall.mp hw).trans_lt hr_lt_δ
  have hsub_neg : (-v) z₀ ≤ ⨍ w in ball z₀ r, (-v) w := by
    refine TauCeti.le_setAverage_ball_of_laplacian_nonneg
      (hv.neg.mono (ball_subset_closedBall.trans hr_closed))
      (hv.continuousOn.neg.mono hr_closed) (fun w hw ↦ ?_) hr_pos
    rw [InnerProductSpace.laplacian_neg, Pi.neg_apply, neg_nonneg]
    have hlt := hr_strict w (ball_subset_closedBall hw)
    linarith
  rw [Pi.neg_apply] at hsub_neg
  simp_rw [Pi.neg_apply] at hsub_neg
  rw [setAverage_eq, integral_neg, smul_neg, ← setAverage_eq] at hsub_neg
  have heq_avg : ⨍ w in ball z₀ r, v w = v z₀ := by linarith
  let η : ℝ := (-Laplacian.laplacian v z₀) / 8
  have hη : 0 < η := by
    dsimp only [η]
    linarith
  let g : ℂ → ℝ := fun w ↦ -v w - η * ‖w - z₀‖ ^ 2
  have hq_c2 : ContDiff ℝ 2 (fun w : ℂ ↦ η * ‖w - z₀‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hg_c2_U : ContDiffOn ℝ 2 g U := hv.neg.sub hq_c2.contDiffOn
  have hg_Δ : ∀ w ∈ ball z₀ r, 0 ≤ Laplacian.laplacian g w := by
    intro w hw
    have hwU : w ∈ U := hr_closed (ball_subset_closedBall hw)
    have hv_at : ContDiffAt ℝ 2 (-v) w := hv.neg.contDiffAt (hU.mem_nhds hwU)
    have hg_eq : g = -v - fun y : ℂ ↦ η * ‖y - z₀‖ ^ 2 := rfl
    rw [hg_eq, hv_at.laplacian_sub hq_c2.contDiffAt, InnerProductSpace.laplacian_neg,
      Pi.neg_apply]
    have hlap_q : Laplacian.laplacian (fun y : ℂ ↦ η * ‖y - z₀‖ ^ 2) w = 4 * η := by
      have hsmul : (fun y : ℂ ↦ η * ‖y - z₀‖ ^ 2) = η • fun y : ℂ ↦ ‖y - z₀‖ ^ 2 := rfl
      have hbase_c2 : ContDiffAt ℝ 2 (fun y : ℂ ↦ ‖y - z₀‖ ^ 2) w :=
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
      rw [hsmul, InnerProductSpace.laplacian_smul η hbase_c2, smul_eq_mul]
      have hshift : (fun y : ℂ ↦ ‖y - z₀‖ ^ 2) = fun y : ℂ ↦ ‖y + (-z₀)‖ ^ 2 := by
        ext y
        rw [sub_eq_add_neg]
      rw [hshift, TauCeti.laplacian_comp_add_right (fun y : ℂ ↦ ‖y‖ ^ 2) (-z₀)]
      dsimp only
      have hdim : Module.finrank ℝ ℂ = 2 := by
        rw [Module.finrank_eq_card_basis Complex.basisOneI]
        simp
      rw [TauCeti.laplacian_norm_sq, hdim]
      push_cast
      ring
    rw [hlap_q]
    have hvw : Laplacian.laplacian v w < Laplacian.laplacian v z₀ / 2 :=
      hr_strict w (ball_subset_closedBall hw)
    dsimp only [η]
    linarith
  have hg_avg := TauCeti.le_setAverage_ball_of_laplacian_nonneg (μ := volume)
    (hg_c2_U.mono (ball_subset_closedBall.trans hr_closed))
    (hg_c2_U.continuousOn.mono hr_closed) hg_Δ hr_pos
  have hint_v : IntegrableOn v (ball z₀ r) :=
    ((hv.continuousOn.mono hr_closed).integrableOn_compact
      (isCompact_closedBall z₀ r)).mono_set ball_subset_closedBall
  have hint_q : IntegrableOn (fun w : ℂ ↦ η * ‖w - z₀‖ ^ 2) (ball z₀ r) :=
    ((continuous_const.mul
      ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ r)).mono_set ball_subset_closedBall
  have hg_rew : ⨍ w in ball z₀ r, g w =
      -(⨍ w in ball z₀ r, v w) - ⨍ w in ball z₀ r, η * ‖w - z₀‖ ^ 2 := by
    have hfun : g = (-v) - (fun w : ℂ ↦ η * ‖w - z₀‖ ^ 2) := rfl
    rw [hfun, setAverage_sub hint_v.neg hint_q, setAverage_eq]
    simp_rw [Pi.neg_apply]
    rw [integral_neg, smul_neg, ← setAverage_eq]
  rw [hg_rew, heq_avg] at hg_avg
  have hgz₀ : g z₀ = -v z₀ := by simp [g]
  rw [hgz₀] at hg_avg
  have hq_pos : 0 < ⨍ w in ball z₀ r, η * ‖w - z₀‖ ^ 2 := by
    have hmeas_pos : 0 < volume (ball z₀ r) := measure_ball_pos volume z₀ hr_pos
    have hmeas_lt : volume (ball z₀ r) < ⊤ := measure_ball_lt_top (μ := volume)
    rw [setAverage_eq, smul_eq_mul, Measure.real]
    refine mul_pos (inv_pos.mpr (ENNReal.toReal_pos hmeas_pos.ne' hmeas_lt.ne)) ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_ball fun w _ ↦ by positivity) hint_q]
    have hsupp : ball z₀ r \ {z₀} ⊆
        (Function.support (fun w : ℂ ↦ η * ‖w - z₀‖ ^ 2)) ∩ ball z₀ r := by
      intro w ⟨hw_ball, hw0⟩
      refine ⟨?_, hw_ball⟩
      simp only [Function.mem_support, ne_eq, mul_eq_zero, hη.ne', false_or, sq_eq_zero_iff,
        norm_eq_zero, sub_eq_zero]
      exact hw0
    refine lt_of_lt_of_le ?_ (measure_mono hsupp)
    have hsing : volume ({z₀} : Set ℂ) = 0 := measure_singleton z₀
    rw [measure_sdiff (singleton_subset_iff.mpr (mem_ball_self hr_pos))
      (measurableSet_singleton z₀).nullMeasurableSet (by simp [hsing]), hsing, tsub_zero]
    exact hmeas_pos
  linarith

/-! ### Section 2.5: Biernacki–Krzyż power-series quotient monotonicity (Lemma 2.5) -/

private lemma summable_succ_nat_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q ^ n) := by
  let b : ℝ := (q + 1) / 2
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (q / b) ^ n) atTop (nhds 0) := by
    have hqb0 : 0 ≤ q / b := div_nonneg hq0 (by dsimp only [b]; linarith)
    have hqb1 : q / b < 1 :=
      (div_lt_one (by dsimp only [b]; linarith)).mpr (by dsimp only [b]; linarith)
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hqb0 hqb1
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (q / b) ^ n) atTop (nhds 0) :=
      tendsto_self_mul_const_pow_of_lt_one hqb0 hqb1
    have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (q / b) ^ n + (q / b) ^ n) atTop (nhds (0 + 0)) :=
      h2.add h1
    rw [zero_add] at h3
    refine h3.congr fun n ↦ ?_
    push_cast
    ring
  obtain ⟨M, hM⟩ := hlim.bddAbove_range
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hb0 hb1).mul_left (max M 0))
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hn_le : ((n + 1 : ℕ) : ℝ) * (q / b) ^ n ≤ max M 0 :=
    (hM (mem_range_self n)).trans (le_max_left _ _)
  calc
    ((n + 1 : ℕ) : ℝ) * q ^ n = (((n + 1 : ℕ) : ℝ) * (q / b) ^ n) * b ^ n := by
      rw [div_pow]
      field_simp [hb_pos.ne']
    _ ≤ max M 0 * b ^ n := mul_le_mul_of_nonneg_right hn_le (pow_nonneg hb0 n)

/-- **Lemma 2.5 (Biernacki–Krzyż / Ponnusamy–Vuorinen / Yang–Chu–Wang)**: let
$R(x) = \sum_{n=0}^\infty r_n x^n$ and $S(x) = \sum_{n=0}^\infty s_n x^n$ converge for $|x| < r$
($r > 0$) with $s_n > 0$ for all $n$. If the sequence $n \mapsto r_n / s_n$ is monotone increasing
and not constant, then $x \mapsto R(x) / S(x)$ is strictly increasing on $(0, r)$. -/
theorem powerSeries_div_strictMonoOn {r : ℝ} (hr : 0 < r)
    {rseq sseq : ℕ → ℝ}
    (hr_conv : ∀ x : ℝ, |x| < r → Summable fun n : ℕ ↦ rseq n * x ^ n)
    (hs_conv : ∀ x : ℝ, |x| < r → Summable fun n : ℕ ↦ sseq n * x ^ n)
    (hs_pos : ∀ n : ℕ, 0 < sseq n)
    (hmono : Monotone fun n : ℕ ↦ rseq n / sseq n)
    (hnonconst : ∃ m : ℕ, rseq 0 / sseq 0 < rseq m / sseq m) :
    StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, rseq n * x ^ n) / (∑' n : ℕ, sseq n * x ^ n))
      (Ioo (0 : ℝ) r) := by
  have hgeom_bound : ∀ (aseq : ℕ → ℝ),
      (∀ x : ℝ, |x| < r → Summable fun n : ℕ ↦ aseq n * x ^ n) →
      ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < r →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |aseq n| * ρ ^ n ≤ M := by
    intro aseq ha_conv ρ hρ0 hρr
    have hlim : Tendsto (fun n : ℕ ↦ aseq n * ρ ^ n) atTop (nhds 0) := by
      simpa [Nat.cofinite_eq_atTop] using
        (ha_conv ρ (by rw [abs_of_nonneg hρ0]; exact hρr)).tendsto_cofinite_zero
    obtain ⟨M, hM⟩ := hlim.norm.bddAbove_range
    refine ⟨max M 0, le_max_right _ _, fun n ↦ ?_⟩
    have hn : ‖aseq n * ρ ^ n‖ ≤ M := hM (mem_range_self n)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hρ0] at hn
    exact hn.trans (le_max_left _ _)
  have hnorm_summ : ∀ (aseq : ℕ → ℝ),
      (∀ x : ℝ, |x| < r → Summable fun n : ℕ ↦ aseq n * x ^ n) →
      ∀ {x : ℝ}, |x| < r → Summable fun n : ℕ ↦ ‖aseq n * x ^ n‖ := by
    intro aseq ha_conv x hx
    let ρ : ℝ := (|x| + r) / 2
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith [abs_nonneg x]
    have hρr : ρ < r := by dsimp only [ρ]; linarith
    obtain ⟨M, _, hM⟩ := hgeom_bound aseq ha_conv hρ0 hρr
    by_cases hx0 : x = 0
    · subst hx0
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := Finset.mem_singleton.not.mp hn
      simp [hn0]
    · have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [abs_pos.mpr hx0]
      let q : ℝ := |x| / ρ
      have hq0 : 0 ≤ q := div_nonneg (abs_nonneg x) hρ_pos.le
      have hq1 : q < 1 := (div_lt_one hρ_pos).mpr (by dsimp only [ρ]; linarith)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc
        |aseq n| * |x| ^ n = |aseq n| * (ρ ^ n * q ^ n) := by
          have hq_mul : ρ * q = |x| := mul_div_cancel₀ _ hρ_pos.ne'
          rw [← mul_pow, hq_mul]
        _ = (|aseq n| * ρ ^ n) * q ^ n := by ring
        _ ≤ M * q ^ n := mul_le_mul_of_nonneg_right (hM n) (pow_nonneg hq0 n)
  have hderiv_series : ∀ (aseq : ℕ → ℝ),
      (∀ x : ℝ, |x| < r → Summable fun n : ℕ ↦ aseq n * x ^ n) →
      ∀ {x : ℝ}, |x| < r →
      HasDerivAt (fun y : ℝ ↦ ∑' n : ℕ, aseq n * y ^ n)
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * aseq (n + 1) * x ^ n) x := by
    intro aseq ha_conv x hx
    let ρ : ℝ := (|x| + r) / 2
    have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith [abs_nonneg x]
    have hρr : ρ < r := by dsimp only [ρ]; linarith
    let σ : ℝ := (ρ + r) / 2
    have hσ0 : 0 < σ := by dsimp only [σ]; linarith
    have hσr : σ < r := by dsimp only [σ]; linarith
    obtain ⟨M, _, hM⟩ := hgeom_bound aseq ha_conv hσ0.le hσr
    let q : ℝ := ρ / σ
    have hq0 : 0 ≤ q := div_nonneg hρ0.le hσ0.le
    have hq1 : q < 1 := (div_lt_one hσ0).mpr (by dsimp only [σ]; linarith)
    let u : ℕ → ℝ := fun m ↦ match m with
      | 0 => 0
      | n + 1 => ((n + 1 : ℕ) : ℝ) * (M / σ) * q ^ n
    have hu_summ : Summable u := by
      rw [← summable_nat_add_iff 1]
      simpa [u, mul_left_comm, mul_assoc] using (summable_succ_nat_mul_pow hq0 hq1).mul_left (M / σ)
    have hderiv_term : ∀ (m : ℕ) (y : ℝ), y ∈ Ioo (-ρ) ρ →
        HasDerivAt (fun w : ℝ ↦ aseq m * w ^ m)
          (((m : ℝ) * aseq m * y ^ (m - 1))) y := fun m y _ ↦
      ((hasDerivAt_pow m y).const_mul (aseq m)).congr_deriv (by ring)
    have hbound_term : ∀ (m : ℕ) (y : ℝ), y ∈ Ioo (-ρ) ρ →
        ‖(m : ℝ) * aseq m * y ^ (m - 1)‖ ≤ u m := by
      intro m y hy
      cases m with
      | zero => simp [u]
      | succ n =>
        dsimp only [u]
        rw [Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg _)]
        have hyρ : |y| ≤ ρ := (abs_lt.mpr hy).le
        have hq_mul : σ * q = ρ := mul_div_cancel₀ _ hσ0.ne'
        calc
          ((n + 1 : ℕ) : ℝ) * |aseq (n + 1)| * |y| ^ n
            ≤ ((n + 1 : ℕ) : ℝ) * |aseq (n + 1)| * ρ ^ n := by gcongr
          _ = ((n + 1 : ℕ) : ℝ) * ((|aseq (n + 1)| * σ ^ (n + 1)) / σ) * q ^ n := by
              rw [← hq_mul, mul_pow, pow_succ]
              field_simp [hσ0.ne']
          _ ≤ ((n + 1 : ℕ) : ℝ) * (M / σ) * q ^ n := by
              gcongr
              exact hM (n + 1)
    have hx_mem : x ∈ Ioo (-ρ) ρ := abs_lt.mp (by dsimp only [ρ]; linarith)
    have hd := hasDerivAt_tsum_of_isPreconnected (t := Ioo (-ρ) ρ) (y₀ := 0) hu_summ
      isOpen_Ioo (convex_Ioo (-ρ) ρ).isPreconnected hderiv_term hbound_term
      (⟨neg_lt_zero.mpr hρ0, hρ0⟩) (ha_conv 0 (by simp [hr])) hx_mem
    refine hd.congr_deriv ?_
    have hsum_d : HasSum (fun m : ℕ ↦ (m : ℝ) * aseq m * x ^ (m - 1))
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * aseq (n + 1) * x ^ n) := by
      rw [← hasSum_nat_add_iff' 1]
      have h0 : ∑ i ∈ Finset.range 1, (i : ℝ) * aseq i * x ^ (i - 1) = 0 := by simp
      rw [h0, sub_zero]
      refine Summable.hasSum ?_
      have hsub : Summable (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℝ) * aseq (n + 1) * x ^ n‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (hu_summ.comp_injective (add_left_injective 1))
        exact hbound_term (n + 1) x hx_mem
      exact hsub.of_norm
    exact hsum_d.tsum_eq
  let R : ℝ → ℝ := fun x ↦ ∑' n : ℕ, rseq n * x ^ n
  let S : ℝ → ℝ := fun x ↦ ∑' n : ℕ, sseq n * x ^ n
  have hS_pos : ∀ x ∈ Ioo (0 : ℝ) r, 0 < S x := by
    intro x hx
    have hx_abs : |x| < r := by rw [abs_of_pos hx.1]; exact hx.2
    refine (hs_conv x hx_abs).tsum_pos (fun n ↦ mul_nonneg (hs_pos n).le (pow_nonneg hx.1.le n))
      0 (by simp [hs_pos 0])
  have hquot_deriv_pos : ∀ x ∈ Ioo (0 : ℝ) r, 0 < deriv (R / S) x := by
    intro x hx
    have hx_abs : |x| < r := by rw [abs_of_pos hx.1]; exact hx.2
    have hR_d : HasDerivAt R (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * rseq (n + 1) * x ^ n) x :=
      hderiv_series rseq hr_conv hx_abs
    have hS_d : HasDerivAt S (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * sseq (n + 1) * x ^ n) x :=
      hderiv_series sseq hs_conv hx_abs
    have hSx_ne : S x ≠ 0 := (hS_pos x hx).ne'
    rw [(hR_d.div hS_d hSx_ne).deriv]
    refine div_pos ?_ (sq_pos_of_pos (hS_pos x hx))
    have hdR_norm : Summable fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℝ) * rseq (n + 1) * x ^ n‖ := by
      let ρ : ℝ := (|x| + r) / 2
      have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith [abs_nonneg x]
      have hρr : ρ < r := by dsimp only [ρ]; linarith
      obtain ⟨M, _, hM⟩ := hgeom_bound rseq hr_conv hρ0.le hρr
      let q : ℝ := |x| / ρ
      have hq0 : 0 ≤ q := div_nonneg (abs_nonneg x) hρ0.le
      have hq1 : q < 1 := (div_lt_one hρ0).mpr (by dsimp only [ρ]; linarith)
      have hq_mul : ρ * q = |x| := mul_div_cancel₀ _ hρ0.ne'
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_succ_nat_mul_pow hq0 hq1).mul_left (M / ρ))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        ((n + 1 : ℕ) : ℝ) * |rseq (n + 1)| * |x| ^ n
          = ((n + 1 : ℕ) : ℝ) * ((|rseq (n + 1)| * ρ ^ (n + 1)) / ρ) * q ^ n := by
              rw [← hq_mul, mul_pow, pow_succ]
              field_simp [hρ0.ne']
        _ = ((|rseq (n + 1)| * ρ ^ (n + 1)) / ρ) * (((n + 1 : ℕ) : ℝ) * q ^ n) := by ring
        _ ≤ (M / ρ) * (((n + 1 : ℕ) : ℝ) * q ^ n) := by
              gcongr
              exact hM (n + 1)
    have hdS_norm : Summable fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℝ) * sseq (n + 1) * x ^ n‖ := by
      let ρ : ℝ := (|x| + r) / 2
      have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith [abs_nonneg x]
      have hρr : ρ < r := by dsimp only [ρ]; linarith
      obtain ⟨M, _, hM⟩ := hgeom_bound sseq hs_conv hρ0.le hρr
      let q : ℝ := |x| / ρ
      have hq0 : 0 ≤ q := div_nonneg (abs_nonneg x) hρ0.le
      have hq1 : q < 1 := (div_lt_one hρ0).mpr (by dsimp only [ρ]; linarith)
      have hq_mul : ρ * q = |x| := mul_div_cancel₀ _ hρ0.ne'
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_succ_nat_mul_pow hq0 hq1).mul_left (M / ρ))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        ((n + 1 : ℕ) : ℝ) * |sseq (n + 1)| * |x| ^ n
          = ((n + 1 : ℕ) : ℝ) * ((|sseq (n + 1)| * ρ ^ (n + 1)) / ρ) * q ^ n := by
              rw [← hq_mul, mul_pow, pow_succ]
              field_simp [hρ0.ne']
        _ = ((|sseq (n + 1)| * ρ ^ (n + 1)) / ρ) * (((n + 1 : ℕ) : ℝ) * q ^ n) := by ring
        _ ≤ (M / ρ) * (((n + 1 : ℕ) : ℝ) * q ^ n) := by
              gcongr
              exact hM (n + 1)
    have hprod1 := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hdR_norm
      (hnorm_summ sseq hs_conv hx_abs)
    have hprod2 := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (hnorm_summ rseq hr_conv hx_abs) hdS_norm
    dsimp only [R, S]
    rw [hprod1, hprod2]
    let c : ℕ → ℝ := fun n ↦
      ∑ j ∈ Finset.range (n + 2),
        (2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ)) * rseq j * sseq (n + 1 - j)
    have hc_eq : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1),
          (((k + 1 : ℕ) : ℝ) * rseq (k + 1) * x ^ k) * (sseq (n - k) * x ^ (n - k))) -
        (∑ k ∈ Finset.range (n + 1),
          (rseq k * x ^ k) * (((n - k + 1 : ℕ) : ℝ) * sseq (n - k + 1) * x ^ (n - k))) =
        c n * x ^ n := by
      intro n
      have hpow : ∀ k ∈ Finset.range (n + 1), x ^ k * x ^ (n - k) = x ^ n := fun k hk ↦ by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      have hs1 :
          (∑ k ∈ Finset.range (n + 1),
            (((k + 1 : ℕ) : ℝ) * rseq (k + 1) * x ^ k) * (sseq (n - k) * x ^ (n - k))) =
          (∑ j ∈ Finset.range (n + 2), (j : ℝ) * rseq j * sseq (n + 1 - j)) * x ^ n := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub]
        calc
          (((k + 1 : ℕ) : ℝ) * rseq (k + 1) * x ^ k) * (sseq (n - k) * x ^ (n - k))
            = (((k + 1 : ℕ) : ℝ) * rseq (k + 1) * sseq (n - k)) * (x ^ k * x ^ (n - k)) := by ring
          _ = (((k + 1 : ℕ) : ℝ) * rseq (k + 1) * sseq (n - k)) * x ^ n := by rw [hpow k hk]
      have hs2 :
          (∑ k ∈ Finset.range (n + 1),
            (rseq k * x ^ k) * (((n - k + 1 : ℕ) : ℝ) * sseq (n - k + 1) * x ^ (n - k))) =
          (∑ j ∈ Finset.range (n + 2), ((n + 1 - j : ℕ) : ℝ) * rseq j * sseq (n + 1 - j)) *
            x ^ n := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : n + 1 - k = n - k + 1 := by omega
        rw [hsub]
        calc
          (rseq k * x ^ k) * (((n - k + 1 : ℕ) : ℝ) * sseq (n - k + 1) * x ^ (n - k))
            = (((n - k + 1 : ℕ) : ℝ) * rseq k * sseq (n - k + 1)) * (x ^ k * x ^ (n - k)) := by
              ring
          _ = (((n - k + 1 : ℕ) : ℝ) * rseq k * sseq (n - k + 1)) * x ^ n := by rw [hpow k hk]
      rw [hs1, hs2, ← sub_mul]
      congr 1
      dsimp only [c]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.cast_sub hj_le]
      ring
    have hs1_summ : Summable fun n : ℕ ↦
        ∑ k ∈ Finset.range (n + 1),
          (((k + 1 : ℕ) : ℝ) * rseq (k + 1) * x ^ k) * (sseq (n - k) * x ^ (n - k)) :=
      (hasSum_sum_range_mul_of_summable_norm hdR_norm (hnorm_summ sseq hs_conv hx_abs)).summable
    have hs2_summ : Summable fun n : ℕ ↦
        ∑ k ∈ Finset.range (n + 1),
          (rseq k * x ^ k) * (((n - k + 1 : ℕ) : ℝ) * sseq (n - k + 1) * x ^ (n - k)) :=
      (hasSum_sum_range_mul_of_summable_norm (hnorm_summ rseq hr_conv hx_abs) hdS_norm).summable
    have hdiff_summ : Summable fun n : ℕ ↦ c n * x ^ n :=
      (hs1_summ.sub hs2_summ).congr hc_eq
    rw [← hs1_summ.tsum_sub hs2_summ]
    simp_rw [hc_eq]
    have hc_two : ∀ n : ℕ, 2 * c n =
        ∑ j ∈ Finset.range (n + 2),
          (2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ)) * sseq j * sseq (n + 1 - j) *
            (rseq j / sseq j - rseq (n + 1 - j) / sseq (n + 1 - j)) := by
      intro n
      have hrefl := Finset.sum_range_reflect
        (fun j ↦ (2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ)) * rseq j * sseq (n + 1 - j)) (n + 2)
      have h2 : 2 * c n = c n + c n := two_mul _
      rw [h2]
      dsimp only [c]
      conv_lhs =>
        arg 2
        rw [← hrefl]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub1 : n + 2 - 1 - j = n + 1 - j := by omega
      have hsub2 : n + 1 - (n + 1 - j) = j := by omega
      rw [hsub1, hsub2, Nat.cast_sub hj_le]
      have hsj : sseq j ≠ 0 := (hs_pos j).ne'
      have hsnj : sseq (n + 1 - j) ≠ 0 := (hs_pos (n + 1 - j)).ne'
      field_simp [hsj, hsnj]
      ring
    have hc_term_nn : ∀ n : ℕ, ∀ j ∈ Finset.range (n + 2),
        0 ≤ (2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ)) * sseq j * sseq (n + 1 - j) *
          (rseq j / sseq j - rseq (n + 1 - j) / sseq (n + 1 - j)) := by
      intro n j hj
      have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hs_prod : 0 < sseq j * sseq (n + 1 - j) :=
        mul_pos (hs_pos j) (hs_pos (n + 1 - j))
      rcases le_total (n + 1 - j) j with hge | hle
      · have h1 : 0 ≤ 2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ) := by
          have : ((n + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * j)
          linarith
        have h2 : 0 ≤ rseq j / sseq j - rseq (n + 1 - j) / sseq (n + 1 - j) :=
          sub_nonneg.mpr (hmono hge)
        have hmul : 0 ≤ (2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ)) *
            (rseq j / sseq j - rseq (n + 1 - j) / sseq (n + 1 - j)) := mul_nonneg h1 h2
        nlinarith
      · have h1 : 2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ) ≤ 0 := by
          have : 2 * (j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ n + 1)
          linarith
        have h2 : rseq j / sseq j - rseq (n + 1 - j) / sseq (n + 1 - j) ≤ 0 :=
          sub_nonpos.mpr (hmono hle)
        have hmul : 0 ≤ (2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ)) *
            (rseq j / sseq j - rseq (n + 1 - j) / sseq (n + 1 - j)) :=
          mul_nonneg_of_nonpos_of_nonpos h1 h2
        nlinarith
    have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by
      have hsum_nn := Finset.sum_nonneg (hc_term_nn n)
      linarith [hc_two n]
    obtain ⟨m, hm_lt⟩ := hnonconst
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · exact absurd hm_lt (lt_irrefl _)
      · exact hp
    have hcm_pos : 0 < c (m - 1) := by
      have hidx : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      have hsum_pos : 0 < ∑ j ∈ Finset.range (m - 1 + 2),
          (2 * (j : ℝ) - ((m - 1 + 1 : ℕ) : ℝ)) * sseq j * sseq (m - 1 + 1 - j) *
            (rseq j / sseq j - rseq (m - 1 + 1 - j) / sseq (m - 1 + 1 - j)) := by
        refine Finset.sum_pos' (hc_term_nn (m - 1)) ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
        rw [hidx, Nat.sub_self]
        have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have h1 : 0 < 2 * (m : ℝ) - (m : ℝ) := by linarith
        have h2 : 0 < sseq m * sseq 0 := mul_pos (hs_pos m) (hs_pos 0)
        have h3 : 0 < rseq m / sseq m - rseq 0 / sseq 0 := sub_pos.mpr hm_lt
        have h123 : 0 < (2 * (m : ℝ) - (m : ℝ)) * (sseq m * sseq 0) *
            (rseq m / sseq m - rseq 0 / sseq 0) := mul_pos (mul_pos h1 h2) h3
        linarith
      linarith [hc_two (m - 1)]
    exact hdiff_summ.tsum_pos (fun n ↦ mul_nonneg (hc_nn n) (pow_nonneg hx.1.le n)) (m - 1)
      (mul_pos hcm_pos (pow_pos hx.1 (m - 1)))
  change StrictMonoOn (R / S) (Ioo (0 : ℝ) r)
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 r) (fun x hx ↦ ?_)
    (fun x hx ↦ hquot_deriv_pos x (by simpa [interior_Ioo] using hx))
  have hx_abs : |x| < r := by rw [abs_of_pos hx.1]; exact hx.2
  have hd : HasDerivAt (R / S) _ x :=
    (hderiv_series rseq hr_conv hx_abs).div (hderiv_series sseq hs_conv hx_abs) (hS_pos x hx).ne'
  exact hd.differentiableAt.continuousAt.continuousWithinAt

end Papers.arxiv_2410_12137
