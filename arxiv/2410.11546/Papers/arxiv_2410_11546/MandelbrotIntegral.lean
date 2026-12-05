module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Woszczek, Agnieszka Wylomanska,
   Aleksei Chechkin, "Riemann-Liouville fractional Brownian motion with random Hurst exponent",
   arXiv:2410.11546, https://arxiv.org/abs/2410.11546. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2410_11546.Defs
public import Papers.arxiv_2410_11546.RLKernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Mandelbrot–van Ness Integral and Kernel Identities for `arXiv:2410.11546`

This module evaluates the improper Mandelbrot–van Ness integral in closed Beta/Gamma form, proves
Proposition A.1, and establishes the $L^2$ norm, stationary-increment norm, and
covariance identities for `mvnPosKernel` and `mvnNegKernel` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_11546.rlAsymptoticConst_pos`,
  `Papers.arxiv_2410_11546.rlAsymptoticConst_half`,
  `Papers.arxiv_2410_11546.gamma_cos_eq_div_gamma_sin`: positivity, `H = 1 / 2` value, and Euler
  reflection identity for the Riemann–Liouville asymptotic prefactor.
* `Papers.arxiv_2410_11546.integrableOn_mandelbrot_integrand`,
  `Papers.arxiv_2410_11546.mandelbrot_van_ness_integral`: integrability on `(0, ∞)` and closed
  Beta/Gamma evaluation of `(∫ u in Ioi 0, ((1 + u)^(H - 1/2) - u^(H - 1/2))^2) + 1 / (2 H)`.
* `Papers.arxiv_2410_11546.rlIncrementIntegral_eq_div`,
  `Papers.arxiv_2410_11546.tendsto_rlIncrementIntegral_one_atTop`,
  `Papers.arxiv_2410_11546.prop_Isampt`, `Papers.arxiv_2410_11546.prop_Isampt_cos`: scaling
  reduction and long-time asymptotic equivalences as `t / τ → ∞`.
* `Papers.arxiv_2410_11546.mvnNormConst_pos`,
  `Papers.arxiv_2410_11546.mvnNormConst_sq_mul_mandelbrot`,
  `Papers.arxiv_2410_11546.measurable_mvnPosKernel`,
  `Papers.arxiv_2410_11546.measurable_mvnNegKernel`,
  `Papers.arxiv_2410_11546.memLp_mvnPosKernel`, `Papers.arxiv_2410_11546.memLp_mvnNegKernel`,
  `Papers.arxiv_2410_11546.integral_mvnKernel_sq`,
  `Papers.arxiv_2410_11546.integral_mvnKernel_sub_sq`,
  `Papers.arxiv_2410_11546.integral_mvnKernel_mul`: Mandelbrot–van Ness kernel $L^2$ API.

## Source correspondence

* `main.tex` (`arXiv:2410.11546v1`):
  - Proposition A.1 (`\label{Isampt}`, `main.tex:715-724`): `gamma_cos_eq_div_gamma_sin`,
    `mandelbrot_van_ness_integral`, `tendsto_rlIncrementIntegral_one_atTop`, `prop_Isampt`,
    `prop_Isampt_cos`.
  - Definition IV.1 (`\label{fbmredef}`, `main.tex:333-352`): `mvnNormConst_pos`,
    `mvnNormConst_sq_mul_mandelbrot`, `measurable_mvnPosKernel`, `measurable_mvnNegKernel`,
    `memLp_mvnPosKernel`, `memLp_mvnNegKernel`, `integral_mvnKernel_sq`,
    `integral_mvnKernel_sub_sq`, `integral_mvnKernel_mul`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2410_11546

/-! ### 1. Constants and Gamma Reflection Identities -/

private lemma sin_pi_mul_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < Real.sin (Real.pi * H) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hH0) (by nlinarith [Real.pi_pos])

/-- Strict positivity of `rlAsymptoticConst H` for `H ∈ (0, 1)`. -/
theorem rlAsymptoticConst_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < rlAsymptoticConst H := by
  rw [rlAsymptoticConst_apply]
  have hsin := sin_pi_mul_pos hH0 hH1
  have hg1 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (1 + 2 * H) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- At the standard Brownian exponent `H = 1 / 2`, `rlAsymptoticConst (1 / 2) = 1`. -/
theorem rlAsymptoticConst_half : rlAsymptoticConst (1 / 2) = 1 := by
  rw [rlAsymptoticConst_apply, show (1 / 2 + 1 / 2 : ℝ) = 1 by ring,
    show (1 + 2 * (1 / 2) : ℝ) = 2 by ring, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
    Real.Gamma_one, Real.Gamma_two, Real.sin_pi_div_two]
  norm_num

private lemma cos_pi_mul_ne_zero {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hH_half : H ≠ 1 / 2) :
    Real.cos (Real.pi * H) ≠ 0 := by
  rcases lt_or_gt_of_ne hH_half with hlt | hgt
  · exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
  · have hpos : 0 < Real.cos (Real.pi - Real.pi * H) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [Real.cos_pi_sub] at hpos; linarith

/-- Euler reflection identity equating the cosine and sine forms of the Gamma factor for
`H ∈ (0, 1) \ {1 / 2}`. -/
theorem gamma_cos_eq_div_gamma_sin {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hH_half : H ≠ 1 / 2) :
    Real.Gamma (H + 1 / 2) ^ 2 * Real.Gamma (1 - 2 * H) * Real.cos (Real.pi * H) /
        (Real.pi * H) =
      Real.Gamma (H + 1 / 2) ^ 2 / (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H)) := by
  have hsin_pos := sin_pi_mul_pos hH0 hH1
  have hcos_ne := cos_pi_mul_ne_zero hH0 hH1 hH_half
  have hg12H : Real.Gamma (1 + 2 * H) = 2 * H * Real.Gamma (2 * H) := by
    rw [show (1 + 2 * H : ℝ) = 2 * H + 1 by ring, Real.Gamma_add_one (by positivity)]
  have hrefl := Real.Gamma_mul_Gamma_one_sub (2 * H)
  rw [show Real.pi * (2 * H) = 2 * (Real.pi * H) by ring, Real.sin_two_mul] at hrefl
  have hrefl' : Real.Gamma (2 * H) * Real.Gamma (1 - 2 * H) *
      (2 * Real.sin (Real.pi * H) * Real.cos (Real.pi * H)) = Real.pi :=
    (eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hsin_pos.ne') hcos_ne)).mp hrefl
  have hg12H_ne : Real.Gamma (1 + 2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [div_eq_div_iff (mul_ne_zero Real.pi_pos.ne' hH0.ne') (mul_ne_zero hg12H_ne hsin_pos.ne')]
  calc
    Real.Gamma (H + 1 / 2) ^ 2 * Real.Gamma (1 - 2 * H) * Real.cos (Real.pi * H) *
        (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H))
      = Real.Gamma (H + 1 / 2) ^ 2 * H *
          (Real.Gamma (2 * H) * Real.Gamma (1 - 2 * H) *
            (2 * Real.sin (Real.pi * H) * Real.cos (Real.pi * H))) := by rw [hg12H]; ring
    _ = Real.Gamma (H + 1 / 2) ^ 2 * (Real.pi * H) := by rw [hrefl']; ring

/-! ### 2. Improper Mandelbrot–van Ness Integral Evaluation -/

/-- Integrability of `u ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2` on `(0, ∞)` for
`H ∈ (0, 1)`. -/
theorem integrableOn_mandelbrot_integrand {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    IntegrableOn (fun u : ℝ ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) (Set.Ioi (0 : ℝ)) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_mandelbrot_integrand hH0 zero_le_one)) ?_
  have hdom : IntegrableOn (fun u : ℝ ↦ (H - 1 / 2) ^ 2 * u ^ (2 * H - 3)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : 2 * H - 3 < -1) zero_lt_one).const_mul _
  refine hdom.mono' (Measurable.aestronglyMeasurable
    ((((measurable_const.add measurable_id).pow_const (H - 1 / 2)).sub
      (measurable_id.pow_const (H - 1 / 2))).pow_const 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_one_add_rpow_sub_rpow_le hH1 (lt_trans zero_lt_one hu)

private lemma hasDerivAt_one_add_rpow {x : ℝ} (hx : 1 + x ≠ 0) (p : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 + y) ^ p) (p * (1 + x) ^ (p - 1)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  exact (hd.rpow_const (Or.inl hx)).congr_deriv (by ring)

private lemma continuousOn_one_add_rpow {b : ℝ} (p : ℝ) :
    ContinuousOn (fun y : ℝ ↦ (1 + y) ^ p) (Set.Icc 0 b) := fun y hy ↦
  ((continuousAt_const.add continuousAt_id).rpow (g := fun _ ↦ p) continuousAt_const
    (Or.inl (by linarith [hy.1] : (1 : ℝ) + y ≠ 0))).continuousWithinAt

private noncomputable def mandelbrotPrimitive (H u : ℝ) : ℝ :=
  ((1 + u) ^ (2 * H) + u ^ (2 * H) - 2 * (u ^ (H + 1 / 2) * (1 + u) ^ (H - 1 / 2)) -
    u ^ (H + 1 / 2) * (1 + u) ^ (H - 3 / 2)) / (2 * H)

private lemma mandelbrotPrimitive_zero {H : ℝ} (hH0 : 0 < H) :
    mandelbrotPrimitive H 0 = 1 / (2 * H) := by
  simp only [mandelbrotPrimitive, add_zero, Real.one_rpow,
    Real.zero_rpow (by positivity : (2 * H : ℝ) ≠ 0),
    Real.zero_rpow (by positivity : (H + 1 / 2 : ℝ) ≠ 0), mul_zero, zero_mul, sub_zero]

private lemma continuousWithinAt_mandelbrotPrimitive_zero {H : ℝ} (hH0 : 0 < H) :
    ContinuousWithinAt (mandelbrotPrimitive H) (Set.Ici (0 : ℝ)) 0 := by
  refine ContinuousAt.continuousWithinAt ?_
  unfold mandelbrotPrimitive
  have hc1 (p : ℝ) : ContinuousAt (fun u : ℝ ↦ (1 + u) ^ p) 0 :=
    (continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
  have hc2 : ContinuousAt (fun u : ℝ ↦ u ^ (2 * H)) 0 :=
    continuousAt_id.rpow continuousAt_const (Or.inr (by positivity))
  have hc3 : ContinuousAt (fun u : ℝ ↦ u ^ (H + 1 / 2)) 0 :=
    continuousAt_id.rpow continuousAt_const (Or.inr (by positivity))
  exact ((((hc1 (2 * H)).add hc2).sub (continuousAt_const.mul (hc3.mul (hc1 (H - 1 / 2))))).sub
    (hc3.mul (hc1 (H - 3 / 2)))).div_const (2 * H)

private lemma hasDerivAt_mandelbrotPrimitive {H u : ℝ} (hH0 : 0 < H) (hu : 0 < u) :
    HasDerivAt (mandelbrotPrimitive H)
      (((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 -
        (3 / 2 - H) / (2 * H) * (u ^ (H - 1 / 2) * (1 + u) ^ (H - 5 / 2))) u := by
  have hu1 : 0 < 1 + u := by linarith
  have hd1 := hasDerivAt_one_add_rpow hu1.ne' (2 * H)
  have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * H)) (2 * H * u ^ (2 * H - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hd_uH : HasDerivAt (fun x : ℝ ↦ x ^ (H + 1 / 2)) ((H + 1 / 2) * u ^ (H - 1 / 2)) u :=
    (Real.hasDerivAt_rpow_const (x := u) (p := H + 1 / 2) (Or.inl hu.ne')).congr_deriv
      (by rw [show H + 1 / 2 - 1 = H - 1 / 2 by ring])
  have hd_1u1 := (hasDerivAt_one_add_rpow hu1.ne' (H - 1 / 2)).congr_deriv
    (by rw [show H - 1 / 2 - 1 = H - 3 / 2 by ring])
  have hd_1u3 := (hasDerivAt_one_add_rpow hu1.ne' (H - 3 / 2)).congr_deriv
    (by rw [show H - 3 / 2 - 1 = H - 5 / 2 by ring])
  have hd_all := (((hd1.add hd2).sub ((hd_uH.mul hd_1u1).const_mul (2 : ℝ))).sub
    (hd_uH.mul hd_1u3)).div_const (2 * H)
  refine (hd_all.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by unfold mandelbrotPrimitive; rfl)).congr_deriv ?_
  set A : ℝ := u ^ (H - 1 / 2)
  set B : ℝ := (1 + u) ^ (H - 5 / 2)
  have hp_u1 : u ^ (H + 1 / 2) = A * u := by
    rw [show H + 1 / 2 = (H - 1 / 2) + 1 by ring, Real.rpow_add hu, Real.rpow_one]
  have hp_u2 : u ^ (2 * H - 1) = A ^ 2 := by
    dsimp [A]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le]; ring_nf
  have hp_b1 : (1 + u) ^ (H - 3 / 2) = B * (1 + u) := by
    rw [show H - 3 / 2 = (H - 5 / 2) + 1 by ring, Real.rpow_add hu1, Real.rpow_one]
  have hp_b2 : (1 + u) ^ (H - 1 / 2) = B * (1 + u) ^ 2 := by
    rw [show H - 1 / 2 = (H - 5 / 2) + 2 by ring, Real.rpow_add hu1, Real.rpow_two]
  have hp_b4 : (1 + u) ^ (2 * H - 1) = B ^ 2 * (1 + u) ^ 4 := by
    rw [show 2 * H - 1 = (H - 1 / 2) * (2 : ℕ) by push_cast; ring,
      Real.rpow_mul hu1.le, Real.rpow_natCast, hp_b2]; ring
  rw [hp_u1, hp_u2, hp_b1, hp_b2, hp_b4]
  have h2H : (2 * H : ℝ) ≠ 0 := by positivity
  field_simp [h2H]; ring

private lemma abs_mandelbrotAux_le {H x : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hx : 0 < x) :
    |(1 + x) ^ (2 * H) + 1 - 2 * (1 + x) ^ (H - 1 / 2) - x * (1 + x) ^ (H - 3 / 2)| ≤
      (2 * H * (|2 * H - 1| + |H - 3 / 2|) + |H - 3 / 2|) * x ^ 2 := by
  let φ : ℝ → ℝ := fun y ↦
    (1 + y) ^ (2 * H) + 1 - 2 * (1 + y) ^ (H - 1 / 2) - y * (1 + y) ^ (H - 3 / 2)
  let φ' : ℝ → ℝ := fun y ↦
    2 * H * ((1 + y) ^ (2 * H - 1) - (1 + y) ^ (H - 3 / 2)) -
      (H - 3 / 2) * y * (1 + y) ^ (H - 5 / 2)
  have hcont_φ : ContinuousOn φ (Set.Icc 0 x) :=
    (((continuousOn_one_add_rpow (2 * H)).add continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_one_add_rpow (H - 1 / 2)))).sub
      (continuousOn_id.mul (continuousOn_one_add_rpow (H - 3 / 2)))
  have hderiv_φ : ∀ y ∈ Set.Ioo 0 x, HasDerivAt φ (φ' y) y := fun y hy ↦ by
    have hy1 : (1 : ℝ) + y ≠ 0 := by linarith [hy.1]
    have hd1 := hasDerivAt_one_add_rpow hy1 (2 * H)
    have hd2 := (hasDerivAt_one_add_rpow hy1 (H - 1 / 2)).congr_deriv
      (by rw [show H - 1 / 2 - 1 = H - 3 / 2 by ring])
    have hd3 := (hasDerivAt_one_add_rpow hy1 (H - 3 / 2)).congr_deriv
      (by rw [show H - 3 / 2 - 1 = H - 5 / 2 by ring])
    have hd_all := ((hd1.add (hasDerivAt_const y (1 : ℝ))).sub (hd2.const_mul 2)).sub
      ((hasDerivAt_id y).mul hd3)
    exact (hd_all.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp [φ']; ring)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hx hcont_φ hderiv_φ
  have hφ0 : φ 0 = 0 := by norm_num [φ]
  have hφx : φ x = x * φ' c := by
    rw [hφ0, sub_zero, sub_zero, eq_div_iff hx.ne'] at hslope; linarith
  let ψ : ℝ → ℝ := fun z ↦ (1 + z) ^ (2 * H - 1) - (1 + z) ^ (H - 3 / 2)
  let ψ' : ℝ → ℝ := fun z ↦
    (2 * H - 1) * (1 + z) ^ (2 * H - 2) - (H - 3 / 2) * (1 + z) ^ (H - 5 / 2)
  have hcont_ψ : ContinuousOn ψ (Set.Icc 0 c) :=
    (continuousOn_one_add_rpow (2 * H - 1)).sub (continuousOn_one_add_rpow (H - 3 / 2))
  have hderiv_ψ : ∀ z ∈ Set.Ioo 0 c, HasDerivAt ψ (ψ' z) z := fun z hz ↦ by
    have hz1 : (1 : ℝ) + z ≠ 0 := by linarith [hz.1]
    exact ((hasDerivAt_one_add_rpow hz1 (2 * H - 1)).congr_deriv
      (by rw [show 2 * H - 1 - 1 = 2 * H - 2 by ring])).sub
      ((hasDerivAt_one_add_rpow hz1 (H - 3 / 2)).congr_deriv
        (by rw [show H - 3 / 2 - 1 = H - 5 / 2 by ring]))
  obtain ⟨d, hd, hslope_ψ⟩ := exists_hasDerivAt_eq_slope ψ ψ' hc.1 hcont_ψ hderiv_ψ
  have hψ0 : ψ 0 = 0 := by norm_num [ψ]
  have hψc : ψ c = c * ψ' d := by
    rw [hψ0, sub_zero, sub_zero, eq_div_iff hc.1.ne'] at hslope_ψ; linarith
  have hp_d1 : (1 + d) ^ (2 * H - 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hd.1]) (by linarith)
  have hp_d2 : (1 + d) ^ (H - 5 / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hd.1]) (by linarith)
  have hp_c2 : (1 + c) ^ (H - 5 / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hc.1]) (by linarith)
  have habs_ψ' : |ψ' d| ≤ |2 * H - 1| + |H - 3 / 2| := by
    calc
      |ψ' d| ≤ |(2 * H - 1) * (1 + d) ^ (2 * H - 2)| +
          |(H - 3 / 2) * (1 + d) ^ (H - 5 / 2)| := abs_sub _ _
      _ = |2 * H - 1| * (1 + d) ^ (2 * H - 2) + |H - 3 / 2| * (1 + d) ^ (H - 5 / 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hd.1]) _),
            abs_of_pos (Real.rpow_pos_of_pos (by linarith [hd.1]) _)]
      _ ≤ |2 * H - 1| * 1 + |H - 3 / 2| * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp_d1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hp_d2 (abs_nonneg _))
      _ = |2 * H - 1| + |H - 3 / 2| := by ring
  have habs_ψc : |ψ c| ≤ (|2 * H - 1| + |H - 3 / 2|) * c := by
    rw [hψc, abs_mul, abs_of_pos hc.1, mul_comm]
    exact mul_le_mul_of_nonneg_right habs_ψ' hc.1.le
  have habs_φ'c : |φ' c| ≤ (2 * H * (|2 * H - 1| + |H - 3 / 2|) + |H - 3 / 2|) * c := by
    change |2 * H * ψ c - (H - 3 / 2) * c * (1 + c) ^ (H - 5 / 2)| ≤ _
    calc
      |2 * H * ψ c - (H - 3 / 2) * c * (1 + c) ^ (H - 5 / 2)|
        ≤ |2 * H * ψ c| + |(H - 3 / 2) * c * (1 + c) ^ (H - 5 / 2)| := abs_sub _ _
      _ = 2 * H * |ψ c| + |H - 3 / 2| * c * (1 + c) ^ (H - 5 / 2) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * H), abs_mul, abs_mul,
            abs_of_pos hc.1, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hc.1]) _)]
      _ ≤ 2 * H * ((|2 * H - 1| + |H - 3 / 2|) * c) + |H - 3 / 2| * c * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left habs_ψc (by positivity))
            (mul_le_mul_of_nonneg_left hp_c2 (mul_nonneg (abs_nonneg _) hc.1.le))
      _ = (2 * H * (|2 * H - 1| + |H - 3 / 2|) + |H - 3 / 2|) * c := by ring
  change |φ x| ≤ _
  rw [hφx, abs_mul, abs_of_pos hx]
  calc
    x * |φ' c| ≤ x * ((2 * H * (|2 * H - 1| + |H - 3 / 2|) + |H - 3 / 2|) * c) :=
      mul_le_mul_of_nonneg_left habs_φ'c hx.le
    _ ≤ x * ((2 * H * (|2 * H - 1| + |H - 3 / 2|) + |H - 3 / 2|) * x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc.2.le (by positivity)) hx.le
    _ = (2 * H * (|2 * H - 1| + |H - 3 / 2|) + |H - 3 / 2|) * x ^ 2 := by ring

private lemma tendsto_mandelbrotPrimitive_atTop {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    Tendsto (mandelbrotPrimitive H) atTop (𝓝 0) := by
  let C : ℝ := (2 * H * (|2 * H - 1| + |H - 3 / 2|) + |H - 3 / 2|) / (2 * H)
  have htend : Tendsto (fun u : ℝ ↦ C * u ^ (-(2 - 2 * H))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - 2 * H)).const_mul C
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have h1u : 1 + u = u * (1 + u⁻¹) := by field_simp [hu.ne']; ring
  have hu_inv_pos : 0 < u⁻¹ := inv_pos.mpr hu
  have h1u_inv_pos : 0 < 1 + u⁻¹ := by positivity
  have hfact : mandelbrotPrimitive H u = u ^ (2 * H) *
      ((1 + u⁻¹) ^ (2 * H) + 1 - 2 * (1 + u⁻¹) ^ (H - 1 / 2) -
        u⁻¹ * (1 + u⁻¹) ^ (H - 3 / 2)) / (2 * H) := by
    unfold mandelbrotPrimitive; congr 1
    have hp1 : (1 + u) ^ (2 * H) = u ^ (2 * H) * (1 + u⁻¹) ^ (2 * H) := by
      rw [h1u, Real.mul_rpow hu.le h1u_inv_pos.le]
    have hp2 : u ^ (H + 1 / 2) * (1 + u) ^ (H - 1 / 2) =
        u ^ (2 * H) * (1 + u⁻¹) ^ (H - 1 / 2) := by
      rw [h1u, Real.mul_rpow hu.le h1u_inv_pos.le, ← mul_assoc, ← Real.rpow_add hu]; ring_nf
    have hp3 : u ^ (H + 1 / 2) * (1 + u) ^ (H - 3 / 2) =
        u ^ (2 * H) * (u⁻¹ * (1 + u⁻¹) ^ (H - 3 / 2)) := by
      rw [h1u, Real.mul_rpow hu.le h1u_inv_pos.le, ← mul_assoc, ← Real.rpow_add hu,
        show H + 1 / 2 + (H - 3 / 2) = 2 * H + (-1) by ring, Real.rpow_add hu, Real.rpow_neg_one,
        mul_assoc]
    rw [hp1, hp2, hp3]; ring
  rw [Real.norm_eq_abs, hfact, abs_div, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hu _), abs_of_pos (by positivity : 0 < 2 * H)]
  have habs := abs_mandelbrotAux_le hH0 hH1 hu_inv_pos
  have hpow : u ^ (2 * H) * (u⁻¹) ^ 2 = u ^ (-(2 - 2 * H)) := by
    rw [inv_pow, ← Real.rpow_natCast u 2, ← div_eq_mul_inv, ← Real.rpow_sub hu]
    congr 1; push_cast; ring
  calc
    u ^ (2 * H) * |(1 + u⁻¹) ^ (2 * H) + 1 - 2 * (1 + u⁻¹) ^ (H - 1 / 2) -
        u⁻¹ * (1 + u⁻¹) ^ (H - 3 / 2)| / (2 * H)
      ≤ u ^ (2 * H) *
          ((2 * H * (|2 * H - 1| + |H - 3 / 2|) + |H - 3 / 2|) * (u⁻¹) ^ 2) / (2 * H) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg hu.le _)) (by positivity)
    _ = C * u ^ (-(2 - 2 * H)) := by dsimp [C]; rw [← hpow]; ring

private lemma beta_eq_gamma_div (a b : ℝ) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := rfl

private lemma mul_beta_eq_gamma_div_sin {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    (3 / 2 - H) / (2 * H) * ProbabilityTheory.beta (H + 1 / 2) (2 - 2 * H) =
      Real.Gamma (H + 1 / 2) ^ 2 / (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H)) := by
  rw [beta_eq_gamma_div]
  by_cases hH_half : H = 1 / 2
  · subst hH_half; norm_num [show Real.pi * (1 / 2) = Real.pi / 2 by ring,
      Real.Gamma_one, Real.Gamma_two, Real.sin_pi_div_two]
  · rw [← gamma_cos_eq_div_gamma_sin hH0 hH1 hH_half]
    have hg_den : Real.Gamma ((H + 1 / 2) + (2 - 2 * H)) =
        (3 / 2 - H) * Real.Gamma (3 / 2 - H) := by
      rw [show (H + 1 / 2) + (2 - 2 * H) = (3 / 2 - H) + 1 by ring,
        Real.Gamma_add_one (by linarith)]
    have hg_22H : Real.Gamma (2 - 2 * H) = (1 - 2 * H) * Real.Gamma (1 - 2 * H) := by
      rw [show (2 - 2 * H : ℝ) = (1 - 2 * H) + 1 by ring,
        Real.Gamma_add_one (fun h ↦ hH_half (by linarith))]
    have hg_H12 : Real.Gamma (H + 1 / 2) = (H - 1 / 2) * Real.Gamma (H - 1 / 2) := by
      rw [show (H + 1 / 2 : ℝ) = (H - 1 / 2) + 1 by ring,
        Real.Gamma_add_one (sub_ne_zero.mpr hH_half)]
    have hrefl := Real.Gamma_mul_Gamma_one_sub (3 / 2 - H)
    rw [show (1 - (3 / 2 - H) : ℝ) = H - 1 / 2 by ring,
      show Real.pi * (3 / 2 - H) = (Real.pi / 2 - Real.pi * H) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two_sub] at hrefl
    have hrefl_prod := (eq_div_iff (neg_ne_zero.mpr (cos_pi_mul_ne_zero hH0 hH1 hH_half))).mp hrefl
    have hg_32H_ne : Real.Gamma (3 / 2 - H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hclear : (3 / 2 - H) / (2 * H) * (Real.Gamma (H + 1 / 2) *
        ((1 - 2 * H) * Real.Gamma (1 - 2 * H)) / ((3 / 2 - H) * Real.Gamma (3 / 2 - H))) =
        Real.Gamma (H + 1 / 2) * ((1 - 2 * H) * Real.Gamma (1 - 2 * H)) /
          (2 * H * Real.Gamma (3 / 2 - H)) := by
      rw [div_mul_div_comm, mul_left_comm (2 * H), ← div_mul_div_comm,
        div_self (by linarith : (3 / 2 - H : ℝ) ≠ 0), one_mul]
    rw [hg_den, hg_22H, hclear, div_eq_div_iff (mul_ne_zero (by positivity) hg_32H_ne)
      (mul_ne_zero Real.pi_pos.ne' hH0.ne')]
    calc
      Real.Gamma (H + 1 / 2) * ((1 - 2 * H) * Real.Gamma (1 - 2 * H)) * (Real.pi * H)
        = H * Real.Gamma (H + 1 / 2) * ((1 - 2 * H) * Real.Gamma (1 - 2 * H)) *
            (Real.Gamma (3 / 2 - H) * Real.Gamma (H - 1 / 2) * (-Real.cos (Real.pi * H))) := by
          rw [hrefl_prod]; ring
      _ = Real.Gamma (H + 1 / 2) * Real.Gamma (1 - 2 * H) * Real.cos (Real.pi * H) *
            ((H - 1 / 2) * Real.Gamma (H - 1 / 2)) * (2 * H * Real.Gamma (3 / 2 - H)) := by ring
      _ = Real.Gamma (H + 1 / 2) ^ 2 * Real.Gamma (1 - 2 * H) * Real.cos (Real.pi * H) *
            (2 * H * Real.Gamma (3 / 2 - H)) := by rw [← hg_H12]; ring

/-- Closed-form Beta/Gamma evaluation of the improper Mandelbrot–van Ness integral for
`H ∈ (0, 1)`. -/
theorem mandelbrot_van_ness_integral {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    (∫ u in Set.Ioi (0 : ℝ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) + 1 / (2 * H) =
      Real.Gamma (H + 1 / 2) ^ 2 / (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H)) := by
  have ha : 0 < H + 1 / 2 := by positivity
  have hb : 0 < 2 - 2 * H := by linarith
  have hint_m := integrableOn_mandelbrot_integrand hH0 hH1
  have hint_b0 := TauCeti.integrableOn_rpow_mul_one_add_rpow ha hb
  have hexp1 : H + 1 / 2 - 1 = H - 1 / 2 := by ring
  have hexp2 : -((H + 1 / 2) + (2 - 2 * H)) = H - 5 / 2 := by ring
  rw [hexp1, hexp2] at hint_b0
  have hint_b := hint_b0.const_mul ((3 / 2 - H) / (2 * H))
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (continuousWithinAt_mandelbrotPrimitive_zero hH0)
    (fun u hu ↦ hasDerivAt_mandelbrotPrimitive hH0 hu)
    (hint_m.sub hint_b) (tendsto_mandelbrotPrimitive_atTop hH0 hH1)
  rw [integral_sub hint_m hint_b, integral_const_mul, mandelbrotPrimitive_zero hH0,
    zero_sub] at hftc
  have hbeta := TauCeti.integral_rpow_mul_one_add_rpow ha hb
  rw [hexp1, hexp2] at hbeta
  rw [hbeta, mul_beta_eq_gamma_div_sin hH0 hH1] at hftc
  linarith

/-! ### 3. Long-Time Asymptotics of `rlIncrementIntegral` -/

/-- Scaling reduction `I(t, τ; H) = I(t / τ, 1; H)` for `rlIncrementIntegral`. -/
theorem rlIncrementIntegral_eq_div (t τ H : ℝ) :
    rlIncrementIntegral t τ H = rlIncrementIntegral (t / τ) 1 H := by
  rw [rlIncrementIntegral_apply, rlIncrementIntegral_apply, div_one]

/-- Convergence of `rlIncrementIntegral r 1 H + 1 / (2 H)` as `r → ∞` to the Mandelbrot–van Ness
Gamma/sine limit for `H ∈ (0, 1)`. -/
theorem tendsto_rlIncrementIntegral_one_atTop {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    Tendsto (fun r : ℝ ↦ rlIncrementIntegral r 1 H + 1 / (2 * H)) atTop
      (𝓝 (Real.Gamma (H + 1 / 2) ^ 2 / (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H)))) := by
  rw [← mandelbrot_van_ness_integral hH0 hH1]
  exact ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (integrableOn_mandelbrot_integrand hH0 hH1) tendsto_id).add_const (1 / (2 * H))).congr
    fun r ↦ by simp [rlIncrementIntegral_apply]

/-- Asymptotic equivalence of `rlIncrementIntegral p.1 p.2 H + 1 / (2 H)` as `p.1 / p.2 → ∞`
with `Γ(H + 1 / 2) ^ 2 / (Γ(1 + 2 H) * sin(π H))` for `H ∈ (0, 1)`. -/
theorem prop_Isampt {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    (fun p : ℝ × ℝ ↦ rlIncrementIntegral p.1 p.2 H + 1 / (2 * H)) ~[Filter.comap
      (fun p : ℝ × ℝ ↦ p.1 / p.2) atTop]
      (fun _ ↦ Real.Gamma (H + 1 / 2) ^ 2 /
        (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H))) := by
  set C : ℝ := Real.Gamma (H + 1 / 2) ^ 2 / (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H))
  have hsin := sin_pi_mul_pos hH0 hH1
  have hg1 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (1 + 2 * H) := Real.Gamma_pos_of_pos (by positivity)
  have hC_pos : 0 < C := by positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall fun _ ↦ hC_pos.ne')]
  have htend : Tendsto (fun p : ℝ × ℝ ↦ rlIncrementIntegral p.1 p.2 H + 1 / (2 * H))
      (Filter.comap (fun p : ℝ × ℝ ↦ p.1 / p.2) atTop) (𝓝 C) :=
    ((tendsto_rlIncrementIntegral_one_atTop hH0 hH1).comp
      (tendsto_comap : Tendsto (fun p : ℝ × ℝ ↦ p.1 / p.2) _ atTop)).congr fun p ↦ by
        simp only [Function.comp_apply, ← rlIncrementIntegral_eq_div]
  simpa [Pi.div_def, div_self hC_pos.ne'] using htend.div_const C

/-- Cosine-form asymptotic equivalence of `rlIncrementIntegral p.1 p.2 H + 1 / (2 H)` as
`p.1 / p.2 → ∞` for `H ∈ (0, 1) \ {1 / 2}`. -/
theorem prop_Isampt_cos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hH_half : H ≠ 1 / 2) :
    (fun p : ℝ × ℝ ↦ rlIncrementIntegral p.1 p.2 H + 1 / (2 * H)) ~[Filter.comap
      (fun p : ℝ × ℝ ↦ p.1 / p.2) atTop]
      (fun _ ↦ Real.Gamma (H + 1 / 2) ^ 2 * Real.Gamma (1 - 2 * H) *
        Real.cos (Real.pi * H) / (Real.pi * H)) := by
  rw [gamma_cos_eq_div_gamma_sin hH0 hH1 hH_half]
  exact prop_Isampt hH0 hH1

/-! ### 4. Mandelbrot–van Ness Kernel $L^2$ Identities -/

/-- Strict positivity of the Mandelbrot–van Ness normalization constant `mvnNormConst H` for
`H ∈ (0, 1)`. -/
theorem mvnNormConst_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < mvnNormConst H := by
  rw [mvnNormConst_apply]
  have hsin := sin_pi_mul_pos hH0 hH1
  have hg1 : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Unit-normalization identity for `mvnNormConst H ^ 2` against the Mandelbrot–van Ness integral
plus `1 / (2 H)` for `H ∈ (0, 1)`. -/
theorem mvnNormConst_sq_mul_mandelbrot {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    mvnNormConst H ^ 2 *
        ((∫ u in Set.Ioi (0 : ℝ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) +
          1 / (2 * H)) = 1 := by
  rw [mandelbrot_van_ness_integral hH0 hH1, mvnNormConst_apply]
  have hsin := sin_pi_mul_pos hH0 hH1
  have hg1 : 0 < Real.Gamma (1 + 2 * H) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [show (2 * H + 1 : ℝ) = 1 + 2 * H by ring, div_pow,
    Real.sq_sqrt (mul_nonneg hg1.le hsin.le), div_mul_div_comm,
    mul_comm (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H)),
    div_self (mul_ne_zero (pow_ne_zero 2 hg2.ne') (mul_ne_zero hg1.ne' hsin.ne'))]

/-- Borel measurability of `mvnPosKernel H t` on `ℝ≥0`. -/
theorem measurable_mvnPosKernel (H : ℝ) (t : ℝ≥0) : Measurable (mvnPosKernel H t) := by
  rw [mvnPosKernel_def]
  have hcoe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  exact Measurable.ite (measurableSet_lt hcoe measurable_const)
    (measurable_const.mul ((measurable_const.sub hcoe).pow_const (H - 1 / 2))) measurable_const

/-- Borel measurability of `mvnNegKernel H t` on `ℝ≥0`. -/
theorem measurable_mvnNegKernel (H : ℝ) (t : ℝ≥0) : Measurable (mvnNegKernel H t) := by
  rw [mvnNegKernel_def]
  have hcoe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  exact Measurable.ite (measurableSet_lt measurable_const hcoe)
    (measurable_const.mul
      (((measurable_const.add hcoe).pow_const (H - 1 / 2)).sub (hcoe.pow_const (H - 1 / 2))))
    measurable_const

private lemma mvnPosKernel_eq_mul_rlFbmKernel {H : ℝ} (hH0 : 0 < H) (t : ℝ≥0) :
    mvnPosKernel H t = fun u ↦ (mvnNormConst H / Real.sqrt (2 * H)) * rlFbmKernel H t u := by
  ext u; rw [mvnPosKernel_apply, rlFbmKernel_apply]
  split_ifs
  · field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * H)]
  · ring

/-- Membership of `mvnPosKernel H t` in `L^2(halfLineMeasure)` for `0 < H`. -/
theorem memLp_mvnPosKernel {H : ℝ} (hH0 : 0 < H) (t : ℝ≥0) :
    MemLp (mvnPosKernel H t) 2 halfLineMeasure := by
  rw [mvnPosKernel_eq_mul_rlFbmKernel hH0 t]
  exact (memLp_rlFbmKernel hH0 t).const_mul _

private lemma mvnNegKernel_sq_toNNReal (H : ℝ) (t : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    (mvnNegKernel H t (Real.toNNReal x)) ^ 2 =
      mvnNormConst H ^ 2 * (((t : ℝ) + x) ^ (H - 1 / 2) - x ^ (H - 1 / 2)) ^ 2 := by
  rw [mvnNegKernel_apply, Real.coe_toNNReal x hx.le, ite_eq_left_of_eq_true _ _ (eq_true hx)]
  ring

private lemma sq_add_mul_rpow_sub_rpow {H c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    ((c + c * u) ^ (H - 1 / 2) - (c * u) ^ (H - 1 / 2)) ^ 2 =
      c ^ (2 * H - 1) * ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 := by
  have h1u : 0 < 1 + u := by linarith
  rw [show c + c * u = c * (1 + u) by ring, Real.mul_rpow hc.le h1u.le, Real.mul_rpow hc.le hu.le]
  have hpow : (c ^ (H - 1 / 2)) ^ 2 = c ^ (2 * H - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc.le]; ring_nf
  calc
    (c ^ (H - 1 / 2) * (1 + u) ^ (H - 1 / 2) - c ^ (H - 1 / 2) * u ^ (H - 1 / 2)) ^ 2
      = (c ^ (H - 1 / 2)) ^ 2 * ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 := by ring
    _ = c ^ (2 * H - 1) * ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 := by rw [hpow]

/-- Membership of `mvnNegKernel H t` in `L^2(halfLineMeasure)` for `H ∈ (0, 1)`. -/
theorem memLp_mvnNegKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    MemLp (mvnNegKernel H t) 2 halfLineMeasure := by
  rw [memLp_two_iff_integrable_sq (measurable_mvnNegKernel H t).aestronglyMeasurable,
    integrable_halfLineMeasure_iff]
  by_cases ht0 : (t : ℝ) = 0
  · refine integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [mvnNegKernel_sq_toNNReal H t hx, ht0, zero_add, sub_self]; ring
  · have ht : 0 < (t : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg t) (Ne.symm ht0)
    have hint_u : IntegrableOn
        (fun u : ℝ ↦ mvnNormConst H ^ 2 * ((t : ℝ) ^ (2 * H - 1) *
          ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2)) (Set.Ioi (0 : ℝ)) :=
      ((integrableOn_mandelbrot_integrand hH0 hH1).const_mul _).const_mul _
    have hiff := MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ mvnNormConst H ^ 2 * ((t : ℝ) ^ (2 * H - 1) *
        ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2)) 0 (inv_pos.mpr ht)
    rw [mul_zero] at hiff
    refine (hiff.mpr hint_u).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx_pos : 0 < x := hx
    dsimp only
    rw [mvnNegKernel_sq_toNNReal H t hx_pos,
      ← sq_add_mul_rpow_sub_rpow ht (mul_pos (inv_pos.mpr ht) hx_pos),
      mul_inv_cancel_left₀ ht.ne']

/-- Total squared $L^2$ norm identity
`(∫ (mvnPosKernel H t)^2) + (∫ (mvnNegKernel H t)^2) = t ^ (2 H)` for `H ∈ (0, 1)`. -/
theorem integral_mvnKernel_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    (∫ u, (mvnPosKernel H t u) ^ 2 ∂halfLineMeasure) +
        (∫ v, (mvnNegKernel H t v) ^ 2 ∂halfLineMeasure) = (t : ℝ) ^ (2 * H) := by
  have hpos_int : ∫ u, (mvnPosKernel H t u) ^ 2 ∂halfLineMeasure =
      mvnNormConst H ^ 2 * (1 / (2 * H)) * (t : ℝ) ^ (2 * H) := by
    have hsq : (fun u ↦ (mvnPosKernel H t u) ^ 2) =
        fun u ↦ (mvnNormConst H ^ 2 / (2 * H)) * (rlFbmKernel H t u) ^ 2 := by
      ext u; rw [congr_fun (mvnPosKernel_eq_mul_rlFbmKernel hH0 t) u, mul_pow, div_pow,
        Real.sq_sqrt (by positivity)]
    rw [hsq, integral_const_mul, integral_rlFbmKernel_sq hH0 t]; ring
  rw [hpos_int, integral_halfLineMeasure_eq_integral_Ioi]
  by_cases ht0 : (t : ℝ) = 0
  · have hc : EqOn (fun x ↦ (mvnNegKernel H t (Real.toNNReal x)) ^ 2) (fun _ ↦ 0)
        (Set.Ioi (0 : ℝ)) := fun x hx ↦ by
      dsimp only; rw [mvnNegKernel_sq_toNNReal H t hx, ht0, zero_add, sub_self]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_zero, ht0,
      Real.zero_rpow (by positivity)]; ring
  · have ht : 0 < (t : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg t) (Ne.symm ht0)
    have hcomp := integral_comp_mul_left_Ioi'
      (fun x : ℝ ↦ mvnNormConst H ^ 2 * (((t : ℝ) + x) ^ (H - 1 / 2) - x ^ (H - 1 / 2)) ^ 2) 0 ht
    rw [mul_zero, smul_eq_mul] at hcomp
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ mvnNegKernel_sq_toNNReal H t hx),
      ← hcomp]
    have hscale : ∫ u in Set.Ioi (0 : ℝ), mvnNormConst H ^ 2 *
        (((t : ℝ) + (t : ℝ) * u) ^ (H - 1 / 2) - ((t : ℝ) * u) ^ (H - 1 / 2)) ^ 2 =
        mvnNormConst H ^ 2 * (t : ℝ) ^ (2 * H - 1) *
          ∫ u in Set.Ioi (0 : ℝ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        rw [sq_add_mul_rpow_sub_rpow ht hu]; ring
    have ht_pow : (t : ℝ) * (t : ℝ) ^ (2 * H - 1) = (t : ℝ) ^ (2 * H) := by
      conv_rhs => rw [show (2 * H : ℝ) = 1 + (2 * H - 1) by ring, Real.rpow_add ht, Real.rpow_one]
    rw [hscale]
    calc
      mvnNormConst H ^ 2 * (1 / (2 * H)) * (t : ℝ) ^ (2 * H) +
          (t : ℝ) * (mvnNormConst H ^ 2 * (t : ℝ) ^ (2 * H - 1) *
            ∫ u in Set.Ioi (0 : ℝ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2)
        = (t : ℝ) ^ (2 * H) * (mvnNormConst H ^ 2 *
            ((∫ u in Set.Ioi (0 : ℝ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) +
              1 / (2 * H))) := by rw [← ht_pow]; ring
      _ = (t : ℝ) ^ (2 * H) := by rw [mvnNormConst_sq_mul_mandelbrot hH0 hH1, mul_one]

private lemma setIntegral_Ioi_eq_intervalIntegral_of_vanish {g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hvan : ∀ x, a < x → g x = 0) : ∫ x in Set.Ioi (0 : ℝ), g x = ∫ x in (0 : ℝ)..a, g x := by
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), g x =
      ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) a).indicator g x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      by_cases hxle : x ≤ a
      · exact (indicator_of_mem (mem_Ioc.mpr ⟨hx, hxle⟩) g).symm
      · rw [indicator_of_notMem (fun h : x ∈ Set.Ioc (0 : ℝ) a ↦ hxle h.2),
          hvan x (lt_of_not_ge hxle)]
  rw [hcongr, setIntegral_indicator measurableSet_Ioc, Set.inter_comm,
    Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le ha]

private lemma integral_Ioi_zero_add_right (g : ℝ → ℝ) (s : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), g (x + s) = ∫ x in Set.Ioi s, g x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun y ↦ (Set.Ioi s).indicator g y) s]
  congr 1; ext x
  by_cases hx : 0 < x
  · rw [indicator_of_mem hx, indicator_of_mem (show s < x + s by linarith)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (show ¬ s < x + s by linarith)]

private lemma integral_mvnKernel_sub_sq_of_le {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {s t : ℝ≥0}
    (hst : s ≤ t) :
    (∫ u, (mvnPosKernel H t u - mvnPosKernel H s u) ^ 2 ∂halfLineMeasure) +
        (∫ v, (mvnNegKernel H t v - mvnNegKernel H s v) ^ 2 ∂halfLineMeasure) =
      ((t : ℝ) - (s : ℝ)) ^ (2 * H) := by
  set τ : ℝ≥0 := t - s
  have hsτ : s + τ = t := add_tsub_cancel_of_le hst
  have hτ_coe : (τ : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst
  rw [← hτ_coe, ← hsτ, ← integral_mvnKernel_sq hH0 hH1 τ]
  have hs_nonneg : 0 ≤ (s : ℝ) := NNReal.coe_nonneg s
  have hτ_nonneg : 0 ≤ (τ : ℝ) := NNReal.coe_nonneg τ
  have hmem_pos := (memLp_mvnPosKernel hH0 (s + τ)).sub (memLp_mvnPosKernel hH0 s)
  set gPos : ℝ → ℝ := fun x ↦
    (mvnPosKernel H (s + τ) (Real.toNNReal x) - mvnPosKernel H s (Real.toNNReal x)) ^ 2
  have hint_pos_Ioi : IntegrableOn gPos (Set.Ioi (0 : ℝ)) := integrable_halfLineMeasure_iff.mp
    ((memLp_two_iff_integrable_sq hmem_pos.aestronglyMeasurable).mp hmem_pos)
  have hsupp : ∫ x in Set.Ioi (0 : ℝ), gPos x = ∫ x in (0 : ℝ)..((s : ℝ) + (τ : ℝ)), gPos x :=
    setIntegral_Ioi_eq_intervalIntegral_of_vanish (by positivity) fun x hx ↦ by
      simp [gPos, mvnPosKernel_apply, NNReal.coe_add, not_lt.mpr hx.le,
        show ¬ x < (s : ℝ) by linarith]
  have hint1 : IntervalIntegrable gPos volume 0 (s : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs_nonneg).mpr
      (hint_pos_Ioi.mono_set fun x hx ↦ hx.1)
  have hint2 : IntervalIntegrable gPos volume (s : ℝ) ((s : ℝ) + (τ : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr
      (hint_pos_Ioi.mono_set fun x hx ↦ lt_of_le_of_lt hs_nonneg hx.1)
  have hpart_pos_τ : ∫ x in (s : ℝ)..((s : ℝ) + (τ : ℝ)), gPos x =
      ∫ u, (mvnPosKernel H τ u) ^ 2 ∂halfLineMeasure := by
    have hshift := intervalIntegral.integral_comp_add_right gPos (s : ℝ) (a := (0 : ℝ))
      (b := (τ : ℝ))
    rw [zero_add, add_comm (τ : ℝ) (s : ℝ)] at hshift
    have hsupp_τ : ∫ y in Set.Ioi (0 : ℝ), (mvnPosKernel H τ (Real.toNNReal y)) ^ 2 =
        ∫ y in (0 : ℝ)..(τ : ℝ), (mvnPosKernel H τ (Real.toNNReal y)) ^ 2 :=
      setIntegral_Ioi_eq_intervalIntegral_of_vanish hτ_nonneg fun y hy ↦ by
        simp [mvnPosKernel_apply, not_lt.mpr hy.le]
    rw [← hshift, integral_halfLineMeasure_eq_integral_Ioi, hsupp_τ,
      intervalIntegral.integral_of_le hτ_nonneg, intervalIntegral.integral_of_le hτ_nonneg,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    simp only [gPos, mvnPosKernel_apply, Real.coe_toNNReal (y + (s : ℝ)) (by linarith [hy.1]),
      Real.coe_toNNReal y hy.1.le, NNReal.coe_add,
      ite_eq_left_of_eq_true _ _
        (eq_true (show y + (s : ℝ) < (s : ℝ) + (τ : ℝ) by linarith [hy.2])),
      ite_eq_right_of_eq_false _ _ (eq_false (show ¬ y + (s : ℝ) < (s : ℝ) by linarith [hy.1])),
      ite_eq_left_of_eq_true _ _ (eq_true hy.2), sub_zero]
    congr 2; ring_nf
  set gNeg : ℝ → ℝ := fun w ↦ (mvnNegKernel H τ (Real.toNNReal w)) ^ 2
  have hpart_neg_0s : ∫ x in (0 : ℝ)..(s : ℝ), gPos x = ∫ w in (0 : ℝ)..(s : ℝ), gNeg w := by
    have hrefl := intervalIntegral.integral_comp_sub_left gNeg (s : ℝ) (a := (0 : ℝ)) (b := (s : ℝ))
    rw [sub_self, sub_zero] at hrefl
    rw [← hrefl, intervalIntegral.integral_of_le hs_nonneg,
      intervalIntegral.integral_of_le hs_nonneg, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hxs_pos : 0 < (s : ℝ) - x := sub_pos.mpr hx.2
    simp only [gPos, gNeg, mvnPosKernel_apply, mvnNegKernel_apply, Real.coe_toNNReal x hx.1.le,
      Real.coe_toNNReal ((s : ℝ) - x) hxs_pos.le, NNReal.coe_add,
      ite_eq_left_of_eq_true _ _ (eq_true (show x < (s : ℝ) + (τ : ℝ) by linarith [hx.2])),
      ite_eq_left_of_eq_true _ _ (eq_true hx.2), ite_eq_left_of_eq_true _ _ (eq_true hxs_pos)]
    rw [show (s : ℝ) + (τ : ℝ) - x = (τ : ℝ) + ((s : ℝ) - x) by ring]; ring
  have hpart_neg_tail : ∫ v, (mvnNegKernel H (s + τ) v - mvnNegKernel H s v) ^ 2 ∂halfLineMeasure =
      ∫ w in Set.Ioi (s : ℝ), gNeg w := by
    rw [integral_halfLineMeasure_eq_integral_Ioi, ← integral_Ioi_zero_add_right gNeg (s : ℝ)]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy_pos : 0 < y := hy
    have hys_pos : 0 < y + (s : ℝ) := by linarith
    simp only [gNeg, mvnNegKernel_apply, Real.coe_toNNReal y hy_pos.le,
      Real.coe_toNNReal (y + (s : ℝ)) hys_pos.le, NNReal.coe_add,
      ite_eq_left_of_eq_true _ _ (eq_true hy_pos), ite_eq_left_of_eq_true _ _ (eq_true hys_pos)]
    rw [show (s : ℝ) + (τ : ℝ) + y = (τ : ℝ) + (y + (s : ℝ)) by ring,
      show (s : ℝ) + y = y + (s : ℝ) by ring]; ring
  have hint_gNeg_Ioi0 : IntegrableOn gNeg (Set.Ioi (0 : ℝ)) := integrable_halfLineMeasure_iff.mp
    ((memLp_two_iff_integrable_sq (measurable_mvnNegKernel H τ).aestronglyMeasurable).mp
      (memLp_mvnNegKernel hH0 hH1 τ))
  have hglue := intervalIntegral.integral_interval_add_Ioi hint_gNeg_Ioi0
    (hint_gNeg_Ioi0.mono_set (Set.Ioi_subset_Ioi hs_nonneg))
  rw [integral_halfLineMeasure_eq_integral_Ioi (fun u ↦ (mvnPosKernel H (s + τ) u - _) ^ 2),
    hsupp, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    hpart_pos_τ, hpart_neg_0s, hpart_neg_tail, add_comm (∫ x in (0 : ℝ)..(s : ℝ), gNeg x),
    add_assoc, hglue, ← integral_halfLineMeasure_eq_integral_Ioi
      (fun v ↦ (mvnNegKernel H τ v) ^ 2)]

/-- Stationary-increment squared $L^2$ norm identity for `mvnPosKernel` and `mvnNegKernel` for
`H ∈ (0, 1)`. -/
theorem integral_mvnKernel_sub_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (s t : ℝ≥0) :
    (∫ u, (mvnPosKernel H t u - mvnPosKernel H s u) ^ 2 ∂halfLineMeasure) +
        (∫ v, (mvnNegKernel H t v - mvnNegKernel H s v) ^ 2 ∂halfLineMeasure) =
      |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    exact integral_mvnKernel_sub_sq_of_le hH0 hH1 hst
  · have h1 : (fun u ↦ (mvnPosKernel H t u - mvnPosKernel H s u) ^ 2) =
        fun u ↦ (mvnPosKernel H s u - mvnPosKernel H t u) ^ 2 := by ext u; ring
    have h2 : (fun v ↦ (mvnNegKernel H t v - mvnNegKernel H s v) ^ 2) =
        fun v ↦ (mvnNegKernel H s v - mvnNegKernel H t v) ^ 2 := by ext v; ring
    rw [h1, h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
    exact integral_mvnKernel_sub_sq_of_le hH0 hH1 hts

private lemma integral_mul_eq_half_sq_sub_sq {f g : ℝ≥0 → ℝ}
    (hf : MemLp f 2 halfLineMeasure) (hg : MemLp g 2 halfLineMeasure) :
    ∫ u, f u * g u ∂halfLineMeasure = (1 / 2 : ℝ) *
      ((∫ u, f u ^ 2 ∂halfLineMeasure) + (∫ u, g u ^ 2 ∂halfLineMeasure) -
        ∫ u, (g u - f u) ^ 2 ∂halfLineMeasure) := by
  have hf2 : Integrable (fun u ↦ f u ^ 2) halfLineMeasure :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hg2 : Integrable (fun u ↦ g u ^ 2) halfLineMeasure :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hf2g2 : Integrable (fun u ↦ f u ^ 2 + g u ^ 2) halfLineMeasure := hf2.add hg2
  have hsub2 : Integrable (fun u ↦ (g u - f u) ^ 2) halfLineMeasure :=
    (memLp_two_iff_integrable_sq (hg.sub hf).aestronglyMeasurable).mp (hg.sub hf)
  have hpol : (fun u ↦ f u * g u) =
      fun u ↦ (1 / 2 : ℝ) * ((f u ^ 2 + g u ^ 2) - (g u - f u) ^ 2) := by ext u; ring
  rw [hpol, integral_const_mul, integral_sub hf2g2 hsub2, integral_add hf2 hg2]

/-- Fractional Brownian covariance kernel identity for the Mandelbrot–van Ness inner product for
`H ∈ (0, 1)`. -/
theorem integral_mvnKernel_mul {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (s t : ℝ≥0) :
    (∫ u, mvnPosKernel H s u * mvnPosKernel H t u ∂halfLineMeasure) +
        (∫ v, mvnNegKernel H s v * mvnNegKernel H t v ∂halfLineMeasure) =
      ProbabilityTheory.fbmCov H s t := by
  rw [integral_mul_eq_half_sq_sub_sq (memLp_mvnPosKernel hH0 s) (memLp_mvnPosKernel hH0 t),
    integral_mul_eq_half_sq_sub_sq (memLp_mvnNegKernel hH0 hH1 s) (memLp_mvnNegKernel hH0 hH1 t),
    ProbabilityTheory.fbmCov_apply]
  linarith [integral_mvnKernel_sq hH0 hH1 s, integral_mvnKernel_sq hH0 hH1 t,
    integral_mvnKernel_sub_sq hH0 hH1 s t]

end Papers.arxiv_2410_11546
