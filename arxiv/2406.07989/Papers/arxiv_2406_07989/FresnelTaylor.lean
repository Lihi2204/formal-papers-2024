module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyue Zheng, Mingyao Cui, Zidong Wu,
   Linglong Dai, "Near-Field Wideband Beam Training Based on Distance-Dependent Beam Split",
   arXiv:2406.07989 (v1), https://arxiv.org/abs/2406.07989. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07989.Defs
public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Spherical-to-Fresnel Expansion, Fresnel Gain Taylor Expansion, and Array Gain Quadratic Profile

This module formalizes the analytic approximation results from
`rainbow.tex`:
- Section II-A (`rainbow.tex:201–203`): rigorous third-order error bound for the
  spherical-to-Fresnel antenna distance expansion `r^{(n)} - r ≈ -n d θ + n² d² α`.
- Section IV-A1 & Appendices B–C (`rainbow.tex:813–826, 1095–1137`): symmetric power-sum
  identities, explicit Taylor bounds for the Dirichlet sinc `Ξ_{N_t}` (`\eqref{gain_theta}`) and
  Euler–Fresnel beam-gain modulus `F(β)` (`\eqref{gain_alpha}`, `\eqref{eq_Fapprox}`), and the
  repaired exact two-dimensional second-order Taylor expansion of `G(k Δθ, k Δα)`
  (`\label{pro1_distance}`, `\eqref{eq_ell}`) together with its large-`N_t` asymptotic limit.

## Main declarations

* `Papers.arxiv_2406_07989.sum_Icc_sq`, `Papers.arxiv_2406_07989.sum_Icc_pow_four`:
  closed-form sums of `n²` and `n⁴` over `{-N, ..., N}` in terms of `N_t = 2N + 1`.
* `Papers.arxiv_2406_07989.dirichletKernelSinc_sub_quadratic_le`,
  `Papers.arxiv_2406_07989.dirichletKernelSinc_taylor`:
  explicit `O(u⁴)` remainder bound and second-order Taylor expansion for `Ξ_{N_t}(u)`.
* `Papers.arxiv_2406_07989.fresnelCosRatio`, `Papers.arxiv_2406_07989.fresnelSinRatio`,
  `Papers.arxiv_2406_07989.fresnelGain`, `Papers.arxiv_2406_07989.fresnelGain_taylor`:
  Euler–Fresnel integral modulus `F(β) = |C(β) + j S(β)| / |β|` and its `1 - π² β⁴ / 90 + O(β⁸)`
  Taylor expansion.
* `Papers.arxiv_2406_07989.arrayGain_sq_taylor`, `Papers.arxiv_2406_07989.arrayGain_taylor`,
  `Papers.arxiv_2406_07989.proposition1_arrayGain_taylor`,
  `Papers.arxiv_2406_07989.tendsto_angleCurvatureExact_div_asymp`,
  `Papers.arxiv_2406_07989.tendsto_ringCurvatureExact_div_asymp`:
  exact 2D second-order Taylor expansion of `G(x, y)` and `G(k Δθ, k Δα)` (`O(‖p‖⁴)`) with exact
  finite-array curvature coefficients and their `N → ∞` asymptotic agreement.
* `Papers.arxiv_2406_07989.abs_antennaDistance_sub_fresnel_le`:
  explicit `O(|n d|³ / r²)` bound for the spherical-to-Fresnel distance expansion.

## Formalization Notes

* In `rainbow.tex:823` and `rainbow.tex:1133`, `σ₁` is written as `(1/24) N_t² π² f² / f_c` with
  a missing square on `f_c`; the true dimensionless curvature scales as `f² / f_c²`
  (`d k = π f / f_c`).
* In `rainbow.tex:823–824`, `σ₁, σ₂` use the large-`N_t` asymptotes `N_t²` and `N_t⁴`; for finite
  `N_t = 2N + 1`, the exact curvatures have factors `N_t² - 1` and `(N_t² - 1)(N_t² - 4)`.
-/

public section

noncomputable section

open Complex Real Finset Filter
open scoped Topology

namespace Papers.arxiv_2406_07989

/-! ### Symmetric Power Sums and Elementary Taylor Bounds -/

private lemma sum_Icc_succ (N : ℕ) (f : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), f n =
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n) +
        f (-((N + 1 : ℕ) : ℤ)) + f ((N + 1 : ℕ) : ℤ) := by
  have hmem1 : ((N + 1 : ℕ) : ℤ) ∉
      insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hmem2 : (-((N + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  have heq : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
      insert ((N + 1 : ℕ) : ℤ)
        (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [heq, Finset.sum_insert hmem1, Finset.sum_insert hmem2]
  ring

/-- Closed-form sum of squares `∑_{n = -N}^N n² = N_t (N_t² - 1) / 12` for `N_t = 2N + 1`. -/
theorem sum_Icc_sq (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) ^ 2 =
      (antennaCount N : ℝ) * ((antennaCount N : ℝ) ^ 2 - 1) / 12 := by
  induction N with
  | zero => simp [antennaCount_def]
  | succ N ih =>
    rw [sum_Icc_succ, ih, antennaCount_def, antennaCount_def]
    push_cast
    ring

/-- Closed-form sum of fourth powers
`∑_{n = -N}^N n⁴ = N_t (N_t² - 1)(3 N_t² - 7) / 240` for `N_t = 2N + 1`. -/
theorem sum_Icc_pow_four (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) ^ 4 =
      (antennaCount N : ℝ) * ((antennaCount N : ℝ) ^ 2 - 1) *
        (3 * (antennaCount N : ℝ) ^ 2 - 7) / 240 := by
  induction N with
  | zero => simp [antennaCount_def]
  | succ N ih =>
    rw [sum_Icc_succ, ih, antennaCount_def, antennaCount_def]
    push_cast
    ring

/-- Second-order Taylor remainder bound for cosine: `|cos t - (1 - t² / 2)| ≤ t⁴ / 24`. -/
theorem abs_cos_sub_quadratic_le (t : ℝ) :
    |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 4 / 24 := by
  wlog ht : 0 ≤ t
  · simpa only [Real.cos_neg, neg_sq, show (-t) ^ 4 = t ^ 4 by ring] using
      this (-t) (by linarith)
  have hlow : 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  rw [abs_of_nonneg hlow]
  let f : ℝ → ℝ := fun s ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (-Real.sin s + s - s ^ 3 / 6) s := fun s ↦ by
    exact ((Real.hasDerivAt_cos s).sub
      ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)))).congr_deriv (by norm_num; ring)
  have hanti : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hf_deriv s).differentiableAt.continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hf_deriv s).deriv]
    linarith [Real.sin_ge_sub_cube hs.le]
  have hle : f t ≤ f 0 := hanti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

private lemma abs_cos_sub_one_le (t : ℝ) : |Real.cos t - 1| ≤ t ^ 2 / 2 :=
  abs_le.mpr ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := t)],
    by linarith [Real.cos_le_one t, sq_nonneg t]⟩

/-- First-order square-root linearization error bound: for `|h| ≤ 1 / 2`,
`|√(1 + h) - (1 + h / 2)| ≤ h²`. -/
theorem abs_sqrt_one_add_sub_linear_le {h : ℝ} (hh : |h| ≤ 1 / 2) :
    |Real.sqrt (1 + h) - (1 + h / 2)| ≤ h ^ 2 := by
  rw [abs_le] at hh
  have h1h : (0 : ℝ) ≤ 1 + h := by linarith
  have hlin : (3 / 4 : ℝ) ≤ 1 + h / 2 := by linarith
  have hden : (3 / 4 : ℝ) ≤ Real.sqrt (1 + h) + (1 + h / 2) := by
    linarith [Real.sqrt_nonneg (1 + h)]
  have hsq : Real.sqrt (1 + h) ^ 2 = 1 + h := Real.sq_sqrt h1h
  have hmul : (Real.sqrt (1 + h) - (1 + h / 2)) * (Real.sqrt (1 + h) + (1 + h / 2)) =
      -(h ^ 2 / 4) := by
    linear_combination hsq
  have hprod : |Real.sqrt (1 + h) - (1 + h / 2)| * (Real.sqrt (1 + h) + (1 + h / 2)) =
      h ^ 2 / 4 := by
    rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt (1 + h) + (1 + h / 2)),
      ← abs_mul, hmul, abs_neg, abs_of_nonneg (by positivity)]
  nlinarith [abs_nonneg (Real.sqrt (1 + h) - (1 + h / 2)), sq_nonneg h]

/-! ### Dirichlet Sinc Second-Order Taylor Expansion -/

/-- Explicit fourth-order error bound for the Dirichlet sinc function `dirichletKernelSinc N u`
around its quadratic approximation `1 - ((N_t² - 1) / 24) π² u²`. -/
theorem dirichletKernelSinc_sub_quadratic_le (N : ℕ) (u : ℝ) :
    |dirichletKernelSinc N u -
        (1 - (((antennaCount N : ℝ) ^ 2 - 1) / 24) * Real.pi ^ 2 * u ^ 2)| ≤
      (Real.pi ^ 4 * (((antennaCount N : ℝ) ^ 2 - 1) *
        (3 * (antennaCount N : ℝ) ^ 2 - 7)) / 5760) * u ^ 4 := by
  have hNt : (0 : ℝ) < (antennaCount N : ℝ) := antennaCount_cast_pos N
  have hcard : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) = (antennaCount N : ℝ) := by
    rw [Int.card_Icc, antennaCount_def]
    have hc : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [hc]
  have hquad : 1 - (((antennaCount N : ℝ) ^ 2 - 1) / 24) * Real.pi ^ 2 * u ^ 2 =
      (1 / (antennaCount N : ℝ)) *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - (Real.pi * (n : ℝ) * u) ^ 2 / 2) := by
    have hsum : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - (Real.pi * (n : ℝ) * u) ^ 2 / 2) =
        (antennaCount N : ℝ) -
          (Real.pi ^ 2 * u ^ 2 / 2) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsum, sum_Icc_sq]
    field_simp [hNt.ne']
    ring
  have hdiff : dirichletKernelSinc N u -
        (1 - (((antennaCount N : ℝ) ^ 2 - 1) / 24) * Real.pi ^ 2 * u ^ 2) =
      (1 / (antennaCount N : ℝ)) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (Real.cos (Real.pi * (n : ℝ) * u) - (1 - (Real.pi * (n : ℝ) * u) ^ 2 / 2)) := by
    rw [dirichletKernelSinc_eq_sum_cos, hquad, ← mul_sub, ← Finset.sum_sub_distrib]
  have hrhs : (1 / (antennaCount N : ℝ)) *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (Real.pi * (n : ℝ) * u) ^ 4 / 24 =
      (Real.pi ^ 4 * (((antennaCount N : ℝ) ^ 2 - 1) *
        (3 * (antennaCount N : ℝ) ^ 2 - 7)) / 5760) * u ^ 4 := by
    have hsum4 : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (Real.pi * (n : ℝ) * u) ^ 4 / 24 =
        (Real.pi ^ 4 * u ^ 4 / 24) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsum4, sum_Icc_pow_four]
    field_simp [hNt.ne']
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hNt.le), ← hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hNt.le)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun n _ ↦ abs_cos_sub_quadratic_le (Real.pi * (n : ℝ) * u))

/-- Second-order Taylor expansion of `dirichletKernelSinc N u` near `u = 0` (`O(u⁴)`). -/
theorem dirichletKernelSinc_taylor (N : ℕ) :
    (fun u : ℝ ↦ dirichletKernelSinc N u -
        (1 - (((antennaCount N : ℝ) ^ 2 - 1) / 24) * Real.pi ^ 2 * u ^ 2)) =O[𝓝 0]
      fun u ↦ u ^ 4 := by
  refine Asymptotics.IsBigO.of_bound
    (Real.pi ^ 4 * (((antennaCount N : ℝ) ^ 2 - 1) *
      (3 * (antennaCount N : ℝ) ^ 2 - 7)) / 5760)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg u) 2),
    show u ^ 4 = (u ^ 2) ^ 2 by ring] using dirichletKernelSinc_sub_quadratic_le N u

/-! ### Fresnel Integral Modulus Taylor Expansion -/

/-- Normalized Fresnel cosine integral ratio `C(β) / β = ∫_0^1 cos(π β² u² / 2) du`. -/
def fresnelCosRatio (β : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.cos (Real.pi / 2 * β ^ 2 * u ^ 2)

/-- Definitional equality for `fresnelCosRatio`. -/
theorem fresnelCosRatio_def (β : ℝ) :
    fresnelCosRatio β = ∫ u in (0 : ℝ)..1, Real.cos (Real.pi / 2 * β ^ 2 * u ^ 2) := by rfl

/-- Normalized Fresnel sine integral ratio `S(β) / β = ∫_0^1 sin(π β² u² / 2) du`. -/
def fresnelSinRatio (β : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.sin (Real.pi / 2 * β ^ 2 * u ^ 2)

/-- Definitional equality for `fresnelSinRatio`. -/
theorem fresnelSinRatio_def (β : ℝ) :
    fresnelSinRatio β = ∫ u in (0 : ℝ)..1, Real.sin (Real.pi / 2 * β ^ 2 * u ^ 2) := by rfl

/-- Fresnel integral modulus `F(β) = √((C(β) / β)² + (S(β) / β)²)` (`\eqref{gain_alpha}`). -/
def fresnelGain (β : ℝ) : ℝ :=
  Real.sqrt (fresnelCosRatio β ^ 2 + fresnelSinRatio β ^ 2)

/-- Definitional equality for `fresnelGain`. -/
theorem fresnelGain_def (β : ℝ) :
    fresnelGain β = Real.sqrt (fresnelCosRatio β ^ 2 + fresnelSinRatio β ^ 2) := by rfl

/-- Nonnegativity of `fresnelGain`. -/
theorem fresnelGain_nonneg (β : ℝ) : 0 ≤ fresnelGain β := by
  rw [fresnelGain_def]
  exact Real.sqrt_nonneg _

/-- Value `fresnelCosRatio 0 = 1`. -/
@[simp, grind =] theorem fresnelCosRatio_zero : fresnelCosRatio 0 = 1 := by
  simp [fresnelCosRatio_def]

/-- Value `fresnelSinRatio 0 = 0`. -/
@[simp, grind =] theorem fresnelSinRatio_zero : fresnelSinRatio 0 = 0 := by
  simp [fresnelSinRatio_def]

/-- Value `fresnelGain 0 = 1`. -/
@[simp, grind =] theorem fresnelGain_zero : fresnelGain 0 = 1 := by
  simp [fresnelGain_def]

/-- Quotient representation `fresnelCosRatio β = Real.fresnelC β / β` for `β ≠ 0`. -/
theorem fresnelCosRatio_eq_div {β : ℝ} (hβ : β ≠ 0) :
    fresnelCosRatio β = Real.fresnelC β / β := by
  rw [fresnelCosRatio_def, Real.fresnelC_def]
  have harg : (fun u : ℝ ↦ Real.cos (Real.pi / 2 * β ^ 2 * u ^ 2)) =
      fun u : ℝ ↦ Real.cos (Real.pi / 2 * (β * u) ^ 2) := by
    funext u; congr 1; ring
  rw [harg, intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ Real.cos (Real.pi / 2 * t ^ 2)) hβ]
  simp only [mul_zero, mul_one, smul_eq_mul, inv_mul_eq_div]

/-- Quotient representation `fresnelSinRatio β = Real.fresnelS β / β` for `β ≠ 0`. -/
theorem fresnelSinRatio_eq_div {β : ℝ} (hβ : β ≠ 0) :
    fresnelSinRatio β = Real.fresnelS β / β := by
  rw [fresnelSinRatio_def, Real.fresnelS_def]
  have harg : (fun u : ℝ ↦ Real.sin (Real.pi / 2 * β ^ 2 * u ^ 2)) =
      fun u : ℝ ↦ Real.sin (Real.pi / 2 * (β * u) ^ 2) := by
    funext u; congr 1; ring
  rw [harg, intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ Real.sin (Real.pi / 2 * t ^ 2)) hβ]
  simp only [mul_zero, mul_one, smul_eq_mul, inv_mul_eq_div]

/-- Complex modulus representation `F(β) = ‖C(β) + i S(β)‖ / |β|` for `β ≠ 0`. -/
theorem fresnelGain_eq_norm_div_abs {β : ℝ} (hβ : β ≠ 0) :
    fresnelGain β = ‖(Real.fresnelC β : ℂ) + Complex.I * (Real.fresnelS β : ℂ)‖ / |β| := by
  rw [fresnelGain_def, fresnelCosRatio_eq_div hβ, fresnelSinRatio_eq_div hβ,
    div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
  congr 1
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp

/-- Explicit remainder bound `|fresnelCosRatio β - (1 - π² β⁴ / 40)| ≤ (π⁴ / 3456) β⁸`. -/
theorem abs_fresnelCosRatio_sub_le (β : ℝ) :
    |fresnelCosRatio β - (1 - Real.pi ^ 2 / 40 * β ^ 4)| ≤ (Real.pi ^ 4 / 3456) * β ^ 8 := by
  let f : ℝ → ℝ := fun u ↦ Real.cos (Real.pi / 2 * β ^ 2 * u ^ 2)
  let g : ℝ → ℝ := fun u ↦ 1 - (Real.pi / 2 * β ^ 2 * u ^ 2) ^ 2 / 2
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by dsimp only [f]; fun_prop) 0 1)
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) 0 1)
  have hg_eval : (∫ u in (0 : ℝ)..1, g u) = 1 - Real.pi ^ 2 / 40 * β ^ 4 := by
    have hg_rew : g = fun u : ℝ ↦ (1 : ℝ) - (Real.pi ^ 2 / 8 * β ^ 4) * u ^ 4 := by
      funext u; dsimp only [g]; ring
    rw [hg_rew, intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 4).intervalIntegrable 0 1 |>.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  have hmaj_eval : (∫ u in (0 : ℝ)..1, (Real.pi / 2 * β ^ 2 * u ^ 2) ^ 4 / 24) =
      (Real.pi ^ 4 / 3456) * β ^ 8 := by
    have hrew : (fun u : ℝ ↦ (Real.pi / 2 * β ^ 2 * u ^ 2) ^ 4 / 24) =
        fun u : ℝ ↦ (Real.pi ^ 4 / 384 * β ^ 8) * u ^ 8 := by
      funext u; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  have hmaj_int : IntervalIntegrable
      (fun u : ℝ ↦ (Real.pi / 2 * β ^ 2 * u ^ 2) ^ 4 / 24) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [fresnelCosRatio_def, ← hg_eval, ← intervalIntegral.integral_sub hf_int hg_int,
    ← Real.norm_eq_abs, ← hmaj_eval]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
    (intervalIntegral.integral_mono (by norm_num)
      (IntervalIntegrable.norm (hf_int.sub hg_int)) hmaj_int fun u ↦ ?_)
  exact abs_cos_sub_quadratic_le (Real.pi / 2 * β ^ 2 * u ^ 2)

/-- Explicit remainder bound `|fresnelSinRatio β - π β² / 6| ≤ (π³ / 336) |β|⁶`. -/
theorem abs_fresnelSinRatio_sub_le (β : ℝ) :
    |fresnelSinRatio β - Real.pi / 6 * β ^ 2| ≤ (Real.pi ^ 3 / 336) * |β| ^ 6 := by
  let f : ℝ → ℝ := fun u ↦ Real.sin (Real.pi / 2 * β ^ 2 * u ^ 2)
  let g : ℝ → ℝ := fun u ↦ Real.pi / 2 * β ^ 2 * u ^ 2
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by dsimp only [f]; fun_prop) 0 1)
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by dsimp only [g]; fun_prop) 0 1)
  have hg_eval : (∫ u in (0 : ℝ)..1, g u) = Real.pi / 6 * β ^ 2 := by
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  have hmaj_eval : (∫ u in (0 : ℝ)..1, |Real.pi / 2 * β ^ 2 * u ^ 2| ^ 3 / 6) =
      (Real.pi ^ 3 / 336) * |β| ^ 6 := by
    have hrew : (fun u : ℝ ↦ |Real.pi / 2 * β ^ 2 * u ^ 2| ^ 3 / 6) =
        fun u : ℝ ↦ (Real.pi ^ 3 / 48 * |β| ^ 6) * u ^ 6 := by
      funext u
      rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2 * β ^ 2 * u ^ 2),
        show |β| ^ 6 = (|β| ^ 2) ^ 3 by ring, sq_abs]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  have hmaj_int : IntervalIntegrable
      (fun u : ℝ ↦ |Real.pi / 2 * β ^ 2 * u ^ 2| ^ 3 / 6) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [fresnelSinRatio_def, ← hg_eval, ← intervalIntegral.integral_sub hf_int hg_int,
    ← Real.norm_eq_abs, ← hmaj_eval]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
    (intervalIntegral.integral_mono (by norm_num)
      (IntervalIntegrable.norm (hf_int.sub hg_int)) hmaj_int fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact Real.abs_sub_sin_le (Real.pi / 2 * β ^ 2 * u ^ 2)

/-- Second-order Taylor expansion of the Fresnel modulus `F(β) = 1 - π² β⁴ / 90 + O(β⁸)`
(`\eqref{eq_Fapprox}`, `rainbow.tex:1134`). -/
theorem fresnelGain_taylor :
    (fun β : ℝ ↦ fresnelGain β - (1 - Real.pi ^ 2 / 90 * β ^ 4)) =O[𝓝 0] fun β ↦ β ^ 8 := by
  let c₀ : ℝ → ℝ := fun β ↦ 1 - Real.pi ^ 2 / 40 * β ^ 4
  let s₀ : ℝ → ℝ := fun β ↦ Real.pi / 6 * β ^ 2
  have hc_err : (fun β ↦ fresnelCosRatio β - c₀ β) =O[𝓝 0] fun β ↦ β ^ 8 := by
    refine Asymptotics.IsBigO.of_bound (Real.pi ^ 4 / 3456)
      (Filter.Eventually.of_forall fun β ↦ ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg β) 4),
      show β ^ 8 = (β ^ 2) ^ 4 by ring] using abs_fresnelCosRatio_sub_le β
  have hs_err : (fun β ↦ fresnelSinRatio β - s₀ β) =O[𝓝 0] fun β ↦ β ^ 6 := by
    refine Asymptotics.IsBigO.of_bound (Real.pi ^ 3 / 336)
      (Filter.Eventually.of_forall fun β ↦ ?_)
    simpa only [Real.norm_eq_abs, show |β| ^ 6 = β ^ 6 by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul],
      abs_of_nonneg (pow_nonneg (sq_nonneg β) 3), show β ^ 6 = (β ^ 2) ^ 3 by ring]
      using abs_fresnelSinRatio_sub_le β
  have hc₀_O1 : c₀ =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    ((by dsimp only [c₀]; fun_prop : Continuous c₀).tendsto 0).isBigO_one ℝ
  have h8_O1 : (fun β : ℝ ↦ β ^ 8) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 0 < 8)).isBigO.trans
      (by simpa using Asymptotics.isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝 0))
  have hc_O1 : fresnelCosRatio =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have h := (hc_err.trans h8_O1).add hc₀_O1
    exact h.congr (fun β ↦ sub_add_cancel _ _) fun _ ↦ rfl
  have hc_sq : (fun β ↦ fresnelCosRatio β ^ 2 - c₀ β ^ 2) =O[𝓝 0] fun β ↦ β ^ 8 := by
    have hmul := hc_err.mul (hc_O1.add hc₀_O1)
    exact hmul.congr (fun β ↦ by ring) fun β ↦ by ring
  have hs₀_O2 : s₀ =O[𝓝 0] fun β ↦ β ^ 2 :=
    Asymptotics.isBigO_const_mul_self (Real.pi / 6) (fun β : ℝ ↦ β ^ 2) (𝓝 0)
  have h6_O2 : (fun β : ℝ ↦ β ^ 6) =O[𝓝 0] fun β ↦ β ^ 2 :=
    (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 6)).isBigO
  have hs_O2 : fresnelSinRatio =O[𝓝 0] fun β ↦ β ^ 2 := by
    have h := (hs_err.trans h6_O2).add hs₀_O2
    exact h.congr (fun β ↦ sub_add_cancel _ _) fun _ ↦ rfl
  have hs_sq : (fun β ↦ fresnelSinRatio β ^ 2 - s₀ β ^ 2) =O[𝓝 0] fun β ↦ β ^ 8 := by
    have hmul := hs_err.mul (hs_O2.add hs₀_O2)
    exact hmul.congr (fun β ↦ by ring) fun β ↦ by ring
  have hc₀s₀ : (fun β ↦ c₀ β ^ 2 + s₀ β ^ 2 - (1 - Real.pi ^ 2 / 45 * β ^ 4)) =O[𝓝 0]
      fun β ↦ β ^ 8 := by
    have heq : (fun β : ℝ ↦ c₀ β ^ 2 + s₀ β ^ 2 - (1 - Real.pi ^ 2 / 45 * β ^ 4)) =
        fun β : ℝ ↦ (Real.pi ^ 4 / 1600) * β ^ 8 := by
      funext β; dsimp only [c₀, s₀]; ring
    rw [heq]
    exact Asymptotics.isBigO_const_mul_self _ _ _
  let h : ℝ → ℝ := fun β ↦ fresnelCosRatio β ^ 2 + fresnelSinRatio β ^ 2 - 1
  have hh_err : (fun β ↦ h β + Real.pi ^ 2 / 45 * β ^ 4) =O[𝓝 0] fun β ↦ β ^ 8 := by
    have hsum := (hc_sq.add hs_sq).add hc₀s₀
    exact hsum.congr (fun β ↦ by dsimp only [h]; ring) fun _ ↦ rfl
  have hh_O4 : h =O[𝓝 0] fun β ↦ β ^ 4 := by
    have h84 : (fun β : ℝ ↦ β ^ 8) =O[𝓝 0] fun β ↦ β ^ 4 :=
      (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 4 < 8)).isBigO
    have hquad : (fun β : ℝ ↦ -(Real.pi ^ 2 / 45 * β ^ 4)) =O[𝓝 0] fun β ↦ β ^ 4 :=
      (Asymptotics.isBigO_const_mul_self (Real.pi ^ 2 / 45) (fun β : ℝ ↦ β ^ 4) (𝓝 0)).neg_left
    exact ((hh_err.trans h84).add hquad).congr (fun β ↦ by ring) fun _ ↦ rfl
  have hh_sq : (fun β ↦ h β ^ 2) =O[𝓝 0] fun β ↦ β ^ 8 := by
    simpa only [show ∀ β : ℝ, (β ^ 4) ^ 2 = β ^ 8 by intro β; ring] using hh_O4.pow 2
  have hh_tendsto : Tendsto h (𝓝 0) (𝓝 0) :=
    hh_O4.trans_tendsto (by simpa using (continuous_pow 4).tendsto (0 : ℝ))
  have hh_small : ∀ᶠ β in 𝓝 0, |h β| ≤ 1 / 2 :=
    (hh_tendsto.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun β hβ ↦ by simpa [Real.dist_eq] using hβ.le
  have hsqrt_err : (fun β ↦ fresnelGain β - (1 + h β / 2)) =O[𝓝 0] fun β ↦ β ^ 8 := by
    refine (Asymptotics.IsBigO.of_bound 1 (hh_small.mono fun β hβ ↦ ?_)).trans hh_sq
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h β)),
      fresnelGain_def, show fresnelCosRatio β ^ 2 + fresnelSinRatio β ^ 2 = 1 + h β by
        dsimp only [h]; ring]
    exact abs_sqrt_one_add_sub_linear_le hβ
  have hlin_err : (fun β ↦ (1 + h β / 2) - (1 - Real.pi ^ 2 / 90 * β ^ 4)) =O[𝓝 0]
      fun β ↦ β ^ 8 := by
    have hhalf := hh_err.const_mul_left (1 / 2 : ℝ)
    exact hhalf.congr (fun β ↦ by ring) fun _ ↦ rfl
  exact (hsqrt_err.add hlin_err).congr (fun β ↦ by ring) fun _ ↦ rfl

/-! ### Exact 2D Array-Gain Second-Order Taylor Expansion (Repaired Proposition 1) -/

/-- Exact finite-array angular curvature
`((N_t² - 1) / 24) π² f² / f_c²` (`rainbow.tex:823, 1133`, with repaired `f_c²` denominator and
finite-array factor `N_t² - 1`). -/
def angleCurvatureExact (N : ℕ) (f fc : ℝ) : ℝ :=
  (((antennaCount N : ℝ) ^ 2 - 1) / 24) * Real.pi ^ 2 * f ^ 2 / fc ^ 2

/-- Definitional equality for `angleCurvatureExact`. -/
theorem angleCurvatureExact_def (N : ℕ) (f fc : ℝ) :
    angleCurvatureExact N f fc =
      (((antennaCount N : ℝ) ^ 2 - 1) / 24) * Real.pi ^ 2 * f ^ 2 / fc ^ 2 := by rfl

/-- Exact finite-array distance-ring curvature
`((N_t² - 1)(N_t² - 4) / 90) π² d⁴ / λ²` (`rainbow.tex:824, 1134`). -/
def ringCurvatureExact (N : ℕ) (d lam : ℝ) : ℝ :=
  (((antennaCount N : ℝ) ^ 2 - 1) * ((antennaCount N : ℝ) ^ 2 - 4) / 90) *
    Real.pi ^ 2 * d ^ 4 / lam ^ 2

/-- Definitional equality for `ringCurvatureExact`. -/
theorem ringCurvatureExact_def (N : ℕ) (d lam : ℝ) :
    ringCurvatureExact N d lam =
      (((antennaCount N : ℝ) ^ 2 - 1) * ((antennaCount N : ℝ) ^ 2 - 4) / 90) *
        Real.pi ^ 2 * d ^ 4 / lam ^ 2 := by rfl

/-- Large-`N_t` asymptotic angular curvature `(1 / 24) N_t² π² f² / f_c²` (`rainbow.tex:823`). -/
def angleCurvatureAsymp (N : ℕ) (f fc : ℝ) : ℝ :=
  (1 / 24 : ℝ) * (antennaCount N : ℝ) ^ 2 * Real.pi ^ 2 * f ^ 2 / fc ^ 2

/-- Definitional equality for `angleCurvatureAsymp`. -/
theorem angleCurvatureAsymp_def (N : ℕ) (f fc : ℝ) :
    angleCurvatureAsymp N f fc =
      (1 / 24 : ℝ) * (antennaCount N : ℝ) ^ 2 * Real.pi ^ 2 * f ^ 2 / fc ^ 2 := by rfl

/-- Large-`N_t` asymptotic distance-ring curvature `(π² / 90) N_t⁴ d⁴ / λ²` (`rainbow.tex:824`). -/
def ringCurvatureAsymp (N : ℕ) (d lam : ℝ) : ℝ :=
  (Real.pi ^ 2 / 90) * (antennaCount N : ℝ) ^ 4 * d ^ 4 / lam ^ 2

/-- Definitional equality for `ringCurvatureAsymp`. -/
theorem ringCurvatureAsymp_def (N : ℕ) (d lam : ℝ) :
    ringCurvatureAsymp N d lam =
      (Real.pi ^ 2 / 90) * (antennaCount N : ℝ) ^ 4 * d ^ 4 / lam ^ 2 := by rfl

/-- Symmetric pairing `n ↔ -n` in the array-gain exponential sum. -/
theorem arrayGain_symm_sum (N : ℕ) (d x y : ℝ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Complex.I * (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (Real.cos ((n : ℝ) * d * x) : ℂ) *
          Complex.exp (-Complex.I * (((n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ)) := by
  let f : ℤ → ℂ := fun n ↦
    Complex.exp (Complex.I * (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ))
  let g : ℤ → ℂ := fun n ↦
    (Real.cos ((n : ℝ) * d * x) : ℂ) *
      Complex.exp (-Complex.I * (((n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ))
  have hneg : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (-n) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n := by
    refine Finset.sum_bij (fun n _ ↦ -n) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun n hn ↦ ⟨-n, ?_, neg_neg n⟩) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_Icc] at hn ⊢; omega
    · simp only [Finset.mem_Icc] at hn ⊢; omega
  have hpair : ∀ n : ℤ, f n + f (-n) = 2 * g n := fun n ↦ by
    dsimp only [f, g]
    set a : ℝ := (n : ℝ) * d * x
    set b : ℝ := (n : ℝ) ^ 2 * d ^ 2 * y
    have h1 : Complex.I * (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ) =
        ((a : ℂ) * Complex.I) + (-Complex.I * (b : ℂ)) := by
      dsimp only [a, b]; push_cast; ring
    have h2 : Complex.I * ((((-n : ℤ) : ℝ) * d * x - ((-n : ℤ) : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ) =
        ((-a : ℝ) : ℂ) * Complex.I + (-Complex.I * (b : ℂ)) := by
      dsimp only [a, b]; push_cast; ring
    have hcos : Complex.exp ((a : ℂ) * Complex.I) + Complex.exp (((-a : ℝ) : ℂ) * Complex.I) =
        2 * (Real.cos a : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
      ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add, ← add_mul, hcos, mul_assoc]
  have h2 : 2 * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n =
      2 * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g n := by
    calc 2 * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n
        = (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n) +
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (-n) := by rw [hneg, two_mul]
      _ = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (f n + f (-n)) :=
          Finset.sum_add_distrib.symm
      _ = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 2 * g n :=
          Finset.sum_congr rfl fun n _ ↦ hpair n
      _ = 2 * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g n := by rw [← Finset.mul_sum]
  exact mul_left_cancel₀ two_ne_zero h2

private lemma sum_isBigO {ι α : Type*} {s : Finset ι} {l : Filter α}
    {f : ι → α → ℝ} {g : α → ℝ} (hf : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g := by
  classical
  induction s using Finset.induction with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert i s his ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    have hadd := hf.1.add (ih hf.2)
    refine hadd.congr (fun x ↦ (Finset.sum_insert (f := fun j ↦ f j x) his).symm) (fun _ ↦ rfl)

private lemma fst_isBigO_norm :
    (fun p : ℝ × ℝ ↦ p.1) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ :=
  Asymptotics.isBigO_of_le _ fun p ↦ by simpa only [norm_norm] using norm_fst_le p

private lemma snd_isBigO_norm :
    (fun p : ℝ × ℝ ↦ p.2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ :=
  Asymptotics.isBigO_of_le _ fun p ↦ by simpa only [norm_norm] using norm_snd_le p

private lemma norm_pow_isBigO_of_le {m n : ℕ} (h : m ≤ n) :
    (fun p : ℝ × ℝ ↦ ‖p‖ ^ n) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ m := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Asymptotics.isBigO_refl _ _
  · exact (Asymptotics.isLittleO_norm_pow_norm_pow hlt).isBigO

private lemma norm_pow_isBigO_one (k : ℕ) :
    (fun p : ℝ × ℝ ↦ ‖p‖ ^ k) =O[𝓝 (0, 0)] fun _ ↦ (1 : ℝ) := by
  have h := (Asymptotics.isBigO_const_one ℝ (1 : ℝ) (𝓝 ((0 : ℝ), (0 : ℝ)))).trans
    (Asymptotics.isBigO_refl _ _)
  exact (norm_pow_isBigO_of_le (Nat.zero_le k)).trans
    (by simpa only [pow_zero] using h)

private lemma cos_sub_quad_prod_isBigO (a b : ℝ) :
    (fun p : ℝ × ℝ ↦
      Real.cos (a * p.1) * Real.cos (b * p.2) - (1 - (a * p.1) ^ 2 / 2 - (b * p.2) ^ 2 / 2)) =O[
        𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 := by
  have hcos1 : (fun p : ℝ × ℝ ↦ Real.cos (a * p.1) - (1 - (a * p.1) ^ 2 / 2)) =O[𝓝 (0, 0)]
      fun p ↦ ‖p‖ ^ 4 := by
    refine (Asymptotics.IsBigO.of_bound (a ^ 4 / 24)
      (Filter.Eventually.of_forall fun p ↦ ?_)).trans (fst_isBigO_norm.pow 4)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ p.1 ^ 4)]
    refine (abs_cos_sub_quadratic_le (a * p.1)).trans_eq ?_
    ring
  have hcos2 : (fun p : ℝ × ℝ ↦ Real.cos (b * p.2) - (1 - (b * p.2) ^ 2 / 2)) =O[𝓝 (0, 0)]
      fun p ↦ ‖p‖ ^ 4 := by
    refine (Asymptotics.IsBigO.of_bound (b ^ 4 / 24)
      (Filter.Eventually.of_forall fun p ↦ ?_)).trans (snd_isBigO_norm.pow 4)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ p.2 ^ 4)]
    refine (abs_cos_sub_quadratic_le (b * p.2)).trans_eq ?_
    ring
  have hcosb_O1 : (fun p : ℝ × ℝ ↦ Real.cos (b * p.2)) =O[𝓝 (0, 0)] fun _ ↦ (1 : ℝ) :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun p ↦ by
      simpa using Real.abs_cos_le_one (b * p.2))
  have hq_O1 : (fun p : ℝ × ℝ ↦ 1 - (a * p.1) ^ 2 / 2) =O[𝓝 (0, 0)] fun _ ↦ (1 : ℝ) :=
    ((continuous_const.sub (((continuous_const.mul continuous_fst).pow 2).div_const 2)).tendsto
      (0, 0)).isBigO_one ℝ
  have hcross : (fun p : ℝ × ℝ ↦ ((a * p.1) ^ 2 / 2) * ((b * p.2) ^ 2 / 2)) =O[𝓝 (0, 0)]
      fun p ↦ ‖p‖ ^ 4 := by
    have h1 : (fun p : ℝ × ℝ ↦ (a * p.1) ^ 2 / 2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 2 :=
      ((fst_isBigO_norm.pow 2).const_mul_left (a ^ 2 / 2)).congr
        (fun p ↦ by ring) (fun _ ↦ rfl)
    have h2 : (fun p : ℝ × ℝ ↦ (b * p.2) ^ 2 / 2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 2 :=
      ((snd_isBigO_norm.pow 2).const_mul_left (b ^ 2 / 2)).congr
        (fun p ↦ by ring) (fun _ ↦ rfl)
    exact (h1.mul h2).congr (fun _ ↦ rfl) fun p ↦ by ring
  have hterm1 : (fun p : ℝ × ℝ ↦
      (Real.cos (a * p.1) - (1 - (a * p.1) ^ 2 / 2)) * Real.cos (b * p.2)) =O[𝓝 (0, 0)]
      fun p ↦ ‖p‖ ^ 4 :=
    (hcos1.mul hcosb_O1).congr (fun _ ↦ rfl) fun p ↦ mul_one _
  have hterm2 : (fun p : ℝ × ℝ ↦
      (1 - (a * p.1) ^ 2 / 2) * (Real.cos (b * p.2) - (1 - (b * p.2) ^ 2 / 2))) =O[𝓝 (0, 0)]
      fun p ↦ ‖p‖ ^ 4 :=
    (hq_O1.mul hcos2).congr (fun _ ↦ rfl) fun p ↦ one_mul _
  exact ((hterm1.add hterm2).add hcross).congr (fun p ↦ by ring) fun _ ↦ rfl

private lemma cos_sin_sub_prod_isBigO (a b : ℝ) :
    (fun p : ℝ × ℝ ↦ Real.cos (a * p.1) * Real.sin (b * p.2) - b * p.2) =O[𝓝 (0, 0)]
      fun p ↦ ‖p‖ ^ 3 := by
  have hcos1 : (fun p : ℝ × ℝ ↦ Real.cos (a * p.1) - 1) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 2 := by
    refine (Asymptotics.IsBigO.of_bound (a ^ 2 / 2)
      (Filter.Eventually.of_forall fun p ↦ ?_)).trans (fst_isBigO_norm.pow 2)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg p.1)]
    refine (abs_cos_sub_one_le (a * p.1)).trans_eq ?_
    ring
  have hsinb : (fun p : ℝ × ℝ ↦ Real.sin (b * p.2)) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ := by
    refine (Asymptotics.IsBigO.of_bound |b|
      (Filter.Eventually.of_forall fun p ↦ ?_)).trans snd_isBigO_norm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
    exact Real.abs_sin_le_abs
  have hsin_err : (fun p : ℝ × ℝ ↦ Real.sin (b * p.2) - b * p.2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 3 := by
    refine (Asymptotics.IsBigO.of_bound (|b| ^ 3 / 6)
      (Filter.Eventually.of_forall fun p ↦ ?_)).trans (snd_isBigO_norm.pow 3)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_pow]
    refine (Real.abs_sub_sin_le (b * p.2)).trans_eq ?_
    rw [abs_mul, mul_pow]
    ring
  have h1 : (fun p : ℝ × ℝ ↦ (Real.cos (a * p.1) - 1) * Real.sin (b * p.2)) =O[𝓝 (0, 0)]
      fun p ↦ ‖p‖ ^ 3 :=
    (hcos1.mul hsinb).congr (fun _ ↦ rfl) fun p ↦ by ring
  exact (h1.add hsin_err).congr (fun p ↦ by ring) fun _ ↦ rfl

/-- Second-order Taylor expansion of `arrayGain N d x y ^ 2` at `(0, 0)` (`O(‖(x, y)‖⁴)`). -/
theorem arrayGain_sq_taylor (N : ℕ) (d : ℝ) :
    (fun p : ℝ × ℝ ↦ arrayGain N d p.1 p.2 ^ 2 -
        (1 - (((antennaCount N : ℝ) ^ 2 - 1) / 12) * d ^ 2 * p.1 ^ 2 -
          (((antennaCount N : ℝ) ^ 2 - 1) * ((antennaCount N : ℝ) ^ 2 - 4) / 180) *
            d ^ 4 * p.2 ^ 2)) =O[𝓝 (0, 0)]
      fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 := by
  let Nt : ℝ := (antennaCount N : ℝ)
  have hNt : 0 < Nt := antennaCount_cast_pos N
  have hcard : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) = Nt := by
    rw [Int.card_Icc]
    dsimp only [Nt]
    rw [antennaCount_def]
    have hc : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [hc]
  let Z : ℝ × ℝ → ℂ := fun p ↦
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (Real.cos ((n : ℝ) * d * p.1) : ℂ) *
        Complex.exp (-Complex.I * (((n : ℝ) ^ 2 * d ^ 2 * p.2 : ℝ) : ℂ))
  have hGsq : ∀ p : ℝ × ℝ, arrayGain N d p.1 p.2 ^ 2 =
      ((1 / Nt) * (Z p).re) ^ 2 + ((1 / Nt) * (Z p).im) ^ 2 := fun p ↦ by
    rw [arrayGain_def, arrayGain_symm_sum]
    change ((1 / Nt) * ‖Z p‖) ^ 2 = ((1 / Nt) * (Z p).re) ^ 2 + ((1 / Nt) * (Z p).im) ^ 2
    rw [mul_pow, mul_pow, mul_pow, ← mul_add, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hZre : ∀ p : ℝ × ℝ, (Z p).re =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Real.cos ((n : ℝ) * d * p.1) * Real.cos ((n : ℝ) ^ 2 * d ^ 2 * p.2) := fun p ↦ by
    dsimp only [Z]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show -Complex.I * (((n : ℝ) ^ 2 * d ^ 2 * p.2 : ℝ) : ℂ) =
        (((-((n : ℝ) ^ 2 * d ^ 2 * p.2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hZim : ∀ p : ℝ × ℝ, (Z p).im =
      -∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Real.cos ((n : ℝ) * d * p.1) * Real.sin ((n : ℝ) ^ 2 * d ^ 2 * p.2) := fun p ↦ by
    dsimp only [Z]
    rw [Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show -Complex.I * (((n : ℝ) ^ 2 * d ^ 2 * p.2 : ℝ) : ℂ) =
        (((-((n : ℝ) ^ 2 * d ^ 2 * p.2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg]
  let aRe : ℝ × ℝ → ℝ := fun p ↦
    1 - ((Nt ^ 2 - 1) / 24) * d ^ 2 * p.1 ^ 2 -
      ((Nt ^ 2 - 1) * (3 * Nt ^ 2 - 7) / 480) * d ^ 4 * p.2 ^ 2
  let aIm : ℝ × ℝ → ℝ := fun p ↦ -((Nt ^ 2 - 1) / 12) * d ^ 2 * p.2
  have haRe_sum : ∀ p : ℝ × ℝ, (1 / Nt) *
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 - ((n : ℝ) * d * p.1) ^ 2 / 2 - ((n : ℝ) ^ 2 * d ^ 2 * p.2) ^ 2 / 2)) =
      aRe p := fun p ↦ by
    have hs : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (1 - ((n : ℝ) * d * p.1) ^ 2 / 2 - ((n : ℝ) ^ 2 * d ^ 2 * p.2) ^ 2 / 2) =
        Nt - (d ^ 2 * p.1 ^ 2 / 2) * (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) ^ 2) -
          (d ^ 4 * p.2 ^ 2 / 2) * (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) ^ 4) := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        hcard, ← Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
    rw [hs, sum_Icc_sq, sum_Icc_pow_four]
    dsimp only [aRe, Nt]
    field_simp [antennaCount_cast_pos N |>.ne']
    ring
  have haIm_sum : ∀ p : ℝ × ℝ, -(1 / Nt) *
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) ^ 2 * d ^ 2 * p.2) = aIm p := fun p ↦ by
    have hs : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) ^ 2 * d ^ 2 * p.2 =
        (d ^ 2 * p.2) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
    rw [hs, sum_Icc_sq]
    dsimp only [aIm, Nt]
    field_simp [antennaCount_cast_pos N |>.ne']
  have hRe_err : (fun p ↦ (1 / Nt) * (Z p).re - aRe p) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 := by
    have hsum := sum_isBigO (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun n _ ↦ cos_sub_quad_prod_isBigO ((n : ℝ) * d) ((n : ℝ) ^ 2 * d ^ 2))
    refine (hsum.const_mul_left (1 / Nt)).congr (fun p ↦ ?_) (fun _ ↦ rfl)
    rw [hZre p, ← haRe_sum p, ← mul_sub, ← Finset.sum_sub_distrib]
  have hIm_err : (fun p ↦ (1 / Nt) * (Z p).im - aIm p) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 3 := by
    have hsum := sum_isBigO (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun n _ ↦ cos_sin_sub_prod_isBigO ((n : ℝ) * d) ((n : ℝ) ^ 2 * d ^ 2))
    refine (hsum.const_mul_left (-(1 / Nt))).congr (fun p ↦ ?_) (fun _ ↦ rfl)
    rw [hZim p, ← haIm_sum p, Finset.sum_sub_distrib]
    ring
  have haRe_O1 : aRe =O[𝓝 (0, 0)] fun _ ↦ (1 : ℝ) :=
    ((by dsimp only [aRe]; fun_prop : Continuous aRe).tendsto (0, 0)).isBigO_one ℝ
  have hRe_O1 : (fun p ↦ (1 / Nt) * (Z p).re) =O[𝓝 (0, 0)] fun _ ↦ (1 : ℝ) :=
    ((hRe_err.trans (norm_pow_isBigO_one 4)).add haRe_O1).congr
      (fun p ↦ sub_add_cancel _ _) (fun _ ↦ rfl)
  have hRe_sq : (fun p ↦ ((1 / Nt) * (Z p).re) ^ 2 - aRe p ^ 2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 := by
    exact (hRe_err.mul (hRe_O1.add haRe_O1)).congr (fun p ↦ by ring) (fun p ↦ by ring)
  have haIm_O1 : aIm =O[𝓝 (0, 0)] fun p ↦ ‖p‖ :=
    snd_isBigO_norm.const_mul_left (-((Nt ^ 2 - 1) / 12) * d ^ 2)
  have hIm_O1 : (fun p ↦ (1 / Nt) * (Z p).im) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ :=
    ((hIm_err.trans ((norm_pow_isBigO_of_le (by norm_num : 1 ≤ 3)).congr
      (fun _ ↦ rfl) fun p ↦ pow_one ‖p‖)).add haIm_O1).congr
      (fun p ↦ sub_add_cancel _ _) (fun _ ↦ rfl)
  have hIm_sq : (fun p ↦ ((1 / Nt) * (Z p).im) ^ 2 - aIm p ^ 2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 := by
    exact (hIm_err.mul (hIm_O1.add haIm_O1)).congr (fun p ↦ by ring) (fun p ↦ by ring)
  have hpoly : (fun p : ℝ × ℝ ↦ aRe p ^ 2 + aIm p ^ 2 -
      (1 - ((Nt ^ 2 - 1) / 12) * d ^ 2 * p.1 ^ 2 -
        ((Nt ^ 2 - 1) * (Nt ^ 2 - 4) / 180) * d ^ 4 * p.2 ^ 2)) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 := by
    let c₁ : ℝ := ((Nt ^ 2 - 1) / 24) * d ^ 2
    let c₂ : ℝ := ((Nt ^ 2 - 1) * (3 * Nt ^ 2 - 7) / 480) * d ^ 4
    have hrem : (fun p : ℝ × ℝ ↦ aRe p ^ 2 + aIm p ^ 2 -
        (1 - ((Nt ^ 2 - 1) / 12) * d ^ 2 * p.1 ^ 2 -
           ((Nt ^ 2 - 1) * (Nt ^ 2 - 4) / 180) * d ^ 4 * p.2 ^ 2)) =
        fun p : ℝ × ℝ ↦ c₁ ^ 2 * p.1 ^ 4 + 2 * c₁ * c₂ * (p.1 ^ 2 * p.2 ^ 2) +
          c₂ ^ 2 * p.2 ^ 4 := by
      funext p; dsimp only [aRe, aIm, c₁, c₂]; ring
    rw [hrem]
    have hx4 : (fun p : ℝ × ℝ ↦ c₁ ^ 2 * p.1 ^ 4) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 :=
      (fst_isBigO_norm.pow 4).const_mul_left _
    have hx2y2 : (fun p : ℝ × ℝ ↦ 2 * c₁ * c₂ * (p.1 ^ 2 * p.2 ^ 2)) =O[𝓝 (0, 0)]
        fun p ↦ ‖p‖ ^ 4 :=
      (((fst_isBigO_norm.pow 2).mul (snd_isBigO_norm.pow 2)).const_mul_left _).congr
        (fun _ ↦ rfl) (fun p ↦ by ring)
    have hy4 : (fun p : ℝ × ℝ ↦ c₂ ^ 2 * p.2 ^ 4) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 :=
      (snd_isBigO_norm.pow 4).const_mul_left _
    exact (hx4.add hx2y2).add hy4
  exact ((hRe_sq.add hIm_sq).add hpoly).congr (fun p ↦ by rw [hGsq p]; dsimp only [Nt]; ring)
    (fun _ ↦ rfl)

/-- Second-order Taylor expansion of `arrayGain N d x y` at `(0, 0)` (`O(‖(x, y)‖⁴)`). -/
theorem arrayGain_taylor (N : ℕ) (d : ℝ) :
    (fun p : ℝ × ℝ ↦ arrayGain N d p.1 p.2 -
        (1 - (((antennaCount N : ℝ) ^ 2 - 1) / 24) * d ^ 2 * p.1 ^ 2 -
          (((antennaCount N : ℝ) ^ 2 - 1) * ((antennaCount N : ℝ) ^ 2 - 4) / 360) *
            d ^ 4 * p.2 ^ 2)) =O[𝓝 (0, 0)]
      fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 := by
  let Nt : ℝ := (antennaCount N : ℝ)
  let h : ℝ × ℝ → ℝ := fun p ↦ arrayGain N d p.1 p.2 ^ 2 - 1
  have hh_sq_err : (fun p : ℝ × ℝ ↦ h p + ((Nt ^ 2 - 1) / 12) * d ^ 2 * p.1 ^ 2 +
      ((Nt ^ 2 - 1) * (Nt ^ 2 - 4) / 180) * d ^ 4 * p.2 ^ 2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 :=
    (arrayGain_sq_taylor N d).congr (fun p ↦ by dsimp only [h, Nt]; ring) (fun _ ↦ rfl)
  have hx2 : (fun p : ℝ × ℝ ↦ ((Nt ^ 2 - 1) / 12) * d ^ 2 * p.1 ^ 2) =O[𝓝 (0, 0)]
      fun p ↦ ‖p‖ ^ 2 :=
    ((fst_isBigO_norm.pow 2).const_mul_left (((Nt ^ 2 - 1) / 12) * d ^ 2)).congr
      (fun p ↦ by ring) (fun _ ↦ rfl)
  have hy2 : (fun p : ℝ × ℝ ↦ ((Nt ^ 2 - 1) * (Nt ^ 2 - 4) / 180) * d ^ 4 * p.2 ^ 2) =O[𝓝 (0, 0)]
      fun p ↦ ‖p‖ ^ 2 :=
    ((snd_isBigO_norm.pow 2).const_mul_left
      (((Nt ^ 2 - 1) * (Nt ^ 2 - 4) / 180) * d ^ 4)).congr
      (fun p ↦ by ring) (fun _ ↦ rfl)
  have hh_O2 : h =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 2 := by
    have h42 := hh_sq_err.trans (norm_pow_isBigO_of_le (by norm_num : 2 ≤ 4))
    exact ((h42.sub hx2).sub hy2).congr (fun p ↦ by ring) (fun _ ↦ rfl)
  have hh_sq : (fun p : ℝ × ℝ ↦ h p ^ 2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 := by
    simpa only [show ∀ p : ℝ × ℝ, (‖p‖ ^ 2) ^ 2 = ‖p‖ ^ 4 by intro p; ring] using hh_O2.pow 2
  have hnorm_cont : Continuous (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) := by fun_prop
  have hh_tendsto : Tendsto h (𝓝 (0, 0)) (𝓝 0) :=
    hh_O2.trans_tendsto (by simpa using hnorm_cont.tendsto (0, 0))
  have hh_small : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), |h p| ≤ 1 / 2 :=
    (hh_tendsto.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun p hp ↦ by simpa [Real.dist_eq] using hp.le
  have hsqrt_err : (fun p : ℝ × ℝ ↦ arrayGain N d p.1 p.2 - (1 + h p / 2)) =O[𝓝 (0, 0)]
      fun p ↦ ‖p‖ ^ 4 := by
    refine (Asymptotics.IsBigO.of_bound 1 (hh_small.mono fun p hp ↦ ?_)).trans hh_sq
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h p)),
      ← Real.sqrt_sq (arrayGain_nonneg N d p.1 p.2),
      show arrayGain N d p.1 p.2 ^ 2 = 1 + h p by dsimp only [h]; ring]
    exact abs_sqrt_one_add_sub_linear_le hp
  have hlin_err : (fun p : ℝ × ℝ ↦ (1 + h p / 2) - (1 - ((Nt ^ 2 - 1) / 24) * d ^ 2 * p.1 ^ 2 -
      ((Nt ^ 2 - 1) * (Nt ^ 2 - 4) / 360) * d ^ 4 * p.2 ^ 2)) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 :=
    (hh_sq_err.const_mul_left (1 / 2 : ℝ)).congr (fun p ↦ by ring) (fun _ ↦ rfl)
  exact (hsqrt_err.add hlin_err).congr (fun p ↦ by dsimp only [Nt]; ring) (fun _ ↦ rfl)

/-- Repaired physical second-order Taylor expansion of the 2D array gain (`\label{pro1_distance}`,
`\eqref{eq_ell}`, `rainbow.tex:813–826, 1120–1137`):
`G(k Δθ, k Δα) = 1 - angleCurvatureExact N f f_c Δθ² - ringCurvatureExact N d λ Δα²`
up to `O(‖(Δθ, Δα)‖⁴)`. -/
theorem proposition1_arrayGain_taylor (N : ℕ) {c fc f : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hf : 0 < f) :
    (fun p : ℝ × ℝ ↦
      arrayGain N (antennaSpacing c fc) (wavenumber c f * p.1) (wavenumber c f * p.2) -
        (1 - angleCurvatureExact N f fc * p.1 ^ 2 -
          ringCurvatureExact N (antennaSpacing c fc) (wavelength c f) * p.2 ^ 2)) =O[𝓝 (0, 0)]
      fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 := by
  let k : ℝ := wavenumber c f
  let d : ℝ := antennaSpacing c fc
  let lam : ℝ := wavelength c f
  let L : ℝ × ℝ → ℝ × ℝ := fun p ↦ (k * p.1, k * p.2)
  have hL_tendsto : Tendsto L (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have hcont : Continuous L := (continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul continuous_snd)
    simpa [L] using hcont.tendsto (0, 0)
  have hcomp := (arrayGain_taylor N d).comp_tendsto hL_tendsto
  have hnorm_scale : (fun p : ℝ × ℝ ↦ ‖L p‖ ^ 4) =O[𝓝 (0, 0)] fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 := by
    refine Asymptotics.IsBigO.of_bound (k ^ 4) (Filter.Eventually.of_forall fun p ↦ ?_)
    have hLp : ‖L p‖ = |k| * ‖p‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      simp only [L, Real.norm_eq_abs, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg k)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4),
      abs_of_nonneg (pow_nonneg (norm_nonneg _) 4), hLp, mul_pow,
      show |k| ^ 4 = k ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
  have hdk : d * k = Real.pi * (f / fc) := antennaSpacing_mul_wavenumber hc.ne' hfc.ne'
  have hklam : k * lam = 2 * Real.pi := by
    dsimp only [k, lam]
    rw [wavenumber_def, wavelength_def]
    field_simp [hc.ne', hf.ne']
  have hquad1 : (((antennaCount N : ℝ) ^ 2 - 1) / 24) * d ^ 2 * k ^ 2 =
      angleCurvatureExact N f fc := by
    rw [angleCurvatureExact_def, mul_assoc (((antennaCount N : ℝ) ^ 2 - 1) / 24),
      show d ^ 2 * k ^ 2 = (d * k) ^ 2 by ring, hdk]
    ring
  have hquad2 : (((antennaCount N : ℝ) ^ 2 - 1) * ((antennaCount N : ℝ) ^ 2 - 4) / 360) *
      d ^ 4 * k ^ 2 = ringCurvatureExact N d lam := by
    rw [ringCurvatureExact_def]
    have hk2 : k ^ 2 = 4 * Real.pi ^ 2 / lam ^ 2 := by
      have hlam_ne : lam ≠ 0 := by
        dsimp only [lam]; rw [wavelength_def]; exact div_ne_zero hc.ne' hf.ne'
      field_simp [hlam_ne]
      linear_combination (k * lam + 2 * Real.pi) * hklam
    rw [hk2]
    ring
  refine (hcomp.trans hnorm_scale).congr (fun p ↦ ?_) (fun _ ↦ rfl)
  dsimp only [Function.comp_apply, L]
  rw [show (((antennaCount N : ℝ) ^ 2 - 1) / 24) * d ^ 2 * (k * p.1) ^ 2 =
      ((((antennaCount N : ℝ) ^ 2 - 1) / 24) * d ^ 2 * k ^ 2) * p.1 ^ 2 by ring,
    show (((antennaCount N : ℝ) ^ 2 - 1) * ((antennaCount N : ℝ) ^ 2 - 4) / 360) * d ^ 4 *
        (k * p.2) ^ 2 =
      ((((antennaCount N : ℝ) ^ 2 - 1) * ((antennaCount N : ℝ) ^ 2 - 4) / 360) *
        d ^ 4 * k ^ 2) * p.2 ^ 2 by ring,
    hquad1, hquad2]

private lemma tendsto_antennaCount_atTop :
    Tendsto (fun N : ℕ ↦ (antennaCount N : ℝ)) atTop atTop := by
  have hrew : (fun N : ℕ ↦ (antennaCount N : ℝ)) = fun N : ℕ ↦ 2 * (N : ℝ) + 1 := by
    funext N; rw [antennaCount_def]; push_cast; ring
  rw [hrew]
  exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds

/-- Asymptotic agreement `angleCurvatureExact / angleCurvatureAsymp → 1` as `N → ∞`. -/
theorem tendsto_angleCurvatureExact_div_asymp {f fc : ℝ} (hf : f ≠ 0) (hfc : fc ≠ 0) :
    Tendsto (fun N : ℕ ↦ angleCurvatureExact N f fc / angleCurvatureAsymp N f fc)
      atTop (𝓝 1) := by
  have heq : (fun N : ℕ ↦ angleCurvatureExact N f fc / angleCurvatureAsymp N f fc) =
      fun N : ℕ ↦ 1 - 1 / (antennaCount N : ℝ) ^ 2 := by
    funext N
    have hNt : (antennaCount N : ℝ) ≠ 0 := (antennaCount_cast_pos N).ne'
    rw [angleCurvatureExact_def, angleCurvatureAsymp_def]
    field_simp [hNt, hf, hfc, Real.pi_ne_zero]
  rw [heq]
  have hsq : Tendsto (fun N : ℕ ↦ (antennaCount N : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_antennaCount_atTop
  have hdiv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (antennaCount N : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  simpa only [sub_zero] using hsub

/-- Asymptotic agreement `ringCurvatureExact / ringCurvatureAsymp → 1` as `N → ∞`. -/
theorem tendsto_ringCurvatureExact_div_asymp {d lam : ℝ} (hd : d ≠ 0) (hlam : lam ≠ 0) :
    Tendsto (fun N : ℕ ↦ ringCurvatureExact N d lam / ringCurvatureAsymp N d lam)
      atTop (𝓝 1) := by
  have heq : (fun N : ℕ ↦ ringCurvatureExact N d lam / ringCurvatureAsymp N d lam) =
      fun N : ℕ ↦ (1 - 1 / (antennaCount N : ℝ) ^ 2) * (1 - 4 / (antennaCount N : ℝ) ^ 2) := by
    funext N
    have hNt : (antennaCount N : ℝ) ≠ 0 := (antennaCount_cast_pos N).ne'
    rw [ringCurvatureExact_def, ringCurvatureAsymp_def]
    field_simp [hNt, hd, hlam, Real.pi_ne_zero]
  rw [heq]
  have hsq : Tendsto (fun N : ℕ ↦ (antennaCount N : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_antennaCount_atTop
  have hdiv1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (antennaCount N : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hdiv4 : Tendsto (fun N : ℕ ↦ (4 : ℝ) / (antennaCount N : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have h1 : Tendsto (fun N : ℕ ↦ 1 - 1 / (antennaCount N : ℝ) ^ 2) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv1
  have h4 : Tendsto (fun N : ℕ ↦ 1 - 4 / (antennaCount N : ℝ) ^ 2) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv4
  simpa using h1.mul h4

/-! ### Spherical-to-Fresnel Distance Expansion Error -/

/-- Explicit third-order remainder bound for the spherical-to-Fresnel distance expansion
(`rainbow.tex:201–203`): whenever `0 < r`, `|θ| ≤ 1`, and `|n d| ≤ r / 4`,
`|(r^{(n)} - r) - (-n d θ + n² d² α)| ≤ 4 |n d|³ / r²`. -/
theorem abs_antennaDistance_sub_fresnel_le {d r θ : ℝ} (hr : 0 < r) (hθ : |θ| ≤ 1)
    (n : ℤ) (hn : |(n : ℝ) * d| ≤ r / 4) :
    |(antennaDistance d r θ n - r) -
        (-((n : ℝ) * d) * θ + ((n : ℝ) * d) ^ 2 * distanceRingParam θ r)| ≤
      4 * |((n : ℝ) * d)| ^ 3 / r ^ 2 := by
  let δ : ℝ := (n : ℝ) * d
  let x : ℝ := δ / r
  let u : ℝ := -2 * θ * x + x ^ 2
  have hx_le : |x| ≤ 1 / 4 := by
    dsimp only [x]
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    linarith
  have hu_le_x : |u| ≤ (9 / 4) * |x| := by
    dsimp only [u]
    calc |-2 * θ * x + x ^ 2| ≤ |-2 * θ * x| + |x ^ 2| := abs_add_le _ _
      _ = 2 * |θ| * |x| + |x| * |x| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, sq, abs_mul]
      _ ≤ 2 * 1 * |x| + (1 / 4) * |x| := by gcongr
      _ = (9 / 4) * |x| := by ring
  have hu_bound : |u| ≤ 9 / 16 := by linarith
  have hu_mem : -(9 / 16 : ℝ) ≤ u ∧ u ≤ 9 / 16 := abs_le.mp hu_bound
  let q : ℝ := 1 + u / 2 - u ^ 2 / 8
  have h1u_ge : (1 / 4 : ℝ) ≤ 1 + u := by linarith
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 + u) := by
    nlinarith [Real.sqrt_nonneg (1 + u), Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + u)]
  have hq_ge : (1 / 2 : ℝ) ≤ q := by
    dsimp only [q]
    nlinarith [sq_nonneg u]
  have hden : (1 : ℝ) ≤ Real.sqrt (1 + u) + q := by linarith
  have hmul : (Real.sqrt (1 + u) - q) * (Real.sqrt (1 + u) + q) =
      (u ^ 3 / 8) * (1 - u / 8) := by
    have hsq : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
    dsimp only [q]
    linear_combination hsq
  have h1u8 : |1 - u / 8| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsqrt_err : |Real.sqrt (1 + u) - q| ≤ 3 * |x| ^ 3 := by
    have hprod : |Real.sqrt (1 + u) - q| * (Real.sqrt (1 + u) + q) =
        |(u ^ 3 / 8) * (1 - u / 8)| := by
      rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt (1 + u) + q), ← abs_mul, hmul]
    have hbound : |(u ^ 3 / 8) * (1 - u / 8)| ≤ 3 * |x| ^ 3 := by
      calc |(u ^ 3 / 8) * (1 - u / 8)| = (|u| ^ 3 / 8) * |1 - u / 8| := by
            rw [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        _ ≤ (|u| ^ 3 / 8) * 2 := by gcongr
        _ = |u| ^ 3 / 4 := by ring
        _ ≤ ((9 / 4) * |x|) ^ 3 / 4 := by gcongr
        _ = (729 / 256) * |x| ^ 3 := by ring
        _ ≤ 3 * |x| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg x) 3]
    nlinarith [abs_nonneg (Real.sqrt (1 + u) - q)]
  have hq_err : |q - (1 - θ * x + ((1 - θ ^ 2) / 2) * x ^ 2)| ≤ |x| ^ 3 := by
    have heq : q - (1 - θ * x + ((1 - θ ^ 2) / 2) * x ^ 2) =
        (θ / 2) * x ^ 3 - x ^ 4 / 8 := by
      dsimp only [q, u]; ring
    rw [heq]
    calc |(θ / 2) * x ^ 3 - x ^ 4 / 8| ≤ |(θ / 2) * x ^ 3| + |x ^ 4 / 8| := abs_sub _ _
      _ = (|θ| / 2) * |x| ^ 3 + (|x| / 8) * |x| ^ 3 := by
          rw [abs_mul, abs_div, abs_div, abs_of_pos (a := (2 : ℝ)) two_pos,
            abs_of_pos (a := (8 : ℝ)) (by norm_num), abs_pow, abs_pow, pow_succ']
          ring
      _ ≤ (1 / 2) * |x| ^ 3 + ((1 / 4) / 8) * |x| ^ 3 := by gcongr
      _ ≤ |x| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg x) 3]
  have htot : |Real.sqrt (1 + u) - (1 - θ * x + ((1 - θ ^ 2) / 2) * x ^ 2)| ≤ 4 * |x| ^ 3 :=
    (abs_sub_le _ q _).trans (by linarith)
  have hdist : antennaDistance d r θ n = r * Real.sqrt (1 + u) := by
    rw [antennaDistance_def]
    have hrad : r ^ 2 + δ ^ 2 - 2 * r * θ * δ = r ^ 2 * (1 + u) := by
      dsimp only [u, x, δ]; field_simp [hr.ne']; ring
    rw [show ((n : ℝ) * d) = δ from rfl, hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hdiff : (antennaDistance d r θ n - r) - (-δ * θ + δ ^ 2 * distanceRingParam θ r) =
      r * (Real.sqrt (1 + u) - (1 - θ * x + ((1 - θ ^ 2) / 2) * x ^ 2)) := by
    rw [hdist, distanceRingParam_def]
    dsimp only [x]
    field_simp [hr.ne']
    ring
  rw [show ((n : ℝ) * d) = δ from rfl, hdiff, abs_mul, abs_of_pos hr]
  calc r * |Real.sqrt (1 + u) - (1 - θ * x + ((1 - θ ^ 2) / 2) * x ^ 2)|
      ≤ r * (4 * |x| ^ 3) := mul_le_mul_of_nonneg_left htot hr.le
    _ = 4 * |δ| ^ 3 / r ^ 2 := by
        dsimp only [x]
        rw [abs_div, abs_of_pos hr]
        field_simp [hr.ne']

end Papers.arxiv_2406_07989
