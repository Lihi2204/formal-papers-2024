module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iaroslav V. Blagouchine, "On a
   generalization of Watson's trigonometric sum (on Dowker's sum of order one half)",
   arXiv:2407.19223, https://arxiv.org/abs/2407.19223, DOI:
   https://doi.org/10.5281/zenodo.15091086. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_19223.Defs

import PaperLib.Analysis.SpecialFunctions.FermiDiracMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Integral Representations and Fermi–Dirac Bridge for Generalized Watson Sums

This module formalizes Section III of Blagouchine (2024/2025) on integral representations for the
generalized Watson trigonometric sum $C_n(\nu)$ and alternating sum $C_{2m}$, together with the
Fermi–Dirac Laplace integral decomposition that links Theorem 1 directly to the enveloping
asymptotic expansion in `PaperLib.Analysis.SpecialFunctions.FermiDiracMoments`.

## Main declarations

* `sum_pow_mul_cos`, `sum_pow_mul_sin`: closed forms of the finite geometric cosine and sine sums
  $\sum_{l=1}^{n-1} x^l \cos(\varphi l)$ and $\sum_{l=1}^{n-1} x^l \sin(\varphi l)$.
* `integral_rpow_sub_one_div_one_add`: Euler's beta-cosecant integral
  $\int_0^\infty x^{p-1} / (1 + x)\,dx = \pi \csc(\pi p)$ for $0 < p < 1$.
* `integrableOn_inv_cosh_sub_cos`, `integral_inv_cosh_sub_cos`, `integral_inv_cosh_add_one`:
  integrability and exact evaluation of $\int_0^\infty (\cosh t - \cos\varphi)^{-1}\,dt$ for
  $\varphi \in (0, 2\pi)$.
* `genWatsonSum_eq_integral_unit`: Theorem 1 (first integral), representing $C_n(\nu)$ on $[0, 1]$
  with the discrete Poisson kernel denominator $x^2 - 2x\cos(2\pi\nu/n) + 1$.
* `genWatsonSum_eq_integral_cosh_sub`: intermediate hyperbolic-cosine integral representation on
  $(0, \infty)$ obtained via $x = e^{-t}$.
* `integrableOn_cosh_div_cosh_mul_cosh_sub_cos`, `genWatsonSum_eq_cot_sub_integral_cosh`,
  `altWatsonSum_two_mul_eq_integral_cosh`: Theorem 1 (second integral) in cotangent-minus-integral
  form for $2\nu \ne n$, together with the midpoint specialization for $C_{2m}$.
* `genWatsonSum_eq_neg_log_sub_fermiDirac`: Fermi–Dirac decomposition separating the leading
  logarithmic term $-(2n/\pi)\log(2\sin(\pi\nu/n))$ from the Fermi–Dirac hyperbolic-Poisson
  integral.

## Source correspondence

* `article.tex`, Section III:
  - `\label{874db3478v1}`: `sum_pow_mul_cos`.
  - `\label{874db3478v2}`: `sum_pow_mul_sin`.
  - `\label{hd2893dh2}`: `integral_rpow_sub_one_div_one_add`.
  - Elementary hyperbolic-cosine integral (`article.tex:795-799`):
    `integrableOn_inv_cosh_sub_cos`, `integral_inv_cosh_sub_cos`, `integral_inv_cosh_add_one`.
  - `\label{jh97yb876vb}`, `\label{9034dyh3y4r}`: `genWatsonSum_eq_integral_unit`.
  - `\label{08u4nvc38}`: `genWatsonSum_eq_integral_cosh_sub`.
  - `\label{jh97yb876vb}` (second form): `integrableOn_cosh_div_cosh_mul_cosh_sub_cos`,
    `genWatsonSum_eq_cot_sub_integral_cosh`, `altWatsonSum_two_mul_eq_integral_cosh`.
  - Fermi–Dirac reformulation of `\label{08u4nvc38}`:
    `genWatsonSum_eq_neg_log_sub_fermiDirac`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19223

open Filter MeasureTheory Set
open scoped Topology

/-! ### Part 1: Finite geometric cosine and sine sums -/

private lemma mul_sum_Icc_geom {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    (z - 1) * ∑ l ∈ Finset.Icc 1 (n - 1), z ^ l = z ^ n - z := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton]
    ring
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk_not_mem : k ∉ Finset.Icc 1 (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Nat.add_sub_cancel, hsplit, Finset.sum_insert hk_not_mem, mul_add, ih]
    ring

private lemma geom_complex_identity {n : ℕ} (hn : 2 ≤ n) (x φ : ℝ) :
    ((x ^ 2 - 2 * x * Real.cos φ + 1 : ℝ) : ℂ) *
        ∑ l ∈ Finset.Icc 1 (n - 1),
          ((x : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ l =
      (((x ^ (n + 1) : ℝ) : ℂ) * Complex.exp ((((φ * ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) -
        ((x ^ n : ℝ) : ℂ) * Complex.exp ((((φ * (n : ℝ) : ℝ) : ℂ) * Complex.I)) +
        (x : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) - ((x ^ 2 : ℝ) : ℂ)) := by
  let z : ℂ := (x : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  let w : ℂ := (x : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I))
  have hzw : z * w = ((x ^ 2 : ℝ) : ℂ) := by
    dsimp only [z, w]
    rw [show (x : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) *
          ((x : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I))) =
        ((x : ℂ) * (x : ℂ)) *
          (Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-((φ : ℂ) * Complex.I))) by ring,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    push_cast; ring
  have hcos : Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-((φ : ℂ) * Complex.I)) =
      (2 * Real.cos φ : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_neg, ← Complex.exp_neg,
      show -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg]
    ring
  have hfac : ((x ^ 2 - 2 * x * Real.cos φ + 1 : ℝ) : ℂ) = (w - 1) * (z - 1) := by
    have hexp : (w - 1) * (z - 1) =
        z * w - (x : ℂ) *
          (Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-((φ : ℂ) * Complex.I))) + 1 := by
      dsimp only [z, w]; ring
    rw [hexp, hzw, hcos]
    push_cast; ring
  have hzn : z ^ n = ((x ^ n : ℝ) : ℂ) * Complex.exp ((((φ * (n : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    dsimp only [z]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2; ring
  have hznw : z ^ n * w =
      ((x ^ (n + 1) : ℝ) : ℂ) * Complex.exp ((((φ * ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    rw [hzn]
    dsimp only [w]
    rw [show ((x ^ n : ℝ) : ℂ) * Complex.exp ((((φ * (n : ℝ) : ℝ) : ℂ) * Complex.I)) *
          ((x : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I))) =
        (((x ^ n : ℝ) : ℂ) * (x : ℂ)) *
          (Complex.exp ((((φ * (n : ℝ) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (-((φ : ℂ) * Complex.I))) by ring,
      ← Complex.exp_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    push_cast
    rw [pow_succ]
    congr 2; ring
  rw [hfac, mul_assoc, mul_sum_Icc_geom hn z]
  calc
    (w - 1) * (z ^ n - z) = z ^ n * w - z ^ n + z - z * w := by ring
    _ = _ := by rw [hznw, hzn, hzw]

/-- Finite geometric cosine sum (`article.tex`):
`∑_{l=1}^{n-1} x^l cos (φ l) = (x^(n+1) cos (φ(n-1)) - x^n cos (φ n) + x cos φ - x^2) /
(x^2 - 2 x cos φ + 1)`. -/
theorem sum_pow_mul_cos {n : ℕ} (hn : 2 ≤ n) {x φ : ℝ}
    (hden : x ^ 2 - 2 * x * Real.cos φ + 1 ≠ 0) :
    ∑ l ∈ Finset.Icc 1 (n - 1), x ^ l * Real.cos (φ * (l : ℝ)) =
      (x ^ (n + 1) * Real.cos (φ * ((n - 1 : ℕ) : ℝ)) - x ^ n * Real.cos (φ * (n : ℝ)) +
        x * Real.cos φ - x ^ 2) / (x ^ 2 - 2 * x * Real.cos φ + 1) := by
  refine (eq_div_iff hden).mpr ?_
  rw [mul_comm]
  have hre := congrArg Complex.re (geom_complex_identity hn x φ)
  have hterm (l : ℕ) :
      (((x : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ l).re = x ^ l * Real.cos (φ * (l : ℝ)) := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
      show (l : ℂ) * ((φ : ℂ) * Complex.I) = (((φ * (l : ℝ) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, hterm, Complex.sub_re, Complex.add_re, Complex.exp_ofReal_mul_I_re] at hre
  exact hre

/-- Finite geometric sine sum (`article.tex`):
`∑_{l=1}^{n-1} x^l sin (φ l) = (x^(n+1) sin (φ(n-1)) - x^n sin (φ n) + x sin φ) /
(x^2 - 2 x cos φ + 1)`. -/
theorem sum_pow_mul_sin {n : ℕ} (hn : 2 ≤ n) {x φ : ℝ}
    (hden : x ^ 2 - 2 * x * Real.cos φ + 1 ≠ 0) :
    ∑ l ∈ Finset.Icc 1 (n - 1), x ^ l * Real.sin (φ * (l : ℝ)) =
      (x ^ (n + 1) * Real.sin (φ * ((n - 1 : ℕ) : ℝ)) - x ^ n * Real.sin (φ * (n : ℝ)) +
        x * Real.sin φ) / (x ^ 2 - 2 * x * Real.cos φ + 1) := by
  refine (eq_div_iff hden).mpr ?_
  rw [mul_comm]
  have him := congrArg Complex.im (geom_complex_identity hn x φ)
  have hterm (l : ℕ) :
      (((x : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ l).im = x ^ l * Real.sin (φ * (l : ℝ)) := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
      show (l : ℂ) * ((φ : ℂ) * Complex.I) = (((φ * (l : ℝ) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero,
    Complex.im_sum, hterm, Complex.sub_im, Complex.add_im, Complex.exp_ofReal_mul_I_im] at him
  exact him

/-! ### Part 2: Euler's beta-cosecant integral -/

/-- Euler's beta-cosecant integral (`article.tex`):
`∫_{x > 0} x^(p - 1) / (1 + x) dx = π csc (π p)` for `0 < p < 1`. -/
theorem integral_rpow_sub_one_div_one_add {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (p - 1) / (1 + x) = Real.pi * (Real.sin (Real.pi * p))⁻¹ := by
  have h := TauCeti.integral_rpow_div_add p 1 hp0 hp1 one_pos
  rw [Real.one_rpow, one_mul, div_eq_mul_inv] at h
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [add_comm]

/-! ### Part 3: Elementary hyperbolic-cosine integral -/

private lemma cos_lt_one_of_Ioo {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < 2 * Real.pi) :
    Real.cos φ < 1 := by
  rcases le_or_gt φ Real.pi with hle | hgt
  · simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ0.le, hle⟩ hφ0
  · have hψ0 : 0 < 2 * Real.pi - φ := by linarith
    have hψπ : 2 * Real.pi - φ ≤ Real.pi := by linarith
    have hcos : Real.cos (2 * Real.pi - φ) = Real.cos φ := by
      rw [show 2 * Real.pi - φ = -φ + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
    rw [← hcos]
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hψ0.le, hψπ⟩ hψ0

private lemma two_pi_mul_div_mem_Ioo {n ν : ℕ} (hν1 : 1 ≤ ν) (hνn : ν < n) :
    0 < 2 * Real.pi * (ν : ℝ) / (n : ℝ) ∧ 2 * Real.pi * (ν : ℝ) / (n : ℝ) < 2 * Real.pi := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hνn_R : (ν : ℝ) < n := by exact_mod_cast hνn
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hn_pos]
  nlinarith [Real.pi_pos]

private lemma one_le_cosh_aux (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

private lemma cosh_sub_cos_pos_of_Ioo {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < 2 * Real.pi) (t : ℝ) :
    0 < Real.cosh t - Real.cos φ := by
  linarith [one_le_cosh_aux t, cos_lt_one_of_Ioo hφ0 hφ2]

private lemma cosh_sub_cos_ge_quarter_mul_exp {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < 2 * Real.pi)
    (t : ℝ) :
    ((1 - Real.cos φ) / 4) * Real.exp t < Real.cosh t - Real.cos φ := by
  set c : ℝ := 1 - Real.cos φ
  have hc0 : 0 < c := sub_pos.mpr (cos_lt_one_of_Ioo hφ0 hφ2)
  have hc2 : c ≤ 2 := by linarith [Real.neg_one_le_cos φ]
  set u : ℝ := Real.exp t
  have hu : 0 < u := Real.exp_pos t
  have hcosh : Real.cosh t = (u + u⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg]
  have hpoly : 0 < (2 - c) * (u - 1) ^ 2 + 2 * c * u + c := by
    have hsq : 0 ≤ (2 - c) * (u - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  have hmul : 4 * u * (Real.cosh t - Real.cos φ - (c / 4) * u) =
      (2 - c) * (u - 1) ^ 2 + 2 * c * u + c := by
    rw [hcosh, show Real.cos φ = 1 - c by dsimp only [c]; ring]
    field_simp [hu.ne']
    ring
  have hdiff : 0 < Real.cosh t - Real.cos φ - (c / 4) * u :=
    (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * u)).mp (by linarith)
  linarith

/-- For `0 < φ < 2π`, the hyperbolic-cosine reciprocal `(cosh t - cos φ)⁻¹` is integrable on
`(0, ∞)`. -/
theorem integrableOn_inv_cosh_sub_cos {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < 2 * Real.pi) :
    IntegrableOn (fun t : ℝ ↦ (Real.cosh t - Real.cos φ)⁻¹) (Set.Ioi 0) := by
  have hc0 : 0 < 1 - Real.cos φ := sub_pos.mpr (cos_lt_one_of_Ioo hφ0 hφ2)
  have hmaj : IntegrableOn (fun t : ℝ ↦ (4 / (1 - Real.cos φ)) * Real.exp (-1 * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul _
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (Real.cosh t - Real.cos φ)⁻¹)
      (volume.restrict (Ioi 0)) :=
    ((Real.continuous_cosh.sub continuous_const).inv₀
      fun t ↦ (cosh_sub_cos_pos_of_Ioo hφ0 hφ2 t).ne').aestronglyMeasurable
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hpos : 0 < Real.cosh t - Real.cos φ := cosh_sub_cos_pos_of_Ioo hφ0 hφ2 t
  have hlow := cosh_sub_cos_ge_quarter_mul_exp hφ0 hφ2 t
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), neg_one_mul, Real.exp_neg]
  calc
    (Real.cosh t - Real.cos φ)⁻¹
      ≤ (((1 - Real.cos φ) / 4) * Real.exp t)⁻¹ :=
        inv_anti₀ (by positivity) hlow.le
    _ = (4 / (1 - Real.cos φ)) * (Real.exp t)⁻¹ := by
        field_simp [hc0.ne', (Real.exp_pos t).ne']

private lemma integral_inv_cosh_sub_cos_of_lt_pi {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    ∫ t in Set.Ioi (0 : ℝ), (Real.cosh t - Real.cos φ)⁻¹ = (Real.pi - φ) / Real.sin φ := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hφ2 : φ < 2 * Real.pi := by linarith [Real.pi_pos]
  let F : ℝ → ℝ := fun t ↦ (2 / Real.sin φ) * Real.arctan ((Real.exp t - Real.cos φ) / Real.sin φ)
  have hderiv (t : ℝ) : HasDerivAt F ((Real.cosh t - Real.cos φ)⁻¹) t := by
    have hinner : HasDerivAt (fun u : ℝ ↦ (Real.exp u - Real.cos φ) / Real.sin φ)
        (Real.exp t / Real.sin φ) t :=
      ((Real.hasDerivAt_exp t).sub_const (Real.cos φ)).div_const (Real.sin φ)
    have hF := (hinner.arctan).const_mul (2 / Real.sin φ)
    refine hF.congr_deriv ?_
    have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    have hden_pos : 0 < Real.cosh t - Real.cos φ := cosh_sub_cos_pos_of_Ioo hφ0 hφ2 t
    have hsq_eq : 1 + ((Real.exp t - Real.cos φ) / Real.sin φ) ^ 2 =
        2 * Real.exp t * (Real.cosh t - Real.cos φ) / Real.sin φ ^ 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
      field_simp [hsin_pos.ne', (Real.exp_pos t).ne']
      nlinarith [hsc]
    rw [hsq_eq]
    field_simp [hsin_pos.ne', (Real.exp_pos t).ne', hden_pos.ne']
  have hlim : Tendsto F atTop (𝓝 (Real.pi / Real.sin φ)) := by
    have hexp : Tendsto (fun t : ℝ ↦ (Real.exp t - Real.cos φ) / Real.sin φ) atTop atTop :=
      (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds).atTop_div_const hsin_pos
    have hatan : Tendsto (fun t : ℝ ↦ Real.arctan ((Real.exp t - Real.cos φ) / Real.sin φ))
        atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hexp
    have hmul := hatan.const_mul (2 / Real.sin φ)
    simpa [F, show (2 / Real.sin φ) * (Real.pi / 2) = Real.pi / Real.sin φ by
      field_simp [hsin_pos.ne']] using hmul
  have hF0 : F 0 = φ / Real.sin φ := by
    have hhalf0 : -(Real.pi / 2) < φ / 2 := by linarith [Real.pi_pos]
    have hhalf1 : φ / 2 < Real.pi / 2 := by linarith
    have hcos_half : Real.cos (φ / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨hhalf0, hhalf1⟩).ne'
    have hsin_half : 0 < Real.sin (φ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have htan : (Real.exp 0 - Real.cos φ) / Real.sin φ = Real.tan (φ / 2) := by
      rw [Real.exp_zero, Real.tan_eq_sin_div_cos]
      conv_lhs => rw [show φ = 2 * (φ / 2) by ring, Real.cos_two_mul', Real.sin_two_mul]
      have h1 : Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ / 2)
      field_simp [hcos_half, hsin_half.ne']
      nlinarith [h1]
    dsimp only [F]
    rw [htan, Real.arctan_tan hhalf0 hhalf1]
    field_simp [hsin_pos.ne']
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    (hderiv 0).continuousAt.continuousWithinAt
  have hint := integrableOn_inv_cosh_sub_cos hφ0 hφ2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun t _ ↦ hderiv t) hint hlim, hF0, sub_div]

/-- Elementary hyperbolic-cosine integral (`article.tex:795-799`): for `0 < φ < 2π` with `φ ≠ π`,
`∫_{t > 0} (cosh t - cos φ)⁻¹ dt = (π - φ) / sin φ`. -/
theorem integral_inv_cosh_sub_cos {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < 2 * Real.pi)
    (hφπ : φ ≠ Real.pi) :
    ∫ t in Set.Ioi (0 : ℝ), (Real.cosh t - Real.cos φ)⁻¹ = (Real.pi - φ) / Real.sin φ := by
  rcases lt_or_gt_of_ne hφπ with hlt | hgt
  · exact integral_inv_cosh_sub_cos_of_lt_pi hφ0 hlt
  · let ψ : ℝ := 2 * Real.pi - φ
    have hψ0 : 0 < ψ := by linarith
    have hψπ : ψ < Real.pi := by linarith
    have hcos : Real.cos ψ = Real.cos φ := by
      rw [show ψ = -φ + 2 * Real.pi by dsimp only [ψ]; ring, Real.cos_add_two_pi, Real.cos_neg]
    have hsin : Real.sin ψ = -Real.sin φ := by
      rw [show ψ = -φ + 2 * Real.pi by dsimp only [ψ]; ring, Real.sin_add_two_pi, Real.sin_neg]
    rw [← hcos, integral_inv_cosh_sub_cos_of_lt_pi hψ0 hψπ, hsin]
    dsimp only [ψ]
    field_simp [(Real.sin_pos_of_pos_of_lt_pi hψ0 hψπ).ne',
      show Real.sin φ ≠ 0 by intro h; linarith [Real.sin_pos_of_pos_of_lt_pi hψ0 hψπ, hsin]]
    ring

/-- Midpoint case `φ = π` of the elementary hyperbolic-cosine integral (`article.tex:798`):
`∫_{t > 0} (cosh t - cos π)⁻¹ dt = 1`. -/
theorem integral_inv_cosh_add_one :
    ∫ t in Set.Ioi (0 : ℝ), (Real.cosh t - Real.cos Real.pi)⁻¹ = 1 := by
  let G : ℝ → ℝ := fun t ↦ -2 / (Real.exp t + 1)
  have hderiv (t : ℝ) : HasDerivAt G ((Real.cosh t - Real.cos Real.pi)⁻¹) t := by
    have hden : Real.exp t + 1 ≠ 0 := by positivity
    have hG : HasDerivAt G (2 * Real.exp t / (Real.exp t + 1) ^ 2) t := by
      have h1 := ((Real.hasDerivAt_exp t).add_const 1).inv hden
      simpa [G, div_eq_mul_inv] using (h1.const_mul (-2)).congr_deriv (by ring)
    refine hG.congr_deriv ?_
    rw [Real.cos_pi, sub_neg_eq_add, Real.cosh_eq, Real.exp_neg]
    field_simp [hden, (Real.exp_pos t).ne']
    ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hden : Tendsto (fun t : ℝ ↦ Real.exp t + 1) atTop atTop :=
      Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds
    simpa [G] using tendsto_const_nhds.div_atTop hden
  have hG0 : G 0 = -1 := by norm_num [G]
  have hint := integrableOn_inv_cosh_sub_cos Real.pi_pos (by linarith [Real.pi_pos])
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv 0).continuousAt.continuousWithinAt
    (fun t _ ↦ hderiv t) hint hlim, hG0]
  norm_num

/-! ### Part 4: Theorem 1 — First integral representation on `[0, 1]` -/

private lemma quad_cos_ge_mul_one_add_sq {φ y : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < 2 * Real.pi)
    (hy : 0 ≤ y) :
    ((1 - Real.cos φ) / 2) * (1 + y ^ 2) ≤ y ^ 2 - 2 * y * Real.cos φ + 1 := by
  have h1 : 0 ≤ 1 + Real.cos φ := by linarith [Real.neg_one_le_cos φ]
  have h2 : 0 < 1 - Real.cos φ := sub_pos.mpr (cos_lt_one_of_Ioo hφ0 hφ2)
  have hid : y ^ 2 - 2 * y * Real.cos φ + 1 =
      ((1 + Real.cos φ) / 2) * (y - 1) ^ 2 + ((1 - Real.cos φ) / 2) * (y + 1) ^ 2 := by ring
  nlinarith [sq_nonneg (y - 1)]

private lemma quad_cos_pos {φ y : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < 2 * Real.pi) (hy : 0 ≤ y) :
    0 < y ^ 2 - 2 * y * Real.cos φ + 1 := by
  have h2 : 0 < 1 - Real.cos φ := sub_pos.mpr (cos_lt_one_of_Ioo hφ0 hφ2)
  have hlow := quad_cos_ge_mul_one_add_sq hφ0 hφ2 hy
  have hpos : 0 < ((1 - Real.cos φ) / 2) * (1 + y ^ 2) := by positivity
  linarith

private lemma integrableOn_unit_kernel_Ioi {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ2 : θ < 2 * Real.pi) :
    IntegrableOn
      (fun y : ℝ ↦
        ((1 + y ^ n) * Real.cos θ - y ^ (n - 1) - y) /
          ((1 + y ^ n) * (y ^ 2 - 2 * y * Real.cos θ + 1)))
      (Ioi 0) := by
  have hc0 : 0 < 1 - Real.cos θ := sub_pos.mpr (cos_lt_one_of_Ioo hθ0 hθ2)
  have hmaj : IntegrableOn (fun y : ℝ ↦ (6 / (1 - Real.cos θ)) * (1 + y ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.integrableOn).const_mul _
  have hcont : ContinuousOn
      (fun y : ℝ ↦
        ((1 + y ^ n) * Real.cos θ - y ^ (n - 1) - y) /
          ((1 + y ^ n) * (y ^ 2 - 2 * y * Real.cos θ + 1)))
      (Ioi 0) := by
    refine ContinuousOn.div ?_ ?_ fun y (hy : 0 < y) ↦ ?_
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (by positivity) (quad_cos_pos hθ0 hθ2 hy.le).ne'
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  have hyn1 : y ^ (n - 1) ≤ 1 + y ^ n := by
    rcases le_or_gt y 1 with hy1 | hy1
    · have : y ^ (n - 1) ≤ 1 := pow_le_one₀ hy.le hy1
      linarith [pow_nonneg hy.le n]
    · have hle : y ^ (n - 1) ≤ y ^ n := pow_le_pow_right₀ hy1.le (by omega)
      linarith
  have hy1_le : y ≤ 1 + y ^ n := by
    rcases le_or_gt y 1 with hy1 | hy1
    · linarith [pow_nonneg hy.le n]
    · have hle : y ^ 1 ≤ y ^ n := pow_le_pow_right₀ hy1.le (by omega)
      rw [pow_one] at hle
      linarith
  have hnum : |((1 + y ^ n) * Real.cos θ - y ^ (n - 1) - y)| ≤ 3 * (1 + y ^ n) := by
    have h1 : |(1 + y ^ n) * Real.cos θ| ≤ 1 + y ^ n := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + y ^ n)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one θ)
    have h2 : |y ^ (n - 1)| = y ^ (n - 1) := abs_of_nonneg (pow_nonneg hy.le _)
    have h3 : |y| = y := abs_of_pos hy
    have htri : |((1 + y ^ n) * Real.cos θ - y ^ (n - 1) - y)| ≤
        |(1 + y ^ n) * Real.cos θ| + |y ^ (n - 1)| + |y| := by
      calc
        |((1 + y ^ n) * Real.cos θ - y ^ (n - 1) - y)|
          ≤ |(1 + y ^ n) * Real.cos θ - y ^ (n - 1)| + |y| := abs_sub _ _
        _ ≤ |(1 + y ^ n) * Real.cos θ| + |y ^ (n - 1)| + |y| := by
            linarith [abs_sub ((1 + y ^ n) * Real.cos θ) (y ^ (n - 1))]
    linarith
  have hquad_pos := quad_cos_pos hθ0 hθ2 hy.le
  have hquad_ge := quad_cos_ge_mul_one_add_sq hθ0 hθ2 hy.le
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by positivity) hquad_pos)]
  calc
    |((1 + y ^ n) * Real.cos θ - y ^ (n - 1) - y)| /
        ((1 + y ^ n) * (y ^ 2 - 2 * y * Real.cos θ + 1))
      ≤ (3 * (1 + y ^ n)) / ((1 + y ^ n) * (y ^ 2 - 2 * y * Real.cos θ + 1)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = 3 / (y ^ 2 - 2 * y * Real.cos θ + 1) := by
        field_simp [(by positivity : (0 : ℝ) < 1 + y ^ n).ne', hquad_pos.ne']
    _ ≤ 3 / (((1 - Real.cos θ) / 2) * (1 + y ^ 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hquad_ge
    _ = (6 / (1 - Real.cos θ)) * (1 + y ^ 2)⁻¹ := by
        field_simp [hc0.ne', (by positivity : (0 : ℝ) < 1 + y ^ 2).ne']
        norm_num

/-- **Theorem 1, first integral representation (`article.tex`)**:
for `n ≥ 2` and `1 ≤ ν < n`,
`C_n(ν) = (2 n / π) ∫_0^1 ((1 + x^n) cos (2πν/n) - x^(n-1) - x) /
((1 + x^n) (x^2 - 2 x cos (2πν/n) + 1)) dx`. -/
theorem genWatsonSum_eq_integral_unit {n ν : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν) (hνn : ν < n) :
    genWatsonSum n (ν : ℤ) =
      (2 * (n : ℝ) / Real.pi) *
        ∫ x in (0 : ℝ)..1,
          ((1 + x ^ n) * Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)) - x ^ (n - 1) - x) /
            ((1 + x ^ n) * (x ^ 2 - 2 * x * Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)) + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := 2 * Real.pi * (ν : ℝ) / (n : ℝ)
  obtain ⟨hθ0, hθ2⟩ := two_pi_mul_div_mem_Ioo hν1 hνn
  let g : ℝ → ℝ := fun y ↦
    ((1 + y ^ n) * Real.cos θ - y ^ (n - 1) - y) /
      ((1 + y ^ n) * (y ^ 2 - 2 * y * Real.cos θ + 1))
  -- Step 1: Express each `csc (π l / n)` via Euler's beta-cosecant integral and pull sum inside.
  have hstep1 : genWatsonSum n (ν : ℤ) =
      (1 / Real.pi) *
        ∫ x in Ioi (0 : ℝ),
          ∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (θ * (l : ℝ)) * (x ^ ((l : ℝ) / (n : ℝ) - 1) / (1 + x)) := by
    rw [genWatsonSum_natCast_apply]
    have hterm (l : ℕ) (hl : l ∈ Finset.Icc 1 (n - 1)) :
        Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ =
          (1 / Real.pi) *
            ∫ x in Ioi (0 : ℝ),
              Real.cos (θ * (l : ℝ)) * (x ^ ((l : ℝ) / (n : ℝ) - 1) / (1 + x)) := by
      obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
      have hp0 : 0 < (l : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
      have hp1 : (l : ℝ) / (n : ℝ) < 1 :=
        (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : l < n))
      have heul := integral_rpow_sub_one_div_one_add hp0 hp1
      rw [show Real.pi * ((l : ℝ) / (n : ℝ)) = Real.pi * (l : ℝ) / (n : ℝ) by ring] at heul
      rw [integral_const_mul, heul,
        show 2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ) = θ * (l : ℝ) by dsimp only [θ]; ring]
      field_simp [Real.pi_ne_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    symm
    refine integral_finsetSum (Finset.Icc 1 (n - 1)) fun l hl ↦ ?_
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
    have hp0 : 0 < (l : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
    have hp1 : (l : ℝ) / (n : ℝ) < 1 :=
      (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : l < n))
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ ((l : ℝ) / (n : ℝ) - 1) / (1 + x)) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_div_add ((l : ℝ) / (n : ℝ)) 1 hp0 hp1 one_pos).congr_fun
        (fun x _ ↦ by dsimp only; rw [add_comm]) measurableSet_Ioi
    exact hint.const_mul _
  -- Step 2: Apply the finite geometric cosine sum and substitute `x = y ^ n`.
  have hcos_n : Real.cos (θ * (n : ℝ)) = 1 := by
    rw [show θ * (n : ℝ) = (ν : ℝ) * (2 * Real.pi) by dsimp only [θ]; field_simp [hn_pos.ne']]
    exact Real.cos_nat_mul_two_pi ν
  have hcos_n1 : Real.cos (θ * ((n - 1 : ℕ) : ℝ)) = Real.cos θ := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      show θ * ((n : ℝ) - 1) = -θ + (ν : ℝ) * (2 * Real.pi) by
        dsimp only [θ]; field_simp [hn_pos.ne']; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  have hstep2 :
      ∫ x in Ioi (0 : ℝ),
          ∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (θ * (l : ℝ)) * (x ^ ((l : ℝ) / (n : ℝ) - 1) / (1 + x)) =
        (n : ℝ) * ∫ y in Ioi (0 : ℝ), g y := by
    have hcomp := integral_comp_rpow_Ioi
      (fun x : ℝ ↦
        ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (θ * (l : ℝ)) * (x ^ ((l : ℝ) / (n : ℝ) - 1) / (1 + x)))
      hn_pos.ne'
    rw [← hcomp, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hyrpow (l : ℕ) : (y ^ (n : ℝ)) ^ ((l : ℝ) / (n : ℝ) - 1) = y ^ l / y ^ n := by
      rw [← Real.rpow_mul hy.le,
        show (n : ℝ) * ((l : ℝ) / (n : ℝ) - 1) = (l : ℝ) - (n : ℝ) by
          field_simp [hn_pos.ne'],
        Real.rpow_sub hy, Real.rpow_natCast, Real.rpow_natCast]
    have hsum_eq :
        (∑ l ∈ Finset.Icc 1 (n - 1),
            Real.cos (θ * (l : ℝ)) *
              ((y ^ (n : ℝ)) ^ ((l : ℝ) / (n : ℝ) - 1) / (1 + y ^ (n : ℝ)))) =
          (∑ l ∈ Finset.Icc 1 (n - 1), y ^ l * Real.cos (θ * (l : ℝ))) /
            (y ^ n * (1 + y ^ n)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hyrpow l, Real.rpow_natCast]
      field_simp [(pow_pos hy n).ne', (by positivity : (0 : ℝ) < 1 + y ^ n).ne']
    have hden : y ^ 2 - 2 * y * Real.cos θ + 1 ≠ 0 := (quad_cos_pos hθ0 hθ2 hy.le).ne'
    rw [smul_eq_mul, abs_of_pos hn_pos, hsum_eq, sum_pow_mul_cos hn hden, hcos_n, hcos_n1,
      show y ^ ((n : ℝ) - 1) = y ^ (n - 1) by
        rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]]
    dsimp only [g]
    have hyn : y ^ n = y * y ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hyn1 : y ^ (n + 1) = y ^ 2 * y ^ (n - 1) := by
      conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
      ring
    rw [hyn1, hyn]
    field_simp [(pow_pos hy (n - 1)).ne', hy.ne',
      (by positivity : (0 : ℝ) < 1 + y * y ^ (n - 1)).ne', hden]
    ring
  -- Step 3: Split `(0, ∞)` into `(0, 1]` and `(1, ∞)` and invert `y ↦ y⁻¹` on `(1, ∞)`.
  have hint_g : IntegrableOn g (Ioi 0) := integrableOn_unit_kernel_Ioi hn hθ0 hθ2
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
  have hsplit : ∫ y in Ioi (0 : ℝ), g y =
      (∫ y in Ioc (0 : ℝ) 1, g y) + ∫ y in Ioi (1 : ℝ), g y := by
    rw [hunion]
    exact setIntegral_union hdisj measurableSet_Ioi
      (hint_g.mono_set (hunion ▸ subset_union_left))
      (hint_g.mono_set (hunion ▸ subset_union_right))
  have hinv_eq : ∫ y in Ioi (1 : ℝ), g y = ∫ x in Ioo (0 : ℝ) 1, g x := by
    have himg : (fun x : ℝ ↦ x⁻¹) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
        exact one_lt_inv_iff₀.mpr ⟨hx0, hx1⟩
      · intro (hy : 1 < y)
        exact ⟨y⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hy⟩, inv_inv y⟩
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun u : ℝ ↦ u⁻¹) (-(x ^ 2)⁻¹) (Ioo 0 1) x := fun x hx ↦
      (hasDerivAt_inv hx.1.ne').hasDerivWithinAt
    have hinj : InjOn (fun u : ℝ ↦ u⁻¹) (Ioo 0 1) := fun _ _ _ _ h ↦ inv_injective h
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : 0 < x := hx.1
    have hdenx : x ^ 2 - 2 * x * Real.cos θ + 1 ≠ 0 := (quad_cos_pos hθ0 hθ2 hx0.le).ne'
    have hdeni : (x⁻¹) ^ 2 - 2 * x⁻¹ * Real.cos θ + 1 ≠ 0 :=
      (quad_cos_pos hθ0 hθ2 (inv_pos.mpr hx0).le).ne'
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hx0 2))]
    dsimp only [g]
    have hxn : x ^ n = x * x ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [inv_pow, inv_pow, inv_pow, hxn]
    field_simp [hx0.ne', (pow_pos hx0 (n - 1)).ne',
      (by positivity : (0 : ℝ) < 1 + x * x ^ (n - 1)).ne',
      (by positivity : (0 : ℝ) < 1 + (x * x ^ (n - 1))⁻¹).ne', hdenx, hdeni]
    ring
  rw [hstep1, hstep2, hsplit, hinv_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  dsimp only [g, θ]
  ring

/-! ### Part 5: Intermediate hyperbolic-cosine integral (`x = e^{-t}`) -/

/-- Intermediate hyperbolic-cosine representation (`article.tex`):
obtained from `genWatsonSum_eq_integral_unit` via the substitution `x = exp (-t)`. -/
theorem genWatsonSum_eq_integral_cosh_sub {n ν : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν) (hνn : ν < n) :
    genWatsonSum n (ν : ℤ) =
      ((n : ℝ) / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ),
          (Real.cosh (t * (n : ℝ) / 2) * Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)) -
              Real.cosh (t * ((n : ℝ) / 2 - 1))) /
            ((Real.cosh t - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ))) *
              Real.cosh (t * (n : ℝ) / 2)) := by
  let θ : ℝ := 2 * Real.pi * (ν : ℝ) / (n : ℝ)
  obtain ⟨hθ0, hθ2⟩ := two_pi_mul_div_mem_Ioo hν1 hνn
  let g : ℝ → ℝ := fun x ↦
    ((1 + x ^ n) * Real.cos θ - x ^ (n - 1) - x) /
      ((1 + x ^ n) * (x ^ 2 - 2 * x * Real.cos θ + 1))
  have himg : (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨t, (ht : 0 < t), rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    · rintro ⟨hx0, hx1⟩
      exact ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx0 hx1),
        by dsimp only; rw [neg_neg, Real.exp_log hx0]⟩
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) (Ioi 0) t := fun t _ ↦ by
    simpa using ((hasDerivAt_id t).neg.exp).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) := fun _ _ _ _ h ↦
    neg_injective (Real.exp_injective h)
  have hsub : ∫ x in (0 : ℝ)..1, g x =
      (1 / 2 : ℝ) *
        ∫ t in Ioi (0 : ℝ),
          (Real.cosh (t * (n : ℝ) / 2) * Real.cos θ - Real.cosh (t * ((n : ℝ) / 2 - 1))) /
            ((Real.cosh t - Real.cos θ) * Real.cosh (t * (n : ℝ) / 2)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-t))]
    dsimp only [g]
    set a : ℝ := Real.exp (-t)
    set b : ℝ := Real.exp (-(t * (n : ℝ) / 2))
    have ha_pos : 0 < a := Real.exp_pos _
    have hb_pos : 0 < b := Real.exp_pos _
    have ha_inv : Real.exp t = a⁻¹ := by dsimp only [a]; rw [Real.exp_neg, inv_inv]
    have hb_sq : b ^ 2 = a ^ n := by
      dsimp only [a, b]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; ring
    have hcosh_t : Real.cosh t = (a⁻¹ + a) / 2 := by rw [Real.cosh_eq, ha_inv]
    have hcosh_half : Real.cosh (t * (n : ℝ) / 2) = (b⁻¹ + b) / 2 := by
      rw [Real.cosh_eq]
      congr 1
      rw [show Real.exp (t * (n : ℝ) / 2) = b⁻¹ by dsimp only [b]; rw [Real.exp_neg, inv_inv]]
    have hcosh_shift : Real.cosh (t * ((n : ℝ) / 2 - 1)) = (b⁻¹ * a + b * a⁻¹) / 2 := by
      rw [Real.cosh_eq]
      congr 1
      have h1 : Real.exp (t * ((n : ℝ) / 2 - 1)) = b⁻¹ * a := by
        dsimp only [a, b]
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1; ring
      have h2 : Real.exp (-(t * ((n : ℝ) / 2 - 1))) = b * a⁻¹ := by
        dsimp only [a, b]
        rw [← Real.exp_neg (-t), ← Real.exp_add]
        congr 1; ring
      rw [h1, h2]
    have han1 : a ^ (n - 1) = a⁻¹ * b ^ 2 := by
      rw [hb_sq]
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      field_simp [ha_pos.ne']
    have hquad_pos : 0 < a ^ 2 - 2 * a * Real.cos θ + 1 := quad_cos_pos hθ0 hθ2 ha_pos.le
    have hcc_pos : 0 < Real.cosh t - Real.cos θ := cosh_sub_cos_pos_of_Ioo hθ0 hθ2 t
    have hch_pos : 0 < Real.cosh (t * (n : ℝ) / 2) := Real.cosh_pos _
    rw [hcosh_t] at hcc_pos
    rw [hcosh_half] at hch_pos
    rw [hcosh_t, hcosh_half, hcosh_shift, ← hb_sq, han1]
    field_simp [ha_pos.ne', hb_pos.ne', (by positivity : (0 : ℝ) < 1 + b ^ 2).ne',
      hquad_pos.ne', hcc_pos.ne', hch_pos.ne']
    ring
  rw [genWatsonSum_eq_integral_unit hn hν1 hνn]
  change (2 * (n : ℝ) / Real.pi) * ∫ x in (0 : ℝ)..1, g x = _
  rw [hsub]
  dsimp only [θ]
  ring

/-! ### Part 6: Theorem 1 — Second integral representation and midpoint case -/

private lemma cosh_le_cosh_of_nonneg_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h2 : Real.exp (-b) * Real.exp (-a) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hdiff :
      Real.exp b + Real.exp (-b) - (Real.exp a + Real.exp (-a)) =
        (Real.exp b - Real.exp a) * (1 - Real.exp (-b) * Real.exp (-a)) := by
    have hba : Real.exp b * Real.exp (-b) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have haa : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      Real.exp b + Real.exp (-b) - (Real.exp a + Real.exp (-a))
        = Real.exp b - Real.exp a - (Real.exp b * Real.exp (-b)) * Real.exp (-a) +
            (Real.exp a * Real.exp (-a)) * Real.exp (-b) := by rw [hba, haa]; ring
      _ = (Real.exp b - Real.exp a) * (1 - Real.exp (-b) * Real.exp (-a)) := by ring
  have hnn : 0 ≤ (Real.exp b - Real.exp a) * (1 - Real.exp (-b) * Real.exp (-a)) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  linarith

/-- Integrability of the hyperbolic kernel `cosh (t (n/2 - 1)) / (cosh (t n/2) (cosh t - cos θ))`
on `(0, ∞)` for `n ≥ 2` and `1 ≤ ν < n`. -/
theorem integrableOn_cosh_div_cosh_mul_cosh_sub_cos {n ν : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν)
    (hνn : ν < n) :
    IntegrableOn
      (fun t : ℝ ↦
        Real.cosh (t * ((n : ℝ) / 2 - 1)) /
          (Real.cosh (t * (n : ℝ) / 2) *
            (Real.cosh t - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)))))
      (Set.Ioi 0) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let θ : ℝ := 2 * Real.pi * (ν : ℝ) / (n : ℝ)
  obtain ⟨hθ0, hθ2⟩ := two_pi_mul_div_mem_Ioo hν1 hνn
  have hcont : Continuous
      (fun t : ℝ ↦
        Real.cosh (t * ((n : ℝ) / 2 - 1)) /
          (Real.cosh (t * (n : ℝ) / 2) * (Real.cosh t - Real.cos θ))) := by
    refine Continuous.div ?_ ?_ fun t ↦ ?_
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (Real.cosh_pos _).ne' (cosh_sub_cos_pos_of_Ioo hθ0 hθ2 t).ne'
  refine (integrableOn_inv_cosh_sub_cos hθ0 hθ2).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hcc : 0 < Real.cosh t - Real.cos θ := cosh_sub_cos_pos_of_Ioo hθ0 hθ2 t
  have hch_pos : 0 < Real.cosh (t * (n : ℝ) / 2) := Real.cosh_pos _
  have hch_le : Real.cosh (t * ((n : ℝ) / 2 - 1)) ≤ Real.cosh (t * (n : ℝ) / 2) :=
    cosh_le_cosh_of_nonneg_of_le (mul_nonneg ht.le (by linarith)) (by nlinarith)
  rw [Real.norm_of_nonneg (div_nonneg (Real.cosh_pos _).le (mul_pos hch_pos hcc).le),
    ← one_div]
  calc
    Real.cosh (t * ((n : ℝ) / 2 - 1)) / (Real.cosh (t * (n : ℝ) / 2) * (Real.cosh t - Real.cos θ))
      ≤ Real.cosh (t * (n : ℝ) / 2) / (Real.cosh (t * (n : ℝ) / 2) * (Real.cosh t - Real.cos θ)) :=
        div_le_div_of_nonneg_right hch_le (mul_pos hch_pos hcc).le
    _ = 1 / (Real.cosh t - Real.cos θ) := by field_simp [hch_pos.ne', hcc.ne']

/-- **Theorem 1, second integral representation (`article.tex`)**:
for `n ≥ 2`, `1 ≤ ν < n`, and `2ν ≠ n`,
`C_n(ν) = (n - 2ν) cot (2πν/n) - (n / π) ∫_{t > 0} cosh (t (n/2 - 1)) /
(cosh (t n/2) (cosh t - cos (2πν/n))) dt`. -/
theorem genWatsonSum_eq_cot_sub_integral_cosh {n ν : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν) (hνn : ν < n)
    (h2ν : 2 * ν ≠ n) :
    genWatsonSum n (ν : ℤ) =
      ((n : ℝ) - 2 * (ν : ℝ)) * Real.cot (2 * Real.pi * (ν : ℝ) / (n : ℝ)) -
        ((n : ℝ) / Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ),
            Real.cosh (t * ((n : ℝ) / 2 - 1)) /
              (Real.cosh (t * (n : ℝ) / 2) *
                (Real.cosh t - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := 2 * Real.pi * (ν : ℝ) / (n : ℝ)
  obtain ⟨hθ0, hθ2⟩ := two_pi_mul_div_mem_Ioo hν1 hνn
  have hθπ : θ ≠ Real.pi := by
    intro h
    have hmul : 2 * Real.pi * (ν : ℝ) = Real.pi * (n : ℝ) := by
      dsimp only [θ] at h
      exact (div_eq_iff hn_pos.ne').mp h
    have hR : 2 * (ν : ℝ) = (n : ℝ) := by nlinarith [Real.pi_pos]
    exact h2ν (by exact_mod_cast hR)
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.cos θ * (Real.cosh t - Real.cos θ)⁻¹) (Ioi 0) :=
    (integrableOn_inv_cosh_sub_cos hθ0 hθ2).const_mul (Real.cos θ)
  have hint2 : IntegrableOn
      (fun t : ℝ ↦
        Real.cosh (t * ((n : ℝ) / 2 - 1)) /
          (Real.cosh (t * (n : ℝ) / 2) * (Real.cosh t - Real.cos θ))) (Ioi 0) :=
    integrableOn_cosh_div_cosh_mul_cosh_sub_cos hn hν1 hνn
  have hcongr :
      ∫ t in Ioi (0 : ℝ),
          (Real.cosh (t * (n : ℝ) / 2) * Real.cos θ - Real.cosh (t * ((n : ℝ) / 2 - 1))) /
            ((Real.cosh t - Real.cos θ) * Real.cosh (t * (n : ℝ) / 2)) =
        (∫ t in Ioi (0 : ℝ), Real.cos θ * (Real.cosh t - Real.cos θ)⁻¹) -
          ∫ t in Ioi (0 : ℝ),
            Real.cosh (t * ((n : ℝ) / 2 - 1)) /
              (Real.cosh (t * (n : ℝ) / 2) * (Real.cosh t - Real.cos θ)) := by
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hch : Real.cosh (t * (n : ℝ) / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hcc : Real.cosh t - Real.cos θ ≠ 0 := (cosh_sub_cos_pos_of_Ioo hθ0 hθ2 t).ne'
    field_simp [hch, hcc]
  rw [genWatsonSum_eq_integral_cosh_sub hn hν1 hνn]
  change ((n : ℝ) / Real.pi) *
      ∫ t in Ioi (0 : ℝ),
        (Real.cosh (t * (n : ℝ) / 2) * Real.cos θ - Real.cosh (t * ((n : ℝ) / 2 - 1))) /
          ((Real.cosh t - Real.cos θ) * Real.cosh (t * (n : ℝ) / 2)) = _
  rw [hcongr, integral_const_mul, integral_inv_cosh_sub_cos hθ0 hθ2 hθπ, mul_sub]
  congr 1
  rw [Real.cot_eq_cos_div_sin]
  have hsin_ne : Real.sin θ ≠ 0 := by
    rcases lt_or_gt_of_ne hθπ with hlt | hgt
    · exact (Real.sin_pos_of_pos_of_lt_pi hθ0 hlt).ne'
    · have hψ0 : 0 < 2 * Real.pi - θ := by linarith
      have hψπ : 2 * Real.pi - θ < Real.pi := by linarith
      have hsin_neg : Real.sin θ = -Real.sin (2 * Real.pi - θ) := by
        rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg,
          neg_neg]
      rw [hsin_neg]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hψ0 hψπ).ne'
  dsimp only [θ] at hsin_ne ⊢
  field_simp [Real.pi_ne_zero, hn_pos.ne', hsin_ne]

/-- Midpoint (`2ν = n`) specialization of Theorem 1 for the alternating Watson sum `C_{2m}`:
for `m ≥ 1`,
`C_{2m} = (2 m / π) + (2 m / π) ∫_{t > 0} cosh (t (m - 1)) / (cosh (t m) (cosh t + 1)) dt`. -/
theorem altWatsonSum_two_mul_eq_integral_cosh {m : ℕ} (hm : 1 ≤ m) :
    altWatsonSum (2 * m) =
      (2 * (m : ℝ) / Real.pi) +
        (2 * (m : ℝ) / Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ),
            Real.cosh (t * ((m : ℝ) - 1)) / (Real.cosh (t * (m : ℝ)) * (Real.cosh t + 1)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2m_ge : 2 ≤ 2 * m := by omega
  have hlt : m < 2 * m := by omega
  have harg : 2 * Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi := by
    push_cast; field_simp [hm_pos.ne']
  have hhalf : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  have hneg : altWatsonSum (2 * m) = -genWatsonSum (2 * m) (m : ℤ) := by
    linarith [genWatsonSum_two_mul_half m]
  have hint1 : IntegrableOn (fun t : ℝ ↦ -(Real.cosh t - Real.cos Real.pi)⁻¹) (Ioi 0) :=
    (integrableOn_inv_cosh_sub_cos Real.pi_pos (by linarith [Real.pi_pos])).neg
  have hint2 : IntegrableOn
      (fun t : ℝ ↦
        Real.cosh (t * ((m : ℝ) - 1)) / (Real.cosh (t * (m : ℝ)) * (Real.cosh t + 1))) (Ioi 0) := by
    have h := integrableOn_cosh_div_cosh_mul_cosh_sub_cos h2m_ge hm hlt
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [harg, Real.cos_pi, sub_neg_eq_add, hhalf,
      show t * ((2 * m : ℕ) : ℝ) / 2 = t * (m : ℝ) by push_cast; ring]
  have hcongr :
      ∫ t in Ioi (0 : ℝ),
          (Real.cosh (t * ((2 * m : ℕ) : ℝ) / 2) *
              Real.cos (2 * Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ)) -
              Real.cosh (t * (((2 * m : ℕ) : ℝ) / 2 - 1))) /
            ((Real.cosh t - Real.cos (2 * Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ))) *
              Real.cosh (t * ((2 * m : ℕ) : ℝ) / 2)) =
        -(∫ t in Ioi (0 : ℝ), (Real.cosh t - Real.cos Real.pi)⁻¹) -
          ∫ t in Ioi (0 : ℝ),
            Real.cosh (t * ((m : ℝ) - 1)) / (Real.cosh (t * (m : ℝ)) * (Real.cosh t + 1)) := by
    rw [← integral_neg, ← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [harg, hhalf, Real.cos_pi, sub_neg_eq_add,
      show t * ((2 * m : ℕ) : ℝ) / 2 = t * (m : ℝ) by push_cast; ring]
    have hch : Real.cosh (t * (m : ℝ)) ≠ 0 := (Real.cosh_pos _).ne'
    have hcc : Real.cosh t + 1 ≠ 0 := by linarith [one_le_cosh_aux t]
    field_simp [hch, hcc]
  rw [hneg, genWatsonSum_eq_integral_cosh_sub h2m_ge hm hlt, hcongr, integral_inv_cosh_add_one]
  push_cast
  ring

/-! ### Part 7: Fermi–Dirac bridge -/

private lemma integral_sinh_div_cosh_sub_cos_sub_one {θ : ℝ} (hθ0 : 0 < θ)
    (hθ2 : θ < 2 * Real.pi) :
    IntegrableOn (fun t : ℝ ↦ Real.sinh t / (Real.cosh t - Real.cos θ) - 1) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (Real.sinh t / (Real.cosh t - Real.cos θ) - 1) =
        -2 * Real.log (2 * Real.sin (θ / 2)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.sinh t / (Real.cosh t - Real.cos θ) - 1) (Ioi 0) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.sinh t / (Real.cosh t - Real.cos θ) - 1) :=
      (Real.continuous_sinh.div (Real.continuous_cosh.sub continuous_const)
        fun t ↦ (cosh_sub_cos_pos_of_Ioo hθ0 hθ2 t).ne').sub continuous_const
    refine ((integrableOn_inv_cosh_sub_cos hθ0 hθ2).const_mul 2).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hcc : 0 < Real.cosh t - Real.cos θ := cosh_sub_cos_pos_of_Ioo hθ0 hθ2 t
    have hrew : Real.sinh t / (Real.cosh t - Real.cos θ) - 1 =
        (Real.cos θ - Real.exp (-t)) / (Real.cosh t - Real.cos θ) := by
      have hsc : Real.sinh t - Real.cosh t = -Real.exp (-t) := by
        rw [Real.sinh_eq, Real.cosh_eq]; ring
      field_simp [hcc.ne']
      linarith
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnum : |Real.cos θ - Real.exp (-t)| ≤ 2 := by
      calc
        |Real.cos θ - Real.exp (-t)| ≤ |Real.cos θ| + |Real.exp (-t)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one θ)
            (by rw [abs_of_pos (Real.exp_pos _)]; exact hexp_le)
        _ = 2 := by norm_num
    rw [hrew, Real.norm_eq_abs, abs_div, abs_of_pos hcc, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hcc.le)
  refine ⟨hint, ?_⟩
  let H : ℝ → ℝ := fun t ↦ Real.log (Real.cosh t - Real.cos θ) - t
  have hderiv (t : ℝ) : HasDerivAt H (Real.sinh t / (Real.cosh t - Real.cos θ) - 1) t := by
    have hinner : HasDerivAt (fun u : ℝ ↦ Real.cosh u - Real.cos θ) (Real.sinh t) t :=
      (Real.hasDerivAt_cosh t).sub_const (Real.cos θ)
    exact (hinner.log (cosh_sub_cos_pos_of_Ioo hθ0 hθ2 t).ne').sub (hasDerivAt_id t)
  have hlim : Tendsto H atTop (𝓝 (-Real.log 2)) := by
    have heq : H = fun t : ℝ ↦
        Real.log ((1 + Real.exp (-2 * t) - 2 * Real.cos θ * Real.exp (-t)) / 2) := by
      ext t
      have hcc : 0 < Real.cosh t - Real.cos θ := cosh_sub_cos_pos_of_Ioo hθ0 hθ2 t
      have hquot : (Real.cosh t - Real.cos θ) / Real.exp t =
          (1 + Real.exp (-2 * t) - 2 * Real.cos θ * Real.exp (-t)) / 2 := by
        rw [Real.cosh_eq, show Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) by
            rw [← Real.exp_add]; congr 1; ring,
          Real.exp_neg]
        field_simp [(Real.exp_pos t).ne']
      dsimp only [H]
      rw [← hquot, Real.log_div hcc.ne' (Real.exp_pos t).ne', Real.log_exp]
    rw [heq]
    have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop' two_pos)).congr
        fun t ↦ by dsimp only [Function.comp_def, id_eq]; rw [neg_mul]
    have hinner :
        Tendsto (fun t : ℝ ↦ (1 + Real.exp (-2 * t) - 2 * Real.cos θ * Real.exp (-t)) / 2)
          atTop (𝓝 (1 / 2)) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).add hexp2).sub
        (hexp1.const_mul (2 * Real.cos θ))).div_const 2
      simpa using h
    have hlog := (Real.continuousAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp hinner
    simpa [Function.comp_def, Real.log_div one_ne_zero two_ne_zero, Real.log_one] using hlog
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hH0 : H 0 = Real.log (2 * Real.sin (θ / 2) ^ 2) := by
    dsimp only [H]
    rw [Real.cosh_zero, sub_zero]
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
    have h1 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
    congr 1; linarith
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv 0).continuousAt.continuousWithinAt
    (fun t _ ↦ hderiv t) hint hlim, hH0]
  rw [Real.log_mul two_ne_zero (pow_pos hsin_pos 2).ne', Real.log_pow,
    Real.log_mul two_ne_zero hsin_pos.ne']
  push_cast
  ring

/-- **Fermi–Dirac bridge for `C_n(ν)`**: for `n ≥ 2` and `1 ≤ ν < n`,
`C_n(ν) = -(2 n / π) log (2 sin (π ν / n)) -
(2 n / π) ∫_{t > 0} (sinh t / (cosh t - cos (2 π ν / n))) / (exp (n t) + 1) dt`.
This connects Theorem 1 directly to `Real.exists_fermiDirac_sinh_div_cosh_sub_cos_expansion` in
`PaperLib.Analysis.SpecialFunctions.FermiDiracMoments`. -/
theorem genWatsonSum_eq_neg_log_sub_fermiDirac {n ν : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν)
    (hνn : ν < n) :
    genWatsonSum n (ν : ℤ) =
      -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
        (2 * (n : ℝ) / Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ),
            (Real.sinh t / (Real.cosh t - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)))) /
              (Real.exp ((n : ℝ) * t) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := 2 * Real.pi * (ν : ℝ) / (n : ℝ)
  obtain ⟨hθ0, hθ2⟩ := two_pi_mul_div_mem_Ioo hν1 hνn
  obtain ⟨hint1, hval1⟩ := integral_sinh_div_cosh_sub_cos_sub_one hθ0 hθ2
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ 2 * ((Real.sinh t / (Real.cosh t - Real.cos θ)) /
        (Real.exp ((n : ℝ) * t) + 1)))
      (Ioi 0) :=
    (Real.integrableOn_sinh_div_cosh_sub_cos_div_exp_add_one_Ioi hn_pos ⟨hθ0, hθ2⟩).const_mul 2
  have hcongr :
      ∫ t in Ioi (0 : ℝ),
          (Real.cosh (t * (n : ℝ) / 2) * Real.cos θ - Real.cosh (t * ((n : ℝ) / 2 - 1))) /
            ((Real.cosh t - Real.cos θ) * Real.cosh (t * (n : ℝ) / 2)) =
        (∫ t in Ioi (0 : ℝ), (Real.sinh t / (Real.cosh t - Real.cos θ) - 1)) -
          ∫ t in Ioi (0 : ℝ),
            2 * ((Real.sinh t / (Real.cosh t - Real.cos θ)) / (Real.exp ((n : ℝ) * t) + 1)) := by
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hch : Real.cosh (t * (n : ℝ) / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hcc : Real.cosh t - Real.cos θ ≠ 0 := (cosh_sub_cos_pos_of_Ioo hθ0 hθ2 t).ne'
    have hsub_cosh : Real.cosh (t * ((n : ℝ) / 2 - 1)) =
        Real.cosh (t * (n : ℝ) / 2) * Real.cosh t - Real.sinh (t * (n : ℝ) / 2) * Real.sinh t := by
      rw [show t * ((n : ℝ) / 2 - 1) = t * (n : ℝ) / 2 - t by ring, Real.cosh_sub]
    have htanh : Real.sinh (t * (n : ℝ) / 2) / Real.cosh (t * (n : ℝ) / 2) =
        1 - 2 / (Real.exp ((n : ℝ) * t) + 1) := by
      set e : ℝ := Real.exp (t * (n : ℝ) / 2)
      have he_pos : 0 < e := Real.exp_pos _
      have he_sq : Real.exp ((n : ℝ) * t) = e ^ 2 := by
        dsimp only [e]; rw [sq, ← Real.exp_add]; congr 1; ring
      have he_neg : Real.exp (-(t * (n : ℝ) / 2)) = e⁻¹ := Real.exp_neg _
      rw [Real.sinh_eq, Real.cosh_eq, he_sq, he_neg]
      field_simp [he_pos.ne', (by positivity : 0 < e + e⁻¹).ne',
        (by positivity : 0 < e ^ 2 + 1).ne']
      ring
    rw [hsub_cosh]
    have hstep :
        (Real.cosh (t * (n : ℝ) / 2) * Real.cos θ -
            (Real.cosh (t * (n : ℝ) / 2) * Real.cosh t -
              Real.sinh (t * (n : ℝ) / 2) * Real.sinh t)) /
          ((Real.cosh t - Real.cos θ) * Real.cosh (t * (n : ℝ) / 2)) =
        (Real.sinh (t * (n : ℝ) / 2) / Real.cosh (t * (n : ℝ) / 2)) *
          (Real.sinh t / (Real.cosh t - Real.cos θ)) - 1 := by
      field_simp [hch, hcc]
      ring
    rw [hstep, htanh]
    ring
  rw [genWatsonSum_eq_integral_cosh_sub hn hν1 hνn]
  change ((n : ℝ) / Real.pi) *
      ∫ t in Ioi (0 : ℝ),
        (Real.cosh (t * (n : ℝ) / 2) * Real.cos θ - Real.cosh (t * ((n : ℝ) / 2 - 1))) /
          ((Real.cosh t - Real.cos θ) * Real.cosh (t * (n : ℝ) / 2)) = _
  rw [hcongr, hval1, integral_const_mul,
    show θ / 2 = Real.pi * (ν : ℝ) / (n : ℝ) by dsimp only [θ]; ring]
  dsimp only [θ]
  ring

end Papers.arxiv_2407_19223
