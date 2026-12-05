module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10434.Kernel
public import Papers.arxiv_2401_10434.PoissonKernel
public import Papers.arxiv_2401_10434.RadialBoundary
public import Papers.arxiv_2401_10434.Representation
public import Papers.arxiv_2401_10434.SpecialBounds

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Extremal Mapping of Remark 1 and Refutation of Remark 1(2)

This module constructs and analyzes the extremal $\alpha$-harmonic Poisson integral $U_\alpha$ from
Section 2 (Remark 1, `\label{remark1}`) of Boyong Long, *"Some coefficient estimates on complex
valued kernel $\alpha$-harmonic mappings"* (`arXiv:2401.10434`):

- `extremalBoundary` and `extremalU`: the three-valued unimodular $2\pi$-periodic boundary map
  $f_0$ taking values $1, e^{2\pi i/3}, e^{-2\pi i/3}$ on arcs of length $2\pi/3$, and its
  $\mathcal{P}_\alpha$-Poisson integral $U_\alpha(z)$.
- `hasAlphaSeries_extremalU`, `isAlphaHarmonic_extremalU`, and `extremalU_coeffs`: $\alpha$-harmonic
  series representation of $U_\alpha$ with $c_0 = c_{-1} = 0$ and
  $c_1 = \frac{3\sqrt{3}}{2\pi}$ (so the Heinz quantity equals $\frac{27}{4\pi^2}$).
- `norm_extremalU_le_gAlpha`: the valid Remark 1 bound $|U_\alpha(z)| \le g(\alpha)$ for
  $\alpha > -1$ and $z \in \mathbb{D}$.
- `tendsto_extremalU_radial_zero_one`, `not_closure_image_extremalU_subset_disk`, and
  `exists_norm_extremalU_gt_one`: refutation of Remark 1(2) (`L365-368`, which claimed
  $|U_\alpha(z)| \le g(\alpha) < 1$ and $U_\alpha(\mathbb{D})$ relatively compact in $\mathbb{D}$
  for $\alpha \in (-1, 0)$).

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2401_10434

/-! ### Three-Fold Symmetric Extremal Boundary Function and Fourier Coefficients -/

private def extremalPiece (t : ℝ) : ℂ :=
  if t < Real.pi / 3 then 1
  else if t < Real.pi then Complex.exp (Complex.I * (2 * Real.pi / 3))
  else if t < 5 * Real.pi / 3 then Complex.exp (-Complex.I * (2 * Real.pi / 3))
  else 1

/-- The unimodular $2\pi$-periodic boundary function $f_0(\varphi)$ from Remark 1 / Section 2 of
`arXiv:2401.10434`, taking values $1$, $e^{2\pi i/3}$, and $e^{-2\pi i/3}$ on arcs of length
$2\pi/3$. -/
def extremalBoundary (φ : ℝ) : ℂ :=
  let t := toIcoMod Real.two_pi_pos 0 φ
  if t < Real.pi / 3 then 1
  else if t < Real.pi then Complex.exp (Complex.I * (2 * Real.pi / 3))
  else if t < 5 * Real.pi / 3 then Complex.exp (-Complex.I * (2 * Real.pi / 3))
  else 1

/-- Pointwise evaluation of `extremalBoundary`. -/
@[simp, grind =]
lemma extremalBoundary_apply (φ : ℝ) :
    extremalBoundary φ =
      let t := toIcoMod Real.two_pi_pos 0 φ
      if t < Real.pi / 3 then 1
      else if t < Real.pi then Complex.exp (Complex.I * (2 * Real.pi / 3))
      else if t < 5 * Real.pi / 3 then Complex.exp (-Complex.I * (2 * Real.pi / 3))
      else 1 := by rfl

/-- Function-level unfolding of `extremalBoundary`. -/
lemma extremalBoundary_def :
    extremalBoundary = fun φ ↦
      let t := toIcoMod Real.two_pi_pos 0 φ
      if t < Real.pi / 3 then 1
      else if t < Real.pi then Complex.exp (Complex.I * (2 * Real.pi / 3))
      else if t < 5 * Real.pi / 3 then Complex.exp (-Complex.I * (2 * Real.pi / 3))
      else 1 := by rfl

private lemma extremalBoundary_eq_piece (φ : ℝ) :
    extremalBoundary φ = extremalPiece (toIcoMod Real.two_pi_pos 0 φ) := rfl

/-- `extremalBoundary` is $2\pi$-periodic. -/
theorem periodic_extremalBoundary : Function.Periodic extremalBoundary (2 * Real.pi) := by
  intro φ
  simp [extremalBoundary_apply, add_comm φ (2 * Real.pi)]

/-- `extremalBoundary` has modulus `1` everywhere. -/
theorem norm_extremalBoundary (φ : ℝ) : ‖extremalBoundary φ‖ = 1 := by
  rw [extremalBoundary_eq_piece, extremalPiece]
  split_ifs
  · simp
  · rw [show Complex.I * (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · rw [show -Complex.I * (2 * (Real.pi : ℂ) / 3) = ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · simp

/-- On `(-π/3, π/3)`, `extremalBoundary φ = 1`. -/
theorem extremalBoundary_eq_one_of_mem_Ioo {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 3)) (Real.pi / 3)) :
    extremalBoundary φ = 1 := by
  rw [extremalBoundary_eq_piece]
  rcases le_or_gt 0 φ with h0 | h0
  · have hmod : toIcoMod Real.two_pi_pos 0 φ = φ :=
      (toIcoMod_eq_self Real.two_pi_pos).mpr ⟨h0, by linarith [hφ.2, Real.pi_pos]⟩
    rw [hmod, extremalPiece, ite_eq_left hφ.2]
  · have hshift : φ + 2 * Real.pi ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
      ⟨by linarith [hφ.1, Real.pi_pos], by linarith⟩
    have hmod : toIcoMod Real.two_pi_pos 0 φ = φ + 2 * Real.pi := by
      rw [← toIcoMod_add_right Real.two_pi_pos 0 φ,
        (toIcoMod_eq_self Real.two_pi_pos).mpr hshift]
    rw [hmod, extremalPiece]
    have h1 : ¬ φ + 2 * Real.pi < Real.pi / 3 := by linarith [hφ.1, Real.pi_pos]
    have h2 : ¬ φ + 2 * Real.pi < Real.pi := by linarith [hφ.1, Real.pi_pos]
    have h3 : ¬ φ + 2 * Real.pi < 5 * Real.pi / 3 := by linarith [hφ.1, Real.pi_pos]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private lemma extremalBoundary_eq_omega_of_mem_Ioo {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (Real.pi / 3) Real.pi) :
    extremalBoundary φ = Complex.exp (Complex.I * (2 * Real.pi / 3)) := by
  rw [extremalBoundary_eq_piece]
  have hmod : toIcoMod Real.two_pi_pos 0 φ = φ :=
    (toIcoMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
  rw [hmod, extremalPiece, ite_eq_right (not_lt.mpr hφ.1.le), ite_eq_left hφ.2]

private lemma extremalBoundary_eq_omegaSq_of_mem_Ioo {φ : ℝ}
    (hφ : φ ∈ Set.Ioo Real.pi (5 * Real.pi / 3)) :
    extremalBoundary φ = Complex.exp (-Complex.I * (2 * Real.pi / 3)) := by
  rw [extremalBoundary_eq_piece]
  have hmod : toIcoMod Real.two_pi_pos 0 φ = φ :=
    (toIcoMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
  rw [hmod, extremalPiece, ite_eq_right (by linarith [hφ.1, Real.pi_pos]),
    ite_eq_right (not_lt.mpr hφ.1.le), ite_eq_left hφ.2]

private lemma measurable_extremalBoundary : Measurable extremalBoundary := by
  have hm_piece : Measurable extremalPiece :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const))
  have hm_mod : Measurable (toIcoMod Real.two_pi_pos (0 : ℝ)) := by
    have heq : toIcoMod Real.two_pi_pos (0 : ℝ) =
        fun x : ℝ ↦ x - (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
      ext x
      have h := toIcoMod_sub_self Real.two_pi_pos (0 : ℝ) x
      rw [toIcoDiv_eq_floor, sub_zero, zsmul_eq_mul, Int.cast_neg] at h
      linarith
    rw [heq]
    exact measurable_id.sub
      ((measurable_from_top.comp (measurable_id.div_const (2 * Real.pi)).floor).mul_const _)
  have heq_fn : extremalBoundary = fun φ ↦ extremalPiece (toIcoMod Real.two_pi_pos 0 φ) :=
    funext extremalBoundary_eq_piece
  rw [heq_fn]
  exact hm_piece.comp hm_mod

private lemma intervalIntegrable_exp_mul_extremalBoundary (k : ℤ) :
    IntervalIntegrable (fun φ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * φ) * extremalBoundary φ)
      volume 0 (2 * Real.pi) := by
  refine (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume) (a := 0)
    (b := 2 * Real.pi)).mono_fun' ?_ ?_
  · have hm : Measurable (fun φ : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * φ) * extremalBoundary φ) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.mul
        measurable_extremalBoundary
    exact hm.aestronglyMeasurable
  · rw [Set.uIoc_of_le Real.two_pi_pos.le]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun φ _ ↦ ?_
    dsimp only
    rw [norm_mul, norm_extremalBoundary, mul_one,
      show Complex.I * (k : ℂ) * (φ : ℂ) = (((k : ℝ) * φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma intervalIntegrable_exp_neg_mul_extremalBoundary (k : ℤ) :
    IntervalIntegrable (fun φ : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * φ) * extremalBoundary φ)
      volume 0 (2 * Real.pi) := by
  simpa [mul_neg, neg_mul, Int.cast_neg] using intervalIntegrable_exp_mul_extremalBoundary (-k)

private def extremalFourier (n : ℤ) : ℂ :=
  (2 * Real.pi)⁻¹ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ

private lemma norm_extremalFourier_le_one (n : ℤ) : ‖extremalFourier n‖ ≤ 1 := by
  rw [extremalFourier, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint : ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ‖ ≤ 2 * Real.pi := by
    have hbd : ∀ φ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ‖ ≤ 1 := fun φ _ ↦ by
      rw [norm_mul, norm_extremalBoundary, mul_one,
        show -Complex.I * (n : ℂ) * (φ : ℂ) = ((-(n : ℝ) * φ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    simpa [sub_zero, abs_of_pos Real.two_pi_pos] using h
  calc (2 * Real.pi)⁻¹ * ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'

private lemma sum_cube_roots_eq_zero {m : ℤ} (hm : ¬ (3 : ℤ) ∣ m) :
    (1 : ℂ) + Complex.exp (Complex.I * (2 * Real.pi / 3) * (m : ℂ)) +
      Complex.exp (Complex.I * (4 * Real.pi / 3) * (m : ℂ)) = 0 := by
  let ω : ℂ := Complex.exp (Complex.I * (2 * Real.pi / 3))
  have hω_cube : ω ^ 3 = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul, show (3 : ℕ) * (Complex.I * (2 * (Real.pi : ℂ) / 3)) =
      (1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    have hcos : ω.re = Real.cos (2 * Real.pi / 3) := by
      dsimp only [ω]
      rw [show Complex.I * (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
    have hcos_val : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      norm_num
    rw [hcos, hcos_val, Complex.one_re] at hre
    norm_num at hre
  have hω_sum : 1 + ω + ω ^ 2 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
    rw [hω_cube, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
  have hpow : ∀ k : ℕ, Complex.exp (Complex.I * (2 * Real.pi / 3) * (m : ℂ)) ^ k =
      Complex.exp (Complex.I * (2 * Real.pi / 3) * ((k : ℤ) * m : ℤ)) := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hexp2 : Complex.exp (Complex.I * (4 * Real.pi / 3) * (m : ℂ)) =
      (Complex.exp (Complex.I * (2 * Real.pi / 3) * (m : ℂ))) ^ 2 := by
    rw [hpow 2]
    congr 1; push_cast; ring
  rw [hexp2]
  have hmod : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hbase : ∀ (r : ℤ), m % 3 = r →
      Complex.exp (Complex.I * (2 * Real.pi / 3) * (m : ℂ)) = ω ^ r.toNat := by
    intro r hr
    have hm_eq : m = r + 3 * (m / 3) := by omega
    rw [hm_eq]
    have hexp_split :
        Complex.I * (2 * (Real.pi : ℂ) / 3) * ((r + 3 * (m / 3) : ℤ) : ℂ) =
          (Complex.I * (2 * Real.pi / 3) * (r : ℂ)) + (m / 3 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    have hr0 : 0 ≤ r := by rcases hmod with h | h <;> linarith
    have hcast : (r : ℂ) = ((r.toNat : ℕ) : ℂ) := by
      exact_mod_cast (Int.toNat_of_nonneg hr0).symm
    rw [hexp_split, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      show Complex.I * (2 * (Real.pi : ℂ) / 3) * (r : ℂ) =
        ((r.toNat : ℕ) : ℂ) * (Complex.I * (2 * Real.pi / 3)) by rw [hcast]; ring,
      Complex.exp_nat_mul]
  rcases hmod with h | h
  · have h1 : (1 : ℤ).toNat = 1 := rfl
    rw [hbase 1 h, h1, pow_one]
    exact hω_sum
  · have h2 : (2 : ℤ).toNat = 2 := rfl
    rw [hbase 2 h, h2]
    calc 1 + ω ^ 2 + (ω ^ 2) ^ 2 = 1 + ω ^ 2 + ω ^ 3 * ω := by ring
      _ = 1 + ω + ω ^ 2 := by rw [hω_cube]; ring
      _ = 0 := hω_sum

private lemma integral_exp_neg_symm_Icc (n : ℤ) :
    ∫ ψ in (-(Real.pi / 3))..(Real.pi / 3), Complex.exp (-Complex.I * (n : ℂ) * ψ) =
      if n = 0 then ((2 * Real.pi / 3 : ℝ) : ℂ)
      else ((2 * Real.sin ((n : ℝ) * (Real.pi / 3)) / (n : ℝ) : ℝ) : ℂ) := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, ↓reduceIte, Complex.real_smul]
    push_cast; ring
  · rw [ite_eq_right hn]
    have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hden_ne : -Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hn_ne
    have hderiv : ∀ ψ ∈ Set.uIcc (-(Real.pi / 3)) (Real.pi / 3),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * t) / (-Complex.I * (n : ℂ)))
          (Complex.exp (-Complex.I * (n : ℂ) * ψ)) ψ := fun ψ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (n : ℂ) * (t : ℂ))
          (-Complex.I * (n : ℂ)) ψ := by
        simpa using ((hasDerivAt_id ψ).ofReal_comp).const_mul (-Complex.I * (n : ℂ))
      have h2 := (h1.cexp).div_const (-Complex.I * (n : ℂ))
      refine h2.congr_deriv ?_
      field_simp [hden_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    have h1 : -Complex.I * (n : ℂ) * ((Real.pi / 3 : ℝ) : ℂ) =
        (-(((n : ℝ) * (Real.pi / 3)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : -Complex.I * (n : ℂ) * ((-(Real.pi / 3) : ℝ) : ℂ) =
        (((n : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [← sub_div, h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    have hc : (Complex.cos (((n : ℝ) * (Real.pi / 3) : ℝ) : ℂ) +
        -Complex.sin (((n : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * Complex.I -
        (Complex.cos (((n : ℝ) * (Real.pi / 3) : ℝ) : ℂ) +
          Complex.sin (((n : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * Complex.I)) =
        -2 * Complex.I * ((Real.sin ((n : ℝ) * (Real.pi / 3)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sin]; ring
    rw [hc]
    have hnr_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    push_cast
    field_simp [hden_ne, hnr_ne, Complex.I_ne_zero]

private lemma extremalFourier_formula (n : ℤ) :
    extremalFourier n =
      if (3 : ℤ) ∣ (1 - n) then
        if n = 0 then 0
        else ((3 * Real.sin ((n : ℝ) * (Real.pi / 3)) / (Real.pi * (n : ℝ)) : ℝ) : ℂ)
      else 0 := by
  have hper : Function.Periodic
      (fun φ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ) (2 * Real.pi) := by
    intro φ
    dsimp only
    rw [show -Complex.I * (n : ℂ) * ((φ + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (n : ℂ) * φ + (-n : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, periodic_extremalBoundary]
  have hshift := hper.intervalIntegral_add_eq 0 (-(Real.pi / 3))
  rw [zero_add, show -(Real.pi / 3) + 2 * Real.pi = 5 * Real.pi / 3 by ring] at hshift
  have hint_full : IntervalIntegrable
      (fun φ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ)
      volume (-(Real.pi / 3)) (5 * Real.pi / 3) := by
    have h0 := intervalIntegrable_exp_neg_mul_extremalBoundary n
    exact hper.intervalIntegrable Real.two_pi_pos.ne' (t := 0) (by rw [zero_add]; exact h0) _ _
  have hI₁ : IntervalIntegrable
      (fun φ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ)
      volume (-(Real.pi / 3)) (Real.pi / 3) :=
    hint_full.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)))
  have hI₂ : IntervalIntegrable
      (fun φ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ)
      volume (Real.pi / 3) Real.pi :=
    hint_full.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)))
  have hI₃ : IntervalIntegrable
      (fun φ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ)
      volume Real.pi (5 * Real.pi / 3) :=
    hint_full.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)))
  have hsplit :
      ∫ φ in (-(Real.pi / 3))..(5 * Real.pi / 3),
          Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ =
        (∫ φ in (-(Real.pi / 3))..(Real.pi / 3),
            Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ) +
          (∫ φ in (Real.pi / 3)..Real.pi,
            Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ) +
          (∫ φ in Real.pi..(5 * Real.pi / 3),
            Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂,
      intervalIntegral.integral_add_adjacent_intervals (hI₁.trans hI₂) hI₃]
  have heq₁ :
      ∫ φ in (-(Real.pi / 3))..(Real.pi / 3),
          Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ =
        ∫ ψ in (-(Real.pi / 3))..(Real.pi / 3), Complex.exp (-Complex.I * (n : ℂ) * ψ) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
    rw [extremalBoundary_eq_one_of_mem_Ioo hφ, mul_one]
  have heq₂ :
      ∫ φ in (Real.pi / 3)..Real.pi,
          Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ =
        Complex.exp (Complex.I * (2 * Real.pi / 3) * (1 - n : ℂ)) *
          ∫ ψ in (-(Real.pi / 3))..(Real.pi / 3), Complex.exp (-Complex.I * (n : ℂ) * ψ) := by
    have hsub :
        ∫ φ in (Real.pi / 3)..Real.pi,
            Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ =
          ∫ φ in (Real.pi / 3)..Real.pi,
            Complex.exp (-Complex.I * (n : ℂ) * φ) *
              Complex.exp (Complex.I * (2 * Real.pi / 3)) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
      rw [extremalBoundary_eq_omega_of_mem_Ioo hφ]
    rw [hsub]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun φ ↦ Complex.exp (-Complex.I * (n : ℂ) * φ) *
        Complex.exp (Complex.I * (2 * Real.pi / 3)))
      (2 * Real.pi / 3) (a := -(Real.pi / 3)) (b := Real.pi / 3)
    rw [show -(Real.pi / 3) + 2 * Real.pi / 3 = Real.pi / 3 by ring,
      show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have heq₃ :
      ∫ φ in Real.pi..(5 * Real.pi / 3),
          Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ =
        Complex.exp (Complex.I * (4 * Real.pi / 3) * (1 - n : ℂ)) *
          ∫ ψ in (-(Real.pi / 3))..(Real.pi / 3), Complex.exp (-Complex.I * (n : ℂ) * ψ) := by
    have hsub :
        ∫ φ in Real.pi..(5 * Real.pi / 3),
            Complex.exp (-Complex.I * (n : ℂ) * φ) * extremalBoundary φ =
          ∫ φ in Real.pi..(5 * Real.pi / 3),
            Complex.exp (-Complex.I * (n : ℂ) * φ) *
              Complex.exp (-Complex.I * (2 * Real.pi / 3)) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
      rw [extremalBoundary_eq_omegaSq_of_mem_Ioo hφ]
    rw [hsub]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun φ ↦ Complex.exp (-Complex.I * (n : ℂ) * φ) *
        Complex.exp (-Complex.I * (2 * Real.pi / 3)))
      (4 * Real.pi / 3) (a := -(Real.pi / 3)) (b := Real.pi / 3)
    rw [show -(Real.pi / 3) + 4 * Real.pi / 3 = Real.pi by ring,
      show Real.pi / 3 + 4 * Real.pi / 3 = 5 * Real.pi / 3 by ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hexp : -Complex.I * (2 * (Real.pi : ℂ) / 3) =
        Complex.I * (4 * Real.pi / 3) - (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    have hdiff : (-Complex.I * (n : ℂ) * ((ψ + 4 * Real.pi / 3 : ℝ) : ℂ) +
        -Complex.I * (2 * (Real.pi : ℂ) / 3)) =
        (Complex.I * (4 * (Real.pi : ℂ) / 3) * (1 - (n : ℂ)) + -Complex.I * (n : ℂ) * ψ) +
        (-(1 : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [extremalFourier, hshift, hsplit, heq₁, heq₂, heq₃]
  have hfac :
      ((∫ ψ in (-(Real.pi / 3))..(Real.pi / 3), Complex.exp (-Complex.I * (n : ℂ) * ψ)) +
        Complex.exp (Complex.I * (2 * Real.pi / 3) * (1 - n : ℂ)) *
          ∫ ψ in (-(Real.pi / 3))..(Real.pi / 3), Complex.exp (-Complex.I * (n : ℂ) * ψ)) +
        Complex.exp (Complex.I * (4 * Real.pi / 3) * (1 - n : ℂ)) *
          ∫ ψ in (-(Real.pi / 3))..(Real.pi / 3), Complex.exp (-Complex.I * (n : ℂ) * ψ) =
        ((1 : ℂ) + Complex.exp (Complex.I * (2 * Real.pi / 3) * ((1 - n : ℤ) : ℂ)) +
          Complex.exp (Complex.I * (4 * Real.pi / 3) * ((1 - n : ℤ) : ℂ))) *
          ∫ ψ in (-(Real.pi / 3))..(Real.pi / 3), Complex.exp (-Complex.I * (n : ℂ) * ψ) := by
    simp only [Int.cast_sub, Int.cast_one]
    ring
  rw [hfac]
  by_cases hdvd : (3 : ℤ) ∣ (1 - n)
  · rw [ite_eq_left hdvd]
    obtain ⟨m, hm⟩ := hdvd
    have h1 : Complex.exp (Complex.I * (2 * Real.pi / 3) * ((1 - n : ℤ) : ℂ)) = 1 := by
      rw [hm, show Complex.I * (2 * (Real.pi : ℂ) / 3) * ((3 * m : ℤ) : ℂ) =
        m * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    have h2 : Complex.exp (Complex.I * (4 * Real.pi / 3) * ((1 - n : ℤ) : ℂ)) = 1 := by
      rw [hm, show Complex.I * (4 * (Real.pi : ℂ) / 3) * ((3 * m : ℤ) : ℂ) =
        (2 * m : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [h1, h2, integral_exp_neg_symm_Icc n]
    have hn0 : n ≠ 0 := by omega
    rw [ite_eq_right hn0, ite_eq_right hn0]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn0
    field_simp [hpi, hn_ne]
    ring
  · rw [ite_eq_right hdvd, sum_cube_roots_eq_zero hdvd, zero_mul, mul_zero]

/-! ### The Remark 1 Extremal Mapping $U_\alpha(z)$ and Its Properties -/

/-- The Remark 1 extremal $\alpha$-harmonic Poisson integral
$U_\alpha(z) = \frac{1}{2\pi}\int_0^{2\pi} \mathcal{P}_\alpha(z e^{-i\varphi})
f_0(\varphi)\,d\varphi$ for $\alpha > -1$ and $z \in \mathbb{D}$. -/
def extremalU (α : ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi)⁻¹ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ

/-- Pointwise evaluation of `extremalU`. -/
@[simp, grind =]
lemma extremalU_apply (α : ℝ) (z : ℂ) :
    extremalU α z = (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ := by rfl

/-- Function-level unfolding of `extremalU`. -/
lemma extremalU_def (α : ℝ) :
    extremalU α = fun z ↦ (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ := by rfl

/-- Valid Remark 1 upper bound (`L361-365`): for every $\alpha > -1$ and $z \in \mathbb{D}$,
$\|U_\alpha(z)\| \le g(\alpha) = \frac{\Gamma(\alpha+1)}{\Gamma(\alpha/2+1)^2}$. -/
theorem norm_extremalU_le_gAlpha {α : ℝ} (hα : -1 < α) {z : ℂ}
    (hz : z ∈ Complex.openUnitDisk) : ‖extremalU α z‖ ≤ gAlpha α := by
  rw [extremalU_apply, gAlpha_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hnorm_int :
      ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
          poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ‖ ≤
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ‖poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ))‖ := by
    have hle := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun φ : ℝ ↦
        poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ)
      Real.two_pi_pos.le
    refine hle.trans_eq ?_
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [norm_mul, norm_extremalBoundary, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
        poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ‖
      ≤ (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ‖poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ))‖ :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ ≤ Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1)) ^ 2 :=
        integral_norm_poissonKernelAlpha_le hα hz

/-- The $\alpha$-harmonic series coefficients $c_k$ of $U_\alpha$: $c_k = d_k$ for $k \ge 0$ and
$c_{-k} = P_{\alpha,k}(1)^{-1} d_{-k}$ for $k \ge 1$. -/
def extremalCoeff (α : ℝ) (k : ℤ) : ℂ :=
  if 0 ≤ k then extremalFourier k
  else (kernelP α k.natAbs 1 : ℂ)⁻¹ * extremalFourier k

/-- Exact values $c_0 = 0$, $c_{-1} = 0$, and $c_1 = \frac{3\sqrt{3}}{2\pi}$ of `extremalCoeff α`
for any $\alpha > -1$ (so the Heinz coefficient combination equals $\frac{27}{4\pi^2}$). -/
theorem extremalCoeff_values (α : ℝ) :
    extremalCoeff α 0 = 0 ∧ extremalCoeff α (-1) = 0 ∧
      extremalCoeff α 1 = ((3 * Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) ∧
      ‖extremalCoeff α 1‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖extremalCoeff α 0‖ ^ 2 +
        (α + 1)⁻¹ ^ 2 * ‖extremalCoeff α (-1)‖ ^ 2 = 27 / (4 * Real.pi ^ 2) := by
  have hc0 : extremalCoeff α 0 = 0 := by
    simp only [extremalCoeff, le_refl, ↓reduceIte, extremalFourier_formula]
    have hnd : ¬ (3 : ℤ) ∣ (1 - 0) := by omega
    rw [ite_eq_right hnd]
  have hcm1 : extremalCoeff α (-1) = 0 := by
    have hnot : ¬ (0 : ℤ) ≤ -1 := by omega
    have hnd : ¬ (3 : ℤ) ∣ (1 - (-1 : ℤ)) := by omega
    simp only [extremalCoeff, hnot, ↓reduceIte, extremalFourier_formula, ite_eq_right hnd, mul_zero]
  have hc1 : extremalCoeff α 1 = ((3 * Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) := by
    have hdiv : (3 : ℤ) ∣ (1 - 1) := by simp
    simp only [extremalCoeff, zero_le_one, ↓reduceIte, extremalFourier_formula, ite_eq_left hdiv,
      one_ne_zero, Int.cast_one, one_mul, mul_one, Real.sin_pi_div_three]
    congr 1; ring
  refine ⟨hc0, hcm1, hc1, ?_⟩
  rw [hc0, hc1, hcm1, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero, add_zero, add_zero,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, mul_pow,
    Real.sq_sqrt (by norm_num)]
  ring

private lemma kernelP_one_beta_inv {α : ℝ} (hα : -1 < α) {k : ℕ} (hk : 1 ≤ k) :
    (kernelP α k 1 : ℂ)⁻¹ =
      ((Real.Gamma (α + 1) * Real.Gamma (k : ℝ) / Real.Gamma ((k : ℝ) + α + 1) : ℝ) : ℂ)⁻¹ := by
  rw [kernelP_one_eq_beta hα hk]

/-- $\alpha$-harmonic series representation `HasAlphaSeries α (extremalU α) (extremalCoeff α)` for
every $\alpha > -1$. -/
theorem hasAlphaSeries_extremalU {α : ℝ} (hα : -1 < α) :
    HasAlphaSeries α (extremalU α) (extremalCoeff α) := by
  have hrad := (hasAlphaSeries_iff.mp (poissonKernelAlpha_hasAlphaSeries hα 0)).1
  have hrad_ext : HasUnitConvergenceRadius (extremalCoeff α) := by
    rw [hasUnitConvergenceRadius_iff] at hrad ⊢
    intro r hr
    filter_upwards [hrad r hr] with k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Int.natAbs_zero, Nat.cast_zero, inv_zero, Real.rpow_zero]
      exact hr.le
    · have hle : ‖extremalCoeff α k‖ ≤
          ‖if 0 ≤ k then Complex.exp (-Complex.I * (k : ℂ) * (0 : ℝ))
            else Complex.exp (Complex.I * (k.natAbs : ℂ) * (0 : ℝ)) /
              ((Real.Gamma (α + 1) * Real.Gamma (k.natAbs : ℝ) /
                Real.Gamma ((k.natAbs : ℝ) + α + 1) : ℝ) : ℂ)‖ := by
        by_cases hkn : 0 ≤ k
        · simp only [extremalCoeff, hkn, ↓reduceIte, Complex.ofReal_zero, mul_zero,
            Complex.exp_zero, norm_one]
          exact norm_extremalFourier_le_one k
        · have hk1 : 1 ≤ k.natAbs := by omega
          simp only [extremalCoeff, hkn, ↓reduceIte, Complex.ofReal_zero, mul_zero,
            Complex.exp_zero, one_div, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            ← kernelP_one_eq_beta hα hk1]
          have hP_pos : 0 < kernelP α k.natAbs 1 := by
            rw [kernelP_one_eq_beta hα hk1]
            exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
              (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hk1)))
              (Real.Gamma_pos_of_pos (by linarith : 0 < (k.natAbs : ℝ) + α + 1))
          rw [abs_of_pos hP_pos]
          exact mul_le_of_le_one_right (inv_nonneg.mpr hP_pos.le) (norm_extremalFourier_le_one k)
      exact (Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)).trans hk
  refine hasAlphaSeries_iff.mpr ⟨hrad_ext, fun z hz ↦ ?_⟩
  have hnorm_disk : (‖z‖ : ℂ) ∈ Complex.openUnitDisk := by
    simpa [Complex.mem_openUnitDisk_iff] using Complex.mem_openUnitDisk_iff.mp hz
  have hsum_z := poissonKernelAlpha_hasSum hα hz
  have hsum_norm := poissonKernelAlpha_hasSum hα hnorm_disk 0
  have hz_lt : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hP_nn (k : ℕ) : 0 ≤ kernelP α (k + 1) (‖z‖ ^ 2) := by
    rw [kernelP_apply, Nat.add_sub_cancel, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
    have hpos : 0 ≤ 1 - t * ‖z‖ ^ 2 := by
      have hle : t * ‖z‖ ^ 2 ≤ 1 * 1 :=
        mul_le_mul ht.2 (by nlinarith [norm_nonneg z, hz_lt]) (sq_nonneg _) zero_le_one
      linarith
    exact mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg hpos _)
  have hB_pos (k : ℕ) :
      0 < Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k))))
      (Real.Gamma_pos_of_pos (by linarith : 0 < ((k + 1 : ℕ) : ℝ) + α + 1))
  let R₁ : ℝ := ∑' k : ℕ, ‖z‖ ^ k
  have hF₁_int : IntervalIntegrable (fun φ : ℝ ↦
      (∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * extremalBoundary φ)
      volume 0 (2 * Real.pi) := by
    refine (intervalIntegrable_const (c := R₁) (μ := volume) (a := 0) (b := 2 * Real.pi)).mono_fun'
      ?_ ?_
    · have hcont : Continuous fun φ : ℝ ↦
          ∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k := by
        refine continuous_tsum (fun k ↦ (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)
          (summable_geometric_of_lt_one (norm_nonneg z) hz_lt) fun k φ ↦ ?_
        rw [norm_mul, norm_pow,
          show -Complex.I * (k : ℂ) * (φ : ℂ) = (-((k : ℝ) * φ) : ℝ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (hcont.aestronglyMeasurable.mul measurable_extremalBoundary.aestronglyMeasurable)
    · rw [Set.uIoc_of_le Real.two_pi_pos.le]
      refine (ae_restrict_mem measurableSet_Ioc).mono fun φ _ ↦ ?_
      dsimp only
      rw [norm_mul, norm_extremalBoundary, mul_one]
      refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun k ↦ ?_)
      · refine (summable_geometric_of_lt_one (norm_nonneg z) hz_lt).congr fun k ↦ ?_
        rw [norm_mul, norm_pow,
          show -Complex.I * (k : ℂ) * (φ : ℂ) = (-((k : ℝ) * φ) : ℝ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      · rw [norm_mul, norm_pow,
          show -Complex.I * (k : ℂ) * (φ : ℂ) = (-((k : ℝ) * φ) : ℝ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  let b_norm : ℕ → ℝ := fun k ↦
    (Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
      Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1))⁻¹ *
      kernelP α (k + 1) (‖z‖ ^ 2) * ‖z‖ ^ (k + 1)
  have hb_summable : Summable b_norm := by
    have hnorm_2 := hsum_norm.2.1
    have heq : (fun k : ℕ ↦ ‖(Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (0 : ℝ)) /
        ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)) *
        (kernelP α (k + 1) (‖(‖z‖ : ℂ)‖ ^ 2) : ℂ) * (star (‖z‖ : ℂ)) ^ (k + 1)‖) = b_norm := by
      ext k
      simp only [b_norm, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hB_pos k), norm_pow, norm_star,
        abs_of_nonneg (norm_nonneg z), abs_of_nonneg (hP_nn k)]
    rw [← heq]
    exact hnorm_2.norm
  have hsum_I₁ :
      HasSum (fun k : ℕ ↦
          (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * extremalBoundary φ)
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * extremalBoundary φ) := by
    refine HasSum.mul_left _ ?_
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun k _ ↦ ‖z‖ ^ k) ?_ ?_
      (Eventually.of_forall fun _ _ ↦ summable_geometric_of_lt_one (norm_nonneg z) hz_lt)
      intervalIntegrable_const ?_
    · intro k
      have hm : Measurable (fun φ : ℝ ↦
          (Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * extremalBoundary φ) :=
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const).measurable.mul
          measurable_extremalBoundary
      exact hm.aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun φ _ ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, norm_extremalBoundary, mul_one,
        show -Complex.I * (k : ℂ) * (φ : ℂ) = (-((k : ℝ) * φ) : ℝ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    · refine Eventually.of_forall fun φ _ ↦ ?_
      exact ((hsum_z φ).1.hasSum).mul_right (extremalBoundary φ)
  have hsum_I₂ :
      HasSum (fun k : ℕ ↦
          (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ((Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
              ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
                Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)) *
              (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * extremalBoundary φ)
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (∑' k : ℕ, (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
            ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
              Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)) *
            (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * extremalBoundary φ) := by
    refine HasSum.mul_left _ ?_
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun k _ ↦ b_norm k) ?_ ?_ (Eventually.of_forall fun _ _ ↦ hb_summable)
      intervalIntegrable_const ?_
    · intro k
      have hm : Measurable (fun φ : ℝ ↦
          ((Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
            ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
              Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)) *
            (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * extremalBoundary φ) :=
        (((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).div_const _).mul
          continuous_const |>.mul continuous_const).measurable.mul measurable_extremalBoundary
      exact hm.aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun φ _ ↦ ?_
      dsimp only [b_norm]
      rw [norm_mul, norm_extremalBoundary, mul_one, norm_mul, norm_mul, norm_div,
        show Complex.I * ((k + 1 : ℕ) : ℂ) * (φ : ℂ) =
          (((k + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (hB_pos k).le,
        one_div, Complex.norm_real, Real.norm_of_nonneg (hP_nn k), norm_pow, norm_star]
    · refine Eventually.of_forall fun φ _ ↦ ?_
      exact ((hsum_z φ).2.1.hasSum).mul_right (extremalBoundary φ)
  have hF₂_int : IntervalIntegrable (fun φ : ℝ ↦
      (∑' k : ℕ, (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
        ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)) *
        (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * extremalBoundary φ)
      volume 0 (2 * Real.pi) := by
    refine (intervalIntegrable_const (c := ∑' k : ℕ, b_norm k) (μ := volume)
      (a := 0) (b := 2 * Real.pi)).mono_fun' ?_ ?_
    · have hcont : Continuous fun φ : ℝ ↦
          ∑' k : ℕ, (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
            ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
              Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)) *
            (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) := by
        refine continuous_tsum (fun k ↦ (((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).div_const _).mul continuous_const).mul
          continuous_const) hb_summable fun k φ ↦ ?_
        dsimp only [b_norm]
        rw [norm_mul, norm_mul, norm_div,
          show Complex.I * ((k + 1 : ℕ) : ℂ) * (φ : ℂ) =
            (((k + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (hB_pos k).le,
          one_div, Complex.norm_real, Real.norm_of_nonneg (hP_nn k), norm_pow, norm_star]
      exact (hcont.aestronglyMeasurable.mul measurable_extremalBoundary.aestronglyMeasurable)
    · rw [Set.uIoc_of_le Real.two_pi_pos.le]
      refine (ae_restrict_mem measurableSet_Ioc).mono fun φ _ ↦ ?_
      dsimp only
      rw [norm_mul, norm_extremalBoundary, mul_one]
      refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun k ↦ ?_)
      · refine hb_summable.congr fun k ↦ ?_
        dsimp only [b_norm]
        rw [norm_mul, norm_mul, norm_div,
          show Complex.I * ((k + 1 : ℕ) : ℂ) * (φ : ℂ) =
            (((k + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (hB_pos k).le,
          one_div, Complex.norm_real, Real.norm_of_nonneg (hP_nn k), norm_pow, norm_star]
      · dsimp only [b_norm]
        rw [norm_mul, norm_mul, norm_div,
          show Complex.I * ((k + 1 : ℕ) : ℂ) * (φ : ℂ) =
            (((k + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (hB_pos k).le,
          one_div, Complex.norm_real, Real.norm_of_nonneg (hP_nn k), norm_pow, norm_star]
  have hterm₁ (k : ℕ) :
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * extremalBoundary φ =
        extremalCoeff α (k : ℤ) * z ^ k := by
    have hp : (fun φ : ℝ ↦
          (Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * extremalBoundary φ) =
        fun φ : ℝ ↦
          z ^ k * (Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * φ) * extremalBoundary φ) := by
      ext φ; push_cast; ring
    rw [hp, intervalIntegral.integral_const_mul, extremalCoeff, ite_eq_left (Nat.cast_nonneg k),
      extremalFourier]
    ring
  have hterm₂ (k : ℕ) :
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
            ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
              Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)) *
            (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * extremalBoundary φ =
        extremalCoeff α (-(k + 1 : ℤ)) *
          (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) := by
    have hnot : ¬ (0 : ℤ) ≤ -(k + 1 : ℤ) := by omega
    have hnat : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
    have hp : (fun φ : ℝ ↦
        ((Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
          ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
            Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)) *
          (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * extremalBoundary φ) =
        fun φ : ℝ ↦ ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
            Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)⁻¹ *
          (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) *
          (Complex.exp (-Complex.I * ((-(k + 1 : ℤ) : ℤ) : ℂ) * φ) * extremalBoundary φ) := by
      ext φ
      rw [show -Complex.I * ((-(k + 1 : ℤ) : ℤ) : ℂ) * φ =
        Complex.I * ((k + 1 : ℕ) : ℂ) * φ by push_cast; ring, div_eq_mul_inv]
      ring
    rw [hp, intervalIntegral.integral_const_mul, extremalCoeff, ite_eq_right hnot, hnat,
      kernelP_one_beta_inv hα (Nat.succ_pos k), extremalFourier]
    ring
  have hs₁ : Summable fun k : ℕ ↦ extremalCoeff α (k : ℤ) * z ^ k := by
    simp_rw [← hterm₁]
    exact hsum_I₁.summable
  have hs₂ : Summable fun k : ℕ ↦
      extremalCoeff α (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) := by
    simp_rw [← hterm₂]
    exact hsum_I₂.summable
  refine ⟨hs₁, hs₂, ?_⟩
  have heq_fn :
      (fun φ : ℝ ↦ poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ) =
        fun φ : ℝ ↦
          (∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * extremalBoundary φ +
          (∑' k : ℕ, (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
            ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
              Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)) *
            (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * extremalBoundary φ := by
    ext φ
    rw [(hsum_z φ).2.2, add_mul]
  rw [extremalU_apply, heq_fn, intervalIntegral.integral_add hF₁_int hF₂_int, mul_add]
  simp_rw [← hterm₁, ← hterm₂]
  rw [hsum_I₁.tsum_eq, hsum_I₂.tsum_eq]

/-- $U_\alpha$ is $\alpha$-harmonic on `Complex.openUnitDisk` for all $\alpha > -1$. -/
theorem isAlphaHarmonic_extremalU {α : ℝ} (hα : -1 < α) :
    IsAlphaHarmonic α (extremalU α) :=
  alphaHarmonic_of_hasAlphaSeries hα (hasAlphaSeries_extremalU hα)

/-- Exact coefficient identities for `extremalU α` in Remark 1 (`L355`):
$c_0 = c_{-1} = 0$, $c_1 = \frac{3\sqrt{3}}{2\pi}$, and
$|c_1|^2 + \frac{3\sqrt{3}}{\pi}|c_0|^2 + (\alpha+1)^{-2}|c_{-1}|^2 = \frac{27}{4\pi^2}$. -/
theorem extremalU_coeffs {α : ℝ} (hα : -1 < α) :
    ∃ c : ℤ → ℂ, HasAlphaSeries α (extremalU α) c ∧
      c 0 = 0 ∧ c (-1) = 0 ∧ c 1 = ((3 * Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) ∧
      ‖c 1‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖c 0‖ ^ 2 + (α + 1)⁻¹ ^ 2 * ‖c (-1)‖ ^ 2 =
        27 / (4 * Real.pi ^ 2) :=
  ⟨extremalCoeff α, hasAlphaSeries_extremalU hα, extremalCoeff_values α⟩

/-! ### Refutation of Remark 1(2) (`L365-368`) -/

/-- Radial boundary limit $\lim_{r \to 1^-} U_\alpha(r) = 1$ for every $\alpha > -1$. -/
theorem tendsto_extremalU_radial_zero_one {α : ℝ} (hα : -1 < α) :
    Tendsto (fun r : ℝ ↦ extremalU α (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
  have hα1 : 0 < α + 1 := by linarith
  let C_α : ℝ := 2 ^ (α + 1) * Real.pi ^ (α + 2)
  let M_α : ℝ := C_α / (Real.pi / 3) ^ (α + 2) * 2
  have hlim_bd : Tendsto (fun r : ℝ ↦ M_α * (1 - r) ^ (α + 1)) (𝓝[<] 1) (𝓝 0) := by
    have h1r : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_sub_left (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds
    have hrpow : Tendsto (fun r : ℝ ↦ (1 - r) ^ (α + 1)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hα1.ne'] using
        ((Real.continuous_rpow_const hα1.le).tendsto 0).comp h1r
    simpa [mul_zero] using (tendsto_const_nhds (x := M_α)).mul hrpow
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' ?_ ?_ hlim_bd
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hrz : (r : ℂ) ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact hr.2
    have h1 := poissonKernelAlpha_integral_eq_one hα hrz
    have hK_cont : Continuous (fun φ : ℝ ↦
        poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ))) := by
      simp_rw [poissonKernelAlpha_apply]
      have harg_cont : Continuous (fun φ : ℝ ↦ (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) := by
        fun_prop
      have hw_norm (φ : ℝ) : ‖(r : ℂ) * Complex.exp (-Complex.I * φ)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine Continuous.div ?_ ?_ fun φ ↦ ?_
      · exact Complex.continuous_ofReal.comp
          ((Real.continuous_rpow_const hα1.le).comp (continuous_const.sub (harg_cont.norm.pow 2)))
      · refine Continuous.mul (continuous_const.sub harg_cont) ?_
        refine Continuous.cpow (continuous_const.sub (Complex.continuous_conj.comp harg_cont))
          continuous_const fun φ ↦ ?_
        have hre : 0 < (1 - star ((r : ℂ) * Complex.exp (-Complex.I * φ))).re := by
          have hle := Complex.re_le_norm (star ((r : ℂ) * Complex.exp (-Complex.I * φ)))
          rw [norm_star, hw_norm φ] at hle
          simp only [Complex.sub_re, Complex.one_re]
          linarith [hr.2]
        exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
      · have h1w : (1 - (r : ℂ) * Complex.exp (-Complex.I * φ)) ≠ 0 := by
          intro h0
          have hnorm1 : ‖(r : ℂ) * Complex.exp (-Complex.I * φ)‖ = 1 := by
            rw [sub_eq_zero.mp h0 |>.symm, norm_one]
          linarith [hw_norm φ, hr.2]
        have h2w : (1 - star ((r : ℂ) * Complex.exp (-Complex.I * φ))) ≠ 0 := by
          intro h0
          have hnorm1 : ‖star ((r : ℂ) * Complex.exp (-Complex.I * φ))‖ = 1 := by
            rw [sub_eq_zero.mp h0 |>.symm, norm_one]
          rw [norm_star, hw_norm φ] at hnorm1; linarith [hr.2]
        exact mul_ne_zero h1w (Complex.cpow_ne_zero_iff.mpr (Or.inl h2w))
    have hpt_bd : ∀ φ ∈ Set.Ioc (-Real.pi) Real.pi,
        ‖poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) *
          (extremalBoundary φ - 1)‖ ≤ M_α * (1 - r) ^ (α + 1) := by
      intro φ hφ
      by_cases hmid : φ ∈ Set.Ioo (-(Real.pi / 3)) (Real.pi / 3)
      · rw [extremalBoundary_eq_one_of_mem_Ioo hmid, sub_self, mul_zero, norm_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hr.2]) _)
      · have hφ_abs : |φ| ≤ Real.pi := abs_le.mpr ⟨hφ.1.le, hφ.2⟩
        have hφ_ge : Real.pi / 3 ≤ |φ| := by
          rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hmid
          rcases hmid with hlo | hhi
          · rw [abs_of_nonpos (by linarith [Real.pi_pos])]
            linarith
          · rw [abs_of_nonneg (by linarith [Real.pi_pos])]
            exact hhi
        have hK := norm_poissonKernelAlpha_le hα hr.1.le hr.2 hφ_abs
        have hden_le : (Real.pi / 3) ^ (α + 2) ≤ (1 - r + |φ|) ^ (α + 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith [hr.2]) (by linarith)
        have hK' : ‖poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ))‖ ≤
            C_α / (Real.pi / 3) ^ (α + 2) * (1 - r) ^ (α + 1) := by
          calc ‖poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ))‖
              ≤ C_α * (1 - r) ^ (α + 1) / (1 - r + |φ|) ^ (α + 2) := hK
            _ ≤ C_α * (1 - r) ^ (α + 1) / (Real.pi / 3) ^ (α + 2) :=
                div_le_div_of_nonneg_left
                  (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hr.2]) _))
                  (by positivity) hden_le
            _ = C_α / (Real.pi / 3) ^ (α + 2) * (1 - r) ^ (α + 1) := by ring
        have hdiff_le : ‖extremalBoundary φ - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [norm_extremalBoundary, norm_one]; norm_num)
        rw [norm_mul]
        have h1mr_nn : 0 ≤ 1 - r := by linarith [hr.2]
        calc ‖poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ))‖ *
              ‖extremalBoundary φ - 1‖
            ≤ (C_α / (Real.pi / 3) ^ (α + 2) * (1 - r) ^ (α + 1)) * 2 :=
              mul_le_mul hK' hdiff_le (norm_nonneg _) (by positivity)
          _ = M_α * (1 - r) ^ (α + 1) := by dsimp only [M_α]; ring
    have hper_sub : Function.Periodic (fun φ : ℝ ↦
        poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) *
          (extremalBoundary φ - 1)) (2 * Real.pi) := by
      intro φ
      dsimp only
      have hexp : Complex.exp (-Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (φ : ℂ)) := by
        rw [show -Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ) =
          -Complex.I * (φ : ℂ) + (-(1 : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by
            push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp, periodic_extremalBoundary φ]
    have hshift_int :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
            poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) *
              (extremalBoundary φ - 1)) =
          ∫ φ in (-Real.pi)..Real.pi,
            poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) *
              (extremalBoundary φ - 1) := by
      have hp := hper_sub.intervalIntegral_add_eq 0 (-Real.pi)
      rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hp
      exact hp
    have hprod_ii : IntervalIntegrable (fun φ : ℝ ↦
        poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) * extremalBoundary φ)
        volume 0 (2 * Real.pi) := by
      obtain ⟨M₀, hM₀⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
          hK_cont.norm.continuousOn
      refine (intervalIntegrable_const (c := M₀) (μ := volume)
        (a := 0) (b := 2 * Real.pi)).mono_fun'
        (hK_cont.aestronglyMeasurable.mul measurable_extremalBoundary.aestronglyMeasurable) ?_
      rw [Set.uIoc_of_le Real.two_pi_pos.le]
      refine (ae_restrict_mem measurableSet_Ioc).mono fun φ hφ ↦ ?_
      dsimp only
      rw [norm_mul, norm_extremalBoundary, mul_one]
      exact (le_abs_self _).trans (hM₀ φ (Set.Ioc_subset_Icc_self hφ))
    have hK_ii : IntervalIntegrable (fun φ : ℝ ↦
        poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ))) volume 0 (2 * Real.pi) :=
      hK_cont.intervalIntegrable 0 (2 * Real.pi)
    have hsub_eq : extremalU α (r : ℂ) - 1 =
        (2 * Real.pi)⁻¹ * ∫ φ in (-Real.pi)..Real.pi,
          poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) *
            (extremalBoundary φ - 1) := by
      have hsub_fn : (fun φ : ℝ ↦
          poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) *
            (extremalBoundary φ - 1)) =
          fun φ : ℝ ↦
            poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) * extremalBoundary φ -
              poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) := by
        ext φ; ring
      rw [← hshift_int, hsub_fn, intervalIntegral.integral_sub hprod_ii hK_ii, mul_sub,
        extremalU_apply]
      have h1' : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) = 1 := by
        simpa [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using h1
      rw [h1']
    rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hint_le :
        ‖∫ φ in (-Real.pi)..Real.pi,
            poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) *
              (extremalBoundary φ - 1)‖ ≤
          (2 * Real.pi) * (M_α * (1 - r) ^ (α + 1)) := by
      have hbd : ∀ φ ∈ Set.uIoc (-Real.pi) Real.pi,
          ‖poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) *
            (extremalBoundary φ - 1)‖ ≤ M_α * (1 - r) ^ (α + 1) := by
        intro φ hφ
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hφ
        exact hpt_bd φ hφ
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos Real.two_pi_pos, mul_comm] at h
      exact h
    calc (2 * Real.pi)⁻¹ * ‖∫ φ in (-Real.pi)..Real.pi,
          poissonKernelAlpha α ((r : ℂ) * Complex.exp (-Complex.I * φ)) *
            (extremalBoundary φ - 1)‖
        ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (M_α * (1 - r) ^ (α + 1))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = M_α * (1 - r) ^ (α + 1) := by field_simp [Real.two_pi_pos.ne']

/-- Refutation of Remark 1(2) (`L365-368`, topological compactness): for every $\alpha > -1$,
$1 \in \overline{U_\alpha(\mathbb{D})} \setminus \mathbb{D}$, so $\overline{U_\alpha(\mathbb{D})}$
is never contained in $\mathbb{D}$ (in particular $U_\alpha(\mathbb{D})$ is not relatively compact
in $\mathbb{D}$). -/
theorem not_closure_image_extremalU_subset_disk {α : ℝ} (hα : -1 < α) :
    ¬ (closure (extremalU α '' Complex.openUnitDisk) ⊆ Complex.openUnitDisk) := by
  intro hsub
  have h1_mem : (1 : ℂ) ∈ closure (extremalU α '' Complex.openUnitDisk) := by
    refine mem_closure_of_tendsto (tendsto_extremalU_radial_zero_one hα) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    refine ⟨(r : ℂ), ?_, rfl⟩
    rw [Complex.mem_openUnitDisk_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have h1_disk := hsub h1_mem
  rw [Complex.mem_openUnitDisk_iff, norm_one] at h1_disk
  exact lt_irrefl (1 : ℝ) h1_disk

/-- Refutation of Remark 1(2) (`L365-368`, self-map / modulus bound): there exist
$\alpha \in (-1, 0)$ and $z \in \mathbb{D}$ (explicitly $\alpha = -3999/4000$ and $z = -19/20$)
such that $1 < \|U_\alpha(z)\|$. -/
theorem exists_norm_extremalU_gt_one :
    ∃ α ∈ Set.Ioo (-1 : ℝ) 0, ∃ z ∈ Complex.openUnitDisk, 1 < ‖extremalU α z‖ := by
  let α₀ : ℝ := -3999 / 4000
  let r₀ : ℝ := 19 / 20
  let z₀ : ℂ := (-r₀ : ℝ)
  have hα₀_mem : α₀ ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by norm_num [α₀], by norm_num [α₀]⟩
  have hz₀_mem : z₀ ∈ Complex.openUnitDisk := by
    rw [Complex.mem_openUnitDisk_iff, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg (by norm_num [r₀])]
    norm_num [r₀]
  refine ⟨α₀, hα₀_mem, z₀, hz₀_mem, ?_⟩
  have hser := (hasAlphaSeries_iff.mp (hasAlphaSeries_extremalU hα₀_mem.1)).2 z₀ hz₀_mem
  set S_hol : ℂ := ∑' k : ℕ, extremalCoeff α₀ (k : ℤ) * z₀ ^ k
  set S_anti : ℂ := ∑' k : ℕ,
    extremalCoeff α₀ (-(k + 1 : ℤ)) * (kernelP α₀ (k + 1) (‖z₀‖ ^ 2) : ℂ) * (star z₀) ^ (k + 1)
  have hsplit : extremalU α₀ z₀ = S_hol + S_anti := hser.2.2
  have hz₀_pow (k : ℕ) : z₀ ^ k = (((-r₀) ^ k : ℝ) : ℂ) := by
    dsimp only [z₀]
    rw [Complex.ofReal_pow]
  have hterm_re_nonpos (k : ℕ) : (extremalCoeff α₀ (k : ℤ) * z₀ ^ k).re ≤ 0 := by
    rw [extremalCoeff, ite_eq_left (Nat.cast_nonneg k), extremalFourier_formula, hz₀_pow k]
    by_cases hd : (3 : ℤ) ∣ (1 - (k : ℤ))
    · rw [ite_eq_left hd]
      have hk0 : (k : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hk0]
      obtain ⟨q, hq⟩ := hd
      have hq_le0 : q ≤ 0 := by omega
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -q)
      have hk_eq : k = 3 * m + 1 := by omega
      subst hk_eq
      have hsin : Real.sin (((3 * m + 1 : ℕ) : ℝ) * (Real.pi / 3)) =
          (-1 : ℝ) ^ m * (Real.sqrt 3 / 2) := by
        rw [show ((3 * m + 1 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + (m : ℝ) * Real.pi by
          push_cast; ring, Real.sin_add_nat_mul_pi, Real.sin_pi_div_three]
      have hpow_neg : (-r₀) ^ (3 * m + 1) = (-1 : ℝ) ^ m * (-r₀ ^ (3 * m + 1)) := by
        rw [neg_pow, pow_add, pow_mul, show (-1 : ℝ) ^ 3 = -1 by norm_num, pow_one]
        ring
      rw [Int.cast_natCast, hsin, hpow_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← mul_pow]; norm_num
      have hval : 3 * ((-1 : ℝ) ^ m * (Real.sqrt 3 / 2)) / (Real.pi * ((3 * m + 1 : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ m * -r₀ ^ (3 * m + 1)) =
          -(3 * Real.sqrt 3 / (2 * Real.pi * ((3 * m + 1 : ℕ) : ℝ)) * r₀ ^ (3 * m + 1)) := by
        calc _ = 3 * (Real.sqrt 3 / 2) / (Real.pi * ((3 * m + 1 : ℕ) : ℝ)) *
              (-r₀ ^ (3 * m + 1)) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) := by ring
          _ = _ := by rw [hsign, mul_one]; ring
      rw [hval, neg_nonpos]
      positivity
    · rw [ite_eq_right hd, zero_mul, Complex.zero_re]
  have hsum_re : HasSum (fun k : ℕ ↦ (extremalCoeff α₀ (k : ℤ) * z₀ ^ k).re) S_hol.re :=
    Complex.reCLM.hasSum hser.1.hasSum
  have hS_hol_re : S_hol.re ≤
      ∑ k ∈ ({1, 4, 7, 10, 13, 16} : Finset ℕ), (extremalCoeff α₀ (k : ℤ) * z₀ ^ k).re := by
    have hneg_sum : HasSum (fun k : ℕ ↦ -(extremalCoeff α₀ (k : ℤ) * z₀ ^ k).re) (-S_hol.re) :=
      hsum_re.neg
    have hfin := hneg_sum.summable.sum_le_tsum ({1, 4, 7, 10, 13, 16} : Finset ℕ) fun k _ ↦
      neg_nonneg.mpr (hterm_re_nonpos k)
    rw [hneg_sum.tsum_eq, Finset.sum_neg_distrib] at hfin
    linarith
  have hterm_exact (m : ℕ) :
      (extremalCoeff α₀ ((3 * m + 1 : ℕ) : ℤ) * z₀ ^ (3 * m + 1)).re =
        -(3 * Real.sqrt 3 / (2 * Real.pi) * (r₀ ^ (3 * m + 1) / ((3 * m + 1 : ℕ) : ℝ))) := by
    have hdiv : (3 : ℤ) ∣ (1 - ((3 * m + 1 : ℕ) : ℤ)) := ⟨-(m : ℤ), by omega⟩
    have hk0 : ((3 * m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [extremalCoeff, ite_eq_left (Nat.cast_nonneg _), extremalFourier_formula, ite_eq_left hdiv,
      ite_eq_right hk0, hz₀_pow]
    have hsin : Real.sin (((3 * m + 1 : ℕ) : ℝ) * (Real.pi / 3)) =
        (-1 : ℝ) ^ m * (Real.sqrt 3 / 2) := by
      rw [show ((3 * m + 1 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + (m : ℝ) * Real.pi by
        push_cast; ring, Real.sin_add_nat_mul_pi, Real.sin_pi_div_three]
    have hpow_neg : (-r₀) ^ (3 * m + 1) = (-1 : ℝ) ^ m * (-r₀ ^ (3 * m + 1)) := by
      rw [neg_pow, pow_add, pow_mul, show (-1 : ℝ) ^ 3 = -1 by norm_num, pow_one]
      ring
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← mul_pow]; norm_num
    rw [Int.cast_natCast, hsin, hpow_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    calc 3 * ((-1 : ℝ) ^ m * (Real.sqrt 3 / 2)) / (Real.pi * ((3 * m + 1 : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ m * -r₀ ^ (3 * m + 1))
        = 3 * (Real.sqrt 3 / 2) / (Real.pi * ((3 * m + 1 : ℕ) : ℝ)) *
            (-r₀ ^ (3 * m + 1)) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) := by ring
      _ = _ := by rw [hsign, mul_one]; ring
  have hhol_lt : S_hol.re < -112 / 100 := by
    have hsqrt : (173 / 100 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hpi : Real.pi < (315 / 100 : ℝ) := by
      linarith [Real.pi_lt_d2]
    have hsum6 :
        ∑ k ∈ ({1, 4, 7, 10, 13, 16} : Finset ℕ), (extremalCoeff α₀ (k : ℤ) * z₀ ^ k).re =
          -(3 * Real.sqrt 3 / (2 * Real.pi) *
            (r₀ / 1 + r₀ ^ 4 / 4 + r₀ ^ 7 / 7 + r₀ ^ 10 / 10 + r₀ ^ 13 / 13 + r₀ ^ 16 / 16)) := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
      have t0 := hterm_exact 0
      have t1 := hterm_exact 1
      have t2 := hterm_exact 2
      have t3 := hterm_exact 3
      have t4 := hterm_exact 4
      have t5 := hterm_exact 5
      norm_num at t0 t1 t2 t3 t4 t5 ⊢
      rw [t0, t1, t2, t3, t4, t5]
      ring
    have hfac_lt : (3 * (173 / 100 : ℝ) / (2 * (315 / 100))) < 3 * Real.sqrt 3 / (2 * Real.pi) := by
      exact div_lt_div₀ (by linarith) (by linarith) (by positivity) (by positivity)
    have hnum_lt :
        (112 / 100 : ℝ) <
          (3 * (173 / 100 : ℝ) / (2 * (315 / 100))) *
            (r₀ / 1 + r₀ ^ 4 / 4 + r₀ ^ 7 / 7 + r₀ ^ 10 / 10 + r₀ ^ 13 / 13 + r₀ ^ 16 / 16) := by
      dsimp only [r₀]; norm_num
    have hpos_rsum :
        0 < r₀ / 1 + r₀ ^ 4 / 4 + r₀ ^ 7 / 7 + r₀ ^ 10 / 10 + r₀ ^ 13 / 13 + r₀ ^ 16 / 16 := by
      dsimp only [r₀]; norm_num
    have hmul_lt := mul_lt_mul_of_pos_right hfac_lt hpos_rsum
    rw [hsum6] at hS_hol_re
    exact lt_of_le_of_lt hS_hol_re (by simpa [neg_div] using neg_lt_neg (hnum_lt.trans hmul_lt))
  have hnorm_z0 : ‖z₀‖ = r₀ := by
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (by norm_num [r₀])]
  have hP_le (k : ℕ) : kernelP α₀ (k + 1) (r₀ ^ 2) ≤ (1 - r₀ ^ 2) ^ α₀ := by
    have h1r : 0 < 1 - r₀ ^ 2 := by dsimp only [r₀]; norm_num
    have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖t ^ k * (1 - t * r₀ ^ 2) ^ α₀‖ ≤ (1 - r₀ ^ 2) ^ α₀ := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have htx_nn : 0 < 1 - t * r₀ ^ 2 := by
        have hle : t * r₀ ^ 2 ≤ r₀ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) ht.2
        linarith
      have hge : 1 - r₀ ^ 2 ≤ 1 - t * r₀ ^ 2 := by
        have hle : t * r₀ ^ 2 ≤ r₀ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) ht.2
        linarith
      have hrpow : (1 - t * r₀ ^ 2) ^ α₀ ≤ (1 - r₀ ^ 2) ^ α₀ :=
        Real.rpow_le_rpow_of_nonpos h1r hge hα₀_mem.2.le
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg htx_nn.le _))]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg htx_nn.le _)
        (pow_le_one₀ ht.1.le ht.2)).trans hrpow
    rw [kernelP_apply, Nat.add_sub_cancel]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h
    exact (le_abs_self _).trans h
  have hB_eq (k : ℕ) :
      (kernelP α₀ (k + 1) 1)⁻¹ =
        (α₀ + 1) * (Real.Gamma (α₀ + 2 + k) / (Real.Gamma (α₀ + 2) * (k.factorial : ℝ))) := by
    rw [kernelP_one_eq_beta hα₀_mem.1 (Nat.succ_pos k), inv_div]
    have hα1 : 0 < α₀ + 1 := by linarith [hα₀_mem.1]
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial,
      show α₀ + 2 = (α₀ + 1) + 1 by ring, Real.Gamma_add_one hα1.ne',
      show (k : ℝ) + 1 + α₀ + 1 = (α₀ + 1) + 1 + k by ring]
    field_simp [hα1.ne', (Real.Gamma_pos_of_pos hα1).ne', hk_ne]
  let antiBound : ℕ → ℝ := fun k ↦
    (α₀ + 1) * (1 - r₀ ^ 2) ^ α₀ * r₀ *
      ((Real.Gamma (α₀ + 2 + k) / (Real.Gamma (α₀ + 2) * (k.factorial : ℝ))) * r₀ ^ k)
  have hnb := Real.hasSum_negBinom (by norm_num [α₀] : 0 < α₀ + 2) (by norm_num [r₀] : 0 ≤ r₀)
    (by norm_num [r₀] : r₀ < 1)
  have hanti_sum : HasSum antiBound ((α₀ + 1) * (1 - r₀ ^ 2) ^ α₀ * r₀ * (1 - r₀) ^ (-(α₀ + 2))) :=
    hnb.mul_left ((α₀ + 1) * (1 - r₀ ^ 2) ^ α₀ * r₀)
  have hanti_norm_le :
      ∀ k : ℕ, ‖extremalCoeff α₀ (-(k + 1 : ℤ)) *
        (kernelP α₀ (k + 1) (‖z₀‖ ^ 2) : ℂ) * (star z₀) ^ (k + 1)‖ ≤ antiBound k := by
    intro k
    have hnot : ¬ (0 : ℤ) ≤ -(k + 1 : ℤ) := by omega
    have hnat : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
    have hP_nn : 0 ≤ kernelP α₀ (k + 1) (r₀ ^ 2) := by
      rw [kernelP_apply, Nat.add_sub_cancel, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
      have hpos : 0 ≤ 1 - t * r₀ ^ 2 := by
        have hle : t * r₀ ^ 2 ≤ r₀ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) ht.2
        have hr2 : r₀ ^ 2 < 1 := by dsimp only [r₀]; norm_num
        linarith
      exact mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg hpos _)
    have hP1_pos : 0 < kernelP α₀ (k + 1) 1 := by
      rw [kernelP_one_eq_beta hα₀_mem.1 (Nat.succ_pos k)]
      exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith [hα₀_mem.1]))
        (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k))))
        (Real.Gamma_pos_of_pos (by linarith [hα₀_mem.1] : 0 < ((k + 1 : ℕ) : ℝ) + α₀ + 1))
    rw [extremalCoeff, ite_eq_right hnot, hnat, hnorm_z0, norm_mul, norm_mul, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hP1_pos.le, Complex.norm_real,
      Real.norm_of_nonneg hP_nn, norm_pow, norm_star, hnorm_z0]
    have h1 := mul_le_of_le_one_right (inv_nonneg.mpr hP1_pos.le)
      (norm_extremalFourier_le_one (-(k + 1 : ℤ)))
    have h2 : (kernelP α₀ (k + 1) 1)⁻¹ * kernelP α₀ (k + 1) (r₀ ^ 2) * r₀ ^ (k + 1) ≤
        antiBound k := by
      calc (kernelP α₀ (k + 1) 1)⁻¹ * kernelP α₀ (k + 1) (r₀ ^ 2) * r₀ ^ (k + 1)
          ≤ (kernelP α₀ (k + 1) 1)⁻¹ * (1 - r₀ ^ 2) ^ α₀ * r₀ ^ (k + 1) := by
            gcongr; exact hP_le k
        _ = (1 - r₀ ^ 2) ^ α₀ * r₀ * ((kernelP α₀ (k + 1) 1)⁻¹ * r₀ ^ k) := by
            rw [pow_succ']; ring
        _ = antiBound k := by
            rw [hB_eq k]; dsimp only [antiBound]; ring
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 hP_nn) (pow_nonneg (by norm_num [r₀]) _)).trans h2
  have hS_anti_bd : ‖S_anti‖ ≤ 19 / 200 := by
    have hts := norm_tsum_le_tsum_norm hser.2.1.norm
    have hts2 := hser.2.1.norm.tsum_le_tsum hanti_norm_le hanti_sum.summable
    have hval_bd : (α₀ + 1) * (1 - r₀ ^ 2) ^ α₀ * r₀ * (1 - r₀) ^ (-(α₀ + 2)) ≤ 19 / 200 := by
      have h1r0 : 0 < 1 - r₀ := by norm_num [r₀]
      have h1pr : 0 < 1 + r₀ := by norm_num [r₀]
      have hfac : 1 - r₀ ^ 2 = (1 + r₀) * (1 - r₀) := by ring
      have hpow1 : (1 + r₀) ^ α₀ ≤ 1 := by
        simpa [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one (by norm_num [r₀] :
          (1 : ℝ) ≤ 1 + r₀) hα₀_mem.2.le
      have hpow_comb : (1 - r₀ ^ 2) ^ α₀ * (1 - r₀) ^ (-(α₀ + 2)) =
          (1 + r₀) ^ α₀ * (1 - r₀) ^ (-2 : ℝ) := by
        rw [hfac, Real.mul_rpow h1pr.le h1r0.le, mul_assoc, ← Real.rpow_add h1r0,
          show α₀ + -(α₀ + 2) = (-2 : ℝ) by ring]
      calc (α₀ + 1) * (1 - r₀ ^ 2) ^ α₀ * r₀ * (1 - r₀) ^ (-(α₀ + 2))
          = (α₀ + 1) * r₀ * ((1 - r₀ ^ 2) ^ α₀ * (1 - r₀) ^ (-(α₀ + 2))) := by ring
        _ = (α₀ + 1) * r₀ * ((1 + r₀) ^ α₀ * (1 - r₀) ^ (-2 : ℝ)) := by rw [hpow_comb]
        _ ≤ (α₀ + 1) * r₀ * (1 * (1 - r₀) ^ (-2 : ℝ)) := by gcongr
        _ = 19 / 200 := by
            rw [one_mul, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
            dsimp only [α₀, r₀]
            norm_num
    exact (hts.trans hts2).trans (hanti_sum.tsum_eq ▸ hval_bd)
  have hre_total : (extremalU α₀ z₀).re < -1 := by
    rw [hsplit, Complex.add_re]
    have hre_anti := (abs_le.mp (Complex.abs_re_le_norm S_anti)).2.trans hS_anti_bd
    linarith
  have habs_le := (abs_le.mp (Complex.abs_re_le_norm (extremalU α₀ z₀))).1
  linarith

end Papers.arxiv_2401_10434
