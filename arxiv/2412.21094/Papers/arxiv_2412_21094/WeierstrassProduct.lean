module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.SamplingDefinitions

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Normed.Ring.InfiniteProd

/-!
# Cylindrical Weierstrass Product and Analytic Properties

Formalization of the cylindrical Weierstrass product (`L1064`–`L1072`) from Section 3.2 of
`Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`), together with
elementary exponential-trigonometric bounds and bilateral Gaussian summability estimates:
1. Elementary exponential/trigonometric lower bounds and uniform bilateral Gaussian summation
   (`norm_cexp_two_pi_I_mul`, `norm_one_sub_cexp_two_pi_I_ge`, `summable_exp_neg_quad_nat`,
   `exists_uniform_tsum_exp_neg_quad_shift`).
2. Definition (`cylinderWeierstrassProd`, `cylinderWeierstrassProd_def`), entirety
   (`differentiable_cylinderWeierstrassProd`), `(α, 0)`-quasi-periodicity
   (`isCylinderQuasiPeriodic_cylinderWeierstrassProd`), and exact zero locus
   (`cylinderWeierstrassProd_eq_zero_iff`).

## Main declarations

- `cylinderWeierstrassProd`, `cylinderWeierstrassProd_def`, `cylinderWeierstrassProd_eq_def`
- `differentiable_cylinderWeierstrassProd`
- `isCylinderQuasiPeriodic_cylinderWeierstrassProd`
- `cylinderWeierstrassProd_eq_zero_iff`
- `cylinderWeierstrassQuasiProd`, `differentiable_cylinderWeierstrassQuasiProd`,
  `isCylinderQuasiPeriodic_cylinderWeierstrassQuasiProd`,
  `cylinderWeierstrassQuasiProd_eq_zero_iff`, `deriv_cylinderWeierstrassQuasiProd_at_node`
- `not_isCylinderQuasiPeriodic_cylinderWeierstrassProd_of_not_int`

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Cylindrical Weierstrass product (`L1064`–`L1072`): `cylinderWeierstrassProd`,
  `differentiable_cylinderWeierstrassProd`, `isCylinderQuasiPeriodic_cylinderWeierstrassProd`,
  `cylinderWeierstrassProd_eq_zero_iff`, plus general-`ν` twist `cylinderWeierstrassQuasiProd`.

## Formalization notes

- (`L1069`–`L1070` of `arXiv:2412.21094v2`): `cylinderWeierstrassProd α zSeq` satisfies
  `(α, 0)`-quasi-periodicity, hence satisfies `(α, ν)`-quasi-periodicity (`\eqref{funct-equa}`)
  only when `ν ∈ ℤ` (`not_isCylinderQuasiPeriodic_cylinderWeierstrassProd_of_not_int`). For
  arbitrary `ν : ℝ`, `cylinderWeierstrassQuasiProd α ν zSeq z = exp (2 π i ν z) * G(z)`
  restores `(α, ν)`-quasi-periodicity with the exact same zero locus.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal NNReal ComplexConjugate Pointwise

namespace Papers.arxiv_2412_21094

/-! ### 1. Elementary Exponential-Trigonometric and Bilateral Gaussian Bounds -/

/-- Modulus of `exp (2π i w)` equals `exp (-2π Im w)`. -/
lemma norm_cexp_two_pi_I_mul (w : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * w)‖ = Real.exp (-2 * Real.pi * w.im) := by
  rw [Complex.norm_exp]; congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring

private lemma cexp_two_pi_I_re (w : ℂ) :
    (Complex.exp (2 * Real.pi * Complex.I * w)).re =
      Real.exp (-2 * Real.pi * w.im) * Real.cos (2 * Real.pi * w.re) := by
  rw [Complex.exp_re]; congr 2 <;> (simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring)

private lemma cexp_two_pi_I_im (w : ℂ) :
    (Complex.exp (2 * Real.pi * Complex.I * w)).im =
      Real.exp (-2 * Real.pi * w.im) * Real.sin (2 * Real.pi * w.re) := by
  rw [Complex.exp_im]; congr 2 <;> (simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring)

private lemma normSq_one_sub_cexp_two_pi_I (v : ℂ) :
    Complex.normSq (1 - Complex.exp (2 * Real.pi * Complex.I * v)) =
      (1 - Real.exp (-2 * Real.pi * v.im)) ^ 2 +
        4 * Real.exp (-2 * Real.pi * v.im) * Real.sin (Real.pi * v.re) ^ 2 := by
  rw [Complex.normSq_apply]; simp only [sub_re, one_re, sub_im, one_im, zero_sub,
    cexp_two_pi_I_re, cexp_two_pi_I_im]
  have hcos : Real.cos (2 * Real.pi * v.re) = 1 - 2 * Real.sin (Real.pi * v.re) ^ 2 := by
    rw [show 2 * Real.pi * v.re = 2 * (Real.pi * v.re) by ring, Real.cos_two_mul']
    linear_combination Real.cos_sq_add_sin_sq (Real.pi * v.re)
  have hsc : Real.cos (2 * Real.pi * v.re) ^ 2 + Real.sin (2 * Real.pi * v.re) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  rw [sq, sq, hcos] at hsc ⊢; linear_combination Real.exp (-2 * Real.pi * v.im) ^ 2 * hsc

/-- Uniform lower bound `c₀ * min 1 ‖u - round (Re u)‖ ≤ ‖1 - exp (2π i u)‖`. -/
lemma norm_one_sub_cexp_two_pi_I_ge :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ u : ℂ,
      c₀ * min 1 ‖u - (round u.re : ℂ)‖ ≤ ‖1 - Complex.exp (2 * Real.pi * Complex.I * u)‖ := by
  let c₁ : ℝ := 1 - Real.exp (-Real.pi); let c₂ : ℝ := 2 * Real.pi / (1 + Real.pi)
  let c₀ : ℝ := min c₁ (min (4 * Real.exp (-Real.pi / 2)) c₂)
  have hc₁_pos : 0 < c₁ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hc₁_le1 : c₁ ≤ 1 := by dsimp [c₁]; linarith [Real.exp_pos (-Real.pi)]
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity [Real.pi_pos]
  have hc₀_pos : 0 < c₀ := lt_min hc₁_pos (lt_min (by positivity) hc₂_pos)
  refine ⟨c₀, hc₀_pos, (min_le_left _ _).trans hc₁_le1, fun u ↦ ?_⟩
  let m : ℤ := round u.re; let v : ℂ := u - (m : ℂ)
  rw [show Complex.exp (2 * Real.pi * Complex.I * u) = Complex.exp (2 * Real.pi * Complex.I * v) by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * u =
        2 * Real.pi * Complex.I * v + (m : ℤ) * (2 * Real.pi * Complex.I) by
      dsimp [v]; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]]
  change c₀ * min 1 ‖v‖ ≤ ‖1 - Complex.exp (2 * Real.pi * Complex.I * v)‖
  rw [← sq_le_sq₀ (mul_nonneg hc₀_pos.le (le_min zero_le_one (norm_nonneg v))) (norm_nonneg _),
    Complex.sq_norm, normSq_one_sub_cexp_two_pi_I]
  by_cases hy : 1 / 2 ≤ |v.im|
  · have h1 : c₁ ≤ |1 - Real.exp (-2 * Real.pi * v.im)| := by
      rcases le_abs.mp hy with hy_pos | hy_neg
      · have hexp : Real.exp (-2 * Real.pi * v.im) ≤ Real.exp (-Real.pi) :=
          Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left hy_pos (by positivity : 0 ≤ 2 * Real.pi); linarith)
        exact (by dsimp [c₁]; linarith : c₁ ≤ 1 - Real.exp (-2 * Real.pi * v.im)).trans (le_abs_self
          _)
      · have hexp : Real.exp Real.pi ≤ Real.exp (-2 * Real.pi * v.im) :=
          Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left hy_neg (by positivity : 0 ≤ 2 * Real.pi); linarith)
        have hpi_sum := Real.add_one_le_exp Real.pi; have hneg_sum := Real.add_one_le_exp (-Real.pi)
        have hle : c₁ ≤ Real.exp (-2 * Real.pi * v.im) - 1 := by
          dsimp [c₁]; linarith [Real.pi_pos]
        exact hle.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
    have hsq1 : c₁ ^ 2 ≤ (1 - Real.exp (-2 * Real.pi * v.im)) ^ 2 := by
      rw [← sq_abs (1 - Real.exp (-2 * Real.pi * v.im))]
      exact (sq_le_sq₀ hc₁_pos.le (abs_nonneg _)).mpr h1
    have hsq0 : (c₀ * min 1 ‖v‖) ^ 2 ≤ c₁ ^ 2 :=
      (sq_le_sq₀ (mul_nonneg hc₀_pos.le (le_min zero_le_one (norm_nonneg v))) hc₁_pos.le).mpr
        ((mul_le_of_le_one_right hc₀_pos.le (min_le_left _ _)).trans (min_le_left _ _))
    have hsin_nn : 0 ≤ 4 * Real.exp (-2 * Real.pi * v.im) * Real.sin (Real.pi * v.re) ^ 2 := by
      positivity
    linarith
  · push Not at hy
    have hx_bd : |v.re| ≤ 1 / 2 := by simp only [v, sub_re, intCast_re, m]; exact abs_sub_round u.re
    have hexp_ge : Real.exp (-Real.pi) ≤ Real.exp (-2 * Real.pi * v.im) :=
      Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left (abs_lt.mp hy).2.le (by positivity : 0 ≤ 2 * Real.pi)
        linarith)
    have hsin_ge : 2 * |v.re| ≤ |Real.sin (Real.pi * v.re)| := by
      have hpi_half : Real.pi * |v.re| ≤ Real.pi / 2 := by
        have := mul_le_mul_of_nonneg_left hx_bd Real.pi_pos.le; linarith
      have hmul := Real.mul_le_sin (by positivity) hpi_half
      have heq : |Real.sin (Real.pi * v.re)| = Real.sin (Real.pi * |v.re|) := by
        rcases le_total 0 v.re with hx | hx
        · rw [abs_of_nonneg hx]
          exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by positivity, by
            have hpi_le := hpi_half.trans (half_le_self Real.pi_pos.le)
            rwa [abs_of_nonneg hx] at hpi_le⟩)
        · have hnonpos : Real.sin (Real.pi * v.re) ≤ 0 := by
            have hp := Real.sin_nonneg_of_mem_Icc (x := -(Real.pi * v.re))
              ⟨by linarith [mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hx],
               by rw [← mul_neg, ← abs_of_nonpos hx]; exact hpi_half.trans (half_le_self
                 Real.pi_pos.le)⟩
            rw [Real.sin_neg] at hp; linarith
          rw [abs_of_nonpos hnonpos, ← Real.sin_neg,
            show -(Real.pi * v.re) = Real.pi * |v.re| by rw [abs_of_nonpos hx]; ring]
      rw [heq]; refine le_trans ?_ hmul
      have : (2 / Real.pi) * (Real.pi * |v.re|) = 2 * |v.re| := by field_simp [Real.pi_pos.ne']
      linarith
    have hy_ge : c₂ * |v.im| ≤ |1 - Real.exp (-2 * Real.pi * v.im)| := by
      rcases le_total 0 v.im with hy_nn | hy_neg
      · rw [abs_of_nonneg hy_nn]
        have h1 : 1 + 2 * Real.pi * v.im ≤ Real.exp (2 * Real.pi * v.im) := by
          linarith [Real.add_one_le_exp (2 * Real.pi * v.im)]
        have h2 : Real.exp (-2 * Real.pi * v.im) ≤ (1 + 2 * Real.pi * v.im)⁻¹ := by
          rw [show -2 * Real.pi * v.im = -(2 * Real.pi * v.im) by ring, Real.exp_neg]
          exact inv_anti₀ (by positivity [Real.pi_pos]) h1
        have h3 : (2 * Real.pi * v.im) / (1 + 2 * Real.pi * v.im) ≤
            1 - Real.exp (-2 * Real.pi * v.im) := by
          have : 1 - (1 + 2 * Real.pi * v.im)⁻¹ = (2 * Real.pi * v.im) / (1 + 2 * Real.pi * v.im) :=
            by
            field_simp [show (1 + 2 * Real.pi * v.im) ≠ 0 by positivity [Real.pi_pos]]; ring
          linarith
        have h4 : c₂ * v.im ≤ (2 * Real.pi * v.im) / (1 + 2 * Real.pi * v.im) := by
          rw [le_div_iff₀ (by positivity [Real.pi_pos])]
          have h5 : 1 + 2 * Real.pi * v.im ≤ 1 + Real.pi := by
            have := mul_le_mul_of_nonneg_left (abs_lt.mp hy).2.le (by positivity : 0 ≤ 2 * Real.pi)
            linarith
          have h6 : c₂ * v.im * (1 + 2 * Real.pi * v.im) ≤ c₂ * v.im * (1 + Real.pi) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
          have h7 : c₂ * v.im * (1 + Real.pi) = 2 * Real.pi * v.im := by
            dsimp [c₂]; field_simp [show (1 + Real.pi) ≠ 0 by positivity [Real.pi_pos]]
          linarith
        exact (h4.trans h3).trans (le_abs_self _)
      · rw [abs_of_nonpos hy_neg]
        have h1 : -2 * Real.pi * v.im ≤ Real.exp (-2 * Real.pi * v.im) - 1 := by
          linarith [Real.add_one_le_exp (-2 * Real.pi * v.im)]
        have h2 : c₂ * (-v.im) ≤ -2 * Real.pi * v.im := by
          have h3 : c₂ ≤ 2 * Real.pi := by
            dsimp [c₂]; rw [div_le_iff₀ (by positivity [Real.pi_pos])]
            nlinarith [Real.pi_pos]
          nlinarith
        exact (h2.trans h1).trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
    have hterm1 : c₀ ^ 2 * v.im ^ 2 ≤ (1 - Real.exp (-2 * Real.pi * v.im)) ^ 2 := by
      have hc0_c2 : c₀ ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : c₀ * |v.im| ≤ |1 - Real.exp (-2 * Real.pi * v.im)| :=
        (mul_le_mul_of_nonneg_right hc0_c2 (abs_nonneg _)).trans hy_ge
      have h2 := (sq_le_sq₀ (mul_nonneg hc₀_pos.le (abs_nonneg _)) (abs_nonneg _)).mpr h1
      simpa only [mul_pow, sq_abs] using h2
    have hterm2 : c₀ ^ 2 * v.re ^ 2 ≤
        4 * Real.exp (-2 * Real.pi * v.im) * Real.sin (Real.pi * v.re) ^ 2 := by
      have hc0_exp : c₀ ≤ 4 * Real.exp (-Real.pi / 2) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 := (sq_le_sq₀ (mul_nonneg zero_le_two (abs_nonneg _)) (abs_nonneg _)).mpr hsin_ge
      simp only [mul_pow, sq_abs] at h1; norm_num at h1
      have h2 : c₀ ^ 2 ≤ 16 * Real.exp (-Real.pi) := by
        have h3 := (sq_le_sq₀ hc₀_pos.le (by positivity)).mpr hc0_exp
        rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
          show (2 : ℝ) * (-Real.pi / 2) = -Real.pi by ring] at h3; norm_num at h3; exact h3
      calc c₀ ^ 2 * v.re ^ 2 ≤ (16 * Real.exp (-Real.pi)) * v.re ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = 4 * Real.exp (-Real.pi) * (4 * v.re ^ 2) := by ring
        _ ≤ 4 * Real.exp (-2 * Real.pi * v.im) * Real.sin (Real.pi * v.re) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge zero_le_four) h1 (by positivity)
              (by positivity)
    have hnorm_sq : (c₀ * min 1 ‖v‖) ^ 2 ≤ c₀ ^ 2 * (v.re ^ 2 + v.im ^ 2) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc (min 1 ‖v‖) ^ 2 ≤ ‖v‖ ^ 2 :=
            (sq_le_sq₀ (le_min zero_le_one (norm_nonneg v)) (norm_nonneg v)).mpr (min_le_right _ _)
        _ = v.re ^ 2 + v.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    linarith

private lemma tsum_int_eq_tsum_nat_add_neg {f : ℤ → ℝ} (hf : Summable f) :
    ∑' r : ℤ, f r = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n + 1 : ℤ)) := by
  let s : Set ℤ := {r : ℤ | 0 ≤ r}; have hs := (hf.tsum_subtype_add_tsum_subtype_compl s).symm
  let e₁ : ℕ ≃ s := ⟨fun n ↦ ⟨(n : ℤ), by dsimp [s]; exact Nat.cast_nonneg n⟩,
    fun r ↦ r.1.toNat, fun n ↦ Int.toNat_natCast n, fun r ↦ Subtype.ext (Int.toNat_of_nonneg r.2)⟩
  let e₂ : ℕ ≃ (sᶜ : Set ℤ) :=
    ⟨fun n ↦ ⟨-(n + 1 : ℤ), by simp [s]; omega⟩, fun r ↦ (-r.1 - 1).toNat,
      fun n ↦ by dsimp only; rw [show -(-(n + 1 : ℤ)) - 1 = (n : ℤ) by ring]; exact
        Int.toNat_natCast n,
      fun r ↦ Subtype.ext <| by
        have hr : r.1 < 0 := not_le.mp r.2; dsimp only
        have h1 : ((-r.1 - 1).toNat : ℤ) = -r.1 - 1 := Int.toNat_of_nonneg (by omega); omega⟩
  rw [hs, ← e₁.tsum_eq (fun x : s ↦ f x.1), ← e₂.tsum_eq (fun x : (sᶜ : Set ℤ) ↦ f x.1)]; rfl

/-- Summability of `n ↦ exp (-a n² + b n)` on `ℕ` for `0 < a`. -/
lemma summable_exp_neg_quad_nat {a b : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ Real.exp (-a * (n : ℝ) ^ 2 + b * (n : ℝ))) := by
  let N : ℕ := Nat.ceil ((|b| + a) / a)
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (Real.exp_nonneg (-a))
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (Real.exp (|b| * (N : ℝ))))
  rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hbn : b * (n : ℝ) ≤ |b| * (n : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self b)
    (Nat.cast_nonneg n)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, mul_neg, zero_mul, neg_zero]; positivity
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
    have hsq1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by positivity) hn1
    by_cases hn : n ≤ N
    · have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (abs_nonneg b)
      have h2 := mul_le_mul_of_nonneg_left hsq1 ha.le
      linarith [show (n : ℝ) * (-a) = -a * (n : ℝ) by ring]
    · push Not at hn
      have hba : |b| + a ≤ a * (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left (Nat.le_ceil ((|b| + a) / a)) ha.le
        rwa [mul_div_cancel₀ _ ha.ne'] at this
      have hsqN : (N : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hn)) (by positivity)
      have h1 := mul_le_mul_of_nonneg_right hba (Nat.cast_nonneg n)
      have h2 := mul_le_mul_of_nonneg_left hsqN ha.le; have h0 : 0 ≤ |b| * (N : ℝ) := by positivity
      linarith [show (n : ℝ) * (-a) = -a * (n : ℝ) by ring,
        show (|b| + a) * (n : ℝ) = |b| * (n : ℝ) + a * (n : ℝ) by ring,
        show a * (N : ℝ) * (n : ℝ) = a * ((N : ℝ) * (n : ℝ)) by ring]

/-- Uniform bound on shifted bilateral Gaussian-linear series over `ℤ`. -/
lemma exists_uniform_tsum_exp_neg_quad_shift {ε γ L : ℝ}
    (hε : 0 < ε) (hγ : 0 ≤ γ) (hL : 0 < L) :
    ∃ B > 0, ∀ y₀ : ℝ,
      Summable (fun k : ℤ ↦ Real.exp (-ε * (y₀ - L * (k : ℝ)) ^ 2 + γ * |y₀ - L * (k : ℝ)|)) ∧
      (∑' k : ℤ, Real.exp (-ε * (y₀ - L * (k : ℝ)) ^ 2 + γ * |y₀ - L * (k : ℝ)|)) ≤ B := by
  let a : ℝ := (ε / 2) * L ^ 2; let b : ℝ := γ * L; let C₀ : ℝ := Real.exp (ε * L ^ 2 + γ * L)
  have hsum_nat := summable_exp_neg_quad_nat (a := a) (b := b) (by dsimp [a]; positivity)
  have htsum_pos : 0 < ∑' n : ℕ, Real.exp (-a * (n : ℝ) ^ 2 + b * (n : ℝ)) :=
    hsum_nat.tsum_pos (fun _ ↦ Real.exp_nonneg _) 0 (Real.exp_pos _)
  let B : ℝ := 2 * C₀ * ∑' n : ℕ, Real.exp (-a * (n : ℝ) ^ 2 + b * (n : ℝ))
  refine ⟨B, by positivity, fun y₀ ↦ ?_⟩
  let m : ℤ := ⌊y₀ / L⌋; let θ : ℝ := y₀ - L * (m : ℝ)
  have hθ_nn : 0 ≤ θ := by
    dsimp [θ, m]; have := Int.floor_le (y₀ / L); rw [le_div_iff₀ hL] at this; linarith
  have hθ_lt : θ < L := by
    dsimp [θ, m]; have := Int.lt_floor_add_one (y₀ / L); rw [div_lt_iff₀ hL] at this; linarith
  have hshift : ∀ r : ℤ,
      Real.exp (-ε * (y₀ - L * ((r + m : ℤ) : ℝ)) ^ 2 + γ * |y₀ - L * ((r + m : ℤ) : ℝ)|) ≤
        C₀ * Real.exp (-a * (r : ℝ) ^ 2 + b * |(r : ℝ)|) := fun r ↦ by
    dsimp [C₀, a, b]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [show y₀ - L * ((r + m : ℤ) : ℝ) = θ - L * (r : ℝ) by dsimp [θ]; push_cast; ring]
    have habs : |θ - L * (r : ℝ)| ≤ L + L * |(r : ℝ)| :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hθ_nn, abs_mul, abs_of_pos hL]; linarith)
    have hsq : (1 / 2) * (L * (r : ℝ)) ^ 2 ≤ (θ - L * (r : ℝ)) ^ 2 + L ^ 2 := by
      have h1 : 0 ≤ (θ - (1 / 2) * L * (r : ℝ)) ^ 2 := sq_nonneg _
      have h2 : θ ^ 2 ≤ L ^ 2 := by rw [sq, sq]; exact mul_le_mul hθ_lt.le hθ_lt.le hθ_nn hL.le
      linarith [show (θ - (1 / 2) * L * (r : ℝ)) ^ 2 =
        (1 / 2) * (θ - L * (r : ℝ)) ^ 2 + (1 / 2) * θ ^ 2 - (1 / 4) * (L * (r : ℝ)) ^ 2 by ring]
    have h1 := mul_le_mul_of_nonneg_left habs hγ; have h2 := mul_le_mul_of_nonneg_left hsq hε.le
    linarith [show -(ε / 2 * L ^ 2) * (r : ℝ) ^ 2 = -ε * ((1 / 2) * (L * (r : ℝ)) ^ 2) by ring,
      show γ * L * |(r : ℝ)| = γ * (L * |(r : ℝ)|) by ring]
  have hsum_base : Summable (fun r : ℤ ↦ Real.exp (-a * (r : ℝ) ^ 2 + b * |(r : ℝ)|)) :=
    Summable.of_nat_of_neg (by simpa only [Int.cast_natCast, Nat.abs_cast] using hsum_nat)
      (by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq, abs_neg, Nat.abs_cast] using hsum_nat)
  have hsum_r := hsum_base.mul_left C₀
  have htsum_r : (∑' r : ℤ, C₀ * Real.exp (-a * (r : ℝ) ^ 2 + b * |(r : ℝ)|)) ≤ B := by
    rw [tsum_mul_left, tsum_int_eq_tsum_nat_add_neg hsum_base]
    simp only [Int.cast_natCast, Nat.abs_cast, Int.cast_neg, neg_sq, abs_neg]
    have htail : (∑' n : ℕ, Real.exp (-a * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 +
        b * |(((n : ℤ) + 1 : ℤ) : ℝ)|)) ≤
        ∑' n : ℕ, Real.exp (-a * (n : ℝ) ^ 2 + b * (n : ℝ)) := by
      have h1 := hsum_nat.sum_add_tsum_nat_add 1; simp only [Finset.sum_range_one] at h1
      have h0 : 0 < Real.exp (-a * ((0 : ℕ) : ℝ) ^ 2 + b * ((0 : ℕ) : ℝ)) := Real.exp_pos _
      have hcongr : (∑' n : ℕ, Real.exp (-a * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 +
          b * |(((n : ℤ) + 1 : ℤ) : ℝ)|)) =
          ∑' n : ℕ, Real.exp (-a * ((n : ℝ) + 1) ^ 2 + b * ((n : ℝ) + 1)) :=
        tsum_congr fun n ↦ by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
          simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_nonneg hn_nn]
      rw [hcongr]; simp only [Nat.cast_add, Nat.cast_one] at h1; linarith
    have h1 := mul_le_mul_of_nonneg_left htail (by dsimp [C₀]; positivity : 0 ≤ C₀); dsimp [B];
      linarith
  have hsum_shift := Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hshift hsum_r
  refine ⟨(Equiv.addRight m).summable_iff.mp hsum_shift, ?_⟩
  rw [← (Equiv.addRight m).tsum_eq]; exact (Summable.tsum_le_tsum hshift hsum_shift hsum_r).trans
    htsum_r

/-- Pointwise monotonicity of finite real products with nonnegative factors. -/
lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-! ### 2. Cylindrical Weierstrass Product (`L1064`–`L1072`) -/

/-- Nonnegative-index infinite-product perturbation `-exp (2π i (zSeq n - z))`. -/
def cylinderWeierstrassPosTerm (zSeq : ℤ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  -Complex.exp (2 * Real.pi * Complex.I * (zSeq n - z))

/-- Definitional equation for `cylinderWeierstrassPosTerm`. -/
theorem cylinderWeierstrassPosTerm_def (zSeq : ℤ → ℂ) (z : ℂ) (n : ℕ) :
    cylinderWeierstrassPosTerm zSeq z n =
      -Complex.exp (2 * Real.pi * Complex.I * (zSeq n - z)) := by rfl

/-- Negative-index infinite-product perturbation `-exp (2π i (z - zSeq (-(n + 1))))`. -/
def cylinderWeierstrassNegTerm (zSeq : ℤ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  -Complex.exp (2 * Real.pi * Complex.I * (z - zSeq (-(n + 1 : ℤ))))

/-- Definitional equation for `cylinderWeierstrassNegTerm`. -/
theorem cylinderWeierstrassNegTerm_def (zSeq : ℤ → ℂ) (z : ℂ) (n : ℕ) :
    cylinderWeierstrassNegTerm zSeq z n =
      -Complex.exp (2 * Real.pi * Complex.I * (z - zSeq (-(n + 1 : ℤ)))) := by rfl

/-- Cylindrical Weierstrass product
`G(z) = exp ((α / 2) z²) * (∏' n : ℕ, (1 - exp (2π i (zSeq n - z)))) *
  (∏' n : ℕ, (1 - exp (2π i (z - zSeq (-(n + 1 : ℤ))))))` (`L1064`–`L1072`). -/
def cylinderWeierstrassProd (α : ℝ) (zSeq : ℤ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp ((α / 2 : ℂ) * z ^ 2) *
    (∏' n : ℕ, (1 + cylinderWeierstrassPosTerm zSeq z n)) *
    (∏' n : ℕ, (1 + cylinderWeierstrassNegTerm zSeq z n))

/-- Definitional equation for `cylinderWeierstrassProd` in terms of `1 - exp (...)`. -/
theorem cylinderWeierstrassProd_def (α : ℝ) (zSeq : ℤ → ℂ) (z : ℂ) :
    cylinderWeierstrassProd α zSeq z =
      Complex.exp ((α / 2 : ℂ) * z ^ 2) *
        (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq n - z)))) *
        (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (z - zSeq (-(n + 1 : ℤ)))))) := by
  simp only [cylinderWeierstrassProd, cylinderWeierstrassPosTerm, cylinderWeierstrassNegTerm,
    ← sub_eq_add_neg]

/-- Term-based definitional equation for `cylinderWeierstrassProd`. -/
theorem cylinderWeierstrassProd_eq_def (α : ℝ) (zSeq : ℤ → ℂ) (z : ℂ) :
    cylinderWeierstrassProd α zSeq z =
      Complex.exp ((α / 2 : ℂ) * z ^ 2) *
        (∏' n : ℕ, (1 + cylinderWeierstrassPosTerm zSeq z n)) *
        (∏' n : ℕ, (1 + cylinderWeierstrassNegTerm zSeq z n)) := by rfl

/-- Geometric decay upper bound on `‖cylinderWeierstrassPosTerm zSeq z n‖`. -/
lemma norm_cylinderWeierstrassPosTerm_le {α Q : ℝ} {zSeq : ℤ → ℂ}
    (hα : 0 < α) (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q)
    (z : ℂ) (n : ℕ) :
    ‖cylinderWeierstrassPosTerm zSeq z n‖ ≤
      Real.exp (2 * Real.pi * (z.im + Q)) * (Real.exp (-(2 * Real.pi ^ 2 / α))) ^ n := by
  have hdist := (abs_le.mp (hIm n)).1; simp only [Int.cast_natCast] at hdist
  rw [cylinderWeierstrassPosTerm, norm_neg, norm_cexp_two_pi_I_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, sub_im]
  refine Real.exp_le_exp.mpr ?_
  have hrat : 2 * Real.pi * ((Real.pi / α) * (n : ℝ)) = (n : ℝ) * (2 * Real.pi ^ 2 / α) := by
    field_simp [hα.ne']
  have h1 := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * Real.pi); linarith

private lemma norm_cylinderWeierstrassNegTerm_le {α Q : ℝ} {zSeq : ℤ → ℂ}
    (hα : 0 < α) (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q)
    (z : ℂ) (n : ℕ) :
    ‖cylinderWeierstrassNegTerm zSeq z n‖ ≤
      Real.exp (2 * Real.pi * (-z.im + Q)) * (Real.exp (-(2 * Real.pi ^ 2 / α))) ^ n := by
  have hdist := (abs_le.mp (hIm (-(n + 1 : ℤ)))).2
  have hcast : ((-(n + 1 : ℤ) : ℤ) : ℝ) = -((n : ℝ) + 1) := by push_cast; ring
  rw [hcast] at hdist
  rw [cylinderWeierstrassNegTerm, norm_neg, norm_cexp_two_pi_I_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, sub_im]
  refine Real.exp_le_exp.mpr ?_
  have hrat : 2 * Real.pi * ((Real.pi / α) * (n : ℝ)) = (n : ℝ) * (2 * Real.pi ^ 2 / α) := by
    field_simp [hα.ne']
  have h1 := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * Real.pi)
  have h2 : 0 ≤ 2 * Real.pi * (Real.pi / α) := by positivity
  linarith

/-- Summability of `n ↦ ‖cylinderWeierstrassPosTerm zSeq z n‖`. -/
lemma summable_norm_cylinderWeierstrassPosTerm {α Q : ℝ} {zSeq : ℤ → ℂ}
    (hα : 0 < α) (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖cylinderWeierstrassPosTerm zSeq z n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cylinderWeierstrassPosTerm_le hα hIm z)
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr
      (by linarith [div_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) hα]))).mul_left _)

/-- Summability of `n ↦ ‖cylinderWeierstrassNegTerm zSeq z n‖`. -/
lemma summable_norm_cylinderWeierstrassNegTerm {α Q : ℝ} {zSeq : ℤ → ℂ}
    (hα : 0 < α) (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖cylinderWeierstrassNegTerm zSeq z n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cylinderWeierstrassNegTerm_le hα hIm z)
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr
      (by linarith [div_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) hα]))).mul_left _)

/-- Splitting an absolutely convergent infinite product `∏' n, (1 + f n)` at index `N`. -/
lemma tprod_one_add_eq_prod_range_mul_tprod_add {f : ℕ → ℂ}
    (hf : Summable (fun n : ℕ ↦ ‖f n‖)) (N : ℕ) :
    (∏' n : ℕ, (1 + f n)) =
      (∏ n ∈ Finset.range N, (1 + f n)) * (∏' k : ℕ, (1 + f (k + N))) := by
  have hm := multipliable_one_add_of_summable hf
  have hm_add : Multipliable (fun k : ℕ ↦ 1 + f (k + N)) :=
    multipliable_one_add_of_summable (hf.comp_injective (add_left_injective N))
  have h1 : Tendsto (fun M : ℕ ↦
      (∏ n ∈ Finset.range N, (1 + f n)) * ∏ k ∈ Finset.range M, (1 + f (k + N))) atTop
      (𝓝 ((∏ n ∈ Finset.range N, (1 + f n)) * ∏' k : ℕ, (1 + f (k + N)))) :=
    tendsto_const_nhds.mul hm_add.tendsto_prod_tprod_nat
  have h2 : Tendsto (fun M : ℕ ↦ ∏ n ∈ Finset.range (N + M), (1 + f n)) atTop
      (𝓝 (∏' n : ℕ, (1 + f n))) :=
    hm.tendsto_prod_tprod_nat.comp ((tendsto_add_atTop_nat N).congr fun M ↦ Nat.add_comm M N)
  refine tendsto_nhds_unique h2 (h1.congr fun M ↦ ?_)
  rw [Finset.prod_range_add]; simp only [Nat.add_comm N]

private lemma tendstoLocallyUniformly_tprod_one_add_of_dom
    {f : ℕ → ℂ → ℂ} (hf_diff : ∀ n, Differentiable ℂ (f n))
    (hdom : ∀ R : ℝ, ∃ b : ℕ → ℝ, Summable b ∧ ∀ n : ℕ, ∀ z : ℂ, |z.im| ≤ R → ‖f n z‖ ≤ b n) :
    Differentiable ℂ (fun z : ℂ ↦ ∏' n : ℕ, (1 + f n z)) := by
  have hloc : TendstoLocallyUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∏ n ∈ Finset.range N, (1 + f n z))
      (fun z : ℂ ↦ ∏' n : ℕ, (1 + f n z)) atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]; intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    obtain ⟨b, hb_sum, hb_le⟩ := hdom (max R 1)
    have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ (norm_nonneg (f n 0)).trans (hb_le n 0 (by simp))
    have hK_im : ∀ z ∈ K, |z.im| ≤ max R 1 := fun z hz ↦
      (Complex.abs_im_le_norm z).trans ((mem_ball_zero_iff.mp (hR hz)).le.trans (le_max_left R 1))
    let M : ℝ := Real.exp (∑' n : ℕ, b n)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have htail_eq : ∀ N : ℕ, (∑' k : ℕ, b (k + N)) = (∑' n : ℕ, b n) - ∑ n ∈ Finset.range N, b n :=
      fun N ↦ by linarith [hb_sum.sum_add_tsum_nat_add N]
    have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, b (k + N)) atTop (𝓝 0) := by
      simp_rw [htail_eq]
      simpa using (tendsto_const_nhds.sub (hb_sum.hasSum_iff_tendsto_nat.mp hb_sum.hasSum) :
        Tendsto (fun N : ℕ ↦ (∑' n : ℕ, b n) - ∑ n ∈ Finset.range N, b n) atTop
          (𝓝 ((∑' n : ℕ, b n) - ∑' n : ℕ, b n)))
    have hexp_lim :
        Tendsto (fun N : ℕ ↦ M * (Real.exp (∑' k : ℕ, b (k + N)) - 1)) atTop (𝓝 0) := by
      have h0 := ((Real.continuous_exp.tendsto 0).comp htail_lim).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      simp only [Real.exp_zero, sub_self] at h0; simpa using h0.const_mul M
    filter_upwards [hexp_lim.eventually (gt_mem_nhds hε)] with N hN z hz
    have hsum_z : Summable (fun n : ℕ ↦ ‖f n z‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hb_le n z (hK_im z hz)) hb_sum
    rw [dist_comm, dist_eq_norm, tprod_one_add_eq_prod_range_mul_tprod_add hsum_z N,
      show (∏ n ∈ Finset.range N, (1 + f n z)) -
          (∏ n ∈ Finset.range N, (1 + f n z)) * (∏' k : ℕ, (1 + f (k + N) z)) =
        (∏ n ∈ Finset.range N, (1 + f n z)) * (1 - ∏' k : ℕ, (1 + f (k + N) z)) by ring,
      norm_mul, norm_sub_rev]
    have hfin_le : ‖∏ n ∈ Finset.range N, (1 + f n z)‖ ≤ M := calc
      ‖∏ n ∈ Finset.range N, (1 + f n z)‖ ≤ ∏ n ∈ Finset.range N, ‖1 + f n z‖ :=
        Finset.norm_prod_le _ _
      _ ≤ ∏ n ∈ Finset.range N, (1 + ‖f n z‖) :=
        finset_prod_le_prod_nonneg (Finset.range N) (fun _ _ ↦ norm_nonneg _)
          (fun n _ ↦ by simpa using norm_add_le (1 : ℂ) (f n z))
      _ ≤ Real.exp (∑ n ∈ Finset.range N, ‖f n z‖) :=
        Real.prod_one_add_le_exp_sum _ (fun _ ↦ norm_nonneg _)
      _ ≤ M := Real.exp_le_exp.mpr ((Finset.sum_le_sum fun n _ ↦ hb_le n z (hK_im z hz)).trans
          (hb_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ hb_nn _))
    have htail_le : ‖(∏' k : ℕ, (1 + f (k + N) z)) - 1‖ ≤
        Real.exp (∑' k : ℕ, b (k + N)) - 1 :=
      (TauCeti.norm_tprod_one_add_sub_one_le (hsum_z.comp_injective (add_left_injective N))).trans
        (sub_le_sub_right (Real.exp_le_exp.mpr
          (Summable.tsum_le_tsum (fun k ↦ hb_le (k + N) z (hK_im z hz))
            (hsum_z.comp_injective (add_left_injective N))
            (hb_sum.comp_injective (add_left_injective N)))) 1)
    exact (mul_le_mul hfin_le htail_le (norm_nonneg _) (Real.exp_pos _).le).trans_lt hN
  exact differentiableOn_univ.mp (hloc.differentiableOn
    (Eventually.of_forall fun _ ↦ Differentiable.differentiableOn (by fun_prop)) isOpen_univ)

/-- Entirety of `cylinderWeierstrassProd α zSeq` when `IsUniformlyCloseToStripLattice α Q zSeq`
(`L1068`–`L1070`). -/
theorem differentiable_cylinderWeierstrassProd {α Q : ℝ} {zSeq : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice α Q zSeq) :
    Differentiable ℂ (cylinderWeierstrassProd α zSeq) := by
  have hZ' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ; have hα := hZ'.1
  have hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q := fun k ↦ (hZ'.2.2 k).2
  let r : ℝ := Real.exp (-(2 * Real.pi ^ 2 / α))
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr
    (by linarith [div_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) hα])
  have hpos_diff := tendstoLocallyUniformly_tprod_one_add_of_dom
    (fun n ↦ by unfold cylinderWeierstrassPosTerm; fun_prop)
    (fun R ↦ ⟨fun n ↦ Real.exp (2 * Real.pi * (R + Q)) * r ^ n,
      (summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).mul_left _,
      fun n z hz ↦ (norm_cylinderWeierstrassPosTerm_le hα hIm z n).trans <|
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hz).2]) (by positivity)))
          (by positivity)⟩)
  have hneg_diff := tendstoLocallyUniformly_tprod_one_add_of_dom
    (fun n ↦ by unfold cylinderWeierstrassNegTerm; fun_prop)
    (fun R ↦ ⟨fun n ↦ Real.exp (2 * Real.pi * (R + Q)) * r ^ n,
      (summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).mul_left _,
      fun n z hz ↦ (norm_cylinderWeierstrassNegTerm_le hα hIm z n).trans <|
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hz).1]) (by positivity)))
          (by positivity)⟩)
  unfold cylinderWeierstrassProd; fun_prop

/-- Unconditional `(α, 0)`-quasi-periodicity of `cylinderWeierstrassProd α zSeq`. -/
lemma isCylinderQuasiPeriodic_cylinderWeierstrassProd_raw (α : ℝ) (zSeq : ℤ → ℂ) :
    IsCylinderQuasiPeriodic α 0 (cylinderWeierstrassProd α zSeq) := by
  intro z k
  have hpos_per : ∀ n : ℕ,
      cylinderWeierstrassPosTerm zSeq (z + (k : ℂ)) n =
        cylinderWeierstrassPosTerm zSeq z n := fun n ↦ by
    dsimp [cylinderWeierstrassPosTerm]; congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (zSeq n - (z + (k : ℂ))) =
        2 * Real.pi * Complex.I * (zSeq n - z) + (-k : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hneg_per : ∀ n : ℕ,
      cylinderWeierstrassNegTerm zSeq (z + (k : ℂ)) n =
        cylinderWeierstrassNegTerm zSeq z n := fun n ↦ by
    dsimp [cylinderWeierstrassNegTerm]; congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((z + (k : ℂ)) - zSeq (-(n + 1 : ℤ))) =
        2 * Real.pi * Complex.I * (z - zSeq (-(n + 1 : ℤ))) +
          (k : ℤ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [cylinderWeierstrassProd, hpos_per, hneg_per, Complex.ofReal_zero, mul_zero, zero_add]
  rw [show Complex.exp ((α / 2 : ℂ) * (z + (k : ℂ)) ^ 2) =
      Complex.exp ((α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * (k : ℂ)) *
        Complex.exp ((α / 2 : ℂ) * z ^ 2) by rw [← Complex.exp_add]; congr 1; ring]; ring

/-- `(α, 0)`-quasi-periodicity of `cylinderWeierstrassProd α zSeq` (`L1069`–`L1070`). -/
theorem isCylinderQuasiPeriodic_cylinderWeierstrassProd {α Q : ℝ} {zSeq : ℤ → ℂ}
    (_hZ : IsUniformlyCloseToStripLattice α Q zSeq) :
    IsCylinderQuasiPeriodic α 0 (cylinderWeierstrassProd α zSeq) :=
  isCylinderQuasiPeriodic_cylinderWeierstrassProd_raw α zSeq

/-- Exact zero locus `cylinderWeierstrassProd α zSeq z = 0 ↔ z ∈ cylinderLift (Set.range zSeq)`
(`L1064`–`L1072`). -/
theorem cylinderWeierstrassProd_eq_zero_iff {α Q : ℝ} {zSeq : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice α Q zSeq) (z : ℂ) :
    cylinderWeierstrassProd α zSeq z = 0 ↔ z ∈ cylinderLift (Set.range zSeq) := by
  have hZ' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ; have hα := hZ'.1
  have hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / α) * (k : ℝ)| ≤ Q := fun k ↦ (hZ'.2.2 k).2
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpos_zero : ∀ n : ℕ,
      1 + cylinderWeierstrassPosTerm zSeq z n = 0 ↔ ∃ m : ℤ, z = zSeq n + (m : ℂ) := fun n ↦ by
    rw [cylinderWeierstrassPosTerm, ← sub_eq_add_neg, sub_eq_zero, eq_comm (a := (1 : ℂ)),
      Complex.exp_eq_one_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨-m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨-m, by rw [hm]; push_cast; ring⟩⟩
    have hsub : zSeq n - z = (m : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hm)
    push_cast; linear_combination -hsub
  have hneg_zero : ∀ n : ℕ,
      1 + cylinderWeierstrassNegTerm zSeq z n = 0 ↔
        ∃ m : ℤ, z = zSeq (-(n + 1 : ℤ)) + (m : ℂ) := fun n ↦ by
    rw [cylinderWeierstrassNegTerm, ← sub_eq_add_neg, sub_eq_zero, eq_comm (a := (1 : ℂ)),
      Complex.exp_eq_one_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm]; ring⟩⟩
    have hsub : z - zSeq (-(n + 1 : ℤ)) = (m : ℂ) :=
      mul_left_cancel₀ h2piI (by linear_combination hm)
    linear_combination hsub
  rw [mem_cylinderLift_iff]; constructor
  · intro hz0; by_contra hnot; rw [cylinderWeierstrassProd] at hz0
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (tprod_one_add_ne_zero_of_summable (fun n h ↦ by
        obtain ⟨m, rfl⟩ := (hpos_zero n).mp h; exact hnot ⟨zSeq n, Set.mem_range_self _, m, rfl⟩)
        (summable_norm_cylinderWeierstrassPosTerm hα hIm z)))
      (tprod_one_add_ne_zero_of_summable (fun n h ↦ by
        obtain ⟨m, rfl⟩ := (hneg_zero n).mp h
        exact hnot ⟨zSeq (-(n + 1 : ℤ)), Set.mem_range_self _, m, rfl⟩)
        (summable_norm_cylinderWeierstrassNegTerm hα hIm z)) hz0
  · rintro ⟨_, ⟨k, rfl⟩, m, rfl⟩; rw [cylinderWeierstrassProd]
    by_cases hk : 0 ≤ k
    · have hk_eq : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      rw [tprod_of_exists_eq_zero ⟨k.toNat, (hpos_zero k.toNat).mpr ⟨m, by rw [← hk_eq]⟩⟩,
        mul_zero, zero_mul]
    · push Not at hk; let n : ℕ := (-k - 1).toNat
      have hk_eq : k = -(n + 1 : ℤ) := by
        have h1 : (n : ℤ) = -k - 1 := Int.toNat_of_nonneg (by omega); omega
      rw [mul_assoc,
        tprod_of_exists_eq_zero (f := fun j : ℕ ↦ 1 + cylinderWeierstrassNegTerm zSeq _ j)
          ⟨n, (hneg_zero n).mpr ⟨m, by rw [← hk_eq]⟩⟩, mul_zero, mul_zero]

/-- General-`ν` twisted cylindrical Weierstrass product
`G_ν(z) = exp (2 π i ν z) * cylinderWeierstrassProd α zSeq z`, restoring `(α, ν)`-quasi-periodicity
for arbitrary `ν : ℝ` (`L1064`–`L1072`). -/
def cylinderWeierstrassQuasiProd (α ν : ℝ) (zSeq : ℤ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * z) * cylinderWeierstrassProd α zSeq z

theorem cylinderWeierstrassQuasiProd_def (α ν : ℝ) (zSeq : ℤ → ℂ) (z : ℂ) :
    cylinderWeierstrassQuasiProd α ν zSeq z =
      Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * z) * cylinderWeierstrassProd α zSeq z := by
  simp only [cylinderWeierstrassQuasiProd]

@[simp] theorem cylinderWeierstrassQuasiProd_zero (α : ℝ) (zSeq : ℤ → ℂ) (z : ℂ) :
    cylinderWeierstrassQuasiProd α 0 zSeq z = cylinderWeierstrassProd α zSeq z := by
  simp [cylinderWeierstrassQuasiProd]

/-- Entireness of `cylinderWeierstrassQuasiProd α ν zSeq`. -/
theorem differentiable_cylinderWeierstrassQuasiProd {α Q : ℝ} (ν : ℝ) {zSeq : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice α Q zSeq) :
    Differentiable ℂ (cylinderWeierstrassQuasiProd α ν zSeq) := by
  have hdiff := differentiable_cylinderWeierstrassProd hZ
  unfold cylinderWeierstrassQuasiProd; fun_prop

/-- General `(α, ν)`-quasi-periodicity (`\eqref{funct-equa}`) of
`cylinderWeierstrassQuasiProd α ν zSeq`. -/
theorem isCylinderQuasiPeriodic_cylinderWeierstrassQuasiProd (α ν : ℝ) (zSeq : ℤ → ℂ) :
    IsCylinderQuasiPeriodic α ν (cylinderWeierstrassQuasiProd α ν zSeq) := by
  intro z k
  have hG0 := isCylinderQuasiPeriodic_cylinderWeierstrassProd_raw α zSeq z k
  simp only [Complex.ofReal_zero, mul_zero, zero_add] at hG0
  dsimp only [cylinderWeierstrassQuasiProd]
  rw [hG0, show Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (z + (k : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * z) by
      rw [← Complex.exp_add]; congr 1; ring]
  rw [show Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) +
        (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * (k : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ)) *
        Complex.exp ((α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * (k : ℂ)) by
      rw [← Complex.exp_add]; congr 1; ring]
  ring

/-- Exact zero locus `cylinderWeierstrassQuasiProd α ν zSeq z = 0 ↔ z ∈ cylinderLift (range zSeq)`.
-/
theorem cylinderWeierstrassQuasiProd_eq_zero_iff {α Q : ℝ} (ν : ℝ) {zSeq : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice α Q zSeq) (z : ℂ) :
    cylinderWeierstrassQuasiProd α ν zSeq z = 0 ↔ z ∈ cylinderLift (Set.range zSeq) := by
  rw [cylinderWeierstrassQuasiProd_def, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
  exact cylinderWeierstrassProd_eq_zero_iff hZ z

/-- Derivative of `cylinderWeierstrassQuasiProd α ν zSeq` at a node `zSeq k`. -/
theorem deriv_cylinderWeierstrassQuasiProd_at_node {α Q : ℝ} (ν : ℝ) {zSeq : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice α Q zSeq) (k : ℤ) :
    deriv (cylinderWeierstrassQuasiProd α ν zSeq) (zSeq k) =
      Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * zSeq k) *
        deriv (cylinderWeierstrassProd α zSeq) (zSeq k) := by
  have hG_diff := differentiable_cylinderWeierstrassProd hZ (zSeq k)
  have hG0 : cylinderWeierstrassProd α zSeq (zSeq k) = 0 :=
    (cylinderWeierstrassProd_eq_zero_iff hZ (zSeq k)).mpr
      (mem_cylinderLift_iff.mpr ⟨zSeq k, Set.mem_range_self k, 0, by simp⟩)
  have hd_lin : HasDerivAt (fun z : ℂ ↦ 2 * Real.pi * Complex.I * (ν : ℂ) * z)
      (2 * Real.pi * Complex.I * (ν : ℂ)) (zSeq k) := by
    simpa using (hasDerivAt_id (zSeq k)).const_mul (2 * Real.pi * Complex.I * (ν : ℂ))
  have hd_exp : HasDerivAt (fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * z))
      (Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * zSeq k) *
        (2 * Real.pi * Complex.I * (ν : ℂ))) (zSeq k) :=
    (Complex.hasDerivAt_exp _).comp (zSeq k) hd_lin
  have hprod := hd_exp.mul hG_diff.hasDerivAt
  have hfun : cylinderWeierstrassQuasiProd α ν zSeq =
      (fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * z)) *
        cylinderWeierstrassProd α zSeq := funext (cylinderWeierstrassQuasiProd_def α ν zSeq)
  rw [hfun]
  refine hprod.deriv.trans ?_
  rw [hG0, mul_zero, zero_add]

/-- **Source erratum counterexample (`L1069`–`L1070` of `arXiv:2412.21094v2`)**: the untwisted
Weierstrass product `cylinderWeierstrassProd α zSeq` fails `\eqref{funct-equa}` whenever `ν ∉ ℤ`
(and in particular fails for `α = 1`, `ν = 1 / 2`, `zSeq k = 1 / 2 + i π k`). -/
theorem not_isCylinderQuasiPeriodic_cylinderWeierstrassProd_of_not_int {α Q ν : ℝ} {zSeq : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice α Q zSeq) (hν : ν ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ¬ IsCylinderQuasiPeriodic α ν (cylinderWeierstrassProd α zSeq) := by
  intro hqp
  obtain ⟨z, hz⟩ : ∃ z : ℂ, cylinderWeierstrassProd α zSeq z ≠ 0 := by
    let X : Set ℝ := ⋃ k : ℤ, Set.range (fun m : ℤ ↦ (zSeq k).re + (m : ℝ))
    have hX_vol : volume X = 0 :=
      (Set.countable_iUnion fun _ ↦ Set.countable_range _).measure_zero volume
    have hx_ne : (Set.univ \ X).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have h1 : (volume (Set.univ : Set ℝ)) = 0 := le_antisymm
        ((measure_mono hempty).trans hX_vol.le) zero_le
      simp at h1
    obtain ⟨x, _, hx_not⟩ := hx_ne
    refine ⟨(x : ℂ), fun h0 ↦ ?_⟩
    obtain ⟨_, ⟨k, rfl⟩, m, heq⟩ :=
      mem_cylinderLift_iff.mp ((cylinderWeierstrassProd_eq_zero_iff hZ (x : ℂ)).mp h0)
    have hre := congrArg Complex.re heq
    simp only [ofReal_re, add_re, intCast_re] at hre
    exact hx_not (Set.mem_iUnion.mpr ⟨k, ⟨m, hre.symm⟩⟩)
  have h1 := hqp z 1
  have h0 := isCylinderQuasiPeriodic_cylinderWeierstrassProd_raw α zSeq z 1
  simp only [Int.cast_one, mul_one, one_pow, Complex.ofReal_zero, mul_zero, zero_add] at h1 h0
  have hL : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ν : ℂ) + (α / 2 : ℂ) + (α : ℂ) * z) =
      Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ)) *
        Complex.exp ((α / 2 : ℂ) + (α : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h0, hL, mul_assoc] at h1
  have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ)) = 1 := by
    have h1' : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ν : ℂ)) *
        (Complex.exp ((α / 2 : ℂ) + (α : ℂ) * z) * cylinderWeierstrassProd α zSeq z) =
        1 * (Complex.exp ((α / 2 : ℂ) + (α : ℂ) * z) * cylinderWeierstrassProd α zSeq z) := by
      rw [one_mul]; exact h1.symm
    exact mul_right_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) hz) h1'
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hν_eq : (ν : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hm)
  exact hν ⟨m, by exact_mod_cast hν_eq.symm⟩

end Papers.arxiv_2412_21094
