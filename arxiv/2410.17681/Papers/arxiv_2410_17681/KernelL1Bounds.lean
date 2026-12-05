module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17681.ModifiedFejerDefs

import Papers.arxiv_2410_17681.BesselRemainder
import Papers.arxiv_2410_17681.BesselZeros
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform `L^1([0, 1])` Bounds for Modified Bessel--Fejér Kernels

Uniform `L^1([0, 1])` bounds for the modified Bessel--Fejér kernels `K_M^α`, `K_M^{α,e}`, and
`K_M^{α,o}` (`0 ≤ α < 1 / 2` with weights `√x` and `x ^ (α + 1)`, and `α = 1 / 2` with weight
`x`) from Acosta Babb, *A partial converse to the Riemann--Lebesgue lemma for Bessel--Fourier
series of order zero* (`arXiv:2410.17681v1`), proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_17681.exists_integral_abs_sqrt_mul_besselFejerKernel_le`
* `Papers.arxiv_2410_17681.exists_integral_abs_sqrt_mul_besselFejerKernelEven_le`
* `Papers.arxiv_2410_17681.exists_integral_abs_sqrt_mul_besselFejerKernelOdd_le`
* `Papers.arxiv_2410_17681.exists_integral_abs_rpow_mul_besselFejerKernel_le_of_sqrt`
* `Papers.arxiv_2410_17681.exists_integral_abs_rpow_mul_besselFejerKernelEven_le`
* `Papers.arxiv_2410_17681.exists_integral_abs_rpow_mul_besselFejerKernelOdd_le`
* `Papers.arxiv_2410_17681.exists_integral_abs_mul_besselFejerKernel_one_half_le`
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Real
open scoped Topology Real

namespace Papers.arxiv_2410_17681

/-! ### 1. Exponential sums and Abel summation -/

private lemma sum_Ico_sub_succ (a b : ℕ) (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.Ico a b, (g m - g (m + 1)) = g a - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring

private lemma norm_sum_Icc_cexp_le (a b : ℕ) (θ : ℝ) (hsin : sin (θ / 2) ≠ 0) :
    ‖∑ k ∈ Finset.Icc a b, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ ≤
      min ((b + 1 - a : ℕ) : ℝ) (1 / |sin (θ / 2)|) := by
  refine le_min ?_ ?_
  · refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ k ∈ Finset.Icc a b,
        ‖Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ = 1 := fun k _ ↦ by
      rw [show Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  · by_cases hab : a ≤ b
    · set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hz_norm : ‖z‖ = 1 := by
        dsimp only [z]; rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
        exact Complex.norm_exp_ofReal_mul_I θ
      have hsum_eq : ∑ k ∈ Finset.Icc a b, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
          z ^ a * ∑ j ∈ Finset.range (b + 1 - a), z ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - a)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega))
          (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun j hj ↦ by
            rw [Finset.mem_range] at hj
            exact ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk; dsimp only [z]
            rw [← pow_add, show a + (k - a) = k by omega, ← Complex.exp_nat_mul]
            congr 1; ring)
      have hmul_sub : (z - 1) *
          ∑ k ∈ Finset.Icc a b, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
          z ^ (b + 1) - z ^ a := by
        rw [hsum_eq, show (z - 1) * (z ^ a * ∑ j ∈ Finset.range (b + 1 - a), z ^ j) =
          z ^ a * ((∑ j ∈ Finset.range (b + 1 - a), z ^ j) * (z - 1)) by ring,
          geom_sum_mul, mul_sub, mul_one, ← pow_add, show a + (b + 1 - a) = b + 1 by omega]
      have hz1 : ‖z - 1‖ = 2 * |sin (θ / 2)| := by
        set w : ℂ := Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
        have hw_norm : ‖w‖ = 1 := by
          dsimp only [w]
          rw [show Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I by ring]
          exact Complex.norm_exp_ofReal_mul_I (θ / 2)
        have hfac : z - 1 = w * (w - w⁻¹) := by
          rw [show z = w * w by dsimp [z, w]; rw [← Complex.exp_add]; congr 1; push_cast; ring,
            mul_sub, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
        have hw_diff : w - w⁻¹ = 2 * (sin (θ / 2) : ℂ) * Complex.I := by
          dsimp only [w]
          rw [← Complex.exp_neg,
            show Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I by ring,
            show -(((θ / 2 : ℝ) : ℂ) * Complex.I) =
              ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, cos_neg, sin_neg]
          push_cast; ring
        rw [hfac, norm_mul, hw_norm, one_mul, hw_diff, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have hprod : (2 * |sin (θ / 2)|) *
          ‖∑ k ∈ Finset.Icc a b, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ ≤ 2 := by
        rw [← hz1, ← norm_mul, hmul_sub]
        exact (norm_sub_le _ _).trans (by
          rw [norm_pow, norm_pow, hz_norm, one_pow, one_pow]; norm_num)
      exact (le_div_iff₀' (abs_pos.mpr hsin)).mpr (by linarith)
    · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, norm_zero]; positivity

private lemma sum_Icc_mul_abel (a b : ℕ) (hab : a ≤ b) (w : ℕ → ℝ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc a b, (w m : ℂ) * f m =
      (∑ m ∈ Finset.Ico a b, ((w m - w (m + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc a m, f k) +
        (w b : ℂ) * ∑ k ∈ Finset.Icc a b, f k := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hab,
      Finset.sum_Icc_succ_top (by omega)]
    push_cast; ring

private lemma norm_sum_Icc_mul_cexp_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (w : ℕ → ℝ)
    (θ : ℝ) (hsin : sin (θ / 2) ≠ 0) :
    ‖∑ m ∈ Finset.Icc a b, (w m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ≤
      (∑ m ∈ Finset.Ico a b, |w m - w (m + 1)| * min (m : ℝ) (1 / |sin (θ / 2)|)) +
        |w b| * min (b : ℝ) (1 / |sin (θ / 2)|) := by
  rw [sum_Icc_mul_abel a b hab w (fun k ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sum_Icc_cexp_le a m θ hsin).trans (min_le_min
      (by exact_mod_cast (by have := (Finset.mem_Ico.mp hm).1; omega : m + 1 - a ≤ m))
      le_rfl)) (abs_nonneg _)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_sum_Icc_cexp_le a b θ hsin).trans
      (min_le_min (by exact_mod_cast (by omega : b + 1 - a ≤ b)) le_rfl)) (abs_nonneg _)

private lemma norm_sum_Icc_mul_cexp_le_of_antitone {a b : ℕ} (hab : a ≤ b) (w : ℕ → ℝ)
    (hw_anti : ∀ m ∈ Finset.Ico a b, w (m + 1) ≤ w m) (hw_nn : 0 ≤ w b)
    (θ : ℝ) (hsin : sin (θ / 2) ≠ 0) :
    ‖∑ m ∈ Finset.Icc a b, (w m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ≤
      w a / |sin (θ / 2)| := by
  rw [sum_Icc_mul_abel a b hab w (fun k ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))]
  have hD : ∀ k : ℕ, ‖∑ j ∈ Finset.Icc a k, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ ≤
      1 / |sin (θ / 2)| := fun k ↦ (norm_sum_Icc_cexp_le a k θ hsin).trans (min_le_right _ _)
  have h1 : ‖∑ m ∈ Finset.Ico a b, ((w m - w (m + 1) : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc a m, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ ≤
      (∑ m ∈ Finset.Ico a b, (w m - w (m + 1))) / |sin (θ / 2)| := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_div]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hw_anti m hm))]
    exact (mul_le_mul_of_nonneg_left (hD m) (sub_nonneg.mpr (hw_anti m hm))).trans_eq
      (mul_one_div _ _)
  have h2 : ‖(w b : ℂ) * ∑ k ∈ Finset.Icc a b, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ ≤
      w b / |sin (θ / 2)| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
    exact (mul_le_mul_of_nonneg_left (hD b) hw_nn).trans_eq (mul_one_div _ _)
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [sum_Ico_sub_succ a b hab w, ← add_div, sub_add_cancel]

private lemma sum_Icc_mul_cexp_shift (a b : ℕ) (w : ℕ → ℝ) (θ φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) *
        ∑ m ∈ Finset.Icc a b, (w m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      ∑ m ∈ Finset.Icc a b, (w m : ℂ) *
        (((cos ((m : ℝ) * θ + φ) : ℝ) : ℂ) + ((sin ((m : ℝ) * θ + φ) : ℝ) : ℂ) * Complex.I) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_left_comm, ← Complex.exp_add,
    show Complex.I * (φ : ℂ) + Complex.I * (m : ℂ) * (θ : ℂ) =
      (((m : ℝ) * θ + φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]

private lemma abs_sum_Icc_mul_cos_le (a b : ℕ) (w : ℕ → ℝ) (θ φ : ℝ) :
    |∑ m ∈ Finset.Icc a b, w m * cos ((m : ℝ) * θ + φ)| ≤
      ‖∑ m ∈ Finset.Icc a b, (w m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ := by
  have hre : (Complex.exp (Complex.I * (φ : ℂ)) *
      ∑ m ∈ Finset.Icc a b, (w m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).re =
      ∑ m ∈ Finset.Icc a b, w m * cos ((m : ℝ) * θ + φ) := by
    rw [sum_Icc_mul_cexp_shift, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [← hre]; exact (Complex.abs_re_le_norm _).trans_eq <| by
    rw [norm_mul, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma abs_sum_Icc_mul_sin_le (a b : ℕ) (w : ℕ → ℝ) (θ φ : ℝ) :
    |∑ m ∈ Finset.Icc a b, w m * sin ((m : ℝ) * θ + φ)| ≤
      ‖∑ m ∈ Finset.Icc a b, (w m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ := by
  have him : (Complex.exp (Complex.I * (φ : ℂ)) *
      ∑ m ∈ Finset.Icc a b, (w m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).im =
      ∑ m ∈ Finset.Icc a b, w m * sin ((m : ℝ) * θ + φ) := by
    rw [sum_Icc_mul_cexp_shift, Complex.im_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      simp [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [← him]; exact (Complex.abs_im_le_norm _).trans_eq <| by
    rw [norm_mul, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### 2. Power sums and Dirichlet-kernel `min` integrals -/

private lemma sum_Icc_rpow_neg_le_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-q) ≤ (1 / (1 - q)) * (M : ℝ) ^ (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hstep : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (-q) ≤
      (1 / (1 - q)) * ((m : ℝ) ^ (1 - q) - ((m - 1 : ℕ) : ℝ) ^ (1 - q)) := fun m hm ↦ by
    have hm1_nn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by positivity
    have hlt : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m - 1 < m)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ (1 - q))
      (fun t : ℝ ↦ (1 - q) * t ^ (-q)) hlt
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr h1q.le) fun t ht ↦
        ((hasDerivAt_id' t).rpow_const (p := 1 - q)
          (Or.inl (lt_of_le_of_lt hm1_nn ht.1).ne')).congr_deriv
          (by rw [one_mul, show (1 - q) - 1 = -q by ring])
    rw [show (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub hm]; simp, div_one] at hslope
    calc (m : ℝ) ^ (-q) ≤ c ^ (-q) :=
          rpow_le_rpow_of_nonpos (lt_of_le_of_lt hm1_nn hc.1) hc.2.le (by linarith)
      _ = (1 / (1 - q)) * ((1 - q) * c ^ (-q)) := by field_simp [h1q.ne']
      _ = (1 / (1 - q)) * ((m : ℝ) ^ (1 - q) - ((m - 1 : ℕ) : ℝ) ^ (1 - q)) := by rw [hslope]
  have htele : ∑ m ∈ Finset.Icc 1 M,
      ((m : ℝ) ^ (1 - q) - ((m - 1 : ℕ) : ℝ) ^ (1 - q)) = (M : ℝ) ^ (1 - q) := by
    induction M with
    | zero => simp [zero_rpow h1q.ne']
    | succ M ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
  exact (Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_Icc.mp hm).1).trans_eq
    (by rw [← Finset.mul_sum, htele])

private lemma sum_Icc_rpow_neg_add_one_le {q : ℝ} (hq0 : 0 < q) (a b : ℕ) (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Icc (a + 1) b, (m : ℝ) ^ (-(q + 1)) ≤ (1 / q) * (a : ℝ) ^ (-q) := by
  have hstep : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ^ (-(q + 1)) ≤
      (1 / q) * (((m - 1 : ℕ) : ℝ) ^ (-q) - (m : ℝ) ^ (-q)) := fun m hm ↦ by
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hlt : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m - 1 < m)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ (-q))
      (fun t : ℝ ↦ -q * t ^ (-(q + 1))) hlt
      (continuousOn_id.rpow_const fun _ ht ↦
        Or.inl (lt_of_lt_of_le hm1_pos ht.1).ne') fun t ht ↦
        ((hasDerivAt_id' t).rpow_const (p := -q)
          (Or.inl (hm1_pos.trans ht.1).ne')).congr_deriv
          (by rw [one_mul, show -q - 1 = -(q + 1) by ring])
    rw [show (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega)]; simp,
      div_one] at hslope
    calc (m : ℝ) ^ (-(q + 1)) ≤ c ^ (-(q + 1)) :=
          rpow_le_rpow_of_nonpos (hm1_pos.trans hc.1) hc.2.le (by linarith)
      _ = (1 / q) * (-(-q * c ^ (-(q + 1)))) := by field_simp [hq0.ne']
      _ = (1 / q) * (((m - 1 : ℕ) : ℝ) ^ (-q) - (m : ℝ) ^ (-q)) := by rw [hslope]; ring
  by_cases hab : a + 1 ≤ b
  · have htele : ∑ m ∈ Finset.Icc (a + 1) b,
        (((m - 1 : ℕ) : ℝ) ^ (-q) - (m : ℝ) ^ (-q)) = (a : ℝ) ^ (-q) - (b : ℝ) ^ (-q) := by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hab ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
    calc ∑ m ∈ Finset.Icc (a + 1) b, (m : ℝ) ^ (-(q + 1))
        ≤ (1 / q) * ((a : ℝ) ^ (-q) - (b : ℝ) ^ (-q)) :=
          (Finset.sum_le_sum fun m hm ↦
            hstep m (by have := (Finset.mem_Icc.mp hm).1; omega)).trans_eq
            (by rw [← Finset.mul_sum, htele])
      _ ≤ (1 / q) * (a : ℝ) ^ (-q) := by
          gcongr; linarith [rpow_nonneg (by positivity : (0 : ℝ) ≤ b) (-q)]
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]; positivity

private lemma sum_Icc_rpow_neg_add_one_from_one_le {q : ℝ} (hq0 : 0 < q) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(q + 1)) ≤ 1 + 1 / q := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]; positivity
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, one_rpow]
    have hrest := sum_Icc_rpow_neg_add_one_le hq0 1 M le_rfl
    rw [Nat.cast_one, one_rpow, mul_one] at hrest; linarith

private lemma one_add_log_le_rpow {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 1 ≤ m) :
    1 + Real.log m ≤ (1 + 1 / δ) * (m : ℝ) ^ δ := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog : Real.log m ≤ (1 / δ) * (m : ℝ) ^ δ := by
    have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos hm_pos δ)
    rw [log_rpow hm_pos] at h1
    exact ((le_div_iff₀' hδ).mpr (by linarith)).trans_eq (by ring)
  nlinarith [one_le_rpow hm1 hδ.le]

private lemma integrableOn_Ioo_rpow {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦ x ^ p) (Ioo 0 1) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hp)).congr_set_ae
    Ioo_ae_eq_Ioc

private lemma setIntegral_Ioo_rpow {p : ℝ} (hp : -1 < p) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ p = 1 / (p + 1) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hp), one_rpow, zero_rpow (by linarith), sub_zero]

private lemma sin_pi_mul_half_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ sin (π * x / 2) := by
  have h := mul_le_sin (x := π * x / 2) (by positivity) (by nlinarith [pi_pos])
  linarith [show 2 / π * (π * x / 2) = x by field_simp [pi_pos.ne']]

private lemma sin_pi_mul_ge_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ sin (π * x) := by
  have h := mul_le_sin (x := π * x) (by positivity) (by nlinarith [pi_pos])
  linarith [show 2 / π * (π * x) = 2 * x by field_simp [pi_pos.ne']]

private lemma integrableOn_min_inv_abs_sin (s m : ℕ) (hs : s = 1 ∨ s = 2) :
    IntegrableOn (fun x : ℝ ↦ min (m : ℝ) (1 / |sin ((s : ℝ) * π * x / 2)|)) (Ioo 0 1) := by
  have hsin_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < sin ((s : ℝ) * π * x / 2) := fun x hx ↦ by
    have hx0 := hx.1; have hx1 := hx.2
    rcases hs with rfl | rfl
    · simp only [Nat.cast_one, one_mul]
      exact sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
    · simp only [Nat.cast_ofNat, show (2 : ℝ) * π * x / 2 = π * x by ring]
      exact sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have hcont : ContinuousOn (fun x : ℝ ↦ min (m : ℝ) (1 / |sin ((s : ℝ) * π * x / 2)|))
      (Ioo 0 1) :=
    ContinuousOn.inf continuousOn_const (ContinuousOn.div continuousOn_const
      (continuous_abs.comp (continuous_sin.comp (by fun_prop))).continuousOn
      fun x hx ↦ abs_ne_zero.mpr (hsin_pos x hx).ne')
  refine (integrableOn_const (C := (m : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
  rw [Real.norm_of_nonneg (le_min (by positivity) (by positivity))]; exact min_le_left _ _

private lemma setIntegral_min_inv_abs_sin_le (s m : ℕ) (hs : s = 1 ∨ s = 2) (hm : 1 ≤ m) :
    ∫ x in Ioo (0 : ℝ) 1, min (m : ℝ) (1 / |sin ((s : ℝ) * π * x / 2)|) ≤ 1 + Real.log m := by
  let f : ℝ → ℝ := fun x ↦ min (m : ℝ) (1 / |sin ((s : ℝ) * π * x / 2)|)
  have hf_int_Ioc : IntegrableOn f (Ioc 0 1) :=
    (integrableOn_min_inv_abs_sin s m hs).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hf_ii : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable f volume a b :=
    fun {a b} ha hab hb ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hf_int_Ioc.mono_set (Ioc_subset_Ioc ha hb))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  change ∫ x in Ioo (0 : ℝ) 1, f x ≤ 1 + Real.log m
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rcases hs with rfl | rfl
  · have h_m_le : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_ii le_rfl (by positivity) h_m_le) (hf_ii (by positivity) h_m_le le_rfl)
    have h1 : ∫ x in (0 : ℝ)..(1 / (m : ℝ)), f x ≤ 1 :=
      (intervalIntegral.integral_mono_on (g := fun _ ↦ (m : ℝ)) (by positivity)
        (hf_ii le_rfl (by positivity) h_m_le) intervalIntegrable_const
        fun _ _ ↦ min_le_left _ _).trans_eq
        (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          div_mul_cancel₀ _ hm_pos.ne'])
    have h2 : ∫ x in (1 / (m : ℝ))..1, f x ≤ Real.log m := by
      have hinv_ii : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume (1 / (m : ℝ)) 1 :=
        (ContinuousOn.inv₀ continuousOn_id fun x hx ↦ by
          rw [Set.uIcc_of_le h_m_le] at hx; dsimp only [id_eq] at *
          linarith [hx.1, show (0 : ℝ) < 1 / m by positivity]).intervalIntegrable
      refine (intervalIntegral.integral_mono_on h_m_le
        (hf_ii (by positivity) h_m_le le_rfl) hinv_ii fun x hx ↦ ?_).trans_eq ?_
      · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
        refine (min_le_right _ _).trans ?_; simp only [Nat.cast_one, one_mul]
        exact (one_div_le_one_div_of_le hx0
          ((sin_pi_mul_half_ge hx0.le hx.2).trans (le_abs_self _))).trans_eq (one_div _)
      · rw [integral_inv_of_pos (by positivity) one_pos, one_div_one_div]
    linarith
  · have h2m_le : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    have hsplit0 := intervalIntegral.integral_add_adjacent_intervals
      (hf_ii (a := 0) (b := 1 / 2) le_rfl (by norm_num) (by norm_num))
      (hf_ii (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl)
    have hsymm : ∫ x in (1 / 2 : ℝ)..1, f x = ∫ x in (0 : ℝ)..(1 / 2), f x := by
      have h := intervalIntegral.integral_comp_sub_left f 1 (a := 1 / 2) (b := 1)
      rw [show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at h
      rw [← h]; refine intervalIntegral.integral_congr fun x _ ↦ ?_; dsimp only [f]
      rw [show sin ((2 : ℕ) * π * x / 2) = sin ((2 : ℕ) * π * (1 - x) / 2) by
        simp only [Nat.cast_ofNat, show (2 : ℝ) * π * x / 2 = π * x by ring,
          show (2 : ℝ) * π * (1 - x) / 2 = π - π * x by ring, sin_pi_sub]]
    have hsplitL := intervalIntegral.integral_add_adjacent_intervals
      (hf_ii le_rfl (by positivity) (h2m_le.trans (by norm_num)))
      (hf_ii (by positivity) h2m_le (by norm_num))
    have hA : ∫ x in (0 : ℝ)..(1 / (2 * (m : ℝ))), f x ≤ 1 / 2 :=
      (intervalIntegral.integral_mono_on (g := fun _ ↦ (m : ℝ)) (by positivity)
        (hf_ii le_rfl (by positivity) (h2m_le.trans (by norm_num))) intervalIntegrable_const
        fun _ _ ↦ min_le_left _ _).trans_eq
        (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hm_pos.ne'])
    have hB : ∫ x in (1 / (2 * (m : ℝ)))..(1 / 2), f x ≤ (1 / 2) * Real.log m := by
      have hinv_ii : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) * x⁻¹) volume
          (1 / (2 * (m : ℝ))) (1 / 2) :=
        ((ContinuousOn.inv₀ continuousOn_id fun x hx ↦ by
          rw [Set.uIcc_of_le h2m_le] at hx; dsimp only [id_eq] at *
          linarith [hx.1, show (0 : ℝ) < 1 / (2 * m) by positivity]).const_mul _).intervalIntegrable
      refine (intervalIntegral.integral_mono_on h2m_le
        (hf_ii (by positivity) h2m_le (by norm_num)) hinv_ii fun x hx ↦ ?_).trans_eq ?_
      · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
        refine (min_le_right _ _).trans ?_
        simp only [Nat.cast_ofNat, show (2 : ℝ) * π * x / 2 = π * x by ring]
        exact (one_div_le_one_div_of_le (by positivity)
          ((sin_pi_mul_ge_two_mul hx0.le hx.2).trans (le_abs_self _))).trans_eq (by ring)
      · rw [intervalIntegral.integral_const_mul,
          integral_inv_of_pos (by positivity) (by norm_num)]
        congr 1; field_simp [hm_pos.ne']
    linarith

/-! ### 3. Shared low-frequency and tail-remainder bounds -/

private lemma cesaro_weight_mem_Icc {M m : ℕ} (hmM : m ≤ M) :
    0 ≤ 1 - (m : ℝ) / ((M : ℝ) + 1) ∧ 1 - (m : ℝ) / ((M : ℝ) + 1) ≤ 1 := by
  have hmM' : (m : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hmM.trans (Nat.le_succ M)
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr hmM'),
    by linarith [show 0 ≤ (m : ℝ) / ((M : ℝ) + 1) by positivity]⟩

private lemma abs_small_freq_sum_le (s c : ℕ) {α Cj : ℝ} (hα0 : 0 ≤ α) (hCj_pos : 0 < Cj)
    (hCj : ∀ k, 1 ≤ k → besselJZero k ≤ Cj * k) (M N : ℕ) {x : ℝ}
    (hN1 : 1 ≤ N) (hN_le : (N : ℝ) ≤ 1 / x) :
    |∑ m ∈ Finset.Icc 1 (min M N),
      (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
        besselJ 0 (besselJZero (s * m + c) * x)| ≤ Cj ^ α * (1 / x) ^ (α + 1) := by
  have hsum : |∑ m ∈ Finset.Icc 1 (min M N), (1 - (m : ℝ) / ((M : ℝ) + 1)) *
      (besselJZero m) ^ α * besselJ 0 (besselJZero (s * m + c) * x)| ≤
      Cj ^ α * (N : ℝ) ^ (α + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.Icc 1 (min M N), |(1 - (m : ℝ) / ((M : ℝ) + 1)) *
          (besselJZero m) ^ α * besselJ 0 (besselJZero (s * m + c) * x)|
        ≤ ∑ _ ∈ Finset.Icc 1 (min M N), Cj ^ α * (N : ℝ) ^ α :=
          Finset.sum_le_sum fun m hm ↦ by
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have ht := cesaro_weight_mem_Icc ((Finset.mem_Icc.mp hm).2.trans (min_le_left _ _))
            have hmN : (m : ℝ) ≤ N := by
              exact_mod_cast (Finset.mem_Icc.mp hm).2.trans (min_le_right _ _)
            have hjm := besselJZero_pos hm1
            rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (rpow_nonneg hjm.le _)]
            exact (mul_le_of_le_one_right (mul_nonneg ht.1 (rpow_nonneg hjm.le _))
              (by simpa using abs_besselJ_natCast_le_one 0 _)).trans <|
              (mul_le_of_le_one_left (rpow_nonneg hjm.le _) ht.2).trans <|
              (rpow_le_rpow hjm.le ((hCj m hm1).trans
                (mul_le_mul_of_nonneg_left hmN hCj_pos.le)) hα0).trans_eq
                (mul_rpow hCj_pos.le (by positivity))
      _ ≤ (N : ℝ) * (Cj ^ α * (N : ℝ) ^ α) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          gcongr; exact_mod_cast (by omega : min M N + 1 - 1 ≤ N)
      _ = Cj ^ α * (N : ℝ) ^ (α + 1) := by
          rw [rpow_add (by exact_mod_cast hN1), rpow_one]; ring
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) hN_le (by linarith)) (by positivity))

private lemma abs_tail_rpow_sum_le (s c : ℕ) (hs1 : 1 ≤ s) {α p CR Cj : ℝ}
    (hα0 : 0 ≤ α) (hp : α + 1 < p) (hCR : 0 ≤ CR) (hCj_pos : 0 < Cj)
    (hCj : ∀ k, 1 ≤ k → besselJZero k ≤ Cj * k)
    (M N : ℕ) {x : ℝ} (hx0 : 0 < x) (hN1 : 1 ≤ N)
    {R : ℕ → ℝ}
    (hR : ∀ m ∈ Finset.Icc (N + 1) M, |R m| ≤ CR * (besselJZero (s * m + c) * x) ^ (-p)) :
    |∑ m ∈ Finset.Icc (N + 1) M,
      (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α * R m| ≤
      Cj ^ α * CR * x ^ (-p) * (1 / (p - α - 1)) * (N : ℝ) ^ (-(p - α - 1)) := by
  set q : ℝ := p - α - 1
  have hq0 : 0 < q := by dsimp [q]; linarith
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∑ m ∈ Finset.Icc (N + 1) M,
        |(1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α * R m| ≤
      ∑ m ∈ Finset.Icc (N + 1) M, Cj ^ α * CR * x ^ (-p) * (m : ℝ) ^ (-(q + 1)) :=
    Finset.sum_le_sum fun m hm ↦ by
      have hmN : N + 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have ht := cesaro_weight_mem_Icc (Finset.mem_Icc.mp hm).2
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hjm := besselJZero_pos hm1
      have hr_ge : (m : ℝ) * x ≤ besselJZero (s * m + c) * x :=
        mul_le_mul_of_nonneg_right (lt_of_le_of_lt
          (by exact_mod_cast (by nlinarith : m ≤ s * m + c))
          (natCast_lt_besselJZero (by nlinarith))).le hx0.le
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (rpow_nonneg hjm.le _)]
      have h1 : (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α ≤ Cj ^ α * (m : ℝ) ^ α :=
        (mul_le_of_le_one_left (rpow_nonneg hjm.le _) ht.2).trans <|
          (rpow_le_rpow hjm.le (hCj m hm1) hα0).trans_eq (mul_rpow hCj_pos.le hm_pos.le)
      have h2 : |R m| ≤ CR * (m : ℝ) ^ (-p) * x ^ (-p) :=
        (hR m hm).trans <| (mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_nonpos (by positivity) hr_ge (by linarith)) hCR).trans_eq
          (by rw [mul_rpow hm_pos.le hx0.le]; ring)
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq
        (by rw [show -(q + 1) = α + (-p) by dsimp [q]; ring, rpow_add hm_pos]; ring)
  refine hterm.trans ?_; rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_add_one_le hq0 N M hN1)
    (by positivity)).trans_eq (by ring)

/-! ### 4. Unified `0 ≤ α < 1 / 2` kernel `L^1` bounds -/

private def shiftedFejerKernel (s c : ℕ) (α : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  if M = 0 then 1
  else ∑ m ∈ Finset.Icc 1 M,
    (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
      besselJ 0 (besselJZero (s * m + c) * x)

private lemma continuous_shiftedFejerKernel (s c : ℕ) (α : ℝ) (M : ℕ) :
    Continuous (shiftedFejerKernel s c α M) := by
  by_cases hM : M = 0
  · subst hM
    exact (continuous_const (y := (1 : ℝ))).congr fun _ ↦ by
      simp only [shiftedFejerKernel, ↓reduceIte]
  · have hfun : shiftedFejerKernel s c α M = fun x ↦ ∑ m ∈ Finset.Icc 1 M,
        ((1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α) *
          besselJ 0 (besselJZero (s * m + c) * x) := by
      ext x; simp [shiftedFejerKernel, hM, mul_assoc]
    rw [hfun]
    have h0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
    have hterm : ∀ m ∈ Finset.Icc 1 M, Continuous (fun x : ℝ ↦
        ((1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α) *
          besselJ 0 (besselJZero (s * m + c) * x)) := fun m _ ↦
      continuous_const.mul (h0.comp (continuous_const.mul continuous_id))
    fun_prop

private lemma split_Icc_filter_le {M N : ℕ} (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 M, f m =
      (∑ m ∈ Finset.Icc 1 (min M N), f m) + ∑ m ∈ Finset.Icc (N + 1) M, f m := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (· ≤ N)]
  congr 1 <;> refine Finset.sum_congr ?_ fun _ _ ↦ rfl <;>
    (ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)

private lemma exists_shifted_abel_weight_bound (s c : ℕ) (hs : s = 1 ∨ s = 2)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M →
      let w : ℕ → ℝ := fun m ↦
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α / √(besselJZero (s * m + c))
      (∑ m ∈ Finset.Ico 1 M, |w m - w (m + 1)| * (1 + Real.log m)) +
        |w M| * (1 + Real.log M) ≤ C := by
  obtain ⟨Cj, hCj_pos, hCj⟩ := besselJZero_le_mul
  obtain ⟨Cg, hCg_pos, hCg⟩ := exists_besselJZero_succ_sub_sub_pi_le
  set δ : ℝ := (1 / 2 - α) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hgap1 : ∀ k : ℕ, 1 ≤ k → besselJZero (k + 1) - besselJZero k ≤ π + Cg := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
    linarith [(abs_le.mp (hCg k hk)).2, div_le_self hCg_pos.le hk1]
  have hCu_pos : 0 < Cj ^ α := rpow_pos_of_pos hCj_pos α
  set K_gap : ℝ := (π + Cg) * (1 + Cj ^ α)
  set C : ℝ := Cj ^ α * (1 + 1 / δ) / (1 - δ) + (K_gap + Cj ^ α) * (1 + 1 / δ) ^ 2
  refine ⟨C, by positivity, fun M hM ↦ ?_⟩
  dsimp only
  set u : ℕ → ℝ := fun m ↦ (besselJZero m) ^ α / √(besselJZero (s * m + c))
  set w : ℕ → ℝ := fun m ↦ (1 - (m : ℝ) / ((M : ℝ) + 1)) * u m
  have hw_eq : ∀ m : ℕ, (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α /
      √(besselJZero (s * m + c)) = w m := fun m ↦ by dsimp [w, u]; ring
  simp_rw [hw_eq]
  have hs1 : 1 ≤ s := by rcases hs with rfl | rfl <;> omega
  have hu_bound : ∀ m : ℕ, 1 ≤ m → 0 ≤ u m ∧ u m ≤ Cj ^ α * (m : ℝ) ^ (α - 1 / 2) :=
    fun m hm ↦ by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hjm_pos : 0 < besselJZero m := besselJZero_pos hm
      have hjsm_gt : (m : ℝ) < besselJZero (s * m + c) :=
        lt_of_le_of_lt (by exact_mod_cast (by nlinarith : m ≤ s * m + c))
          (natCast_lt_besselJZero (by nlinarith))
      have hnum : (besselJZero m) ^ α ≤ Cj ^ α * (m : ℝ) ^ α :=
        (rpow_le_rpow hjm_pos.le (hCj m hm) hα0).trans_eq (mul_rpow hCj_pos.le hm_pos.le)
      refine ⟨div_nonneg (rpow_nonneg hjm_pos.le _) (sqrt_nonneg _), ?_⟩
      exact (div_le_div₀ (by positivity) hnum (sqrt_pos.mpr hm_pos)
        (sqrt_le_sqrt hjsm_gt.le)).trans_eq (by rw [sqrt_eq_rpow, mul_div_assoc, ← rpow_sub hm_pos])
  have hu_diff : ∀ m : ℕ, 1 ≤ m → |u m - u (m + 1)| ≤ K_gap * (m : ℝ) ^ (α - 3 / 2) :=
    fun m hm ↦ by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hjm_pos : 0 < besselJZero m := besselJZero_pos hm
      have hjmp_gt : besselJZero m < besselJZero (m + 1) :=
        strictMono_besselJZero (Nat.lt_succ_self m)
      have hj_sm_gt : (m : ℝ) < besselJZero (s * m + c) :=
        lt_of_le_of_lt (by exact_mod_cast (by nlinarith : m ≤ s * m + c))
          (natCast_lt_besselJZero (by nlinarith))
      have hj_smp_gt : (m : ℝ) < besselJZero (s * (m + 1) + c) :=
        lt_of_le_of_lt (by exact_mod_cast (by nlinarith : m ≤ s * (m + 1) + c))
          (natCast_lt_besselJZero (by nlinarith))
      have h_pow_diff : |(besselJZero m) ^ α - (besselJZero (m + 1)) ^ α| ≤
          (π + Cg) * (m : ℝ) ^ (α - 1) := by
        rcases eq_or_lt_of_le hα0 with rfl | hα_pos
        · simp only [rpow_zero, sub_self, abs_zero]; positivity
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ α)
            (fun t : ℝ ↦ α * t ^ (α - 1)) hjmp_gt
            (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0) fun t ht ↦
              ((hasDerivAt_id' t).rpow_const (p := α)
                (Or.inl (hjm_pos.trans ht.1).ne')).congr_deriv (by ring)
          have hξ_gt : (m : ℝ) < ξ := (natCast_lt_besselJZero hm).trans hξ.1
          have hξ_pos : 0 < ξ := hm_pos.trans hξ_gt
          have hsub_pos : 0 < besselJZero (m + 1) - besselJZero m := sub_pos.mpr hjmp_gt
          have heq : (besselJZero (m + 1)) ^ α - (besselJZero m) ^ α =
              α * ξ ^ (α - 1) * (besselJZero (m + 1) - besselJZero m) := by
            rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
          have hdiff_nn : 0 ≤ (besselJZero (m + 1)) ^ α - (besselJZero m) ^ α :=
            sub_nonneg.mpr (rpow_le_rpow hjm_pos.le hjmp_gt.le hα0)
          have hfactor : α * ξ ^ (α - 1) ≤ (m : ℝ) ^ (α - 1) := by
            have hξ_rpow : ξ ^ (α - 1) ≤ (m : ℝ) ^ (α - 1) :=
              rpow_le_rpow_of_nonpos hm_pos hξ_gt.le (by linarith)
            nlinarith [rpow_nonneg hξ_pos.le (α - 1)]
          rw [abs_sub_comm, abs_of_nonneg hdiff_nn, heq, mul_comm (π + Cg)]
          exact mul_le_mul hfactor (hgap1 m hm) hsub_pos.le (rpow_nonneg hm_pos.le _)
      set a := besselJZero (s * m + c); set b := besselJZero (s * (m + 1) + c)
      have ha_pos : 0 < a := besselJZero_pos (by nlinarith)
      have hab : a < b := strictMono_besselJZero (by nlinarith)
      have hb_pos : 0 < b := ha_pos.trans hab
      have hgap_s : b - a ≤ 2 * (π + Cg) := by
        dsimp only [a, b]
        rcases hs with rfl | rfl
        · have h1 := hgap1 (m + c) (by omega)
          rw [show 1 * (m + 1) + c = m + c + 1 by ring, show 1 * m + c = m + c by ring]
          linarith [show 0 < π + Cg by positivity]
        · have h1 := hgap1 (2 * m + c) (by omega)
          have h2 := hgap1 (2 * m + c + 1) (by omega)
          rw [show 2 * (m + 1) + c = 2 * m + c + 1 + 1 by ring]; linarith
      have hsqrt_diff : 1 / √a - 1 / √b = (b - a) / (√a * √b * (√a + √b)) := by
        have hsa : √a ≠ 0 := (sqrt_pos.mpr ha_pos).ne'
        have hsb : √b ≠ 0 := (sqrt_pos.mpr hb_pos).ne'
        have hsab : √a + √b ≠ 0 := by positivity
        field_simp [hsa, hsb, hsab]
        calc (√b - √a) * (√a + √b) = √b ^ 2 - √a ^ 2 := by ring
          _ = b - a := by rw [sq_sqrt hb_pos.le, sq_sqrt ha_pos.le]
      have hden_ge : 2 * (m : ℝ) ^ (3 / 2 : ℝ) ≤ √a * √b * (√a + √b) := by
        have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * √(m : ℝ) := by
          rw [sqrt_eq_rpow]; nth_rw 2 [← rpow_one (m : ℝ)]; rw [← rpow_add hm_pos]; norm_num
        calc 2 * (m : ℝ) ^ (3 / 2 : ℝ) = (√(m : ℝ) * √(m : ℝ)) * (2 * √(m : ℝ)) := by
              rw [hm32, mul_comm (2 : ℝ), mul_assoc, mul_self_sqrt hm_pos.le]; ring
          _ ≤ √a * √b * (√a + √b) :=
              mul_le_mul (mul_le_mul (sqrt_le_sqrt hj_sm_gt.le) (sqrt_le_sqrt hj_smp_gt.le)
                (sqrt_nonneg _) (sqrt_nonneg _))
                (by linarith [sqrt_le_sqrt hj_sm_gt.le, sqrt_le_sqrt hj_smp_gt.le])
                (by positivity) (by positivity)
      have hinv_diff : |1 / √a - 1 / √b| ≤ (π + Cg) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hnn : 0 ≤ 1 / √a - 1 / √b := by
          rw [hsqrt_diff]; exact div_nonneg (sub_nonneg.mpr hab.le) (by positivity)
        rw [abs_of_nonneg hnn, hsqrt_diff]
        exact (div_le_div₀ (by positivity) hgap_s (by positivity) hden_ge).trans_eq
          (by rw [rpow_neg hm_pos.le, div_eq_mul_inv]; ring)
      have hjm_pow : (besselJZero m) ^ α ≤ Cj ^ α * (m : ℝ) ^ α :=
        (rpow_le_rpow hjm_pos.le (hCj m hm) hα0).trans_eq (mul_rpow hCj_pos.le hm_pos.le)
      have hA : |(besselJZero m) ^ α - (besselJZero (m + 1)) ^ α| / √b ≤
          (π + Cg) * (m : ℝ) ^ (α - 3 / 2) :=
        (div_le_div₀ (by positivity) h_pow_diff (sqrt_pos.mpr hm_pos)
          (sqrt_le_sqrt hj_smp_gt.le)).trans_eq
          (by rw [sqrt_eq_rpow, mul_div_assoc, ← rpow_sub hm_pos]; ring_nf)
      have hB : (besselJZero m) ^ α * |1 / √a - 1 / √b| ≤
          Cj ^ α * (π + Cg) * (m : ℝ) ^ (α - 3 / 2) :=
        (mul_le_mul hjm_pow hinv_diff (abs_nonneg _) (by positivity)).trans_eq
          (by rw [show α - 3 / 2 = α + -(3 / 2 : ℝ) by ring, rpow_add hm_pos]; ring)
      rw [show u m - u (m + 1) = ((besselJZero m) ^ α - (besselJZero (m + 1)) ^ α) / √b +
        (besselJZero m) ^ α * (1 / √a - 1 / √b) by dsimp only [u, a, b]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (sqrt_pos.mpr hb_pos), abs_mul,
        abs_of_nonneg (rpow_nonneg hjm_pos.le α)]
      linarith [show K_gap * (m : ℝ) ^ (α - 3 / 2) =
        (π + Cg) * (m : ℝ) ^ (α - 3 / 2) + Cj ^ α * (π + Cg) * (m : ℝ) ^ (α - 3 / 2) by
          dsimp only [K_gap]; ring]
  have hw_diff : ∀ m ∈ Finset.Ico 1 M, |w m - w (m + 1)| * (1 + Real.log m) ≤
      (1 / ((M : ℝ) + 1)) * (Cj ^ α * (1 + 1 / δ) * (m : ℝ) ^ (-δ)) +
        K_gap * (1 + 1 / δ) * (m : ℝ) ^ (-(δ + 1)) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1; have hmM : m < M := (Finset.mem_Ico.mp hm).2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have ht := cesaro_weight_mem_Icc (by omega : m + 1 ≤ M)
    have h_abs : |w m - w (m + 1)| ≤ (1 / ((M : ℝ) + 1)) * (Cj ^ α * (m : ℝ) ^ (α - 1 / 2)) +
        K_gap * (m : ℝ) ^ (α - 3 / 2) := by
      rw [show w m - w (m + 1) = (1 / ((M : ℝ) + 1)) * u m +
        (1 - ((m + 1 : ℕ) : ℝ) / ((M : ℝ) + 1)) * (u m - u (m + 1)) by
          dsimp only [w]; push_cast; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (hu_bound m hm1).1]
        exact mul_le_mul_of_nonneg_left (hu_bound m hm1).2 (by positivity)
      · rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_left (hu_diff m hm1) ht.1).trans
          (mul_le_of_le_one_left (by positivity) ht.2)
    have hlog_nn : 0 ≤ 1 + Real.log m := by
      linarith [log_nonneg (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
    refine (mul_le_mul h_abs (one_add_log_le_rpow hδ0 hm1) hlog_nn (by positivity)).trans_eq ?_
    have e1 : (m : ℝ) ^ (α - 1 / 2) * (m : ℝ) ^ δ = (m : ℝ) ^ (-δ) := by
      rw [← rpow_add hm_pos]; congr 1; dsimp [δ]; ring
    have e2 : (m : ℝ) ^ (α - 3 / 2) * (m : ℝ) ^ δ = (m : ℝ) ^ (-(δ + 1)) := by
      rw [← rpow_add hm_pos]; congr 1; dsimp [δ]; ring
    linear_combination (1 / ((M : ℝ) + 1)) * Cj ^ α * (1 + 1 / δ) * e1 +
      K_gap * (1 + 1 / δ) * e2
  have hwM_bound : |w M| * (1 + Real.log M) ≤ Cj ^ α * (1 + 1 / δ) ^ 2 := by
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
    have h1M : 1 - (M : ℝ) / ((M : ℝ) + 1) = 1 / ((M : ℝ) + 1) := by
      field_simp [(by positivity : (M : ℝ) + 1 ≠ 0)]; ring
    have hwM_le : |w M| ≤ Cj ^ α * (M : ℝ) ^ (α - 3 / 2) := by
      rw [abs_of_nonneg (by
        dsimp [w]; rw [h1M]; exact mul_nonneg (by positivity) (hu_bound M hM).1)]
      dsimp [w]; rw [h1M]
      exact (mul_le_mul (b := (M : ℝ)⁻¹) (by rw [one_div]; exact inv_anti₀ hM_pos (by linarith))
        (hu_bound M hM).2 (hu_bound M hM).1 (by positivity)).trans_eq
        (by rw [← rpow_neg_one (M : ℝ), mul_left_comm, ← rpow_add hM_pos]; ring_nf)
    have hlog_nn : 0 ≤ 1 + Real.log M := by
      linarith [log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ M)]
    have h1 : |w M| * (1 + Real.log M) ≤ Cj ^ α * (1 + 1 / δ) * (M : ℝ) ^ (-(δ + 1)) :=
      (mul_le_mul hwM_le (one_add_log_le_rpow hδ0 hM) hlog_nn (by positivity)).trans_eq
        (by rw [show Cj ^ α * (M : ℝ) ^ (α - 3 / 2) * ((1 + 1 / δ) * (M : ℝ) ^ δ) =
              Cj ^ α * (1 + 1 / δ) * ((M : ℝ) ^ (α - 3 / 2) * (M : ℝ) ^ δ) by ring,
            ← rpow_add hM_pos]; congr 2; dsimp [δ]; ring)
    exact h1.trans <| (mul_le_of_le_one_right (by positivity)
      (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM) (by linarith))).trans
      (by nlinarith [show 0 ≤ 1 / δ by positivity, show 0 ≤ Cj ^ α * (1 + 1 / δ) by positivity])
  have hS1 : (1 / ((M : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-δ) ≤ 1 / (1 - δ) := by
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
    calc (1 / ((M : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-δ)
        ≤ (M : ℝ)⁻¹ * ((1 / (1 - δ)) * (M : ℝ) ^ (1 - δ)) :=
          mul_le_mul (by rw [one_div]; exact inv_anti₀ hM_pos (by linarith))
            (sum_Icc_rpow_neg_le_of_lt_one hδ0 hδ1 M)
            (Finset.sum_nonneg fun _ _ ↦ rpow_nonneg (by positivity) _) (by positivity)
      _ = (1 / (1 - δ)) * (M : ℝ) ^ (-δ) := by
          rw [← rpow_neg_one (M : ℝ), mul_left_comm, ← rpow_add hM_pos]; ring_nf
      _ ≤ 1 / (1 - δ) := mul_le_of_le_one_right (by positivity)
          (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM) (by linarith))
  have hS_sub : ∑ m ∈ Finset.Ico 1 M, |w m - w (m + 1)| * (1 + Real.log m) ≤
      Cj ^ α * (1 + 1 / δ) / (1 - δ) + K_gap * (1 + 1 / δ) ^ 2 := by
    have hsum_le : ∑ m ∈ Finset.Ico 1 M, |w m - w (m + 1)| * (1 + Real.log m) ≤
        Cj ^ α * (1 + 1 / δ) * ((1 / ((M : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-δ)) +
          K_gap * (1 + 1 / δ) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(δ + 1)) :=
      ((Finset.sum_le_sum hw_diff).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
          fun _ _ _ ↦ by positivity)).trans_eq (by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; ring)
    have h1 := mul_le_mul_of_nonneg_left hS1 (by positivity : 0 ≤ Cj ^ α * (1 + 1 / δ))
    have h2 := mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_add_one_from_one_le hδ0 M)
      (by positivity : 0 ≤ K_gap * (1 + 1 / δ))
    linarith [show Cj ^ α * (1 + 1 / δ) / (1 - δ) = Cj ^ α * (1 + 1 / δ) * (1 / (1 - δ)) by ring,
      show K_gap * (1 + 1 / δ) ^ 2 = K_gap * (1 + 1 / δ) * (1 + 1 / δ) by ring]
  dsimp only [C]; linarith

private lemma exists_integral_abs_sqrt_mul_shiftedFejerKernel_le (s c : ℕ) (hs : s = 1 ∨ s = 2)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |√x * shiftedFejerKernel s c α M x| ≤ C := by
  obtain ⟨Cj, hCj_pos, hCj⟩ := besselJZero_le_mul
  obtain ⟨CR, hCR_pos, hCR⟩ := exists_abs_besselJRemainder0_le_rpow
  obtain ⟨Ce, hCe_pos, hCe⟩ := exists_besselJZero_sub_linear_le
  obtain ⟨Cabel, hCabel_pos, hCabel⟩ := exists_shifted_abel_weight_bound s c hs hα0 hα1
  set q : ℝ := 1 / 2 - α
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hs1 : 1 ≤ s := by rcases hs with rfl | rfl <;> omega
  set C_pow : ℝ := Cj ^ α + Cj ^ α * CR * (1 / q) * 2 ^ q
  set C_ph : ℝ := √(2 / π) * (Cj ^ α * Ce * (1 + 1 / q))
  set C_tot : ℝ := max 1 (C_pow / q + C_ph + √(2 / π) * Cabel)
  refine ⟨C_tot, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun M ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine (intervalIntegral.integral_mono_on (g := fun _ ↦ (1 : ℝ)) zero_le_one
      ((continuous_sqrt.mul (continuous_shiftedFejerKernel s c α 0)).abs.intervalIntegrable 0 1)
      intervalIntegrable_const fun x hx ↦ ?_).trans (by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; exact le_max_left _ _)
    change |√x * shiftedFejerKernel s c α 0 x| ≤ 1
    simp only [shiftedFejerKernel, ↓reduceIte, mul_one, abs_of_nonneg (sqrt_nonneg _)]
    exact (sqrt_le_sqrt hx.2).trans_eq sqrt_one
  let D : ℕ → ℝ → ℝ := fun m x ↦ min (m : ℝ) (1 / |sin ((s : ℝ) * π * x / 2)|)
  let w : ℕ → ℝ := fun m ↦
    (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α / √(besselJZero (s * m + c))
  let G : ℝ → ℝ := fun x ↦ (C_pow * x ^ (-(α + 1 / 2)) + C_ph) +
    √(2 / π) * ((∑ m ∈ Finset.Ico 1 M, |w m - w (m + 1)| * D m x) + |w M| * D M x)
  have hpoint : ∀ x ∈ Ioo (0 : ℝ) 1, |√x * shiftedFejerKernel s c α M x| ≤ G x := fun x hx ↦ by
    have hx0 := hx.1; have hx1 := hx.2
    set N : ℕ := Nat.floor (1 / x)
    have hN1 : 1 ≤ N := Nat.floor_pos.mpr ((one_lt_div hx0).mpr hx1).le
    have hN_le : (N : ℝ) ≤ 1 / x := Nat.floor_le (by positivity)
    have hN_gt : 1 / x < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / x)
    have h2N : 1 / (2 * x) < (N : ℝ) := by
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      rw [show 1 / (2 * x) = (1 / x) / 2 by ring]; linarith
    have hpart1 : |√x * ∑ m ∈ Finset.Icc 1 (min M N), (1 - (m : ℝ) / ((M : ℝ) + 1)) *
        (besselJZero m) ^ α * besselJ 0 (besselJZero (s * m + c) * x)| ≤
        Cj ^ α * x ^ (-(α + 1 / 2)) := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg x)]
      exact (mul_le_mul_of_nonneg_left
        (abs_small_freq_sum_le s c hα0 hCj_pos hCj M N hN1 hN_le) (sqrt_nonneg x)).trans_eq
        (by rw [mul_left_comm, sqrt_eq_rpow, one_div x, inv_rpow hx0.le (α + 1),
          ← rpow_neg hx0.le, ← rpow_add hx0]; congr 2; ring)
    have hrem : |√x * ∑ m ∈ Finset.Icc (N + 1) M, (1 - (m : ℝ) / ((M : ℝ) + 1)) *
        (besselJZero m) ^ α * besselJRemainder0 (besselJZero (s * m + c) * x)| ≤
        Cj ^ α * CR * (1 / q) * 2 ^ q * x ^ (-(α + 1 / 2)) := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg x)]
      have htail := abs_tail_rpow_sum_le s c hs1 hα0 (p := 3 / 2) (by linarith) hCR_pos.le
        hCj_pos hCj M N hx0 hN1 (R := fun m ↦ besselJRemainder0 (besselJZero (s * m + c) * x))
        fun m hm ↦ by
          have hmN : (N : ℝ) + 1 ≤ (m : ℝ) := by
            have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by omega : N + 1 ≤ m)
          have hm_sm : (m : ℝ) ≤ ((s * m + c : ℕ) : ℝ) := by
            have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by nlinarith : m ≤ s * m + c)
          exact hCR _ (((div_lt_iff₀ hx0).mp (lt_of_lt_of_le hN_gt hmN)).le.trans
            (mul_le_mul_of_nonneg_right
              (hm_sm.trans_lt (natCast_lt_besselJZero (by
                have := (Finset.mem_Icc.mp hm).1; nlinarith))).le hx0.le))
      rw [show (3 / 2 : ℝ) - α - 1 = q by simp only [q]; ring] at htail
      have hNq : (N : ℝ) ^ (-q) ≤ 2 ^ q * x ^ q :=
        (rpow_le_rpow_of_nonpos (by positivity) h2N.le (by linarith)).trans_eq
          (by rw [one_div, inv_rpow (by positivity), ← rpow_neg (by positivity), neg_neg,
            ← mul_rpow two_pos.le hx0.le])
      refine (mul_le_mul_of_nonneg_left
        (htail.trans (mul_le_mul_of_nonneg_left hNq (by positivity))) (sqrt_nonneg x)).trans_eq ?_
      have hx_c : √x * x ^ (-(3 / 2 : ℝ)) * x ^ q = x ^ (-(α + 1 / 2)) := by
        rw [sqrt_eq_rpow, ← rpow_add hx0, ← rpow_add hx0]; congr 1; simp only [q]; ring
      rw [show √x * (Cj ^ α * CR * x ^ (-(3 / 2 : ℝ)) * (1 / q) * (2 ^ q * x ^ q)) =
        Cj ^ α * CR * (1 / q) * 2 ^ q * (√x * x ^ (-(3 / 2 : ℝ)) * x ^ q) by ring, hx_c]
    set θ : ℝ := (s : ℝ) * π * x; set φ : ℝ := ((c : ℝ) * π - π / 4) * x - π / 4
    let ε : ℕ → ℝ := fun m ↦ besselJZero (s * m + c) - (((s * m + c : ℕ) : ℝ) * π - π / 4)
    have hphase_err : |√(2 / π) * ∑ m ∈ Finset.Icc (N + 1) M,
        w m * (cos ((m : ℝ) * θ + φ + ε m * x) - cos ((m : ℝ) * θ + φ))| ≤ C_ph := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
      have hsub_ph : ∑ m ∈ Finset.Icc (N + 1) M, Cj ^ α * Ce * (m : ℝ) ^ (-(q + 1)) ≤
          ∑ m ∈ Finset.Icc 1 M, Cj ^ α * Ce * (m : ℝ) ^ (-(q + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (Nat.le_add_left 1 N) le_rfl)
          fun _ _ _ ↦ by positivity
      refine (abs_sum_le_sum_abs _ _).trans <| ((Finset.sum_le_sum fun m hm ↦ ?_).trans
        hsub_ph).trans <| by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_add_one_from_one_le hq0 M) (by positivity)
      have hm1 : 1 ≤ m := Nat.le_trans (Nat.le_add_left 1 N) (Finset.mem_Icc.mp hm).1
      have ht := cesaro_weight_mem_Icc (Finset.mem_Icc.mp hm).2
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hjm := besselJZero_pos hm1
      have hsm_le : (m : ℝ) ≤ ((s * m + c : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : m ≤ s * m + c)
      have hw_le : |w m| ≤ Cj ^ α * (m : ℝ) ^ (α - 1 / 2) := by
        simp only [w]
        rw [abs_of_nonneg (div_nonneg (mul_nonneg ht.1 (rpow_nonneg hjm.le _)) (sqrt_nonneg _))]
        have hnum : (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α ≤
            Cj ^ α * (m : ℝ) ^ α :=
          (mul_le_of_le_one_left (rpow_nonneg hjm.le _) ht.2).trans <|
            (rpow_le_rpow hjm.le (hCj m hm1) hα0).trans_eq (mul_rpow hCj_pos.le hm_pos.le)
        exact (div_le_div₀ (by positivity) hnum (sqrt_pos.mpr hm_pos)
          (sqrt_le_sqrt (hsm_le.trans_lt (natCast_lt_besselJZero (by nlinarith))).le)).trans_eq
          (by rw [sqrt_eq_rpow, mul_div_assoc, ← rpow_sub hm_pos])
      have hcos_err : |cos ((m : ℝ) * θ + φ + ε m * x) - cos ((m : ℝ) * θ + φ)| ≤
          Ce / (m : ℝ) := by
        refine (abs_cos_sub_cos_le _ _).trans ?_; rw [add_sub_cancel_left, abs_mul, abs_of_pos hx0]
        exact (mul_le_of_le_one_right (abs_nonneg _) hx1.le).trans ((hCe (s * m + c)
          (by nlinarith)).trans (div_le_div_of_nonneg_left hCe_pos.le hm_pos hsm_le))
      rw [abs_mul]; exact (mul_le_mul hw_le hcos_err (abs_nonneg _) (by positivity)).trans_eq <| by
        rw [div_eq_mul_inv (a := Ce), ← rpow_neg_one (m : ℝ),
          show Cj ^ α * (m : ℝ) ^ (α - 1 / 2) * (Ce * (m : ℝ) ^ (-1 : ℝ)) =
            Cj ^ α * Ce * ((m : ℝ) ^ (α - 1 / 2) * (m : ℝ) ^ (-1 : ℝ)) by ring,
          ← rpow_add hm_pos]; congr 1; simp only [q]; ring
    have hsin_ne : sin (θ / 2) ≠ 0 := by
      dsimp only [θ]; rcases hs with rfl | rfl
      · exact (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
      · simp only [Nat.cast_ofNat, show (2 : ℝ) * π * x / 2 = π * x by ring]
        exact (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
    have hmain : |√(2 / π) * ∑ m ∈ Finset.Icc (N + 1) M, w m * cos ((m : ℝ) * θ + φ)| ≤
        √(2 / π) * ((∑ m ∈ Finset.Ico 1 M, |w m - w (m + 1)| * D m x) + |w M| * D M x) := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
      by_cases hNM : N + 1 ≤ M
      · exact ((abs_sum_Icc_mul_cos_le (N + 1) M w θ φ).trans
          (norm_sum_Icc_mul_cexp_le (by omega) hNM w θ hsin_ne)).trans <|
          add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico (by omega) le_rfl) fun _ _ _ ↦ by positivity) le_rfl
      · rw [Finset.Icc_eq_empty hNM, Finset.sum_empty, abs_zero]
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    set T1 := √x * ∑ m ∈ Finset.Icc 1 (min M N), (1 - (m : ℝ) / ((M : ℝ) + 1)) *
      (besselJZero m) ^ α * besselJ 0 (besselJZero (s * m + c) * x)
    set T2 := √(2 / π) * ∑ m ∈ Finset.Icc (N + 1) M, w m * cos ((m : ℝ) * θ + φ)
    set T3 := √(2 / π) * ∑ m ∈ Finset.Icc (N + 1) M,
      w m * (cos ((m : ℝ) * θ + φ + ε m * x) - cos ((m : ℝ) * θ + φ))
    set T4 := √x * ∑ m ∈ Finset.Icc (N + 1) M, (1 - (m : ℝ) / ((M : ℝ) + 1)) *
      (besselJZero m) ^ α * besselJRemainder0 (besselJZero (s * m + c) * x)
    have hker_eq : √x * shiftedFejerKernel s c α M x = T1 + T2 + T3 + T4 := by
      dsimp only [T1, T2, T3, T4]
      simp only [shiftedFejerKernel, hM.ne', ↓reduceIte]
      rw [split_Icc_filter_le (N := N), mul_add]
      have htail_eq : √x * ∑ m ∈ Finset.Icc (N + 1) M,
            (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ α *
              besselJ 0 (besselJZero (s * m + c) * x) =
          (√(2 / π) * ∑ m ∈ Finset.Icc (N + 1) M, w m * cos ((m : ℝ) * θ + φ)) +
          (√(2 / π) * ∑ m ∈ Finset.Icc (N + 1) M,
            w m * (cos ((m : ℝ) * θ + φ + ε m * x) - cos ((m : ℝ) * θ + φ))) +
          (√x * ∑ m ∈ Finset.Icc (N + 1) M, (1 - (m : ℝ) / ((M : ℝ) + 1)) *
            (besselJZero m) ^ α * besselJRemainder0 (besselJZero (s * m + c) * x)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hjsm : 0 < besselJZero (s * m + c) :=
          besselJZero_pos (by have := (Finset.mem_Icc.mp hm).1; nlinarith)
        rw [besselJ_zero_eq_cos_add_remainder,
          show besselJZero (s * m + c) * x - π / 4 = (m : ℝ) * θ + φ + ε m * x by
            dsimp only [θ, φ, ε]; push_cast; ring, sqrt_mul hjsm.le]
        dsimp only [w]; field_simp [(sqrt_pos.mpr hx0).ne', (sqrt_pos.mpr hjsm).ne']; ring
      rw [htail_eq]; ring
    rw [hker_eq]; dsimp only [G, C_pow]
    linarith [abs_add_le (T1 + T2 + T3) T4, abs_add_le (T1 + T2) T3, abs_add_le T1 T2]
  have hLHS_int : IntegrableOn (fun x : ℝ ↦ |√x * shiftedFejerKernel s c α M x|) (Ioo 0 1) :=
    ((continuous_sqrt.mul (continuous_shiftedFejerKernel s c α M)).abs.continuousOn.integrableOn_Icc
      ).mono_set Ioo_subset_Icc_self
  have hpow_int : IntegrableOn (fun x : ℝ ↦ C_pow * x ^ (-(α + 1 / 2))) (Ioo 0 1) :=
    (integrableOn_Ioo_rpow (by linarith)).const_mul C_pow
  have hD_int : IntegrableOn (fun x : ℝ ↦ √(2 / π) *
      ((∑ m ∈ Finset.Ico 1 M, |w m - w (m + 1)| * D m x) + |w M| * D M x)) (Ioo 0 1) :=
    ((integrable_finsetSum _ fun m _ ↦
      (integrableOn_min_inv_abs_sin s m hs).const_mul _).add
      ((integrableOn_min_inv_abs_sin s M hs).const_mul _)).const_mul _
  have hpc_int : IntegrableOn (fun x : ℝ ↦ C_pow * x ^ (-(α + 1 / 2)) + C_ph) (Ioo 0 1) :=
    hpow_int.add (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hD_val : ∫ x in Ioo (0 : ℝ) 1, √(2 / π) *
      ((∑ m ∈ Finset.Ico 1 M, |w m - w (m + 1)| * D m x) + |w M| * D M x) ≤ √(2 / π) * Cabel := by
    rw [integral_const_mul, integral_add
      (integrable_finsetSum _ fun m _ ↦ (integrableOn_min_inv_abs_sin s m hs).const_mul _)
      ((integrableOn_min_inv_abs_sin s M hs).const_mul _),
      integral_finsetSum _ fun m _ ↦ (integrableOn_min_inv_abs_sin s m hs).const_mul _,
      integral_const_mul]
    simp_rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((add_le_add
      (Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
        (setIntegral_min_inv_abs_sin_le s m hs (Finset.mem_Ico.mp hm).1) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (setIntegral_min_inv_abs_sin_le s M hs hM) (abs_nonneg _))).trans
        (hCabel M hM)) (sqrt_nonneg _)
  have hset : ∫ x in Ioc (0 : ℝ) 1, |√x * shiftedFejerKernel s c α M x| =
      ∫ x in Ioo (0 : ℝ) 1, |√x * shiftedFejerKernel s c α M x| :=
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm
  rw [intervalIntegral.integral_of_le zero_le_one, hset]
  have hmono : ∫ x in Ioo (0 : ℝ) 1, |√x * shiftedFejerKernel s c α M x| ≤
      ∫ x in Ioo (0 : ℝ) 1, G x :=
    setIntegral_mono_on hLHS_int (hpc_int.add hD_int) measurableSet_Ioo hpoint
  have hG_eq : ∫ x in Ioo (0 : ℝ) 1, G x =
      (∫ x in Ioo (0 : ℝ) 1, (C_pow * x ^ (-(α + 1 / 2)) + C_ph)) +
      ∫ x in Ioo (0 : ℝ) 1, √(2 / π) *
        ((∑ m ∈ Finset.Ico 1 M, |w m - w (m + 1)| * D m x) + |w M| * D M x) :=
    integral_add hpc_int hD_int
  rw [hG_eq, integral_add hpow_int
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)), integral_const_mul,
    setIntegral_Ioo_rpow (by linarith), setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_mul,
    show -(α + 1 / 2) + 1 = q by simp only [q]; ring] at hmono
  simp only [C_tot]
  linarith [le_max_right (1 : ℝ) (C_pow / q + C_ph + √(2 / π) * Cabel),
    show C_pow * (1 / q) = C_pow / q by ring]

/-- Uniform `L^1([0, 1])` bound for `√x * besselFejerKernel α M x` (`0 ≤ α < 1 / 2`). -/
theorem exists_integral_abs_sqrt_mul_besselFejerKernel_le {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |√x * besselFejerKernel α M x| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_abs_sqrt_mul_shiftedFejerKernel_le 1 0 (Or.inl rfl) hα0 hα1
  exact ⟨C, hC, fun M ↦ by
    simpa only [shiftedFejerKernel, one_mul, add_zero, ← besselFejerKernel_def] using hbd M⟩

/-- Uniform `L^1([0, 1])` bound for `√x * besselFejerKernelEven α M x` (`0 ≤ α < 1 / 2`). -/
theorem exists_integral_abs_sqrt_mul_besselFejerKernelEven_le {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |√x * besselFejerKernelEven α M x| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_abs_sqrt_mul_shiftedFejerKernel_le 2 0 (Or.inr rfl) hα0 hα1
  exact ⟨C, hC, fun M ↦ by
    simpa only [shiftedFejerKernel, add_zero, ← besselFejerKernelEven_def] using hbd M⟩

/-- Uniform `L^1([0, 1])` bound for `√x * besselFejerKernelOdd α M x` (`0 ≤ α < 1 / 2`). -/
theorem exists_integral_abs_sqrt_mul_besselFejerKernelOdd_le {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |√x * besselFejerKernelOdd α M x| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_abs_sqrt_mul_shiftedFejerKernel_le 2 1 (Or.inr rfl) hα0 hα1
  exact ⟨C, hC, fun M ↦ by
    simpa only [shiftedFejerKernel, ← besselFejerKernelOdd_def] using hbd M⟩

private lemma exists_integral_abs_rpow_mul_of_sqrt {K : ℕ → ℝ → ℝ}
    (hK_cont : ∀ M : ℕ, Continuous (K M))
    (hsqrt : ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |√x * K M x| ≤ C)
    {α : ℝ} (hα0 : 0 ≤ α) :
    ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |x ^ (α + 1) * K M x| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := hsqrt
  refine ⟨C, hC, fun M ↦ (intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun x hx ↦ ?_).trans
    (hbd M)⟩
  · exact (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
      (hK_cont M).continuousOn).abs).intervalIntegrable
  · exact ((continuous_sqrt.mul (hK_cont M)).abs).intervalIntegrable 0 1
  · have hle : x ^ (α + 1) ≤ √x := by
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · simp [zero_rpow (by linarith : α + 1 ≠ 0)]
      · rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_ge hx0 hx.2 (by linarith)
    rw [abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg hx.1 _), abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Uniform `L^1([0, 1])` bound for `x ^ (α + 1) * besselFejerKernel α M x` (`0 ≤ α < 1 / 2`)
derived from the `√x` kernel bound. -/
theorem exists_integral_abs_rpow_mul_besselFejerKernel_le_of_sqrt {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |x ^ (α + 1) * besselFejerKernel α M x| ≤ C :=
  exists_integral_abs_rpow_mul_of_sqrt (continuous_besselFejerKernel α)
    (exists_integral_abs_sqrt_mul_besselFejerKernel_le hα0 hα1) hα0

/-- Uniform `L^1([0, 1])` bound for `x ^ (α + 1) * besselFejerKernelEven α M x`
(`0 ≤ α < 1 / 2`). -/
theorem exists_integral_abs_rpow_mul_besselFejerKernelEven_le {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |x ^ (α + 1) * besselFejerKernelEven α M x| ≤ C :=
  exists_integral_abs_rpow_mul_of_sqrt (continuous_besselFejerKernelEven α)
    (exists_integral_abs_sqrt_mul_besselFejerKernelEven_le hα0 hα1) hα0

/-- Uniform `L^1([0, 1])` bound for `x ^ (α + 1) * besselFejerKernelOdd α M x`
(`0 ≤ α < 1 / 2`). -/
theorem exists_integral_abs_rpow_mul_besselFejerKernelOdd_le {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |x ^ (α + 1) * besselFejerKernelOdd α M x| ≤ C :=
  exists_integral_abs_rpow_mul_of_sqrt (continuous_besselFejerKernelOdd α)
    (exists_integral_abs_sqrt_mul_besselFejerKernelOdd_le hα0 hα1) hα0

/-! ### 5. Critical-exponent `L^1([0, 1])` bound at `α = 1 / 2` -/

private lemma abs_cos_add_sub_cos_add_mul_sin_le (A δ : ℝ) :
    |cos (A + δ) - cos A + δ * sin A| ≤ δ ^ 2 / 2 := by
  have hf : ∀ t ∈ uIcc (0 : ℝ) δ,
      HasDerivAt (fun y : ℝ ↦ cos (A + y) - cos A + y * sin A) (sin A - sin (A + t)) t :=
    fun t _ ↦ (((((hasDerivAt_id' t).const_add A).cos.fun_sub
      (hasDerivAt_const t (cos A))).fun_add ((hasDerivAt_id' t).mul_const (sin A))).congr_deriv
      (by simp; ring))
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hf
    ((by fun_prop : Continuous fun t : ℝ ↦ sin A - sin (A + t)).intervalIntegrable 0 δ)
  simp only [add_zero, sub_self, zero_mul, sub_zero] at heq; rw [← heq]
  have hbd : ∀ t : ℝ, ‖sin A - sin (A + t)‖ ≤ |t| := fun t ↦ by
    rw [Real.norm_eq_abs]; exact (abs_sin_sub_sin_le _ _).trans (by simp)
  rcases le_total 0 δ with h0δ | hδ0
  · refine (intervalIntegral.norm_integral_le_of_norm_le h0δ (ae_of_all _ fun t _ ↦ hbd t)
      (continuous_abs.intervalIntegrable 0 δ)).trans_eq ?_
    have hcongr : ∫ t in (0 : ℝ)..δ, |t| = ∫ t in (0 : ℝ)..δ, t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le h0δ] at ht; exact abs_of_nonneg ht.1
    rw [hcongr, integral_id, zero_pow two_ne_zero, sub_zero]
  · rw [← Real.norm_eq_abs, intervalIntegral.integral_symm δ 0, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le hδ0 (ae_of_all _ fun t _ ↦ hbd t)
      (continuous_abs.intervalIntegrable δ 0)).trans_eq ?_
    have hcongr : ∫ t in δ..(0 : ℝ), |t| = ∫ t in δ..(0 : ℝ), -t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hδ0] at ht; exact abs_of_nonpos ht.2
    rw [hcongr, intervalIntegral.integral_neg, integral_id, zero_pow two_ne_zero, zero_sub]; ring

private lemma hankelCosApprox_zero_one (r : ℝ) :
    hankelCosApprox 0 1 r = sqrt (2 / π) * cos (r - π / 4) / sqrt r +
      sqrt (2 / π) * sin (r - π / 4) / (8 * r * sqrt r) := by
  rw [hankelCosApprox_def, hankelPhase_def, hankelEvenPoly_def, hankelOddPoly_def,
    Finset.sum_range_one, Finset.sum_range_one]
  simp only [zero_mul, mul_zero, pow_zero, hankelCoeff_zero, one_mul, inv_one,
    mul_one, zero_add, pow_one, hankelCoeff_one, zero_pow two_ne_zero, zero_div, sub_zero]
  rw [show 2 / (π * r) = (2 / π) / r by ring, sqrt_div (by positivity)]; ring

private lemma exists_abs_besselJ_zero_sub_hankelCosApprox_le :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      |besselJ 0 r - hankelCosApprox 0 1 r| ≤ C * r ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le (ν := 0) (by norm_num) 1
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  simpa only [Nat.cast_one, show -(2 * (1 : ℝ) + 1 / 2) = -(5 / 2 : ℝ) by norm_num] using hbd r hr

private lemma abs_sum_Icc_eps_sin_le {Ce Cg : ℝ} (hCe_pos : 0 < Ce)
    (hCe : ∀ k, 1 ≤ k → |besselJZero k - ((k : ℝ) * π - π / 4)| ≤ Ce / k)
    (hCg_pos : 0 < Cg) (hCg : ∀ k, 1 ≤ k → |besselJZero (k + 1) - besselJZero k - π| ≤ Cg / k ^ 2)
    (M N : ℕ) (hM : 1 ≤ M) {x : ℝ} (hx0 : 0 < x)
    (hsin_ge : x ≤ |sin (π * x / 2)|) (hsin_ne : sin (π * x / 2) ≠ 0) :
    |∑ m ∈ Finset.Icc (N + 1) M,
      (1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m - ((m : ℝ) * π - π / 4)) *
        sin ((m : ℝ) * (π * x) + (-(π / 4) * x - π / 4))| ≤ (3 * Ce + 2 * Cg) / x := by
  by_cases hNM : N + 1 ≤ M
  · let ε : ℕ → ℝ := fun m ↦ besselJZero m - ((m : ℝ) * π - π / 4)
    let e_w : ℕ → ℝ := fun m ↦ (1 - (m : ℝ) / ((M : ℝ) + 1)) * ε m
    have hinv_sin : 1 / |sin (π * x / 2)| ≤ 1 / x := one_div_le_one_div_of_le hx0 hsin_ge
    have he_diff : ∀ m ∈ Finset.Ico 1 M, |e_w m - e_w (m + 1)| ≤
        (1 / ((M : ℝ) + 1)) * (Ce * (m : ℝ) ^ (-(1 / 2 : ℝ))) +
          Cg * (m : ℝ) ^ (-((1 : ℝ) + 1)) := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1; have hmM : m < M := (Finset.mem_Ico.mp hm).2
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have ht := cesaro_weight_mem_Icc (by omega : m + 1 ≤ M)
      have hε_m : |ε m| ≤ Ce * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
        refine (hCe m hm1).trans ?_; rw [div_eq_mul_inv, rpow_neg hm_pos.le, ← sqrt_eq_rpow]
        have hrt : √(m : ℝ) ≤ (m : ℝ) := by
          have h1 : (1 : ℝ) ≤ √(m : ℝ) := by
            rw [← sqrt_one]; exact sqrt_le_sqrt (by exact_mod_cast hm1)
          calc √(m : ℝ) ≤ √(m : ℝ) * √(m : ℝ) := le_mul_of_one_le_right (sqrt_nonneg _) h1
            _ = m := mul_self_sqrt hm_pos.le
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (sqrt_pos.mpr hm_pos) hrt) hCe_pos.le
      have hε_diff : |ε m - ε (m + 1)| ≤ Cg * (m : ℝ) ^ (-((1 : ℝ) + 1)) := by
        rw [show ε m - ε (m + 1) = -((besselJZero (m + 1) - besselJZero m) - π) by
          dsimp [ε]; push_cast; ring, abs_neg]
        exact (hCg m hm1).trans_eq (by
          rw [show -((1 : ℝ) + 1) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hm_pos.le,
            rpow_natCast, div_eq_mul_inv])
      rw [show e_w m - e_w (m + 1) = (1 / ((M : ℝ) + 1)) * ε m +
        (1 - ((m + 1 : ℕ) : ℝ) / ((M : ℝ) + 1)) * (ε m - ε (m + 1)) by
          dsimp [e_w]; push_cast; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left hε_m (by positivity)
      · rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_left hε_diff ht.1).trans
          (mul_le_of_le_one_left (by positivity) ht.2)
    have hS_half : (1 / ((M : ℝ) + 1)) *
        ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
      calc (1 / ((M : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (M : ℝ)⁻¹ * (2 * (M : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul (by rw [one_div]; exact inv_anti₀ hM_pos (by linarith))
              ((sum_Icc_rpow_neg_le_of_lt_one (by norm_num) (by norm_num) M).trans_eq
                (by norm_num))
              (Finset.sum_nonneg fun _ _ ↦ rpow_nonneg (by positivity) _) (by positivity)
        _ = 2 * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← rpow_neg_one (M : ℝ), mul_left_comm, ← rpow_add hM_pos]; ring_nf
        _ ≤ 2 := mul_le_of_le_one_right zero_le_two
            (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM) (by norm_num))
    have hsub_sum : ∑ m ∈ Finset.Ico 1 M, |e_w m - e_w (m + 1)| ≤ 2 * Ce + 2 * Cg := by
      calc ∑ m ∈ Finset.Ico 1 M, |e_w m - e_w (m + 1)|
          ≤ Ce * ((1 / ((M : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(1 / 2 : ℝ))) +
              Cg * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-((1 : ℝ) + 1)) :=
            ((Finset.sum_le_sum he_diff).trans
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
                fun _ _ _ ↦ by positivity)).trans_eq (by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                ← Finset.mul_sum]; ring)
        _ ≤ Ce * 2 + Cg * 2 := add_le_add (mul_le_mul_of_nonneg_left hS_half hCe_pos.le)
            (mul_le_mul_of_nonneg_left
              ((sum_Icc_rpow_neg_add_one_from_one_le zero_lt_one M).trans_eq (by norm_num))
              hCg_pos.le)
        _ = 2 * Ce + 2 * Cg := by ring
    have heM : |e_w M| ≤ Ce := by
      have ht := cesaro_weight_mem_Icc (le_refl M)
      dsimp only [e_w]; rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
        ((hCe M hM).trans (div_le_self hCe_pos.le (by exact_mod_cast hM)))
    refine ((abs_sum_Icc_mul_sin_le (N + 1) M e_w (π * x) (-(π / 4) * x - π / 4)).trans
      (norm_sum_Icc_mul_cexp_le (by omega) hNM e_w (π * x) hsin_ne)).trans ?_
    calc (∑ m ∈ Finset.Ico (N + 1) M, |e_w m - e_w (m + 1)| *
            min (m : ℝ) (1 / |sin (π * x / 2)|)) +
          |e_w M| * min (M : ℝ) (1 / |sin (π * x / 2)|)
        ≤ (∑ m ∈ Finset.Ico 1 M, |e_w m - e_w (m + 1)| * (1 / x)) + |e_w M| * (1 / x) :=
          add_le_add ((Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans hinv_sin) (abs_nonneg _)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico (by omega) le_rfl) fun _ _ _ ↦ by positivity))
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hinv_sin) (abs_nonneg _))
      _ = (∑ m ∈ Finset.Ico 1 M, |e_w m - e_w (m + 1)| + |e_w M|) * (1 / x) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (3 * Ce + 2 * Cg) / x :=
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq (mul_one_div _ _)
  · rw [Finset.Icc_eq_empty hNM, Finset.sum_empty, abs_zero]; positivity

/-- Uniform `L^1([0, 1])` bound for `x * besselFejerKernel (1 / 2) M x`. -/
theorem exists_integral_abs_mul_besselFejerKernel_one_half_le :
    ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |x * besselFejerKernel (1 / 2) M x| ≤ C := by
  obtain ⟨Cj, hCj_pos, hCj⟩ := besselJZero_le_mul
  obtain ⟨C₁, hC₁_nn, hbd⟩ := exists_abs_besselJ_zero_sub_hankelCosApprox_le
  obtain ⟨Ce, hCe_pos, hCe⟩ := exists_besselJZero_sub_linear_le
  obtain ⟨Cg, hCg_pos, hCg⟩ := exists_besselJZero_succ_sub_sub_pi_le
  set K_e : ℝ := 3 * Ce + 2 * Cg
  set C_half : ℝ := √Cj + 2 * √Cj * C₁ + √(2 / π) / 8 + √(2 / π) * Ce / 4 +
    √(2 / π) + √(2 / π) * K_e + 2 * √(2 / π) * Ce ^ 2
  have hC_half_nn : 0 ≤ C_half := by positivity
  refine ⟨2 * C_half + 1, by positivity, fun M ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine (intervalIntegral.integral_mono_on (g := fun _ ↦ (1 : ℝ)) zero_le_one
      ((continuous_id.mul (continuous_besselFejerKernel (1 / 2) 0)).abs.intervalIntegrable 0 1)
      intervalIntegrable_const fun x hx ↦ ?_).trans (by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; linarith)
    change |x * besselFejerKernel (1 / 2) 0 x| ≤ 1
    rw [besselFejerKernel_zero, mul_one, abs_of_nonneg hx.1]; exact hx.2
  have hpoint : ∀ x ∈ Ioo (0 : ℝ) 1,
      |x * besselFejerKernel (1 / 2) M x| ≤ C_half * x ^ (-(1 / 2 : ℝ)) := fun x hx ↦ by
    have hx0 := hx.1; have hx1 := hx.2
    have hsqrt_le : √x ≤ x ^ (-(1 / 2 : ℝ)) :=
      ((sqrt_le_sqrt hx1.le).trans_eq sqrt_one).trans
        (one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1.le (by norm_num))
    have hsin_ge : x ≤ |sin (π * x / 2)| :=
      (sin_pi_mul_half_ge hx0.le hx1.le).trans (le_abs_self _)
    have hsin_ne : sin (π * x / 2) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
    set N : ℕ := Nat.floor (1 / x)
    have hN1 : 1 ≤ N := Nat.floor_pos.mpr ((one_lt_div hx0).mpr hx1).le
    have hN_le : (N : ℝ) ≤ 1 / x := Nat.floor_le (by positivity)
    have hN_gt : 1 / x < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / x)
    have h2N : 1 / (2 * x) < (N : ℝ) := by
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      rw [show 1 / (2 * x) = (1 / x) / 2 by ring]; linarith
    have hpart1 : |x * ∑ m ∈ Finset.Icc 1 (min M N), (1 - (m : ℝ) / ((M : ℝ) + 1)) *
        (besselJZero m) ^ (1 / 2 : ℝ) * besselJ 0 (besselJZero m * x)| ≤
        √Cj * x ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_pos hx0]
      have h := abs_small_freq_sum_le 1 0 (α := 1 / 2) (by norm_num) hCj_pos hCj M N hN1 hN_le
      simp only [one_mul, add_zero] at h
      refine (mul_le_mul_of_nonneg_left h hx0.le).trans_eq ?_
      rw [sqrt_eq_rpow Cj, one_div x, inv_rpow hx0.le _, ← rpow_neg hx0.le,
        mul_left_comm,
        show x * x ^ (-(1 / 2 + 1 : ℝ)) = x ^ (1 : ℝ) * x ^ (-(1 / 2 + 1 : ℝ)) by rw [rpow_one],
        ← rpow_add hx0]; ring_nf
    have hrem2 : |x * ∑ m ∈ Finset.Icc (N + 1) M, (1 - (m : ℝ) / ((M : ℝ) + 1)) *
        (besselJZero m) ^ (1 / 2 : ℝ) *
        (besselJ 0 (besselJZero m * x) - hankelCosApprox 0 1 (besselJZero m * x))| ≤
        2 * √Cj * C₁ * x ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_pos hx0]
      have htail := abs_tail_rpow_sum_le 1 0 le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (p := 5 / 2) (by norm_num) hC₁_nn hCj_pos hCj M N hx0 hN1
        (R := fun m ↦ besselJ 0 (besselJZero m * x) - hankelCosApprox 0 1 (besselJZero m * x))
        fun m hm ↦ by
          have hmN : (N : ℝ) + 1 ≤ (m : ℝ) := by
            have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by omega : N + 1 ≤ m)
          simp only [one_mul, add_zero]
          exact hbd _ (((div_lt_iff₀ hx0).mp (lt_of_lt_of_le hN_gt hmN)).le.trans
            (mul_le_mul_of_nonneg_right (natCast_lt_besselJZero
              (by have := (Finset.mem_Icc.mp hm).1; omega)).le hx0.le))
      rw [show (5 / 2 : ℝ) - 1 / 2 - 1 = 1 by norm_num, div_one, mul_one,
        rpow_neg_one, ← sqrt_eq_rpow Cj] at htail
      have hN_inv : (N : ℝ)⁻¹ ≤ 2 * x := by
        rw [inv_le_comm₀ (by exact_mod_cast hN1) (by positivity), ← one_div]; exact h2N.le
      refine (mul_le_mul_of_nonneg_left
        (htail.trans (mul_le_mul_of_nonneg_left hN_inv (by positivity))) hx0.le).trans_eq ?_
      have hx_c : x * x * x ^ (-(5 / 2 : ℝ)) = x ^ (-(1 / 2 : ℝ)) := by
        rw [show x * x = x ^ (1 : ℝ) * x ^ (1 : ℝ) by rw [rpow_one], ← rpow_add hx0,
          ← rpow_add hx0]; ring_nf
      linear_combination 2 * √Cj * C₁ * hx_c
    set θ : ℝ := π * x; set φ : ℝ := -(π / 4) * x - π / 4
    let ε : ℕ → ℝ := fun m ↦ besselJZero m - ((m : ℝ) * π - π / 4)
    let t_w : ℕ → ℝ := fun m ↦ 1 - (m : ℝ) / ((M : ℝ) + 1)
    let v_w : ℕ → ℝ := fun m ↦ t_w m / besselJZero m
    have hsin_main : |(√(2 / π) / (8 * √x)) * ∑ m ∈ Finset.Icc (N + 1) M,
        v_w m * sin ((m : ℝ) * θ + φ)| ≤ (√(2 / π) / 8) * x ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum_s : |∑ m ∈ Finset.Icc (N + 1) M, v_w m * sin ((m : ℝ) * θ + φ)| ≤ 1 := by
        by_cases hNM : N + 1 ≤ M
        · refine (abs_sum_Icc_mul_sin_le (N + 1) M v_w θ φ).trans ?_
          have hv_anti : ∀ m ∈ Finset.Ico (N + 1) M, v_w (m + 1) ≤ v_w m := fun m hm ↦ by
            have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
            exact div_le_div₀ (cesaro_weight_mem_Icc (Finset.mem_Ico.mp hm).2.le).1
              (by dsimp [t_w]; gcongr; exact_mod_cast Nat.le_succ m)
              (besselJZero_pos hm1) (strictMono_besselJZero (Nat.lt_succ_self m)).le
          refine (norm_sum_Icc_mul_cexp_le_of_antitone hNM v_w hv_anti
            (div_nonneg (cesaro_weight_mem_Icc (le_refl M)).1 (besselJZero_pos hM).le)
            θ hsin_ne).trans ?_
          have hv_bd : v_w (N + 1) ≤ x := by
            have hj_gt : 1 / x < besselJZero (N + 1) :=
              hN_gt.trans (by exact_mod_cast natCast_lt_besselJZero (by omega : 1 ≤ N + 1))
            calc v_w (N + 1) ≤ 1 / besselJZero (N + 1) :=
                  div_le_div_of_nonneg_right (by dsimp [t_w]; linarith
                    [show 0 ≤ ((N + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) by positivity])
                    (besselJZero_pos (by omega)).le
              _ ≤ x := by
                  rw [div_le_iff₀ (besselJZero_pos (by omega)), mul_comm]
                  exact ((div_lt_iff₀ hx0).mp hj_gt).le
          exact (div_le_div₀ hx0.le hv_bd hx0 hsin_ge).trans_eq (div_self hx0.ne')
        · rw [Finset.Icc_eq_empty hNM, Finset.sum_empty, abs_zero]; exact zero_le_one
      exact (mul_le_mul_of_nonneg_left hsum_s (by positivity)).trans_eq <| by
        rw [mul_one, sqrt_eq_rpow x, rpow_neg hx0.le]; ring
    have hsin_err : |(√(2 / π) / (8 * √x)) * ∑ m ∈ Finset.Icc (N + 1) M,
        v_w m * (sin ((m : ℝ) * θ + φ + ε m * x) - sin ((m : ℝ) * θ + φ))| ≤
        √(2 / π) * Ce / 4 * x ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum_se : |∑ m ∈ Finset.Icc (N + 1) M,
          v_w m * (sin ((m : ℝ) * θ + φ + ε m * x) - sin ((m : ℝ) * θ + φ))| ≤ 2 * Ce * x := by
        refine (abs_sum_le_sum_abs _ _).trans <|
          ((Finset.sum_le_sum (g := fun m : ℕ ↦ (Ce * x) * (m : ℝ) ^ (-((1 : ℝ) + 1)))
            fun m hm ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc (by omega : 1 ≤ N + 1) le_rfl)
            fun _ _ _ ↦ by positivity)).trans <| by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left
            (sum_Icc_rpow_neg_add_one_from_one_le (q := 1) zero_lt_one M)
            (by positivity)).trans_eq (by ring)
        have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have ht := cesaro_weight_mem_Icc (Finset.mem_Icc.mp hm).2
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
        have hv_le : |v_w m| ≤ 1 / (m : ℝ) := by
          rw [abs_of_nonneg (div_nonneg ht.1 (besselJZero_pos hm1).le)]
          exact div_le_div₀ zero_le_one ht.2 hm_pos (natCast_lt_besselJZero hm1).le
        have hs_err : |sin ((m : ℝ) * θ + φ + ε m * x) - sin ((m : ℝ) * θ + φ)| ≤
            Ce * x / (m : ℝ) := by
          refine (abs_sin_sub_sin_le _ _).trans ?_
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hx0]
          exact (mul_le_mul_of_nonneg_right (hCe m hm1) hx0.le).trans_eq (by ring)
        rw [abs_mul]; exact (mul_le_mul hv_le hs_err (abs_nonneg _) (by positivity)).trans_eq <| by
          rw [one_div, div_eq_mul_inv, ← rpow_neg_one (m : ℝ),
            show (m : ℝ) ^ (-1 : ℝ) * (Ce * x * (m : ℝ) ^ (-1 : ℝ)) =
              Ce * x * ((m : ℝ) ^ (-1 : ℝ) * (m : ℝ) ^ (-1 : ℝ)) by ring,
            ← rpow_add hm_pos]; norm_num
      calc (√(2 / π) / (8 * √x)) * |∑ m ∈ Finset.Icc (N + 1) M, _|
          ≤ (√(2 / π) / (8 * √x)) * (2 * Ce * x) :=
            mul_le_mul_of_nonneg_left hsum_se (by positivity)
        _ = √(2 / π) * Ce / 4 * √x := by
            rw [show (√(2 / π) / (8 * √x)) * (2 * Ce * x) = √(2 / π) * Ce / 4 * (x / √x) by ring,
              div_sqrt]
        _ ≤ √(2 / π) * Ce / 4 * x ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have hcos_main : |√(2 / π) * √x * ∑ m ∈ Finset.Icc (N + 1) M, t_w m * cos ((m : ℝ) * θ + φ)| ≤
        √(2 / π) * x ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum_c : |∑ m ∈ Finset.Icc (N + 1) M, t_w m * cos ((m : ℝ) * θ + φ)| ≤ 1 / x := by
        by_cases hNM : N + 1 ≤ M
        · refine ((abs_sum_Icc_mul_cos_le (N + 1) M t_w θ φ).trans
            (norm_sum_Icc_mul_cexp_le_of_antitone hNM t_w
              (fun m _ ↦ by dsimp [t_w]; gcongr; exact_mod_cast Nat.le_succ m)
              (cesaro_weight_mem_Icc (le_refl M)).1 θ hsin_ne)).trans ?_
          exact div_le_div₀ zero_le_one (by dsimp [t_w]; linarith
            [show 0 ≤ ((N + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) by positivity]) hx0 hsin_ge
        · rw [Finset.Icc_eq_empty hNM, Finset.sum_empty, abs_zero]; positivity
      exact (mul_le_mul_of_nonneg_left hsum_c (by positivity)).trans_eq <| by
        rw [mul_assoc, mul_one_div, sqrt_div_self, rpow_neg hx0.le, ← sqrt_eq_rpow]
    have hcos_lin : |√(2 / π) * x ^ (3 / 2 : ℝ) * ∑ m ∈ Finset.Icc (N + 1) M,
        t_w m * ε m * sin ((m : ℝ) * θ + φ)| ≤ √(2 / π) * K_e * x ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum_e := abs_sum_Icc_eps_sin_le hCe_pos hCe hCg_pos hCg M N hM hx0 hsin_ge hsin_ne
      have hx_c : x ^ (3 / 2 : ℝ) * (K_e / x) = K_e * √x := by
        rw [mul_div_assoc', sqrt_eq_rpow,
          show x ^ (3 / 2 : ℝ) * K_e / x = K_e * (x ^ (3 / 2 : ℝ) / x ^ (1 : ℝ)) by
            rw [rpow_one]; ring,
          ← rpow_sub hx0]; norm_num
      exact (mul_le_mul_of_nonneg_left hsum_e (by positivity)).trans <| by
        rw [mul_assoc, hx_c]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (by positivity)).trans_eq
          (by ring)
    have hcos_quad : |√(2 / π) * √x * ∑ m ∈ Finset.Icc (N + 1) M, t_w m *
        (cos ((m : ℝ) * θ + φ + ε m * x) - cos ((m : ℝ) * θ + φ) +
          (ε m * x) * sin ((m : ℝ) * θ + φ))| ≤ 2 * √(2 / π) * Ce ^ 2 * x ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum_q : |∑ m ∈ Finset.Icc (N + 1) M, t_w m *
          (cos ((m : ℝ) * θ + φ + ε m * x) - cos ((m : ℝ) * θ + φ) +
            (ε m * x) * sin ((m : ℝ) * θ + φ))| ≤ 2 * Ce ^ 2 := by
        refine (abs_sum_le_sum_abs _ _).trans <|
          ((Finset.sum_le_sum (g := fun m : ℕ ↦ Ce ^ 2 * (m : ℝ) ^ (-((1 : ℝ) + 1)))
            fun m hm ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc (by omega : 1 ≤ N + 1) le_rfl)
            fun _ _ _ ↦ by positivity)).trans <| by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left
            (sum_Icc_rpow_neg_add_one_from_one_le (q := 1) zero_lt_one M)
            (by positivity)).trans_eq (by ring)
        have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have ht := cesaro_weight_mem_Icc (Finset.mem_Icc.mp hm).2
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
        rw [abs_mul, abs_of_nonneg ht.1]
        refine (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans <|
          (abs_cos_add_sub_cos_add_mul_sin_le _ _).trans ?_
        have hεx : |ε m * x| ≤ Ce / (m : ℝ) := by
          rw [abs_mul, abs_of_pos hx0]
          exact (mul_le_of_le_one_right (abs_nonneg _) hx1.le).trans (hCe m hm1)
        calc (ε m * x) ^ 2 / 2
            ≤ (Ce / (m : ℝ)) ^ 2 / 2 :=
              div_le_div_of_nonneg_right
                (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hεx 2) zero_le_two
          _ ≤ Ce ^ 2 * (m : ℝ) ^ (-((1 : ℝ) + 1)) := by
              rw [show -((1 : ℝ) + 1) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hm_pos.le,
                rpow_natCast, div_pow, div_div, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left
                (inv_anti₀ (by positivity)
                  (by nlinarith [show (0 : ℝ) < (m : ℝ) ^ 2 by positivity]))
                (by positivity)
      exact (mul_le_mul_of_nonneg_left hsum_q (by positivity)).trans <| by
        rw [show √(2 / π) * √x * (2 * Ce ^ 2) = 2 * √(2 / π) * Ce ^ 2 * √x by ring]
        exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    set S1 := x * ∑ m ∈ Finset.Icc 1 (min M N), (1 - (m : ℝ) / ((M : ℝ) + 1)) *
      (besselJZero m) ^ (1 / 2 : ℝ) * besselJ 0 (besselJZero m * x)
    set S2 := √(2 / π) * √x * ∑ m ∈ Finset.Icc (N + 1) M, t_w m * cos ((m : ℝ) * θ + φ)
    set S3 := √(2 / π) * x ^ (3 / 2 : ℝ) * ∑ m ∈ Finset.Icc (N + 1) M,
      t_w m * ε m * sin ((m : ℝ) * θ + φ)
    set S4 := √(2 / π) * √x * ∑ m ∈ Finset.Icc (N + 1) M, t_w m *
      (cos ((m : ℝ) * θ + φ + ε m * x) - cos ((m : ℝ) * θ + φ) +
        (ε m * x) * sin ((m : ℝ) * θ + φ))
    set S5 := (√(2 / π) / (8 * √x)) * ∑ m ∈ Finset.Icc (N + 1) M, v_w m * sin ((m : ℝ) * θ + φ)
    set S6 := (√(2 / π) / (8 * √x)) * ∑ m ∈ Finset.Icc (N + 1) M,
      v_w m * (sin ((m : ℝ) * θ + φ + ε m * x) - sin ((m : ℝ) * θ + φ))
    set S7 := x * ∑ m ∈ Finset.Icc (N + 1) M, (1 - (m : ℝ) / ((M : ℝ) + 1)) *
      (besselJZero m) ^ (1 / 2 : ℝ) *
      (besselJ 0 (besselJZero m * x) - hankelCosApprox 0 1 (besselJZero m * x))
    have hker_eq : x * besselFejerKernel (1 / 2) M x = S1 + S2 - S3 + S4 + S5 + S6 + S7 := by
      have hx32 : √x * x = x ^ (3 / 2 : ℝ) := by
        rw [sqrt_eq_rpow, show x ^ (1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) * x ^ (1 : ℝ) by rw [rpow_one],
          ← rpow_add hx0]; norm_num
      dsimp only [S1, S2, S3, S4, S5, S6, S7]
      rw [besselFejerKernel_of_pos (1 / 2) hM, split_Icc_filter_le (N := N), mul_add]
      simp only [Finset.mul_sum]
      have htail_eq : ∑ m ∈ Finset.Icc (N + 1) M,
            x * ((1 - (m : ℝ) / ((M : ℝ) + 1)) * (besselJZero m) ^ (1 / 2 : ℝ) *
              besselJ 0 (besselJZero m * x)) =
          (∑ m ∈ Finset.Icc (N + 1) M, √(2 / π) * √x * (t_w m * cos ((m : ℝ) * θ + φ))) -
          (∑ m ∈ Finset.Icc (N + 1) M,
            √(2 / π) * x ^ (3 / 2 : ℝ) * (t_w m * ε m * sin ((m : ℝ) * θ + φ))) +
          (∑ m ∈ Finset.Icc (N + 1) M, √(2 / π) * √x * (t_w m *
            (cos ((m : ℝ) * θ + φ + ε m * x) - cos ((m : ℝ) * θ + φ) +
              (ε m * x) * sin ((m : ℝ) * θ + φ)))) +
          (∑ m ∈ Finset.Icc (N + 1) M, (√(2 / π) / (8 * √x)) * (v_w m * sin ((m : ℝ) * θ + φ))) +
          (∑ m ∈ Finset.Icc (N + 1) M, (√(2 / π) / (8 * √x)) *
            (v_w m * (sin ((m : ℝ) * θ + φ + ε m * x) - sin ((m : ℝ) * θ + φ)))) +
          (∑ m ∈ Finset.Icc (N + 1) M, x * ((1 - (m : ℝ) / ((M : ℝ) + 1)) *
            (besselJZero m) ^ (1 / 2 : ℝ) *
            (besselJ 0 (besselJZero m * x) - hankelCosApprox 0 1 (besselJZero m * x)))) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hjm : 0 < besselJZero m := besselJZero_pos (by have := (Finset.mem_Icc.mp hm).1; omega)
        rw [← sqrt_eq_rpow, show besselJ 0 (besselJZero m * x) =
          hankelCosApprox 0 1 (besselJZero m * x) +
            (besselJ 0 (besselJZero m * x) - hankelCosApprox 0 1 (besselJZero m * x)) by ring,
          hankelCosApprox_zero_one,
          show besselJZero m * x - π / 4 = (m : ℝ) * θ + φ + ε m * x by dsimp [θ, φ, ε]; ring,
          sqrt_mul hjm.le, ← hx32]
        dsimp only [t_w, v_w]
        field_simp [(sqrt_pos.mpr hx0).ne', (sqrt_pos.mpr hjm).ne', hjm.ne', hx0.ne']
        rw [sq_sqrt hx0.le]; ring
      rw [htail_eq]; ring
    rw [hker_eq]; dsimp only [C_half]
    linarith [abs_add_le (S1 + S2 - S3 + S4 + S5 + S6) S7, abs_add_le (S1 + S2 - S3 + S4 + S5) S6,
      abs_add_le (S1 + S2 - S3 + S4) S5, abs_add_le (S1 + S2 - S3) S4,
      abs_sub (S1 + S2) S3, abs_add_le S1 S2]
  have hLHS_int : IntegrableOn (fun x : ℝ ↦ |x * besselFejerKernel (1 / 2) M x|) (Ioo 0 1) :=
    ((continuous_id.mul (continuous_besselFejerKernel (1 / 2) M)).abs.continuousOn.integrableOn_Icc
      ).mono_set Ioo_subset_Icc_self
  have hRHS_int : IntegrableOn (fun x : ℝ ↦ C_half * x ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
    (integrableOn_Ioo_rpow (by norm_num)).const_mul C_half
  have hset : ∫ x in Ioc (0 : ℝ) 1, |x * besselFejerKernel (1 / 2) M x| =
      ∫ x in Ioo (0 : ℝ) 1, |x * besselFejerKernel (1 / 2) M x| :=
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm
  calc ∫ x in (0 : ℝ)..1, |x * besselFejerKernel (1 / 2) M x|
      = ∫ x in Ioo (0 : ℝ) 1, |x * besselFejerKernel (1 / 2) M x| := by
          rw [intervalIntegral.integral_of_le zero_le_one, hset]
    _ ≤ ∫ x in Ioo (0 : ℝ) 1, C_half * x ^ (-(1 / 2 : ℝ)) :=
          setIntegral_mono_on hLHS_int hRHS_int measurableSet_Ioo hpoint
    _ = 2 * C_half := by
          rw [integral_const_mul, setIntegral_Ioo_rpow (by norm_num)]; ring
    _ ≤ 2 * C_half + 1 := by linarith

end Papers.arxiv_2410_17681
