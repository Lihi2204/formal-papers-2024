module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu, "Accelerating the
   Hypergeometric Function with the Beta Integral to Derive New Infinite Series for $\pi$ and
   Values of the Gamma Function", arXiv:2402.08693, https://arxiv.org/abs/2402.08693v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08693.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Beta Integral Acceleration Machinery

This module formalizes Section 2 of `main.tex` (equations (2.0),
(2.1), (2.2), (1.3), (2.3), and (1.4)): expanding $\int_0^1 \frac{x^a(1-x)^b}{z - x^k(1-x)^s}\,dx$
as a Pochhammer–Gamma hypergeometric series via the Beta integral, and accelerating a seed
integral $\int_0^1 \frac{x^a(1-x)^b}{P(x)}\,dx$ via polynomial division
$z - x^k(1-x)^s = P(x) Q(x)$.

## Main declarations

- `gamma_beta_pochhammer_identity`: equation (2.2) expressing $\frac{\Gamma(kn+a+1)\Gamma(sn+b+1)}
  {\Gamma((k+s)n+a+b+2)}$ in terms of ascending Pochhammer symbols.
- `hasSum_beta_geometric_series` and `beta_geometric_series_integral`: equation (1.3) relating
  $\int_0^1 \frac{x^a(1-x)^b}{z - x^k(1-x)^s}\,dx$ to its Pochhammer series.
- `betaAccelWeight`: the polynomial acceleration factor $w_n$ in equation (1.4).
- `hasSum_beta_polynomial_acceleration` and `beta_polynomial_acceleration`: equation (1.4),
  the main polynomial-division acceleration theorem.

## Source correspondence

- `main.tex` (`arXiv:2402.08693`, CC BY 4.0): equations (2.0),
  (2.1), (2.2), (1.3), (2.3), and (1.4).

## Formalization Notes

In equation (1.4) (`main.tex`, line 66), uppercase `Z` is a
typographical variant for the parameter `z` on the right-hand side.
-/

@[expose] public section

namespace Papers.arxiv_2402_08693

open Filter MeasureTheory Polynomial Set
open scoped Topology Nat

/-! ### Gamma–Pochhammer Beta Ratio (Equation 2.2) -/

/-- For `0 < x` and `m : ℕ`, `Real.Gamma (x + m) = (ascPochhammer ℝ m).eval x * Real.Gamma x`. -/
theorem gamma_add_nat_eq_ascPochhammer_mul {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + m) = (ascPochhammer ℝ m).eval x * Real.Gamma x := by
  have hz : ∀ k : ℕ, (x : ℂ) ≠ -k := by
    intro k hk
    have := congrArg Complex.re hk
    simp at this
    linarith
  have hdiv := Complex.Gamma_add_nat_div_Gamma_eq (n := m) (x : ℂ) hz
  have hne : Complex.Gamma (x : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hx)
  have hmul := (div_eq_iff hne).mp hdiv
  have hre := congrArg Complex.re hmul
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.ofReal_re] at hre
  have heval : ((ascPochhammer ℂ m).eval (x : ℂ) * (Real.Gamma x : ℂ)).re =
      (ascPochhammer ℝ m).eval x * Real.Gamma x := by
    have hpe : ((ascPochhammer ℂ m).eval (x : ℂ)).re = (ascPochhammer ℝ m).eval x := by
      rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range]
      have hcast : ∏ j ∈ Finset.range m, ((x : ℂ) + j) =
          ((∏ j ∈ Finset.range m, (x + j) : ℝ) : ℂ) := by
        induction m with
        | zero => simp
        | succ m => simp [Finset.prod_range_succ]
      rw [hcast, Complex.ofReal_re]
    simp [Complex.mul_re, hpe]
  rw [heval] at hre
  exact hre

/-- Equation (2.2): for `-1 < a`, `-1 < b`, and `k, s, n : ℕ`,
$$\frac{\Gamma(kn+a+1)\Gamma(sn+b+1)}{\Gamma((k+s)n+a+b+2)} =
\frac{(a+1)_{kn}(b+1)_{sn}\Gamma(a+1)\Gamma(b+1)}{(a+b+2)_{(k+s)n}\Gamma(a+b+2)}.$$ -/
theorem gamma_beta_pochhammer_identity {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (k s n : ℕ) :
    Real.Gamma (k * n + a + 1) * Real.Gamma (s * n + b + 1) /
        Real.Gamma ((k + s) * n + a + b + 2) =
      (ascPochhammer ℝ (k * n)).eval (a + 1) * (ascPochhammer ℝ (s * n)).eval (b + 1) *
        Real.Gamma (a + 1) * Real.Gamma (b + 1) /
        ((ascPochhammer ℝ ((k + s) * n)).eval (a + b + 2) * Real.Gamma (a + b + 2)) := by
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have hab2 : 0 < a + b + 2 := by linarith
  have h1 : k * n + a + 1 = (a + 1) + ((k * n : ℕ) : ℝ) := by push_cast; ring
  have h2 : s * n + b + 1 = (b + 1) + ((s * n : ℕ) : ℝ) := by push_cast; ring
  have h3 : (k + s) * n + a + b + 2 =
      (a + b + 2) + (((k + s) * n : ℕ) : ℝ) := by push_cast; ring
  have hden1 : (ascPochhammer ℝ ((k + s) * n)).eval (a + b + 2) ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have hden2 : Real.Gamma (a + b + 2) ≠ 0 := (Real.Gamma_pos_of_pos hab2).ne'
  rw [h1, h2, h3, gamma_add_nat_eq_ascPochhammer_mul ha1 (k * n),
    gamma_add_nat_eq_ascPochhammer_mul hb1 (s * n),
    gamma_add_nat_eq_ascPochhammer_mul hab2 ((k + s) * n)]
  field_simp [hden1, hden2]

/-! ### Beta–Geometric Integral Expansion (Equations 2.0, 2.1, 1.3) -/

private lemma gamma_beta_ne_zero {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    Real.Gamma (a + 1) ≠ 0 ∧ Real.Gamma (b + 1) ≠ 0 ∧ Real.Gamma (a + b + 2) ≠ 0 :=
  ⟨(Real.Gamma_pos_of_pos (by linarith)).ne',
   (Real.Gamma_pos_of_pos (by linarith)).ne',
   (Real.Gamma_pos_of_pos (by linarith)).ne'⟩

/-- Series expansion of the Beta-rational integral (equation (1.3)) under a uniform geometric
ratio bound `r < 1` on `(0, 1)`:
$$\frac{z \cdot \Gamma(a+b+2)}{\Gamma(a+1)\Gamma(b+1)}
\int_0^1 \frac{x^a(1-x)^b}{z - x^k(1-x)^s}\,dx =
\sum_{n=0}^\infty \frac{(a+1)_{kn}(b+1)_{sn}}{(a+b+2)_{(k+s)n} z^n}.$$ -/
theorem hasSum_beta_geometric_series {a b z r : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hz : z ≠ 0) (hr : r < 1) (k s : ℕ)
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ k * (1 - x) ^ s ≤ r * |z|) :
    HasSum
      (fun n : ℕ ↦
        (ascPochhammer ℝ (k * n)).eval (a + 1) * (ascPochhammer ℝ (s * n)).eval (b + 1) /
          ((ascPochhammer ℝ ((k + s) * n)).eval (a + b + 2) * z ^ n))
      ((z * Real.Gamma (a + b + 2) / (Real.Gamma (a + 1) * Real.Gamma (b + 1))) *
        ∫ x : ℝ in (0 : ℝ)..1, x ^ a * (1 - x) ^ b / (z - x ^ k * (1 - x) ^ s)) := by
  obtain ⟨hga, hgb, hgab⟩ := gamma_beta_ne_zero ha hb
  have hzm : 0 < |z| := abs_pos.mpr hz
  have hr0 : 0 ≤ r := by
    have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have h0 := hbound (1 / 2) hmem
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ s := by positivity
    nlinarith
  let F : ℕ → ℝ → ℝ := fun n x ↦
    x ^ (k * n + a) * (1 - x) ^ (s * n + b) / z ^ n
  let w : ℕ → ℝ → ℝ := fun n x ↦
    r ^ n * (x ^ a * (1 - x) ^ b)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioc 0 1)) := by
    intro n
    have hkn1 : 0 < (k : ℝ) * n + a + 1 := by
      have : (0 : ℝ) ≤ ((k * n : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at this; linarith
    have hsn1 : 0 < (s : ℝ) * n + b + 1 := by
      have : (0 : ℝ) ≤ ((s * n : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at this; linarith
    have hint := realBetaIntegral_convergent hkn1 hsn1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
    have hint' : Integrable (fun x : ℝ ↦ x ^ (k * n + a) * (1 - x) ^ (s * n + b))
        (volume.restrict (Ioc 0 1)) := by
      simpa only [IntegrableOn, add_sub_cancel_right] using hint
    simpa only [F, div_eq_mul_inv] using hint'.aestronglyMeasurable.mul_const _
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (Ioc 0 1)), ‖F n x‖ ≤ w n x := by
    intro n
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hxb : x ^ (k * n + a) = x ^ a * (x ^ k) ^ n := by
      have : k * n + a = a + ((k * n : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_add hx0, Real.rpow_natCast, pow_mul]
    have h1xb : (1 - x) ^ (s * n + b) = (1 - x) ^ b * ((1 - x) ^ s) ^ n := by
      have : s * n + b = b + ((s * n : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_add h1x, Real.rpow_natCast, pow_mul]
    have hratio : x ^ k * (1 - x) ^ s / |z| ≤ r := (div_le_iff₀ hzm).mpr (hbound x hx)
    simp only [F, w, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_pos (Real.rpow_pos_of_pos hx0 _),
      abs_of_pos (Real.rpow_pos_of_pos h1x _)]
    rw [hxb, h1xb]
    have hrew : x ^ a * (x ^ k) ^ n * ((1 - x) ^ b * ((1 - x) ^ s) ^ n) / |z| ^ n =
        (x ^ k * (1 - x) ^ s / |z|) ^ n * (x ^ a * (1 - x) ^ b) := by
      rw [div_pow, mul_pow]
      ring
    rw [hrew]
    gcongr
  have hw_sum : ∀ᵐ x ∂(volume.restrict (Ioc 0 1)), Summable (fun n ↦ w n x) := by
    filter_upwards with x
    exact (summable_geometric_of_lt_one hr0 hr).mul_right _
  have hw_int : Integrable (fun x ↦ ∑' n, w n x) (volume.restrict (Ioc 0 1)) := by
    have hint := realBetaIntegral_convergent (by linarith : 0 < a + 1) (by linarith : 0 < b + 1)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
    have heq : (fun x ↦ ∑' n, w n x) = fun x ↦ (1 - r)⁻¹ * (x ^ a * (1 - x) ^ b) := by
      ext x
      simp only [w, tsum_mul_right, tsum_geometric_of_lt_one hr0 hr]
    rw [heq]
    have hint' : Integrable (fun x : ℝ ↦ x ^ a * (1 - x) ^ b) (volume.restrict (Ioc 0 1)) := by
      simpa only [IntegrableOn, add_sub_cancel_right] using hint
    exact hint'.const_mul _
  have hsum_pt : ∀ᵐ x ∂(volume.restrict (Ioc 0 1)),
      HasSum (fun n ↦ F n x) (z * (x ^ a * (1 - x) ^ b / (z - x ^ k * (1 - x) ^ s))) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hq_abs : |x ^ k * (1 - x) ^ s / z| < 1 := by
      rw [abs_div, abs_of_nonneg (by positivity)]
      exact lt_of_le_of_lt ((div_le_iff₀ hzm).mpr (hbound x hx)) hr
    have hgeom := hasSum_geometric_of_abs_lt_one hq_abs
    have hmul := hgeom.mul_left (x ^ a * (1 - x) ^ b)
    have hsub_ne : z - x ^ k * (1 - x) ^ s ≠ 0 := by
      intro heq
      have : |x ^ k * (1 - x) ^ s / z| = 1 := by
        have h1 : x ^ k * (1 - x) ^ s = z := by linarith
        rw [h1, div_self hz, abs_one]
      linarith
    have hsum_val : (x ^ a * (1 - x) ^ b) * (1 - x ^ k * (1 - x) ^ s / z)⁻¹ =
        z * (x ^ a * (1 - x) ^ b / (z - x ^ k * (1 - x) ^ s)) := by
      field_simp [hz, hsub_ne]
    rw [hsum_val] at hmul
    convert hmul using 2 with n
    simp only [F]
    have hxb : x ^ (k * n + a) = x ^ a * (x ^ k) ^ n := by
      have : k * n + a = a + ((k * n : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_add hx0, Real.rpow_natCast, pow_mul]
    have h1xb : (1 - x) ^ (s * n + b) = (1 - x) ^ b * ((1 - x) ^ s) ^ n := by
      have : s * n + b = b + ((s * n : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_add h1x, Real.rpow_natCast, pow_mul]
    rw [hxb, h1xb, div_pow, mul_pow]
    ring
  have hdom := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 1))
    w hF_meas hF_bound hw_sum hw_int hsum_pt
  have hterm : ∀ n : ℕ, (∫ x in Ioc (0 : ℝ) 1, F n x) =
      (Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2)) *
        ((ascPochhammer ℝ (k * n)).eval (a + 1) * (ascPochhammer ℝ (s * n)).eval (b + 1) /
          ((ascPochhammer ℝ ((k + s) * n)).eval (a + b + 2) * z ^ n)) := by
    intro n
    have hkn : -1 < ((k * n : ℕ) : ℝ) + a := by
      have : (0 : ℝ) ≤ ((k * n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hsn : -1 < ((s * n : ℕ) : ℝ) + b := by
      have : (0 : ℝ) ≤ ((s * n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    simp only [F, div_eq_mul_inv, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const]
    push_cast at hkn hsn ⊢
    rw [integral_rpow_mul_one_sub_rpow hkn hsn]
    have hsum_exp : (k : ℝ) * n + a + ((s : ℝ) * n + b) + 2 =
        (k + s) * n + a + b + 2 := by ring
    rw [hsum_exp, gamma_beta_pochhammer_identity ha hb k s n]
    ring
  simp_rw [hterm] at hdom
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one] at hdom
  have hdom_scaled := hdom.mul_left
    (Real.Gamma (a + b + 2) / (Real.Gamma (a + 1) * Real.Gamma (b + 1)))
  have hcancel : (Real.Gamma (a + b + 2) / (Real.Gamma (a + 1) * Real.Gamma (b + 1))) *
      (Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2)) = 1 := by
    field_simp [hga, hgb, hgab]
  convert hdom_scaled using 1 with n
  · ext n
    rw [← mul_assoc, hcancel, one_mul]
  · rw [← mul_assoc]
    congr 1
    field_simp [hz, hga, hgb, hgab]

/-- Corollary of `hasSum_beta_geometric_series` when `1 < |z|` (since $x^k(1-x)^s \le 1$ on
$(0,1)$). -/
theorem hasSum_beta_geometric_series_of_one_lt_abs {a b z : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hz : 1 < |z|) (k s : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (ascPochhammer ℝ (k * n)).eval (a + 1) * (ascPochhammer ℝ (s * n)).eval (b + 1) /
          ((ascPochhammer ℝ ((k + s) * n)).eval (a + b + 2) * z ^ n))
      ((z * Real.Gamma (a + b + 2) / (Real.Gamma (a + 1) * Real.Gamma (b + 1))) *
        ∫ x : ℝ in (0 : ℝ)..1, x ^ a * (1 - x) ^ b / (z - x ^ k * (1 - x) ^ s)) := by
  have hz0 : z ≠ 0 := abs_pos.mp (by linarith)
  refine hasSum_beta_geometric_series ha hb hz0 (r := |z|⁻¹)
    (inv_lt_one_of_one_lt₀ hz) k s fun x hx ↦ ?_
  have hx1 : x ^ k ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
  have h1x1 : (1 - x) ^ s ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx.2.le) (by linarith [hx.1])
  rw [inv_mul_cancel₀ (by linarith : |z| ≠ 0)]
  nlinarith [pow_nonneg hx.1.le k]

/-- Integral form of equation (1.3):
$$\int_0^1 \frac{x^a(1-x)^b}{z - x^k(1-x)^s}\,dx =
\frac{\Gamma(a+1)\Gamma(b+1)}{z \cdot \Gamma(a+b+2)}
\sum_{n=0}^\infty \frac{(a+1)_{kn}(b+1)_{sn}}{(a+b+2)_{(k+s)n} z^n}.$$ -/
theorem beta_geometric_series_integral {a b z r : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hz : z ≠ 0) (hr : r < 1) (k s : ℕ)
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ k * (1 - x) ^ s ≤ r * |z|) :
    ∫ x : ℝ in (0 : ℝ)..1, x ^ a * (1 - x) ^ b / (z - x ^ k * (1 - x) ^ s) =
      (Real.Gamma (a + 1) * Real.Gamma (b + 1) / (z * Real.Gamma (a + b + 2))) *
        ∑' n : ℕ,
          (ascPochhammer ℝ (k * n)).eval (a + 1) * (ascPochhammer ℝ (s * n)).eval (b + 1) /
            ((ascPochhammer ℝ ((k + s) * n)).eval (a + b + 2) * z ^ n) := by
  obtain ⟨hga, hgb, hgab⟩ := gamma_beta_ne_zero ha hb
  have htsum := (hasSum_beta_geometric_series ha hb hz hr k s hbound).tsum_eq
  rw [htsum, ← mul_assoc]
  have hcancel : (Real.Gamma (a + 1) * Real.Gamma (b + 1) / (z * Real.Gamma (a + b + 2))) *
      (z * Real.Gamma (a + b + 2) / (Real.Gamma (a + 1) * Real.Gamma (b + 1))) = 1 := by
    field_simp [hz, hga, hgb, hgab]
  rw [hcancel, one_mul]

/-! ### Polynomial Division Acceleration Theorem (Equations 2.3, 1.4) -/

/-- The polynomial acceleration weight $w_n$ in equation (1.4):
$$w_n = \sum_{m=0}^{\deg Q} a_m \prod_{g=1}^m \frac{a + g + kn}{a + b + g + 1 + (k + s)n}.$$ -/
noncomputable def betaAccelWeight (Q : ℝ[X]) (a b : ℝ) (k s n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (Q.natDegree + 1),
    Q.coeff m *
      ∏ g ∈ Finset.Icc 1 m, (a + g + k * n) / (a + b + g + 1 + (k + s) * n)

theorem betaAccelWeight_def (Q : ℝ[X]) (a b : ℝ) (k s n : ℕ) :
    betaAccelWeight Q a b k s n =
      ∑ m ∈ Finset.range (Q.natDegree + 1),
        Q.coeff m *
          ∏ g ∈ Finset.Icc 1 m, (a + g + k * n) / (a + b + g + 1 + (k + s) * n) :=
  rfl

/-- Polynomial-division acceleration identity (equation (1.4)): if
$P(x) Q(x) = z - x^k(1-x)^s$ with $P(x) \neq 0$ on $(0, 1)$, then
$$\int_0^1 \frac{x^a(1-x)^b}{P(x)}\,dx = \int_0^1 \frac{Q(x) x^a(1-x)^b}{z - x^k(1-x)^s}\,dx =
\frac{\Gamma(a+1)\Gamma(b+1)}{z \cdot \Gamma(a+b+2)}
\sum_{n=0}^\infty \frac{(a+1)_{kn}(b+1)_{sn}}{(a+b+2)_{(k+s)n} z^n} w_n.$$ -/
theorem hasSum_beta_polynomial_acceleration {a b z r : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hz : z ≠ 0) (hr : r < 1) (k s : ℕ)
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ k * (1 - x) ^ s ≤ r * |z|)
    (P Q : ℝ[X])
    (hPQ : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x * Q.eval x = z - x ^ k * (1 - x) ^ s)
    (hP_ne : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (Real.Gamma (a + 1) * Real.Gamma (b + 1) / (z * Real.Gamma (a + b + 2))) *
          ((ascPochhammer ℝ (k * n)).eval (a + 1) * (ascPochhammer ℝ (s * n)).eval (b + 1) /
            ((ascPochhammer ℝ ((k + s) * n)).eval (a + b + 2) * z ^ n)) *
          betaAccelWeight Q a b k s n)
      (∫ x : ℝ in (0 : ℝ)..1, x ^ a * (1 - x) ^ b / P.eval x) := by
  obtain ⟨hga, hgb, hgab⟩ := gamma_beta_ne_zero ha hb
  have hterm_hasSum : ∀ m ∈ Finset.range (Q.natDegree + 1),
      HasSum
        (fun n : ℕ ↦
          (Real.Gamma (a + 1) * Real.Gamma (b + 1) / (z * Real.Gamma (a + b + 2))) *
            ((ascPochhammer ℝ (k * n)).eval (a + 1) * (ascPochhammer ℝ (s * n)).eval (b + 1) /
              ((ascPochhammer ℝ ((k + s) * n)).eval (a + b + 2) * z ^ n)) *
            (Q.coeff m *
              ∏ g ∈ Finset.Icc 1 m, (a + g + k * n) / (a + b + g + 1 + (k + s) * n)))
        (Q.coeff m *
          ∫ x : ℝ in (0 : ℝ)..1, x ^ (a + m) * (1 - x) ^ b / (z - x ^ k * (1 - x) ^ s)) := by
    intro m _
    have ham : -1 < a + m := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have h13 := hasSum_beta_geometric_series ham hb hz hr k s hbound
    have h13' := h13.mul_left
      (Q.coeff m * (Real.Gamma (a + m + 1) * Real.Gamma (b + 1) /
        (z * Real.Gamma (a + m + b + 2))))
    have hcancel : (Real.Gamma (a + m + 1) * Real.Gamma (b + 1) /
          (z * Real.Gamma (a + m + b + 2))) *
        (z * Real.Gamma (a + m + b + 2) /
          (Real.Gamma (a + m + 1) * Real.Gamma (b + 1))) = 1 := by
      have h1 : Real.Gamma (a + m + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have h2 : Real.Gamma (a + m + b + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      field_simp [hz, h1, hgb, h2]
    convert h13' using 1
    · ext n
      have hg_num := gamma_add_nat_eq_prod ha m
      have hg_den := gamma_add_two_nat_eq_prod (a := a) (b := b) (by linarith) m
      have hp_num := ascPochhammer_eval_shift_prod a k n m
      have hp_den := ascPochhammer_eval_shift_prod_add_two a b k s n m
      have hprod_a : ∏ g ∈ Finset.Icc 1 m, (a + g) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun g hg ↦ ?_
        have hg1 : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hg).1
        linarith
      have hprod_ab : ∏ g ∈ Finset.Icc 1 m, (a + b + g + 1) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun g hg ↦ ?_
        have hg1 : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hg).1
        linarith
      have hprod_abn : ∏ g ∈ Finset.Icc 1 m, (a + b + g + 1 + (k + s) * n) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun g hg ↦ ?_
        have hg1 : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hg).1
        have hkn0 : (0 : ℝ) ≤ (((k + s) * n : ℕ) : ℝ) := Nat.cast_nonneg _
        push_cast at hkn0
        linarith
      have hpoch_den1 : (ascPochhammer ℝ ((k + s) * n)).eval (a + b + 2) ≠ 0 := by
        rw [ascPochhammer_eval_eq_prod_range]
        exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
      have hpoch_den2 : (ascPochhammer ℝ ((k + s) * n)).eval (a + m + b + 2) ≠ 0 := by
        rw [ascPochhammer_eval_eq_prod_range]
        refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have habm : a + m + b + 2 = a + b + m + 2 := by ring
      rw [Finset.prod_div_distrib, habm, hg_num, hg_den]
      have hp_num' : (ascPochhammer ℝ (k * n)).eval (a + m + 1) =
          (∏ g ∈ Finset.Icc 1 m, (a + g + k * n)) * (ascPochhammer ℝ (k * n)).eval (a + 1) /
            ∏ g ∈ Finset.Icc 1 m, (a + g) := (eq_div_iff hprod_a).mpr hp_num
      have hp_den' : (ascPochhammer ℝ ((k + s) * n)).eval (a + b + m + 2) =
          (∏ g ∈ Finset.Icc 1 m, (a + b + g + 1 + (k + s) * n)) *
            (ascPochhammer ℝ ((k + s) * n)).eval (a + b + 2) /
            ∏ g ∈ Finset.Icc 1 m, (a + b + g + 1) := (eq_div_iff hprod_ab).mpr hp_den
      rw [habm] at hpoch_den2
      rw [hp_num', hp_den']
      field_simp [hz, hga, hgb, hgab, hprod_a, hprod_ab, hprod_abn, hpoch_den1, hpoch_den2]
    · rw [← mul_assoc]
      congr 1
      rw [mul_assoc, hcancel, mul_one]
  have hsum_all := hasSum_sum hterm_hasSum
  have h_int_eq : (∑ m ∈ Finset.range (Q.natDegree + 1),
      Q.coeff m * ∫ x : ℝ in (0 : ℝ)..1, x ^ (a + m) * (1 - x) ^ b / (z - x ^ k * (1 - x) ^ s)) =
      ∫ x : ℝ in (0 : ℝ)..1, x ^ a * (1 - x) ^ b / P.eval x := by
    have hzm : 0 < |z| := abs_pos.mpr hz
    have hsub_lb : ∀ x ∈ Ioo (0 : ℝ) 1, (1 - r) * |z| ≤ |z - x ^ k * (1 - x) ^ s| := by
      intro x hx
      have hb := hbound x hx
      have htri : |z| - |x ^ k * (1 - x) ^ s| ≤ |z - x ^ k * (1 - x) ^ s| :=
        abs_sub_abs_le_abs_sub z (x ^ k * (1 - x) ^ s)
      have hpos : 0 ≤ x ^ k * (1 - x) ^ s :=
        mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2.le) _)
      rw [abs_of_nonneg hpos] at htri
      linarith
    have hint_m : ∀ m ∈ Finset.range (Q.natDegree + 1),
        Integrable (fun x : ℝ ↦ x ^ (a + m) * (1 - x) ^ b / (z - x ^ k * (1 - x) ^ s))
          (volume.restrict (Ioc 0 1)) := by
      intro m _
      have ham1 : 0 < a + m + 1 := by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hb1' : 0 < b + 1 := by linarith
      have hbase := realBetaIntegral_convergent ham1 hb1'
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hbase
      have hbase' : Integrable (fun x : ℝ ↦ x ^ (a + m) * (1 - x) ^ b)
          (volume.restrict (Ioc 0 1)) := by
        simpa only [IntegrableOn, add_sub_cancel_right] using hbase
      have hdom_g : Integrable (fun x : ℝ ↦ ((1 - r) * |z|)⁻¹ * (x ^ (a + m) * (1 - x) ^ b))
          (volume.restrict (Ioc 0 1)) :=
        hbase'.const_mul _
      refine hdom_g.mono' ?_ ?_
      · simp only [div_eq_mul_inv]
        have hmeas : Measurable fun x : ℝ ↦ z - x ^ k * (1 - x) ^ s := by fun_prop
        exact hbase'.aestronglyMeasurable.mul hmeas.inv.aestronglyMeasurable
      · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hpos_num : 0 ≤ x ^ (a + m) * (1 - x) ^ b :=
          mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hpos_num, div_eq_mul_inv, mul_comm]
        gcongr
        exact hsub_lb x hx
    simp_rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    have hint_sum : ∀ N : ℕ, (∀ m ∈ Finset.range N,
        Integrable (fun x : ℝ ↦ Q.coeff m * (x ^ (a + m) * (1 - x) ^ b / (z - x ^ k * (1 - x) ^ s)))
          (volume.restrict (Ioc 0 1))) →
        ((∑ m ∈ Finset.range N,
          ∫ x : ℝ in Ioc (0 : ℝ) 1,
            Q.coeff m * (x ^ (a + m) * (1 - x) ^ b / (z - x ^ k * (1 - x) ^ s))) =
        ∫ x : ℝ in Ioc (0 : ℝ) 1,
          ∑ m ∈ Finset.range N,
            Q.coeff m * (x ^ (a + m) * (1 - x) ^ b / (z - x ^ k * (1 - x) ^ s))) ∧
        Integrable (fun x : ℝ ↦ ∑ m ∈ Finset.range N,
          Q.coeff m * (x ^ (a + m) * (1 - x) ^ b / (z - x ^ k * (1 - x) ^ s)))
          (volume.restrict (Ioc 0 1)) := by
      intro N
      induction N with
      | zero => intro _; exact ⟨by simp, by simp⟩
      | succ N ih =>
        intro hN
        have hN' := ih fun m hm ↦
          hN m (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)))
        have hlast := hN N (Finset.self_mem_range_succ N)
        refine ⟨?_, ?_⟩
        · simp only [Finset.sum_range_succ]
          rw [hN'.1, ← integral_add hN'.2 hlast]
        · simp only [Finset.sum_range_succ]
          exact hN'.2.add hlast
    rw [(hint_sum (Q.natDegree + 1) fun m hm ↦ (hint_m m hm).const_mul _).1]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have hne1 : ∀ᵐ x : ℝ, x ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hne1] with x hxne hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 hxne
    have hPQx := hPQ x ⟨hx0, hx1⟩
    have hPx := hP_ne x ⟨hx0, hx1⟩
    have hQx : Q.eval x ≠ 0 := by
      intro hQ0
      rw [hQ0, mul_zero] at hPQx
      have : |x ^ k * (1 - x) ^ s / z| = 1 := by
        have h1 : x ^ k * (1 - x) ^ s = z := by linarith
        rw [h1, div_self hz, abs_one]
      have hlt : |x ^ k * (1 - x) ^ s / z| < 1 := by
        have hpos : 0 ≤ x ^ k * (1 - x) ^ s :=
          mul_nonneg (pow_nonneg hx0.le _) (pow_nonneg (sub_nonneg.mpr hx1.le) _)
        rw [abs_div, abs_of_nonneg hpos]
        exact lt_of_le_of_lt ((div_le_iff₀ hzm).mpr (hbound x ⟨hx0, hx1⟩)) hr
      linarith
    rw [Q.eval_eq_sum_range] at hPQx hQx
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    have hnum : (∑ i ∈ Finset.range (Q.natDegree + 1),
        Q.coeff i * (x ^ (a + i) * (1 - x) ^ b)) =
        (∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * x ^ i) *
          (x ^ a * (1 - x) ^ b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.rpow_add hx0, Real.rpow_natCast]
      ring
    rw [hnum, ← hPQx]
    field_simp [hPx, hQx]
  rw [h_int_eq] at hsum_all
  convert hsum_all using 1 with n
  ext n
  rw [betaAccelWeight_def, Finset.mul_sum]

/-- `tsum` form of equation (1.4):
$$\int_0^1 \frac{x^a(1-x)^b}{P(x)}\,dx =
\frac{\Gamma(a+1)\Gamma(b+1)}{z \cdot \Gamma(a+b+2)}
\sum_{n=0}^\infty \frac{(a+1)_{kn}(b+1)_{sn}}{(a+b+2)_{(k+s)n} z^n} w_n.$$ -/
theorem beta_polynomial_acceleration {a b z r : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hz : z ≠ 0) (hr : r < 1) (k s : ℕ)
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ k * (1 - x) ^ s ≤ r * |z|)
    (P Q : ℝ[X])
    (hPQ : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x * Q.eval x = z - x ^ k * (1 - x) ^ s)
    (hP_ne : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x ≠ 0) :
    ∫ x : ℝ in (0 : ℝ)..1, x ^ a * (1 - x) ^ b / P.eval x =
      ∑' n : ℕ,
        (Real.Gamma (a + 1) * Real.Gamma (b + 1) / (z * Real.Gamma (a + b + 2))) *
          ((ascPochhammer ℝ (k * n)).eval (a + 1) * (ascPochhammer ℝ (s * n)).eval (b + 1) /
            ((ascPochhammer ℝ ((k + s) * n)).eval (a + b + 2) * z ^ n)) *
          betaAccelWeight Q a b k s n :=
  (hasSum_beta_polynomial_acceleration ha hb hz hr k s hbound P Q hPQ hP_ne).tsum_eq.symm

end Papers.arxiv_2402_08693
