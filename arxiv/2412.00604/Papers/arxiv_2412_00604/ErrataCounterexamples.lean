module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Beckett Y. Zhou, Tim
   Albring, Nicolas R. Gauger, "Windowing Regularization Techniques for Unsteady Aerodynamic
   Shape Optimization", arXiv:2412.00604, https://arxiv.org/abs/2412.00604, DOI:
   https://doi.org/10.2514/1.J059983. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00604.WindowingDefs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Verified Source Discrepancies and Explicit Counterexamples for `arXiv:2412.00604`

This module formalizes two mathematical errata in `main.tex`
(lines 110–139 and line 342) together with explicit Lean 4 counterexamples:

1. **Erratum 1 (Missing piecewise higher regularity of $w^{(l+1)}$)**:
   - For $l = 0$ ($p = 1$): `lacunaryC0Window` is a normalized $C^0(\mathbb{R}, \mathbb{R})$
     windowing function (`isSmoothWindow_lacunaryC0Window`) whose windowed averages of
     $g(t) = \cos(2\pi t)$ along $M_m = 2^{m+2}$ satisfy
     $|J_w(M_m) - J| = (2 c_0 (m + 2)^2)^{-1}$ (`windowedAverage_lacunaryC0Window_cos`),
     refuting $\mathcal{O}(k^{-1})$ convergence (`not_bigO_inv_k_lacunaryC0Window`).
   - For $l = 1$ ($p = 3$): `lacunaryC1Window` is a normalized $C^1(\mathbb{R}, \mathbb{R})$
     windowing function (`isSmoothWindow_lacunaryC1Window`) whose windowed averages of
     $g(t) = \cos(2\pi t)$ along $M_m = 2^{m+2}$ satisfy
     $|J_w(M_m) - J| = (4\pi c_1 \cdot 2^{m+2} (m + 2)^2)^{-1}$
     (`windowedAverage_lacunaryC1Window_cos`), refuting $\mathcal{O}(k^{-3})$ convergence
     (`not_bigO_inv_k_cube_lacunaryC1Window`).

2. **Erratum 2 (Impossibility of exponential convergence $\mathcal{O}(e^{-\alpha M})$)**:
   - `no_exponential_convergence_for_smooth_window`: for any $C^1$ windowing function $w$
     (in particular any $C^\infty$ window), no constants $C > 0, \alpha > 0$ can satisfy
     $|J_w(M) - J| \le C e^{-\alpha M}$ for all smooth $1$-periodic observables $g$ with
     $\|g\|_\infty \le 1$ and all real $M \ge 1$.
   - `no_exponential_convergence_bumpWindow`: specialization to `bumpWindow`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2412_00604

/-! ### 1. Trigonometric Integrals and Asymptotic Helpers -/

section TrigAndAsymptotics

private lemma integral_cos_two_pi_int_mul {n : ℤ} (hn : n ≠ 0) :
    (∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ) * u)) = 0 := by
  have hc : (2 * Real.pi * (n : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
  let F : ℝ → ℝ := fun u ↦ Real.sin (2 * Real.pi * (n : ℝ) * u) / (2 * Real.pi * (n : ℝ))
  have hF : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.cos (2 * Real.pi * (n : ℝ) * u)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * (n : ℝ) * x)
        (2 * Real.pi * (n : ℝ)) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * (n : ℝ))
    simpa [F, mul_div_cancel_right₀ _ hc] using h1.sin.div_const (2 * Real.pi * (n : ℝ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hsin : Real.sin (2 * Real.pi * (n : ℝ) * 1) = 0 := by
    rw [show 2 * Real.pi * (n : ℝ) * 1 = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi (2 * n)
  dsimp only [F]
  rw [hsin, mul_zero, Real.sin_zero]
  ring

private lemma integral_sin_two_pi_one :
    (∫ u in (0 : ℝ)..1, Real.sin (2 * Real.pi * u)) = 0 := by
  have hc : (2 * Real.pi) ≠ 0 := by positivity
  let F : ℝ → ℝ := fun u ↦ -Real.cos (2 * Real.pi * u) / (2 * Real.pi)
  have hF : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (2 * Real.pi * u)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
    convert h1.cos.neg.div_const (2 * Real.pi) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp [F, Real.cos_two_pi]

private lemma periodAverage_cos_two_pi :
    periodAverage (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 1 = 0 := by
  rw [periodAverage_def, zero_add, inv_one, one_mul]
  simpa using integral_cos_two_pi_int_mul (n := 1) one_ne_zero

private lemma periodAverage_sin_two_pi :
    periodAverage (fun t : ℝ ↦ Real.sin (2 * Real.pi * t)) 0 1 = 0 := by
  rw [periodAverage_def, zero_add, inv_one, one_mul]
  exact integral_sin_two_pi_one

private lemma integral_one_sub_cos_mul_cos (j m : ℕ) :
    (∫ u in (0 : ℝ)..1,
      (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * u)) *
        Real.cos (2 * Real.pi * (2 ^ (m + 2) : ℕ) * u)) =
      if j = m then -(1 / 2 : ℝ) else 0 := by
  let a : ℤ := (2 ^ (j + 2) : ℕ)
  let b : ℤ := (2 ^ (m + 2) : ℕ)
  have h_eq : (fun u : ℝ ↦
      (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * u)) *
        Real.cos (2 * Real.pi * (2 ^ (m + 2) : ℕ) * u)) =
      fun u : ℝ ↦ Real.cos (2 * Real.pi * (b : ℝ) * u) -
        ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((a + b : ℤ) : ℝ) * u) +
          (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((a - b : ℤ) : ℝ) * u)) := by
    ext u
    have hprod : 2 * Real.cos (2 * Real.pi * (a : ℝ) * u) *
        Real.cos (2 * Real.pi * (b : ℝ) * u) =
        Real.cos (2 * Real.pi * ((a + b : ℤ) : ℝ) * u) +
          Real.cos (2 * Real.pi * ((a - b : ℤ) : ℝ) * u) := by
      rw [show 2 * Real.pi * ((a + b : ℤ) : ℝ) * u =
          2 * Real.pi * (a : ℝ) * u + 2 * Real.pi * (b : ℝ) * u by push_cast; ring,
        show 2 * Real.pi * ((a - b : ℤ) : ℝ) * u =
          2 * Real.pi * (a : ℝ) * u - 2 * Real.pi * (b : ℝ) * u by push_cast; ring,
        Real.cos_add, Real.cos_sub]
      ring
    change (1 - Real.cos (2 * Real.pi * (a : ℝ) * u)) * Real.cos (2 * Real.pi * (b : ℝ) * u) = _
    linarith
  have hint : ∀ c : ℤ, IntervalIntegrable
      (fun u : ℝ ↦ Real.cos (2 * Real.pi * (c : ℝ) * u)) volume 0 1 := fun c ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [h_eq, intervalIntegral.integral_sub (hint b)
      ((hint (a + b)).const_mul _ |>.add ((hint (a - b)).const_mul _)),
    intervalIntegral.integral_add ((hint (a + b)).const_mul _) ((hint (a - b)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_two_pi_int_mul (by positivity : b ≠ 0),
    integral_cos_two_pi_int_mul (by positivity : a + b ≠ 0), mul_zero, zero_add]
  by_cases hjm : j = m
  · subst hjm
    have hzero : ((a - b : ℤ) : ℝ) = 0 := by simp [a, b]
    rw [hzero]
    simp
  · have hne_pow : (2 ^ (j + 2) : ℕ) ≠ 2 ^ (m + 2) := fun hpow ↦
      hjm (Nat.add_right_cancel (Nat.pow_right_injective (by norm_num) hpow))
    rw [integral_cos_two_pi_int_mul (by dsimp only [a, b]; omega : a - b ≠ 0)]
    simp [hjm]

private lemma add_three_le_two_pow_add_two (k : ℕ) : k + 3 ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ']; omega

private lemma exists_nat_mul_sq_lt_two_pow (B : ℝ) :
    ∃ m : ℕ, B * ((m : ℝ) + 2) ^ 2 < ((2 ^ (m + 2) : ℕ) : ℝ) := by
  let K : ℕ := Nat.ceil B
  let k : ℕ := K + 6
  let m : ℕ := 3 * k
  refine ⟨m, ?_⟩
  have hm2 : m + 2 ≤ 2 ^ (k + 4) := by
    have hk3 := add_three_le_two_pow_add_two k
    have h3 : 4 * 2 ^ (k + 2) = 2 ^ (k + 4) := by
      rw [show k + 4 = (k + 2) + 2 by omega, pow_add]; ring
    omega
  have hsq : (m + 2) ^ 2 ≤ 2 ^ (2 * k + 8) :=
    (Nat.pow_le_pow_left hm2 2).trans_eq (by rw [← pow_mul, show (k + 4) * 2 = 2 * k + 8 by ring])
  have hnat_le : 2 ^ K * (m + 2) ^ 2 ≤ 2 ^ (m + 2) := by
    rw [show 2 ^ (m + 2) = 2 ^ K * 2 ^ (2 * k + 8) by rw [← pow_add]; congr 1; omega]
    exact Nat.mul_le_mul_left (2 ^ K) hsq
  have hK_lt : B < ((2 ^ K : ℕ) : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil B) (Nat.cast_lt.mpr (Nat.lt_pow_self one_lt_two))
  calc B * ((m : ℝ) + 2) ^ 2
      < ((2 ^ K : ℕ) : ℝ) * ((m : ℝ) + 2) ^ 2 := mul_lt_mul_of_pos_right hK_lt (by positivity)
    _ = ((2 ^ K * (m + 2) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((2 ^ (m + 2) : ℕ) : ℝ) := Nat.cast_le.mpr hnat_le

private lemma not_bigO_lacunary_rate {w : ℝ → ℝ} {A : ℝ} (hA : 0 < A) {r p : ℕ} (hrp : r < p)
    (herr : ∀ m : ℕ,
      |windowedAverage w (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) (2 ^ (m + 2)) -
          periodAverage (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 1| =
        (A * ((2 ^ (m + 2) : ℕ) : ℝ) ^ r * ((m : ℝ) + 2) ^ 2)⁻¹) :
    ¬ ∃ C > 0, ∀ m : ℕ,
      |windowedAverage w (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) (2 ^ (m + 2)) -
          periodAverage (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 1| ≤
        C * ((2 ^ (m + 2) : ℕ) : ℝ)⁻¹ ^ p := by
  rintro ⟨C, _, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_mul_sq_lt_two_pow (C * A)
  have hCm := hC m
  rw [herr m] at hCm
  set x : ℝ := ((2 ^ (m + 2) : ℕ) : ℝ)
  have hM : 0 < x := by positivity
  have hden : 0 < A * ((m : ℝ) + 2) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hCm (pow_pos hM p).le
  have hlhs : x ^ p * (A * x ^ r * ((m : ℝ) + 2) ^ 2)⁻¹ =
      x ^ (p - r) * (A * ((m : ℝ) + 2) ^ 2)⁻¹ := by
    rw [show p = (p - r) + r by omega, pow_add]
    field_simp
    congr 1
    omega
  have hrhs : x ^ p * (C * x⁻¹ ^ p) = C := by rw [inv_pow]; field_simp
  rw [hlhs, hrhs] at hmul
  have hle_pr : x ^ (p - r) ≤ (C * A) * ((m : ℝ) + 2) ^ 2 := by
    calc x ^ (p - r)
        = x ^ (p - r) * (A * ((m : ℝ) + 2) ^ 2)⁻¹ * (A * ((m : ℝ) + 2) ^ 2) := by
          rw [mul_assoc, inv_mul_cancel₀ hden.ne', mul_one]
      _ ≤ C * (A * ((m : ℝ) + 2) ^ 2) := mul_le_mul_of_nonneg_right hmul hden.le
      _ = (C * A) * ((m : ℝ) + 2) ^ 2 := by ring
  have h1M : (1 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast Nat.one_le_two_pow
  linarith [le_self_pow₀ h1M (by omega : p - r ≠ 0)]

end TrigAndAsymptotics

/-! ### 2. General Lacunary Cosine Series Machinery -/

section LacunarySeries

private noncomputable def lacunarySeries (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, a j * (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s))

private lemma summable_inv_add_two_sq : Summable (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹ ^ 2) := by
  have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine ((summable_nat_add_iff 2).mpr h2).congr fun j ↦ ?_
  simp only [Nat.cast_add, Nat.cast_ofNat, inv_pow]

private lemma norm_lacunaryTerm_le (a : ℕ → ℝ) (j : ℕ) (s : ℝ) :
    ‖a j * (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s))‖ ≤ 2 * |a j| := by
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s)| ≤ 1 := Real.abs_cos_le_one _
  have h2 : |1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s)| ≤ 2 := by
    linarith [abs_sub (1 : ℝ) (Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s)),
      abs_one (α := ℝ)]
  calc |a j| * |1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s)|
      ≤ |a j| * 2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = 2 * |a j| := mul_comm _ _

private lemma lacunarySeries_zero (a : ℕ → ℝ) : lacunarySeries a 0 = 0 := by
  simp [lacunarySeries]

private lemma lacunarySeries_one (a : ℕ → ℝ) : lacunarySeries a 1 = 0 := by
  have hterm : ∀ j : ℕ,
      a j * (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * 1)) = 0 := fun j ↦ by
    have hcos : Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * 1) = 1 := by
      rw [show 2 * Real.pi * (2 ^ (j + 2) : ℕ) * 1 =
        ((2 ^ (j + 2) : ℕ) : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi (2 ^ (j + 2))
    rw [hcos, sub_self, mul_zero]
  simp only [lacunarySeries]
  rw [tsum_congr hterm, tsum_zero]

private lemma integral_lacunarySeries_mul {a : ℕ → ℝ} (ha : Summable (fun j ↦ |a j|))
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bd : ∀ u : ℝ, |φ u| ≤ 1) :
    (∫ u in (0 : ℝ)..1, lacunarySeries a u * φ u) =
      ∑' j : ℕ, a j *
        ∫ u in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * u)) * φ u := by
  let F : ℕ → ℝ → ℝ := fun j u ↦
    a j * (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * u)) * φ u
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hF_int : ∀ j : ℕ, Integrable (F j) μ := fun j ↦
    (by fun_prop : Continuous (F j)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF_norm : ∀ j : ℕ, ∫ u, ‖F j u‖ ∂μ ≤ 2 * |a j| := fun j ↦ by
    calc ∫ u, ‖F j u‖ ∂μ
        ≤ ∫ _u : ℝ, (2 * |a j|) ∂μ :=
          integral_mono (hF_int j).norm (integrable_const _) fun u ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (norm_lacunaryTerm_le a j u) (hφ_bd u)
              (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      _ = 2 * |a j| := by simp [μ, measureReal_def]
  have h_lhs : (∫ u in (0 : ℝ)..1, lacunarySeries a u * φ u) = ∫ u, (∑' j : ℕ, F j u) ∂μ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ (tsum_mul_right (f := fun j : ℕ ↦
      a j * (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * u)))).symm)
  have h_rhs : (∑' j : ℕ, a j *
      ∫ u in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * u)) * φ u) =
      ∑' j : ℕ, ∫ u, F j u ∂μ := by
    refine tsum_congr fun j ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp only [F, mul_assoc])
  rw [h_lhs, h_rhs, integral_tsum_of_summable_integral_norm hF_int
    ((ha.mul_left 2).of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm)]

private lemma integral_lacunarySeries_eq {a : ℕ → ℝ} (ha : Summable (fun j ↦ |a j|)) :
    (∫ s in (0 : ℝ)..1, lacunarySeries a s) = ∑' j : ℕ, a j := by
  have h := integral_lacunarySeries_mul ha (φ := fun _ ↦ (1 : ℝ)) continuous_const
    (fun _ ↦ by norm_num)
  simp only [mul_one] at h
  rw [h]
  refine tsum_congr fun j ↦ ?_
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ Real.cos (2 * Real.pi * ((2 ^ (j + 2) : ℕ) : ℤ) * u)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [show (∫ u in (0 : ℝ)..1, 1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * u)) =
      (∫ _u in (0 : ℝ)..1, (1 : ℝ)) -
        ∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((2 ^ (j + 2) : ℕ) : ℤ) * u) by
      simpa using intervalIntegral.integral_sub intervalIntegrable_const hint2,
    integral_cos_two_pi_int_mul (by positivity)]
  simp

private lemma integral_lacunarySeries_mul_cos {a : ℕ → ℝ} (ha : Summable (fun j ↦ |a j|))
    (m : ℕ) :
    (∫ u in (0 : ℝ)..1,
      lacunarySeries a u * Real.cos (2 * Real.pi * (2 ^ (m + 2) : ℕ) * u)) = -(a m / 2) := by
  rw [integral_lacunarySeries_mul ha
    (φ := fun u : ℝ ↦ Real.cos (2 * Real.pi * (2 ^ (m + 2) : ℕ) * u))
    (by fun_prop) (fun u ↦ Real.abs_cos_le_one _)]
  have hterm : ∀ j : ℕ,
      a j * (∫ u in (0 : ℝ)..1,
        (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * u)) *
          Real.cos (2 * Real.pi * (2 ^ (m + 2) : ℕ) * u)) =
      if j = m then -(a m / 2) else 0 := fun j ↦ by
    rw [integral_one_sub_cos_mul_cos j m]
    split_ifs with hjm
    · subst hjm; ring
    · simp
  simp_rw [hterm]
  simp

private lemma integral_zeroExtendIoo_mul_eq (f g : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..1, zeroExtendIoo f u * g u) = ∫ u in (0 : ℝ)..1, f u * g u := by
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : {u : ℝ | ¬ (u ∈ Ι (0 : ℝ) 1 → zeroExtendIoo f u * g u = f u * g u)} ⊆ {1} := by
    intro u hu
    simp only [Set.mem_ofPred_eq, not_imp, mem_singleton_iff] at hu ⊢
    rw [uIoc_of_le zero_le_one] at hu
    by_contra hu1
    exact hu.2 (by rw [zeroExtendIoo_of_mem ⟨hu.1.1, lt_of_le_of_ne hu.1.2 hu1⟩])
  exact ae_iff.mpr (measure_mono_null hsub Real.volume_singleton)

private lemma isSmoothWindow_norm_lacunarySeries {l : ℕ} {a : ℕ → ℝ}
    (ha : Summable (fun j ↦ |a j|)) (c : ℝ) (hc : c = ∑' j : ℕ, a j) (hc_pos : 0 < c)
    (hcd_core : ContDiff ℝ l (lacunarySeries a))
    (hbd_core : ∀ j ≤ l,
      iteratedDeriv j (lacunarySeries a) 0 = 0 ∧ iteratedDeriv j (lacunarySeries a) 1 = 0) :
    IsSmoothWindow l (zeroExtendIoo (fun x ↦ c⁻¹ * lacunarySeries a x)) := by
  have hbd : ∀ j ≤ l,
      iteratedDeriv j (fun x ↦ c⁻¹ * lacunarySeries a x) 0 = 0 ∧
        iteratedDeriv j (fun x ↦ c⁻¹ * lacunarySeries a x) 1 = 0 := fun j hj ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      (hbd_core j hj).1, (hbd_core j hj).2, mul_zero]
    exact ⟨rfl, rfl⟩
  have hcd : ContDiff ℝ l (zeroExtendIoo (fun x ↦ c⁻¹ * lacunarySeries a x)) :=
    contDiff_zeroExtendIoo_of_iteratedDeriv_eq_zero l (contDiff_const.mul hcd_core) hbd
  refine ⟨⟨fun _ hs ↦ zeroExtendIoo_of_notMem hs, hcd.continuous.intervalIntegrable 0 1, ?_⟩,
    hcd⟩
  have h_eq : (∫ s in (0 : ℝ)..1, zeroExtendIoo (fun x ↦ c⁻¹ * lacunarySeries a x) s) =
      ∫ s in (0 : ℝ)..1, (c⁻¹ * lacunarySeries a s) * 1 := by
    simpa only [mul_one] using
      integral_zeroExtendIoo_mul_eq (fun x ↦ c⁻¹ * lacunarySeries a x) (fun _ ↦ 1)
  rw [h_eq]
  simp only [mul_one, intervalIntegral.integral_const_mul]
  rw [integral_lacunarySeries_eq ha, ← hc, inv_mul_cancel₀ hc_pos.ne']

private lemma windowedAverage_norm_lacunarySeries_cos {a : ℕ → ℝ}
    (ha : Summable (fun j ↦ |a j|)) (c : ℝ) (m : ℕ) :
    windowedAverage (zeroExtendIoo (fun x ↦ c⁻¹ * lacunarySeries a x))
        (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) (2 ^ (m + 2)) =
      -(c⁻¹ * (a m / 2)) := by
  let g : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * t)
  have hM : (0 : ℝ) < (2 ^ (m + 2) : ℝ) := by positivity
  rw [windowedAverage_eq_unit_integral _ g hM, integral_zeroExtendIoo_mul_eq]
  have h_mul : (∫ u in (0 : ℝ)..1,
      (c⁻¹ * lacunarySeries a u) * g ((2 ^ (m + 2) : ℝ) * u)) =
      c⁻¹ * ∫ u in (0 : ℝ)..1,
        lacunarySeries a u * Real.cos (2 * Real.pi * (2 ^ (m + 2) : ℕ) * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [g]
    rw [show ((2 ^ (m + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (m + 2) by push_cast; rfl,
      show 2 * Real.pi * ((2 : ℝ) ^ (m + 2) * u) =
        2 * Real.pi * (2 : ℝ) ^ (m + 2) * u by ring]
    ring
  rw [h_mul, integral_lacunarySeries_mul_cos ha m]
  ring

end LacunarySeries

/-! ### 3. Erratum 1: $C^0$ and $C^1$ Lacunary Counterexamples -/

section ErratumOne

private noncomputable def lacunaryC0Coeff (j : ℕ) : ℝ :=
  ((j : ℝ) + 2)⁻¹ ^ 2

private lemma summable_abs_lacunaryC0Coeff :
    Summable (fun j : ℕ ↦ |lacunaryC0Coeff j|) :=
  summable_inv_add_two_sq.congr fun j ↦ by simp [lacunaryC0Coeff]

/-- Unnormalized $C^0$ lacunary cosine series $\sum_{j=0}^\infty (j + 2)^{-2}
(1 - \cos(2\pi \cdot 2^{j+2} s))$. -/
@[expose] noncomputable def lacunaryC0Core (s : ℝ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 2)⁻¹ ^ 2 *
    (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s))

/-- Definitional expansion of `lacunaryC0Core`. -/
theorem lacunaryC0Core_def (s : ℝ) :
    lacunaryC0Core s =
      ∑' j : ℕ, ((j : ℝ) + 2)⁻¹ ^ 2 *
        (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s)) :=
  rfl

/-- Unit-interval normalization constant $c_0 = \sum_{j=0}^\infty (j + 2)^{-2}$ for
`lacunaryC0Window`. -/
@[expose] noncomputable def lacunaryC0Norm : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 2)⁻¹ ^ 2

/-- Definitional expansion of `lacunaryC0Norm`. -/
theorem lacunaryC0Norm_def :
    lacunaryC0Norm = ∑' j : ℕ, ((j : ℝ) + 2)⁻¹ ^ 2 :=
  rfl

/-- Positivity of `lacunaryC0Norm`. -/
theorem lacunaryC0Norm_pos : 0 < lacunaryC0Norm := by
  refine Summable.tsum_pos summable_inv_add_two_sq (fun j ↦ by positivity) 0 ?_
  norm_num

/-- Normalized $C^0(\mathbb{R}, \mathbb{R})$ lacunary counterexample window on $(0, 1)$. -/
@[expose] noncomputable def lacunaryC0Window (s : ℝ) : ℝ :=
  zeroExtendIoo (fun x ↦ lacunaryC0Norm⁻¹ * lacunaryC0Core x) s

/-- Definitional expansion of `lacunaryC0Window`. -/
theorem lacunaryC0Window_def (s : ℝ) :
    lacunaryC0Window s =
      if s ∈ Ioo (0 : ℝ) 1 then lacunaryC0Norm⁻¹ * lacunaryC0Core s else 0 :=
  rfl

@[simp, grind =]
theorem lacunaryC0Window_of_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    lacunaryC0Window s = lacunaryC0Norm⁻¹ * lacunaryC0Core s :=
  zeroExtendIoo_of_mem hs

@[simp, grind =]
theorem lacunaryC0Window_of_notMem {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) :
    lacunaryC0Window s = 0 :=
  zeroExtendIoo_of_notMem hs

/-- `lacunaryC0Window` is a normalized $C^0(\mathbb{R}, \mathbb{R})$ windowing function. -/
theorem isSmoothWindow_lacunaryC0Window : IsSmoothWindow 0 lacunaryC0Window := by
  have hcont : Continuous (lacunarySeries lacunaryC0Coeff) :=
    continuousOn_univ.mp <| continuousOn_tsum (fun j ↦ Continuous.continuousOn (by fun_prop))
      (summable_abs_lacunaryC0Coeff.mul_left 2) fun j s _ ↦
        norm_lacunaryTerm_le lacunaryC0Coeff j s
  refine isSmoothWindow_norm_lacunarySeries summable_abs_lacunaryC0Coeff
    lacunaryC0Norm lacunaryC0Norm_def lacunaryC0Norm_pos (contDiff_zero.mpr hcont) fun j hj ↦ ?_
  interval_cases j
  simp [lacunarySeries_zero, lacunarySeries_one]

/-- Exact error of `lacunaryC0Window` on $g(t) = \cos(2\pi t)$ along $M_m = 2^{m+2}$:
$|J_{w_0}(2^{m+2}) - J| = (2 c_0 (m + 2)^2)^{-1}$. -/
theorem windowedAverage_lacunaryC0Window_cos (m : ℕ) :
    |windowedAverage lacunaryC0Window
          (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) (2 ^ (m + 2)) -
        periodAverage (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 1| =
      (2 * lacunaryC0Norm * ((m : ℝ) + 2) ^ 2)⁻¹ := by
  rw [periodAverage_cos_two_pi, sub_zero]
  change |windowedAverage
      (zeroExtendIoo (fun x ↦ lacunaryC0Norm⁻¹ * lacunarySeries lacunaryC0Coeff x))
      (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) (2 ^ (m + 2))| = _
  rw [windowedAverage_norm_lacunarySeries_cos summable_abs_lacunaryC0Coeff lacunaryC0Norm m]
  simp only [lacunaryC0Coeff]
  have hc0 := lacunaryC0Norm_pos
  have hpos : 0 < 2 * lacunaryC0Norm * ((m : ℝ) + 2) ^ 2 := by positivity
  have h_simp : -(lacunaryC0Norm⁻¹ * (((m : ℝ) + 2)⁻¹ ^ 2 / 2)) =
      -(2 * lacunaryC0Norm * ((m : ℝ) + 2) ^ 2)⁻¹ := by field_simp
  rw [h_simp, abs_neg, abs_of_pos (inv_pos.mpr hpos)]

/-- Refutation of $\mathcal{O}(k^{-1})$ convergence for `lacunaryC0Window` ($l = 0$). -/
theorem not_bigO_inv_k_lacunaryC0Window :
    ¬ ∃ C > 0, ∀ m : ℕ,
      |windowedAverage lacunaryC0Window
            (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) (2 ^ (m + 2)) -
          periodAverage (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 1| ≤
        C * ((2 ^ (m + 2) : ℕ) : ℝ)⁻¹ ^ 1 := by
  refine not_bigO_lacunary_rate (mul_pos two_pos lacunaryC0Norm_pos) zero_lt_one fun m ↦ ?_
  rw [windowedAverage_lacunaryC0Window_cos m]
  simp

private noncomputable def lacunaryC1Coeff (j : ℕ) : ℝ :=
  (2 * Real.pi * (2 ^ (j + 2) : ℕ) * ((j : ℝ) + 2) ^ 2)⁻¹

private lemma abs_lacunaryC1Coeff_le (j : ℕ) :
    |lacunaryC1Coeff j| ≤ ((j : ℝ) + 2)⁻¹ ^ 2 := by
  have hpos : 0 < 2 * Real.pi * (2 ^ (j + 2) : ℕ) * ((j : ℝ) + 2) ^ 2 := by positivity
  rw [lacunaryC1Coeff, abs_of_pos (inv_pos.mpr hpos)]
  have hge : ((j : ℝ) + 2) ^ 2 ≤ 2 * Real.pi * (2 ^ (j + 2) : ℕ) * ((j : ℝ) + 2) ^ 2 := by
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi * (2 ^ (j + 2) : ℕ) := by
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hpow : (1 : ℝ) ≤ (2 ^ (j + 2) : ℕ) := by exact_mod_cast Nat.one_le_two_pow
      nlinarith
    nlinarith [sq_nonneg ((j : ℝ) + 2)]
  rw [inv_pow]
  exact inv_anti₀ (by positivity) hge

private lemma summable_abs_lacunaryC1Coeff :
    Summable (fun j : ℕ ↦ |lacunaryC1Coeff j|) :=
  summable_inv_add_two_sq.of_nonneg_of_le (fun _ ↦ abs_nonneg _) abs_lacunaryC1Coeff_le

/-- Unnormalized $C^1$ lacunary cosine series
$\sum_{j=0}^\infty (2\pi \cdot 2^{j+2} (j + 2)^2)^{-1} (1 - \cos(2\pi \cdot 2^{j+2} s))$. -/
@[expose] noncomputable def lacunaryC1Core (s : ℝ) : ℝ :=
  ∑' j : ℕ, (2 * Real.pi * (2 ^ (j + 2) : ℕ) * ((j : ℝ) + 2) ^ 2)⁻¹ *
    (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s))

/-- Definitional expansion of `lacunaryC1Core`. -/
theorem lacunaryC1Core_def (s : ℝ) :
    lacunaryC1Core s =
      ∑' j : ℕ, (2 * Real.pi * (2 ^ (j + 2) : ℕ) * ((j : ℝ) + 2) ^ 2)⁻¹ *
        (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s)) :=
  rfl

/-- Unit-interval normalization constant
$c_1 = \sum_{j=0}^\infty (2\pi \cdot 2^{j+2} (j + 2)^2)^{-1}$ for `lacunaryC1Window`. -/
@[expose] noncomputable def lacunaryC1Norm : ℝ :=
  ∑' j : ℕ, (2 * Real.pi * (2 ^ (j + 2) : ℕ) * ((j : ℝ) + 2) ^ 2)⁻¹

/-- Definitional expansion of `lacunaryC1Norm`. -/
theorem lacunaryC1Norm_def :
    lacunaryC1Norm =
      ∑' j : ℕ, (2 * Real.pi * (2 ^ (j + 2) : ℕ) * ((j : ℝ) + 2) ^ 2)⁻¹ :=
  rfl

/-- Positivity of `lacunaryC1Norm`. -/
theorem lacunaryC1Norm_pos : 0 < lacunaryC1Norm := by
  have hsum : Summable (fun j : ℕ ↦
      (2 * Real.pi * (2 ^ (j + 2) : ℕ) * ((j : ℝ) + 2) ^ 2)⁻¹) :=
    summable_abs_lacunaryC1Coeff.of_abs
  refine Summable.tsum_pos hsum (fun j ↦ ?_) 0 ?_ <;> positivity

private lemma hasDerivAt_lacunaryC1Core (s : ℝ) :
    HasDerivAt (lacunarySeries lacunaryC1Coeff)
      (∑' j : ℕ, ((j : ℝ) + 2)⁻¹ ^ 2 * Real.sin (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s)) s := by
  let g : ℕ → ℝ → ℝ := fun j x ↦
    lacunaryC1Coeff j * (1 - Real.cos (2 * Real.pi * (2 ^ (j + 2) : ℕ) * x))
  let g' : ℕ → ℝ → ℝ := fun j x ↦
    ((j : ℝ) + 2)⁻¹ ^ 2 * Real.sin (2 * Real.pi * (2 ^ (j + 2) : ℕ) * x)
  have hg : ∀ j x, HasDerivAt (g j) (g' j x) x := fun j x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * (2 ^ (j + 2) : ℕ) * y)
        (2 * Real.pi * (2 ^ (j + 2) : ℕ)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (2 ^ (j + 2) : ℕ))
    convert ((hasDerivAt_const x 1).fun_sub h1.cos).const_mul (lacunaryC1Coeff j) using 1
    dsimp only [g', lacunaryC1Coeff]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hg' : ∀ j x, ‖g' j x‖ ≤ ((j : ℝ) + 2)⁻¹ ^ 2 := fun j x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    simpa using mul_le_of_le_one_right (by positivity)
      (Real.abs_sin_le_one (2 * Real.pi * (2 ^ (j + 2) : ℕ) * x))
  exact hasDerivAt_tsum summable_inv_add_two_sq hg hg' (by simp [g] : Summable fun n ↦ g n 0) s

private lemma contDiff_one_lacunaryC1Core : ContDiff ℝ 1 (lacunarySeries lacunaryC1Coeff) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_lacunaryC1Core s).differentiableAt, ?_⟩
  rw [show deriv (lacunarySeries lacunaryC1Coeff) = fun s : ℝ ↦
      ∑' j : ℕ, ((j : ℝ) + 2)⁻¹ ^ 2 * Real.sin (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s) from
    funext fun s ↦ (hasDerivAt_lacunaryC1Core s).deriv]
  refine continuousOn_univ.mp <|
    continuousOn_tsum (fun j ↦ Continuous.continuousOn (by fun_prop))
      summable_inv_add_two_sq fun j s _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  simpa using mul_le_of_le_one_right (by positivity)
    (Real.abs_sin_le_one (2 * Real.pi * (2 ^ (j + 2) : ℕ) * s))

/-- Normalized $C^1(\mathbb{R}, \mathbb{R})$ lacunary counterexample window on $(0, 1)$. -/
@[expose] noncomputable def lacunaryC1Window (s : ℝ) : ℝ :=
  zeroExtendIoo (fun x ↦ lacunaryC1Norm⁻¹ * lacunaryC1Core x) s

/-- Definitional expansion of `lacunaryC1Window`. -/
theorem lacunaryC1Window_def (s : ℝ) :
    lacunaryC1Window s =
      if s ∈ Ioo (0 : ℝ) 1 then lacunaryC1Norm⁻¹ * lacunaryC1Core s else 0 :=
  rfl

@[simp, grind =]
theorem lacunaryC1Window_of_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    lacunaryC1Window s = lacunaryC1Norm⁻¹ * lacunaryC1Core s :=
  zeroExtendIoo_of_mem hs

@[simp, grind =]
theorem lacunaryC1Window_of_notMem {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) :
    lacunaryC1Window s = 0 :=
  zeroExtendIoo_of_notMem hs

/-- `lacunaryC1Window` is a normalized $C^1(\mathbb{R}, \mathbb{R})$ windowing function. -/
theorem isSmoothWindow_lacunaryC1Window : IsSmoothWindow 1 lacunaryC1Window := by
  have hd0 : deriv (lacunarySeries lacunaryC1Coeff) 0 = 0 := by
    rw [(hasDerivAt_lacunaryC1Core 0).deriv]; simp
  have hd1 : deriv (lacunarySeries lacunaryC1Coeff) 1 = 0 := by
    rw [(hasDerivAt_lacunaryC1Core 1).deriv]
    have hterm : ∀ j : ℕ,
        ((j : ℝ) + 2)⁻¹ ^ 2 * Real.sin (2 * Real.pi * (2 ^ (j + 2) : ℕ) * 1) = 0 := fun j ↦ by
      have hsin : Real.sin (2 * Real.pi * (2 ^ (j + 2) : ℕ) * 1) = 0 := by
        rw [show 2 * Real.pi * (2 ^ (j + 2) : ℕ) * 1 =
          ((2 * 2 ^ (j + 2) : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * 2 ^ (j + 2))
      rw [hsin, mul_zero]
    rw [tsum_congr hterm, tsum_zero]
  refine isSmoothWindow_norm_lacunarySeries summable_abs_lacunaryC1Coeff
    lacunaryC1Norm lacunaryC1Norm_def lacunaryC1Norm_pos contDiff_one_lacunaryC1Core
    fun j hj ↦ ?_
  interval_cases j
  · exact ⟨lacunarySeries_zero _, lacunarySeries_one _⟩
  · simpa only [iteratedDeriv_one] using ⟨hd0, hd1⟩

/-- Exact error of `lacunaryC1Window` on $g(t) = \cos(2\pi t)$ along $M_m = 2^{m+2}$:
$|J_{w_1}(2^{m+2}) - J| = (4\pi c_1 \cdot 2^{m+2} (m + 2)^2)^{-1}$. -/
theorem windowedAverage_lacunaryC1Window_cos (m : ℕ) :
    |windowedAverage lacunaryC1Window
          (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) (2 ^ (m + 2)) -
        periodAverage (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 1| =
      (4 * Real.pi * lacunaryC1Norm * 2 ^ (m + 2) * (m + 2) ^ 2)⁻¹ := by
  rw [periodAverage_cos_two_pi, sub_zero]
  change |windowedAverage
      (zeroExtendIoo (fun x ↦ lacunaryC1Norm⁻¹ * lacunarySeries lacunaryC1Coeff x))
      (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) (2 ^ (m + 2))| = _
  rw [windowedAverage_norm_lacunarySeries_cos summable_abs_lacunaryC1Coeff lacunaryC1Norm m]
  simp only [lacunaryC1Coeff]
  have hc1 := lacunaryC1Norm_pos
  have hpos : 0 < 4 * Real.pi * lacunaryC1Norm * (2 : ℝ) ^ (m + 2) * ((m : ℝ) + 2) ^ 2 := by
    positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc1_ne : lacunaryC1Norm ≠ 0 := lacunaryC1Norm_pos.ne'
  have h_simp : -(lacunaryC1Norm⁻¹ *
      ((2 * Real.pi * (2 ^ (m + 2) : ℕ) * ((m : ℝ) + 2) ^ 2)⁻¹ / 2)) =
      -(4 * Real.pi * lacunaryC1Norm * (2 : ℝ) ^ (m + 2) * ((m : ℝ) + 2) ^ 2)⁻¹ := by
    push_cast; field_simp; ring
  rw [h_simp, abs_neg, abs_of_pos (inv_pos.mpr hpos)]

/-- Refutation of $\mathcal{O}(k^{-3})$ convergence for `lacunaryC1Window` ($l = 1$). -/
theorem not_bigO_inv_k_cube_lacunaryC1Window :
    ¬ ∃ C > 0, ∀ m : ℕ,
      |windowedAverage lacunaryC1Window
            (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) (2 ^ (m + 2)) -
          periodAverage (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 1| ≤
        C * ((2 ^ (m + 2) : ℕ) : ℝ)⁻¹ ^ 3 := by
  have hA : 0 < 4 * Real.pi * lacunaryC1Norm :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) lacunaryC1Norm_pos
  refine not_bigO_lacunary_rate hA (by norm_num : (1 : ℕ) < 3) fun m ↦ ?_
  rw [windowedAverage_lacunaryC1Window_cos m]
  push_cast
  simp

end ErratumOne

/-! ### 4. Erratum 2: Impossibility of Exponential Convergence for Smooth Windows -/

section ErratumTwo

private lemma fourier_two_coe (n : ℤ) (x : ℝ) :
    fourier (T := (2 : ℝ)) n (x : AddCircle (2 : ℝ)) =
      Complex.exp (Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private lemma summable_exp_neg_mul_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (C : ℝ) :
    Summable (fun n : ℤ ↦ C * r ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using (summable_geometric_of_lt_one hr0 hr1).mul_left C,
    by simpa using (summable_geometric_of_lt_one hr0 hr1).mul_left C⟩

private lemma norm_cexp_pi_I_mul_le {R : ℝ} (n : ℤ) {z : ℂ} (hz : |z.im| ≤ R) :
    ‖Complex.exp (Real.pi * Complex.I * (n : ℂ) * z)‖ ≤ Real.exp (Real.pi * R * n.natAbs) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (Real.pi * Complex.I * (n : ℂ) * z).re = -(Real.pi * (n : ℝ) * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  calc -(Real.pi * (n : ℝ) * z.im)
      ≤ |-(Real.pi * (n : ℝ) * z.im)| := le_abs_self _
    _ = Real.pi * |(n : ℝ)| * |z.im| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    _ = Real.pi * (n.natAbs : ℝ) * |z.im| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    _ ≤ Real.pi * (n.natAbs : ℝ) * R := by gcongr
    _ = Real.pi * R * n.natAbs := by ring

private lemma norm_fourierCoeff_periodTwo_le {w : ℝ → ℝ} (hw : IsSmoothWindow 1 w)
    {C α : ℝ}
    (hexp : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → Function.Periodic g 1 → (∀ t : ℝ, |g t| ≤ 1) →
      ∀ M : ℝ, 1 ≤ M → |windowedAverage w g M - periodAverage g 0 1| ≤ C * Real.exp (-α * M))
    {n : ℤ} (hn : 2 ≤ n.natAbs) :
    ‖∫ x in (0 : ℝ)..1, (w x : ℂ) * Complex.exp (-Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ ≤
      2 * (C * Real.exp (-(α / 2) * (n.natAbs : ℝ))) := by
  let k : ℕ := n.natAbs
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn
  have hM1 : (1 : ℝ) ≤ (k : ℝ) / 2 := by linarith
  have hMpos : (0 : ℝ) < (k : ℝ) / 2 := by linarith
  have hbdCos : |∫ u in (0 : ℝ)..1, w u * Real.cos (Real.pi * (k : ℝ) * u)| ≤
      C * Real.exp (-(α / 2) * (k : ℝ)) := by
    have h := hexp (fun t ↦ Real.cos (2 * Real.pi * t))
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
      (fun t ↦ by simp [mul_add, Real.cos_add_two_pi])
      (fun t ↦ Real.abs_cos_le_one _) ((k : ℝ) / 2) hM1
    rw [periodAverage_cos_two_pi, sub_zero, windowedAverage_eq_unit_integral w _ hMpos] at h
    have hint_eq : (∫ x in (0 : ℝ)..1, w x * Real.cos (2 * Real.pi * ((k : ℝ) / 2 * x))) =
        ∫ u in (0 : ℝ)..1, w u * Real.cos (Real.pi * (k : ℝ) * u) :=
      intervalIntegral.integral_congr fun u _ ↦ by congr 2; ring
    rw [hint_eq, show -α * ((k : ℝ) / 2) = -(α / 2) * (k : ℝ) by ring] at h
    exact h
  have hbdSin : |∫ u in (0 : ℝ)..1, w u * Real.sin (Real.pi * (k : ℝ) * u)| ≤
      C * Real.exp (-(α / 2) * (k : ℝ)) := by
    have h := hexp (fun t ↦ Real.sin (2 * Real.pi * t))
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
      (fun t ↦ by simp [mul_add, Real.sin_add_two_pi])
      (fun t ↦ Real.abs_sin_le_one _) ((k : ℝ) / 2) hM1
    rw [periodAverage_sin_two_pi, sub_zero, windowedAverage_eq_unit_integral w _ hMpos] at h
    have hint_eq : (∫ x in (0 : ℝ)..1, w x * Real.sin (2 * Real.pi * ((k : ℝ) / 2 * x))) =
        ∫ u in (0 : ℝ)..1, w u * Real.sin (Real.pi * (k : ℝ) * u) :=
      intervalIntegral.integral_congr fun u _ ↦ by congr 2; ring
    rw [hint_eq, show -α * ((k : ℝ) / 2) = -(α / 2) * (k : ℝ) by ring] at h
    exact h
  have h_decomp : (fun x : ℝ ↦
      (w x : ℂ) * Complex.exp (-Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ (((w x * Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ) -
        Complex.I * ((w x * Real.sin (Real.pi * (n : ℝ) * x) : ℝ) : ℂ)) := by
    ext x
    have hexp_eq : Complex.exp (-Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) =
        ((Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ) -
          Complex.I * ((Real.sin (Real.pi * (n : ℝ) * x) : ℝ) : ℂ) := by
      rw [show -Real.pi * Complex.I * (n : ℂ) * (x : ℂ) =
        (((-Real.pi * (n : ℝ) * x : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show -Real.pi * (n : ℝ) * x = -(Real.pi * (n : ℝ) * x) by ring,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hexp_eq]; push_cast; ring
  have hw_cont : Continuous w := hw.contDiff.continuous
  rw [h_decomp, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hnorm_le :
      ‖((∫ x in (0 : ℝ)..1, w x * Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ) -
          Complex.I * ((∫ x in (0 : ℝ)..1, w x * Real.sin (Real.pi * (n : ℝ) * x) : ℝ) : ℂ)‖ ≤
        |∫ x in (0 : ℝ)..1, w x * Real.cos (Real.pi * (n : ℝ) * x)| +
          |∫ x in (0 : ℝ)..1, w x * Real.sin (Real.pi * (n : ℝ) * x)| :=
    (norm_sub_le _ _).trans_eq <| by
      rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
  have habs_cos : |∫ x in (0 : ℝ)..1, w x * Real.cos (Real.pi * (n : ℝ) * x)| =
      |∫ u in (0 : ℝ)..1, w u * Real.cos (Real.pi * (k : ℝ) * u)| := by
    rcases Int.natAbs_eq n with hn_pos | hn_neg
    · rw [hn_pos]; simp [k]
    · rw [hn_neg]; simp [k]
  have habs_sin : |∫ x in (0 : ℝ)..1, w x * Real.sin (Real.pi * (n : ℝ) * x)| =
      |∫ u in (0 : ℝ)..1, w u * Real.sin (Real.pi * (k : ℝ) * u)| := by
    rcases Int.natAbs_eq n with hn_pos | hn_neg
    · rw [hn_pos]; simp [k]
    · rw [hn_neg]
      have h_eq : (fun x : ℝ ↦ w x * Real.sin (Real.pi * ((-(n.natAbs : ℤ) : ℤ) : ℝ) * x)) =
          fun x : ℝ ↦ -(w x * Real.sin (Real.pi * (k : ℝ) * x)) := funext fun x ↦ by
        simp only [Int.cast_neg, Int.cast_natCast, k]
        rw [show Real.pi * -(n.natAbs : ℝ) * x = -(Real.pi * (n.natAbs : ℝ) * x) by ring,
          Real.sin_neg]
        ring
      rw [h_eq, intervalIntegral.integral_neg, abs_neg]
  linarith

/-- **Impossibility of exponential convergence for smooth compactly supported windows**:
for any $C^1(\mathbb{R}, \mathbb{R})$ windowing function $w$, there do not exist $C > 0$ and
$\alpha > 0$ such that $|J_w(M) - J| \le C e^{-\alpha M}$ for all smooth $1$-periodic
observables $g$ with $\|g\|_\infty \le 1$ and all real $M \ge 1$. -/
theorem no_exponential_convergence_for_smooth_window
    {w : ℝ → ℝ} (hw : IsSmoothWindow 1 w) :
    ¬ ∃ (C α : ℝ), 0 < C ∧ 0 < α ∧
      ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → Function.Periodic g 1 → (∀ t : ℝ, |g t| ≤ 1) →
        ∀ M : ℝ, 1 ≤ M →
          |windowedAverage w g M - periodAverage g 0 1| ≤ C * Real.exp (-α * M) := by
  rintro ⟨C, α, _, hα, hexp⟩
  have h2 : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  have hw_cont : Continuous w := hw.contDiff.continuous
  have hw_bd : (w 0 : ℂ) = (w 2 : ℂ) := by
    rw [hw.isWindowFunction.eq_zero_of_notMem_Ioo (by simp),
      hw.isWindowFunction.eq_zero_of_notMem_Ioo (by simp)]
  let w2 : C(AddCircle (2 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc 2 0 (fun x : ℝ ↦ (w x : ℂ)),
      AddCircle.liftIoc_zero_continuous hw_bd (by fun_prop)⟩
  have hw2_coe : ∀ x ∈ Icc (0 : ℝ) 2, w2 (x : AddCircle (2 : ℝ)) = (w x : ℂ) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [show ((0 : ℝ) : AddCircle (2 : ℝ)) = ((2 : ℝ) : AddCircle (2 : ℝ)) by
        simpa using (AddCircle.coe_add_period (2 : ℝ) (0 : ℝ)).symm]
      change AddCircle.liftIoc 2 0 (fun y : ℝ ↦ (w y : ℂ)) ((2 : ℝ) : AddCircle (2 : ℝ)) = _
      rw [AddCircle.liftIoc_zero_coe_apply (by norm_num)]
      exact hw_bd.symm
    · change AddCircle.liftIoc 2 0 (fun y : ℝ ↦ (w y : ℂ)) (x : AddCircle (2 : ℝ)) = _
      exact AddCircle.liftIoc_zero_coe_apply ⟨hx0, hx.2⟩
  let d : ℤ → ℂ := fourierCoeff (T := (2 : ℝ)) w2
  have hd_eq : ∀ n : ℤ, d n =
      (1 / 2 : ℂ) * ∫ x in (0 : ℝ)..1,
        (w x : ℂ) * Complex.exp (-Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
    intro n
    change fourierCoeff (T := (2 : ℝ))
      (AddCircle.liftIoc 2 0 (fun y : ℝ ↦ (w y : ℂ))) n = _
    rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
    simp only [sub_zero, zero_add, Complex.real_smul, smul_eq_mul, fourier_coe_apply]
    push_cast
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 1 2)]
    have h12_zero : (∫ x in (1 : ℝ)..2,
        Complex.exp (2 * Real.pi * Complex.I * (-n : ℂ) * (x : ℂ) / 2) * (w x : ℂ)) = 0 := by
      have hcongr : ∀ x ∈ uIcc (1 : ℝ) 2,
          Complex.exp (2 * Real.pi * Complex.I * (-n : ℂ) * (x : ℂ) / 2) * (w x : ℂ) = 0 :=
        fun x hx ↦ by
          rw [uIcc_of_le (by norm_num)] at hx
          rw [hw.isWindowFunction.eq_zero_of_one_le hx.1, Complex.ofReal_zero, mul_zero]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [h12_zero, add_zero]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [mul_comm]; congr 2; ring
  have hd_bound : ∀ n : ℤ, 2 ≤ n.natAbs →
      ‖d n‖ ≤ C * Real.exp (-(α / 2) * (n.natAbs : ℝ)) := fun n hn ↦ by
    rw [hd_eq n, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    linarith [norm_fourierCoeff_periodTwo_le hw hexp hn]
  have hd_norm_sum : Summable (fun n : ℤ ↦ ‖d n‖) := by
    let r : ℝ := Real.exp (-(α / 2))
    have hdom : Summable (fun n : ℤ ↦
        (C * r ^ n.natAbs) + (if n.natAbs < 2 then ‖d n‖ else 0)) :=
      (summable_exp_neg_mul_natAbs (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith)) C).add
        (summable_of_ne_finset_zero (s := Finset.Icc (-1 : ℤ) 1) fun n hn ↦ by
          simp only [Finset.mem_Icc, not_and, not_le] at hn
          simp [show ¬ (n.natAbs < 2) by omega])
    refine hdom.of_nonneg_of_le (fun n ↦ norm_nonneg (d n)) fun n ↦ ?_
    by_cases hn : n.natAbs < 2
    · exact le_add_of_nonneg_of_le (by positivity) (by simp [hn])
    · have h_pow : Real.exp (-(α / 2) * (n.natAbs : ℝ)) = r ^ n.natAbs := by
        rw [← Real.exp_nat_mul]; ring_nf
      have hle := hd_bound n (by omega)
      rw [h_pow] at hle
      simpa [hn] using hle
  have hd_sum : Summable d := hd_norm_sum.of_norm
  let H : ℂ → ℂ := fun z ↦ ∑' n : ℤ, d n * Complex.exp (Real.pi * Complex.I * (n : ℂ) * z)
  have hH_real : ∀ x : ℝ, H (x : ℂ) = w2 (x : AddCircle (2 : ℝ)) := fun x ↦ by
    have hs := has_pointwise_sum_fourier_series_of_summable hd_sum (x : AddCircle (2 : ℝ))
    have h_eq_term : (fun i : ℤ ↦
        fourierCoeff (T := (2 : ℝ)) w2 i • fourier (T := (2 : ℝ)) i (x : AddCircle (2 : ℝ))) =
        fun n : ℤ ↦ d n * Complex.exp (Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
      ext n; rw [fourier_two_coe n x, smul_eq_mul, mul_comm]
    rw [h_eq_term] at hs
    exact hs.tsum_eq
  let S : Set ℂ := {z : ℂ | |z.im| < α / (2 * Real.pi)}
  have hS_open : IsOpen S := isOpen_lt Complex.continuous_im.abs continuous_const
  have hS_conv : Convex ℝ S := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [S, Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
    rw [show (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im by simp]
    calc |a * z₁.im + b * z₂.im|
        ≤ |a * z₁.im| + |b * z₂.im| := abs_add_le _ _
      _ = a * |z₁.im| + b * |z₂.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * (α / (2 * Real.pi)) + b * (α / (2 * Real.pi)) := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · rw [zero_add] at hab; subst hab; simpa using hz₂
          · rcases eq_or_lt_of_le hb with rfl | hb_pos
            · rw [add_zero] at hab; subst hab; simpa using hz₁
            · exact add_lt_add (mul_lt_mul_of_pos_left hz₁ ha_pos)
                (mul_lt_mul_of_pos_left hz₂ hb_pos)
      _ = α / (2 * Real.pi) := by rw [← add_mul, hab, one_mul]
  have hS_loc : SummableLocallyUniformlyOn
      (fun (n : ℤ) (z : ℂ) ↦ d n * Complex.exp (Real.pi * Complex.I * (n : ℂ) * z)) S := by
    refine SummableLocallyUniformlyOn.of_locally_bounded_eventually hS_open fun K hKS hKc ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨fun _ ↦ 0, summable_zero, Filter.Eventually.of_forall fun _ _ hk ↦ by simp at hk⟩
    · obtain ⟨z₀, hz₀K, hz₀Max⟩ := hKc.exists_isMaxOn hKne Complex.continuous_im.abs.continuousOn
      let δ : ℝ := α / 2 - Real.pi * |z₀.im|
      have hδ : 0 < δ := by
        have hlt : Real.pi * |z₀.im| < α / 2 :=
          (mul_lt_mul_of_pos_left (hKS hz₀K) Real.pi_pos).trans_eq (by field_simp)
        dsimp only [δ]; linarith
      let r : ℝ := Real.exp (-δ)
      refine ⟨fun n : ℤ ↦ C * r ^ n.natAbs,
        summable_exp_neg_mul_natAbs (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) C,
        ?_⟩
      have hcof : ∀ᶠ n : ℤ in cofinite, 2 ≤ n.natAbs := by
        rw [eventually_cofinite]
        exact (Finset.Icc (-1 : ℤ) 1).finite_toSet.subset fun n hn ↦ by
          simp only [Set.mem_ofPred_eq, not_le, Finset.mem_coe, Finset.mem_Icc] at hn ⊢; omega
      filter_upwards [hcof] with n hn z hzK
      rw [norm_mul]
      calc ‖d n‖ * ‖Complex.exp (Real.pi * Complex.I * (n : ℂ) * z)‖
          ≤ (C * Real.exp (-(α / 2) * (n.natAbs : ℝ))) *
              Real.exp (Real.pi * |z₀.im| * (n.natAbs : ℝ)) :=
            mul_le_mul (hd_bound n hn) (norm_cexp_pi_I_mul_le n (hz₀Max hzK))
              (norm_nonneg _) (by positivity)
        _ = C * Real.exp (-δ * (n.natAbs : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [δ]; ring
        _ = C * r ^ n.natAbs := by rw [← Real.exp_nat_mul]; ring_nf
  have hH_ana : AnalyticOnNhd ℂ H S :=
    (hS_loc.differentiableOn hS_open fun n z _ ↦
      (differentiableAt_id.const_mul (Real.pi * Complex.I * (n : ℂ))).cexp.const_mul
        (d n)).analyticOnNhd hS_open
  let z₀ : ℂ := ((3 / 2 : ℝ) : ℂ)
  have hz₀_clos : z₀ ∈ closure ({z : ℂ | H z = 0} \ {z₀}) := by
    refine mem_closure_of_tendsto (b := atTop)
      (f := fun m : ℕ ↦ (((3 / 2 + ((m : ℝ) + 3)⁻¹ : ℝ) : ℂ))) ?_
      (Filter.Eventually.of_forall fun m ↦ ?_)
    · exact Complex.continuous_ofReal.continuousAt.tendsto.comp <| by
        simpa using (tendsto_const_nhds (x := (3 / 2 : ℝ))).add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    · have hm_pos : (0 : ℝ) < ((m : ℝ) + 3)⁻¹ := by positivity
      have hm_le : ((m : ℝ) + 3)⁻¹ ≤ (3 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith : (3 : ℝ) ≤ (m : ℝ) + 3)
      refine ⟨?_, fun heq ↦ by linarith [Complex.ofReal_injective heq]⟩
      rw [Set.mem_ofPred_eq, hH_real, hw2_coe _ ⟨by linarith, by linarith⟩,
        hw.isWindowFunction.eq_zero_of_one_le (by linarith), Complex.ofReal_zero]
  have hH_zero : EqOn H 0 S :=
    hH_ana.eqOn_zero_of_preconnected_of_mem_closure hS_conv.isPreconnected
      (by simp only [S, z₀, Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero]; positivity) hz₀_clos
  have hw_zero_Icc : ∀ u ∈ Icc (0 : ℝ) 1, w u = 0 := fun u hu ↦ by
    have h0 : H (u : ℂ) = 0 :=
      hH_zero (by simp only [S, Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero]; positivity)
    rw [hH_real u, hw2_coe u ⟨hu.1, by linarith [hu.2]⟩] at h0
    exact Complex.ofReal_eq_zero.mp h0
  have hint_zero : (∫ u in (0 : ℝ)..1, w u) = 0 :=
    (intervalIntegral.integral_congr fun u hu ↦
      hw_zero_Icc u (by rwa [uIcc_of_le zero_le_one] at hu)).trans intervalIntegral.integral_zero
  linarith [hw.isWindowFunction.integral_eq_one]

/-- **Impossibility of exponential convergence for `bumpWindow`**:
no constants $C > 0$ and $\alpha > 0$ can satisfy
$|J_{w_{\mathrm{bmp}}}(M) - J| \le C e^{-\alpha M}$ for all smooth $1$-periodic observables $g$
with $\|g\|_\infty \le 1$ and all real $M \ge 1$. -/
theorem no_exponential_convergence_bumpWindow :
    ¬ ∃ (C α : ℝ), 0 < C ∧ 0 < α ∧
      ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → Function.Periodic g 1 → (∀ t : ℝ, |g t| ≤ 1) →
        ∀ M : ℝ, 1 ≤ M →
          |windowedAverage bumpWindow g M - periodAverage g 0 1| ≤ C * Real.exp (-α * M) :=
  no_exponential_convergence_for_smooth_window (isSmoothWindow_bumpWindow 1)

end ErratumTwo

end Papers.arxiv_2412_00604
