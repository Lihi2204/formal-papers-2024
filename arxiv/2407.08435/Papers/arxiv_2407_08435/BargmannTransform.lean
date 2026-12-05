module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P.K. Ratnakumar, Joachim Toft, Jasson
   Vindas, "Non-isometric translation and modulation invariant Hilbert spaces",
   arXiv:2407.08435, https://arxiv.org/abs/2407.08435v1, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129530. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08435.GelfandShilovEmbeddings
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Multi-Dimensional Bargmann Kernel and Entire Bargmann Transform (`arXiv:2407.08435`)

Formalization of the 1D Hermite generating function, the multi-dimensional Bargmann kernel
$\mathfrak{A}_d(z, y) \in \mathcal{H}_\flat(\mathbf{R}^d)$, and the Bargmann transform
$\mathfrak{V}_d$ on the Pilipović ultradistribution space $\mathcal{H}_\flat'(\mathbf{R}^d)$
(`\eqref{bargdistrform}`), proving that $(\mathfrak{V}_d u)(z)$ is an entire function on
$\mathbf{C}^d$, from P. K. Ratnakumar, J. Toft, and J. Vindas, *Non-isometric translation and
modulation invariant Hilbert spaces* (`arXiv:2407.08435v1`, Section 2), under standard Lean
axioms.

## Main declarations

- `hermiteFunction_generating_hasSum`: the 1D Hermite generating series
  $\sum_{n=0}^\infty \frac{z^n}{\sqrt{n!}}\psi_n(y) =
  \pi^{-1/4}\exp(-\frac{1}{2}(z^2 + y^2) + \sqrt{2}zy)$.
- `bargmannKernel`, `bargmannKernelPilipovicFlat`: the multi-dimensional Bargmann kernel
  $\mathfrak{A}_d(z, y)$ as an element of $\mathcal{H}_\flat(\mathbf{R}^d)$ with Hermite
  coefficients $z^\alpha / \sqrt{\alpha!}$.
- `bargmannTransformPilipovicDual`, `bargmannTransformPilipovicDual_eq_tsum`,
  `differentiable_bargmannTransformPilipovicDual`, `analyticOnNhd_bargmannTransformPilipovicDual`:
  the Bargmann transform $\mathfrak{V}_d$ on $\mathcal{H}_\flat'(\mathbf{R}^d)$ and its
  holomorphy on $\mathbf{C}^d$.

## Source correspondence

- Section 2 (`\eqref{bargdistrform}`): `bargmannKernel`, `bargmannKernelPilipovicFlat`,
  `bargmannTransformPilipovicDual`, `differentiable_bargmannTransformPilipovicDual`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2407_08435

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff NNReal Real SchwartzMap

/-! ### 1D Hermite generating function -/

private theorem exists_poly_bound_hermiteFunction :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ (n : ℕ) (y : ℝ),
      |TauCeti.hermiteFunction n y| ≤ C * ((n : ℝ) + 1) ^ N := by
  obtain ⟨C, hC, N, hsem⟩ := SchwartzMap.exists_seminorm_hermitePiSchwartz_le 1 0 0
  refine ⟨C, N, hC, fun n y ↦ ?_⟩
  have hs := hsem (fun _ : Fin 1 ↦ n)
  have hp := (SchwartzMap.hermitePiSchwartz 1 (fun _ : Fin 1 ↦ n)).le_seminorm ℂ 0 0
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ y))
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, SchwartzMap.hermitePiSchwartz_apply,
    Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton,
    Complex.norm_real, Real.norm_eq_abs, Finset.sum_singleton] at hs hp
  rw [add_comm] at hs
  exact hp.trans hs

private theorem exists_pow_div_sqrt_factorial_dom (R : ℝ) (hR : 0 ≤ R) (N : ℕ) :
    ∃ C > 0, ∀ n : ℕ,
      ((n : ℝ) + 1) ^ N * R ^ n / Real.sqrt (n.factorial : ℝ) ≤ C * (1 / 2 : ℝ) ^ n := by
  obtain ⟨C₁, hC₁, hpow1⟩ := exists_one_add_pow_le_exp_sqrt N 1 zero_lt_one
  obtain ⟨C₂, hC₂, hpow2⟩ := exists_pow_le_factorial ((2 * R * Real.exp 1) ^ 2) (sq_nonneg _)
  refine ⟨C₁ * Real.sqrt C₂, mul_pos hC₁ (Real.sqrt_pos.2 hC₂), fun n ↦ ?_⟩
  have hexp : Real.exp (1 * Real.sqrt (n : ℝ)) ≤ (Real.exp 1) ^ n := by
    rw [one_mul, ← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.2 (sqrt_nat_le n)
  have h1 : ((n : ℝ) + 1) ^ N ≤ C₁ * (Real.exp 1) ^ n := by
    have hb := hpow1 n
    rw [add_comm (1 : ℝ) (n : ℝ)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hexp hC₁.le)
  have h2 : (2 * R * Real.exp 1) ^ n ≤ Real.sqrt C₂ * Real.sqrt (n.factorial : ℝ) := by
    have hs := Real.sqrt_le_sqrt (hpow2 n)
    rwa [sqrt_pow_nonneg (sq_nonneg _) n, Real.sqrt_sq (by positivity),
      Real.sqrt_mul hC₂.le] at hs
  rw [div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos n)))]
  calc ((n : ℝ) + 1) ^ N * R ^ n
      ≤ (C₁ * (Real.exp 1) ^ n) * R ^ n := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR n)
    _ = C₁ * (1 / 2 : ℝ) ^ n * (2 * R * Real.exp 1) ^ n := by
          rw [mul_pow, mul_pow, one_div, inv_pow]
          have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
          field_simp [h2n]
    _ ≤ C₁ * (1 / 2 : ℝ) ^ n * (Real.sqrt C₂ * Real.sqrt (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C₁ * Real.sqrt C₂ * (1 / 2 : ℝ) ^ n * Real.sqrt (n.factorial : ℝ) := by ring

private theorem summable_hermiteGenerating_term (R : ℝ) (hR : 0 ≤ R) (y : ℝ) :
    Summable fun n : ℕ ↦
      R ^ n / Real.sqrt (n.factorial : ℝ) * |TauCeti.hermiteFunction n y| := by
  obtain ⟨C₀, N₀, hC₀, hpoly⟩ := exists_poly_bound_hermiteFunction
  obtain ⟨C₁, _, hdom⟩ := exists_pow_div_sqrt_factorial_dom R hR N₀
  have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (hgeom.mul_left (C₀ * C₁)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  calc R ^ n / Real.sqrt (n.factorial : ℝ) * |TauCeti.hermiteFunction n y|
      ≤ R ^ n / Real.sqrt (n.factorial : ℝ) * (C₀ * ((n : ℝ) + 1) ^ N₀) :=
        mul_le_mul_of_nonneg_left (hpoly n y) (by positivity)
    _ = C₀ * (((n : ℝ) + 1) ^ N₀ * R ^ n / Real.sqrt (n.factorial : ℝ)) := by ring
    _ ≤ C₀ * (C₁ * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (hdom n) hC₀.le
    _ = C₀ * C₁ * (1 / 2 : ℝ) ^ n := by ring

private theorem hermiteFunction_coeff_rec (n : ℕ) (y : ℝ) :
    (((n + 1 : ℕ) : ℂ) / Real.sqrt ((n + 1).factorial : ℝ) *
        (TauCeti.hermiteFunction (n + 1) y : ℂ)) =
      (Real.sqrt 2 : ℂ) * (y : ℂ) *
        (1 / Real.sqrt (n.factorial : ℝ) * (TauCeti.hermiteFunction n y : ℂ)) -
      if n = 0 then 0 else
        1 / Real.sqrt ((n - 1).factorial : ℝ) * (TauCeti.hermiteFunction (n - 1) y : ℂ) := by
  have hmul := TauCeti.mul_hermiteFunction n y
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  rcases n with _ | m
  · simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
      Nat.factorial_zero, ↓reduceIte, sub_zero, TauCeti.hermiteFunction_one, Complex.ofReal_mul]
    push_cast; ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hfac_m1 : Real.sqrt (((m + 1).factorial : ℝ)) =
        Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    have hfac_m2 : Real.sqrt (((m + 1 + 1).factorial : ℝ)) =
        Real.sqrt ((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
          Real.sqrt (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), hfac_m1, mul_assoc]
    have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hsq2 : Real.sqrt ((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hreal : ((m + 2 : ℕ) : ℝ) / Real.sqrt ((m + 1 + 1).factorial : ℝ) *
        TauCeti.hermiteFunction (m + 1 + 1) y =
        Real.sqrt 2 * y * (1 / Real.sqrt ((m + 1).factorial : ℝ) *
          TauCeti.hermiteFunction (m + 1) y) -
        1 / Real.sqrt (m.factorial : ℝ) * TauCeti.hermiteFunction m y := by
      have hm12 : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by norm_cast
      have h1 : Real.sqrt 2 * (y * TauCeti.hermiteFunction (m + 1) y) =
          Real.sqrt ((m + 2 : ℕ) : ℝ) * TauCeti.hermiteFunction (m + 1 + 1) y +
          Real.sqrt ((m + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction m y := by
        rw [hmul, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), hm12,
          Nat.add_sub_cancel]
        field_simp [hs2]
      rw [hfac_m2, hfac_m1]
      have hne1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have hne2 : Real.sqrt ((m + 2 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have hne0 : Real.sqrt (m.factorial : ℝ) ≠ 0 :=
        (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos m))).ne'
      field_simp [hne2, hne1, hne0]
      have h1' : Real.sqrt ((m + 2 : ℕ) : ℝ) *
          (Real.sqrt ((m + 2 : ℕ) : ℝ) * TauCeti.hermiteFunction (m + 1 + 1) y) =
          Real.sqrt ((m + 2 : ℕ) : ℝ) *
            (Real.sqrt 2 * y * TauCeti.hermiteFunction (m + 1) y -
              Real.sqrt ((m + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction m y) := by
        linear_combination -Real.sqrt ((m + 2 : ℕ) : ℝ) * h1
      rwa [← mul_assoc, hsq2] at h1'
    exact_mod_cast hreal

/-- The 1D Hermite generating series:
`∑' n, (z ^ n / √(n!)) * ψₙ(y) = π^{-1/4} exp(-(1/2)(z² + y²) + √2 z y)`. -/
theorem hermiteFunction_generating_hasSum (z : ℂ) (y : ℝ) :
    HasSum
      (fun n : ℕ ↦ z ^ n / Real.sqrt (n.factorial : ℝ) * (TauCeti.hermiteFunction n y : ℂ))
      (((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * (z ^ 2 + (y : ℂ) ^ 2) + (Real.sqrt 2 : ℂ) * z * (y : ℂ))) := by
  let a : ℕ → ℂ := fun n ↦
    1 / Real.sqrt (n.factorial : ℝ) * (TauCeti.hermiteFunction n y : ℂ)
  let G : ℂ → ℂ := fun w ↦ ∑' n : ℕ, a n * w ^ n
  have hsum_G : ∀ w : ℂ, Summable fun n : ℕ ↦ a n * w ^ n := fun w ↦ by
    refine ((summable_hermiteGenerating_term ‖w‖ (norm_nonneg w) y).of_norm_bounded ?_)
    intro n
    simp only [a, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_pow]
    ring_nf; rfl
  have hG_deriv : ∀ w : ℂ,
      HasDerivAt G (((Real.sqrt 2 : ℂ) * (y : ℂ) - w) * G w) w := fun w ↦ by
    let R : ℝ := ‖w‖ + 1
    have hR : 0 < R := by positivity
    have hdiff_ball : DifferentiableOn ℂ (fun ζ ↦ ∑' n : ℕ, a n * ζ ^ n) (Metric.ball w 1) := by
      refine differentiableOn_tsum_of_summable_norm
        (u := fun n ↦ R ^ n / Real.sqrt (n.factorial : ℝ) * |TauCeti.hermiteFunction n y|)
        (summable_hermiteGenerating_term R hR.le y)
        (fun n ↦ (differentiable_const _ |>.mul (differentiable_id.pow n)).differentiableOn)
        Metric.isOpen_ball fun n ζ hζ ↦ ?_
      have hζR : ‖ζ‖ ≤ R := by
        have hd := Metric.mem_ball.1 hζ; rw [dist_eq_norm] at hd; linarith [norm_sub_norm_le ζ w]
      simp only [a, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), norm_pow]
      calc 1 / Real.sqrt (n.factorial : ℝ) * |TauCeti.hermiteFunction n y| * ‖ζ‖ ^ n
          ≤ 1 / Real.sqrt (n.factorial : ℝ) * |TauCeti.hermiteFunction n y| * R ^ n := by gcongr
        _ = R ^ n / Real.sqrt (n.factorial : ℝ) * |TauCeti.hermiteFunction n y| := by ring
    have hd_at : HasDerivAt G (deriv G w) w :=
      (hdiff_ball.differentiableAt (Metric.ball_mem_nhds w zero_lt_one)).hasDerivAt
    have hsum_d : HasSum (fun n : ℕ ↦ deriv (fun ζ ↦ a n * ζ ^ n) w) (deriv G w) := by
      refine hasSum_deriv_of_summable_norm
        (u := fun n ↦ R ^ n / Real.sqrt (n.factorial : ℝ) * |TauCeti.hermiteFunction n y|)
        (summable_hermiteGenerating_term R hR.le y)
        (fun n ↦ (differentiable_const _ |>.mul (differentiable_id.pow n)).differentiableOn)
        Metric.isOpen_ball (fun n ζ hζ ↦ ?_) (Metric.mem_ball_self zero_lt_one)
      have hζR : ‖ζ‖ ≤ R := by
        have hd := Metric.mem_ball.1 hζ; rw [dist_eq_norm] at hd; linarith [norm_sub_norm_le ζ w]
      simp only [a, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), norm_pow]
      calc 1 / Real.sqrt (n.factorial : ℝ) * |TauCeti.hermiteFunction n y| * ‖ζ‖ ^ n
          ≤ 1 / Real.sqrt (n.factorial : ℝ) * |TauCeti.hermiteFunction n y| * R ^ n := by gcongr
        _ = R ^ n / Real.sqrt (n.factorial : ℝ) * |TauCeti.hermiteFunction n y| := by ring
    have hterm_d : ∀ n : ℕ, deriv (fun ζ ↦ a n * ζ ^ n) w =
        ((n : ℂ) * a n) * w ^ (n - 1) := fun n ↦ by
      have hd1 : HasDerivAt (fun ζ ↦ a n * ζ ^ n) (a n * ((n : ℂ) * w ^ (n - 1))) w := by
        simpa using (hasDerivAt_pow n w).const_mul (a n)
      rw [hd1.deriv]; ring
    have hsum_d' : HasSum (fun n : ℕ ↦ ((n : ℂ) * a n) * w ^ (n - 1)) (deriv G w) :=
      hsum_d.congr_fun fun n ↦ (hterm_d n).symm
    have hsum_shift : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) * a (n + 1)) * w ^ n) (deriv G w) := by
      have h0 : deriv G w = deriv G w - ∑ i ∈ Finset.range 1, ((i : ℂ) * a i) * w ^ (i - 1) := by
        simp
      have hfn : (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) * a (n + 1)) * w ^ n) =
          fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) * a (n + 1)) * w ^ (n + 1 - 1) := by
        ext n; simp
      rw [hfn, h0, hasSum_nat_add_iff' (f := fun n : ℕ ↦ ((n : ℂ) * a n) * w ^ (n - 1)) 1]
      exact hsum_d'
    have hrec_sum : (∑' n : ℕ, (((n + 1 : ℕ) : ℂ) * a (n + 1)) * w ^ n) =
        ((Real.sqrt 2 : ℂ) * (y : ℂ) - w) * G w := by
      have hrec : ∀ n : ℕ, (((n + 1 : ℕ) : ℂ) * a (n + 1)) * w ^ n =
          ((Real.sqrt 2 : ℂ) * (y : ℂ)) * (a n * w ^ n) -
            if n = 0 then 0 else w * (a (n - 1) * w ^ (n - 1)) := fun n ↦ by
        have hc : ((n + 1 : ℕ) : ℂ) * a (n + 1) =
            (Real.sqrt 2 : ℂ) * (y : ℂ) * a n - if n = 0 then 0 else a (n - 1) := by
          simpa only [a, div_eq_mul_inv, one_mul, mul_assoc] using hermiteFunction_coeff_rec n y
        rw [hc, sub_mul]; congr 1
        · ring
        · split_ifs with hn
          · simp
          · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            simp only [Nat.add_sub_cancel, pow_succ']; ring
      have hs1 : Summable fun n : ℕ ↦ ((Real.sqrt 2 : ℂ) * (y : ℂ)) * (a n * w ^ n) :=
        (hsum_G w).mul_left _
      have hs2 : Summable fun n : ℕ ↦
          if n = 0 then (0 : ℂ) else w * (a (n - 1) * w ^ (n - 1)) := by
        rw [← summable_nat_add_iff 1]; simpa using (hsum_G w).mul_left w
      simp_rw [hrec]
      rw [Summable.tsum_sub hs1 hs2, tsum_mul_left, hs2.tsum_eq_zero_add]
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
        zero_add, tsum_mul_left]
      change ((Real.sqrt 2 : ℂ) * (y : ℂ)) * G w - w * G w = _; ring
    rwa [← hsum_shift.tsum_eq, hrec_sum] at hd_at
  let E : ℂ → ℂ := fun w ↦
    Complex.exp ((1 / 2 : ℂ) * w ^ 2 - (Real.sqrt 2 : ℂ) * (y : ℂ) * w)
  have hE_deriv : ∀ w : ℂ,
      HasDerivAt E ((w - (Real.sqrt 2 : ℂ) * (y : ℂ)) * E w) w := fun w ↦ by
    have hp : HasDerivAt (fun ζ : ℂ ↦ (1 / 2 : ℂ) * ζ ^ 2 - (Real.sqrt 2 : ℂ) * (y : ℂ) * ζ)
        (w - (Real.sqrt 2 : ℂ) * (y : ℂ)) w := by
      have h1 : HasDerivAt (fun ζ : ℂ ↦ (1 / 2 : ℂ) * ζ ^ 2) ((1 / 2 : ℂ) * ((2 : ℂ) * w)) w := by
        simpa using (hasDerivAt_pow 2 w).const_mul (1 / 2 : ℂ)
      have h2 : HasDerivAt (fun ζ : ℂ ↦ (Real.sqrt 2 : ℂ) * (y : ℂ) * ζ)
          ((Real.sqrt 2 : ℂ) * (y : ℂ)) w := by
        simpa using (hasDerivAt_id w).const_mul ((Real.sqrt 2 : ℂ) * (y : ℂ))
      convert h1.sub h2 using 1; ring
    simpa [E, mul_comm] using hp.cexp
  have hprod_deriv : ∀ w : ℂ, HasDerivAt (fun ζ ↦ G ζ * E ζ) 0 w := fun w ↦ by
    have h := (hG_deriv w).mul (hE_deriv w); convert h using 1; ring
  have hconst : G z * E z = G 0 * E 0 :=
    is_const_of_deriv_eq_zero (fun w ↦ (hprod_deriv w).differentiableAt)
      (fun w ↦ (hprod_deriv w).deriv) z 0
  have hG0 : G 0 = ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-(1 / 2 : ℂ) * (y : ℂ) ^ 2) := by
    have h0 : G 0 = a 0 := (tsum_eq_single 0 fun n hn ↦ by simp [a, hn]).trans (by simp)
    rw [h0]
    simp only [a, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, TauCeti.hermiteFunction_zero,
      Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    have hpi : ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ)⁻¹ =
        ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv]; congr 1
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le,
        ← Real.rpow_neg Real.pi_pos.le]
      congr 1; norm_num
    rw [div_eq_mul_inv]
    calc (1 : ℂ) * (1 : ℂ)⁻¹ * (Complex.exp (-((y : ℂ) ^ 2 / 2)) *
            ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ)⁻¹)
        = ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ)⁻¹ *
            Complex.exp (-(1 / 2 : ℂ) * (y : ℂ) ^ 2) := by
          simp only [inv_one, mul_one, one_mul]; rw [mul_comm]; congr 2; ring
      _ = ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (y : ℂ) ^ 2) := by
          rw [hpi]
  have hGz : G z = ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-(1 / 2 : ℂ) * (z ^ 2 + (y : ℂ) ^ 2) + (Real.sqrt 2 : ℂ) * z * (y : ℂ)) := by
    have hexp_inv : E z * Complex.exp (-(1 / 2 : ℂ) * z ^ 2 + (Real.sqrt 2 : ℂ) * z * (y : ℂ)) =
        1 := by
      simp only [E, ← Complex.exp_add]
      have harg : (1 / 2 : ℂ) * z ^ 2 - (Real.sqrt 2 : ℂ) * (y : ℂ) * z +
          (-(1 / 2 : ℂ) * z ^ 2 + (Real.sqrt 2 : ℂ) * z * (y : ℂ)) = 0 := by ring
      rw [harg, Complex.exp_zero]
    calc G z = (G z * E z) *
          Complex.exp (-(1 / 2 : ℂ) * z ^ 2 + (Real.sqrt 2 : ℂ) * z * (y : ℂ)) := by
          rw [mul_assoc, hexp_inv, mul_one]
      _ = (G 0 * E 0) *
          Complex.exp (-(1 / 2 : ℂ) * z ^ 2 + (Real.sqrt 2 : ℂ) * z * (y : ℂ)) := by rw [hconst]
      _ = ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-(1 / 2 : ℂ) * (z ^ 2 + (y : ℂ) ^ 2) +
            (Real.sqrt 2 : ℂ) * z * (y : ℂ)) := by
          rw [hG0, show E 0 = 1 by simp [E], mul_one, mul_assoc, ← Complex.exp_add]
          congr 2; ring
  have hsum' := (hsum_G z).hasSum.congr_fun fun n ↦
    show z ^ n / Real.sqrt (n.factorial : ℝ) * (TauCeti.hermiteFunction n y : ℂ) = a n * z ^ n by
      simp only [a]; ring
  change HasSum _ (G z) at hsum'
  rwa [hGz] at hsum'

/-! ### Multi-dimensional Bargmann kernel $\mathfrak{A}_d(z, y)$ -/

/-- The multi-dimensional Bargmann kernel
`𝔄_d(z, y) = π^{-d/4} exp(-(1/2)(⟨z, z⟩ + |y|²) + √2 ⟨z, y⟩)` on `ℂᵈ × ℝᵈ`. -/
def bargmannKernel (d : ℕ) (z : Fin d → ℂ) (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((Real.pi ^ (-(d : ℝ) / 4) : ℝ) : ℂ) *
    Complex.exp (-(1 / 2 : ℂ) * ((∑ j : Fin d, z j ^ 2) + ((‖y‖ ^ 2 : ℝ) : ℂ)) +
      (Real.sqrt 2 : ℂ) * ∑ j : Fin d, z j * (y j : ℂ))

theorem bargmannKernel_def (d : ℕ) (z : Fin d → ℂ) (y : EuclideanSpace ℝ (Fin d)) :
    bargmannKernel d z y = ((Real.pi ^ (-(d : ℝ) / 4) : ℝ) : ℂ) *
      Complex.exp (-(1 / 2 : ℂ) * ((∑ j : Fin d, z j ^ 2) + ((‖y‖ ^ 2 : ℝ) : ℂ)) +
        (Real.sqrt 2 : ℂ) * ∑ j : Fin d, z j * (y j : ℂ)) := rfl

private theorem bargmannKernel_eq_prod (d : ℕ) (z : Fin d → ℂ) (y : EuclideanSpace ℝ (Fin d)) :
    bargmannKernel d z y = ∏ j : Fin d,
      (((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * (z j ^ 2 + (y j : ℂ) ^ 2) +
          (Real.sqrt 2 : ℂ) * z j * (y j : ℂ))) := by
  rw [bargmannKernel_def, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum]
  congr 1
  · congr 1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  · congr 1
    have hnorm : ((‖y‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin d, (y j : ℂ) ^ 2 := by
      exact_mod_cast (EuclideanSpace.norm_sq_eq y).trans
        (Finset.sum_congr rfl fun j _ ↦ Real.norm_eq_abs (y j) ▸ sq_abs (y j))
    rw [hnorm, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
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

theorem summable_pi_of_summable_coord {ι : Type*} [Fintype ι]
    (g : ι → ℕ → ℝ) (hg : ∀ i, Summable (g i)) (hnonneg : ∀ i k, 0 ≤ g i k) :
    Summable fun α : ι → ℕ ↦ ∏ i : ι, g i (α i) := by
  have hp : ∀ n : ℕ, ∀ f : Fin n → ℕ → ℝ, (∀ i, Summable (f i)) → (∀ i k, 0 ≤ f i k) →
      Summable fun β : Fin n → ℕ ↦ ∏ i : Fin n, f i (β i) := by
    intro n; induction n with
    | zero => intro _ _ _; exact (hasSum_fintype _).summable
    | succ n ihn =>
      intro f hf hnn
      let e' : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
        { toFun := fun β ↦ (β 0, fun j ↦ β j.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun β ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      exact ((hf 0).mul_of_nonneg (ihn (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
        (fun j k ↦ hnn j.succ k)) (hnn 0)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hnn _ _)).comp_injective
          e'.injective |>.congr fun β ↦ by simp [e', Fin.prod_univ_succ]
  let eqF := Fintype.equivFin ι
  have hfin := hp (Fintype.card ι) (fun i k ↦ g (eqF.symm i) k)
    (fun i ↦ hg (eqF.symm i)) (fun i k ↦ hnonneg (eqF.symm i) k)
  exact (hfin.comp_injective (eqF.arrowCongr (Equiv.refl ℕ)).injective).congr fun γ ↦ by
    simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply]
    rw [← eqF.symm.prod_comp]

private theorem hasSum_fin_pi : ∀ (n : ℕ) (g : Fin n → ℕ → ℂ) (t : Fin n → ℂ),
    (∀ i, HasSum (g i) (t i)) → (∀ i, Summable fun k ↦ ‖g i k‖) →
    HasSum (fun β : Fin n → ℕ ↦ ∏ i : Fin n, g i (β i)) (∏ i : Fin n, t i)
  | 0, _, _, _, _ => by simp
  | n + 1, g, t, hg, hgn => by
    let e' : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun β ↦ (β 0, fun j ↦ β j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun β ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have htail := hasSum_fin_pi n (fun j ↦ g j.succ) (fun j ↦ t j.succ)
      (fun j ↦ hg j.succ) (fun j ↦ hgn j.succ)
    have htail_norm : Summable fun γ : Fin n → ℕ ↦ ‖∏ j : Fin n, g j.succ (γ j)‖ :=
      (summable_pi_of_summable_coord (fun j k ↦ ‖g j.succ k‖)
        (fun j ↦ hgn j.succ) (fun _ _ ↦ norm_nonneg _)).congr fun γ ↦ (norm_prod _ _).symm
    have hpair_sum : Summable fun p : ℕ × (Fin n → ℕ) ↦ g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) :=
      ((hgn 0).mul_of_nonneg htail_norm (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).of_norm_bounded fun p ↦ (norm_mul _ _).le
    have hprod := (hg 0).mul htail hpair_sum
    rw [Fin.prod_univ_succ]
    let f1 : ℕ × (Fin n → ℕ) → ℂ := fun p ↦ g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j)
    have hprod' : HasSum (fun β : Fin (n + 1) → ℕ ↦ f1 (e' β)) (t 0 * ∏ j : Fin n, t j.succ) :=
      (e'.hasSum_iff (f := f1)).2 hprod
    exact hprod'.congr_fun fun β ↦ Fin.prod_univ_succ fun i ↦ g i (β i)

theorem hasSum_pi_of_hasSum_coord {ι : Type*} [Fintype ι]
    (f : ι → ℕ → ℂ) (s : ι → ℂ)
    (hf : ∀ i : ι, HasSum (f i) (s i)) (hfnorm : ∀ i : ι, Summable fun n ↦ ‖f i n‖) :
    HasSum (fun α : ι → ℕ ↦ ∏ i : ι, f i (α i)) (∏ i : ι, s i) := by
  let eqF := Fintype.equivFin ι
  let ePi : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) :=
    { toFun := fun γ i ↦ γ (eqF.symm i)
      invFun := fun β x ↦ β (eqF x)
      left_inv := fun γ ↦ by ext x; simp
      right_inv := fun β ↦ by ext i; simp }
  have hfin := hasSum_fin_pi (Fintype.card ι) (fun i k ↦ f (eqF.symm i) k) (fun i ↦ s (eqF.symm i))
    (fun i ↦ hf (eqF.symm i)) (fun i ↦ hfnorm (eqF.symm i))
  let f2 : (Fin (Fintype.card ι) → ℕ) → ℂ :=
    fun β ↦ ∏ i : Fin (Fintype.card ι), f (eqF.symm i) (β i)
  have hfin' : HasSum (fun γ : ι → ℕ ↦ f2 (ePi γ)) (∏ i : Fin (Fintype.card ι), s (eqF.symm i)) :=
    (ePi.hasSum_iff (f := f2)).2 hfin
  rw [eqF.symm.prod_comp s] at hfin'
  exact hfin'.congr_fun fun γ ↦ (eqF.symm.prod_comp fun i ↦ f i (γ i)).symm

private theorem summable_bargmannKernel_schwartz (d : ℕ) (z : Fin d → ℂ) :
    Summable fun α : Fin d → ℕ ↦
      ((∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)) •
        SchwartzMap.hermitePiSchwartz d α := by
  refine WithSeminorms.summable_of_summable_seminorm
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ) fun ⟨k, m⟩ ↦ ?_
  obtain ⟨C₁, hC₁, N₁, hsem⟩ := SchwartzMap.exists_seminorm_hermitePiSchwartz_le d k m
  let R : ℝ := 1 + ∑ j : Fin d, ‖z j‖
  have hR : 0 < R := by positivity
  obtain ⟨C₂, _, hdom⟩ := exists_pow_mul_exp_sqrt_le_sqrt_multiFactorial d R 1 hR zero_lt_one
  obtain ⟨C₃, _, hexp⟩ := exists_one_add_pow_le_exp_sqrt N₁ (1 / 2) (by norm_num)
  refine ((summable_one_add_multiAbs_pow_mul_exp_neg_sqrt d 0 (1 / 2) (by norm_num)).mul_left
    (C₁ * C₂ * C₃)).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) fun α ↦ ?_
  change SchwartzMap.seminorm ℂ k m
    (((∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)) •
      SchwartzMap.hermitePiSchwartz d α) ≤ _
  rw [map_smul_eq_mul, norm_div, norm_prod, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [norm_pow]
  have hprod_le : (∏ j : Fin d, ‖z j‖ ^ (α j)) ≤ R ^ multiAbs α := by
    rw [multiAbs_def, ← Finset.prod_pow_eq_pow_sum]
    refine prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ pow_nonneg (norm_nonneg _) _) fun j _ ↦ ?_
    gcongr
    linarith [Finset.single_le_sum (fun i _ ↦ norm_nonneg (z i)) (Finset.mem_univ j)]
  have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
  have hcoeff_le : (∏ j : Fin d, ‖z j‖ ^ (α j)) / Real.sqrt (multiFactorial α) ≤
      C₂ * Real.exp (-1 * Real.sqrt (multiAbs α)) := by
    rw [div_le_iff₀ hsqrt_pos, neg_mul, Real.exp_neg]
    calc (∏ j : Fin d, ‖z j‖ ^ (α j)) ≤ R ^ multiAbs α := hprod_le
      _ = (R ^ multiAbs α * Real.exp (1 * Real.sqrt (multiAbs α))) *
            (Real.exp (Real.sqrt (multiAbs α)))⁻¹ := by
          rw [one_mul, mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
      _ ≤ (C₂ * Real.sqrt (multiFactorial α)) * (Real.exp (Real.sqrt (multiAbs α)))⁻¹ :=
          mul_le_mul_of_nonneg_right (hdom α) (inv_nonneg.2 (Real.exp_nonneg _))
      _ = C₂ * (Real.exp (1 * Real.sqrt (multiAbs α)))⁻¹ * Real.sqrt (multiFactorial α) := by
          rw [one_mul]; ring
  have hsem_le : SchwartzMap.seminorm ℂ k m (SchwartzMap.hermitePiSchwartz d α) ≤
      C₁ * C₃ * Real.exp ((1 / 2) * Real.sqrt (multiAbs α)) := by
    calc SchwartzMap.seminorm ℂ k m (SchwartzMap.hermitePiSchwartz d α)
        ≤ C₁ * (1 + (multiAbs α : ℝ)) ^ N₁ := by simpa [multiAbs_def] using hsem α
      _ ≤ C₁ * (C₃ * Real.exp ((1 / 2) * Real.sqrt (multiAbs α))) :=
          mul_le_mul_of_nonneg_left (hexp (multiAbs α)) hC₁.le
      _ = C₁ * C₃ * Real.exp ((1 / 2) * Real.sqrt (multiAbs α)) := by ring
  calc (∏ j : Fin d, ‖z j‖ ^ (α j)) / Real.sqrt (multiFactorial α) *
        SchwartzMap.seminorm ℂ k m (SchwartzMap.hermitePiSchwartz d α)
      ≤ (C₂ * Real.exp (-1 * Real.sqrt (multiAbs α))) *
          (C₁ * C₃ * Real.exp ((1 / 2) * Real.sqrt (multiAbs α))) :=
        mul_le_mul hcoeff_le hsem_le (apply_nonneg _ _) (by positivity)
    _ = (C₁ * C₂ * C₃) * (Real.exp (-1 * Real.sqrt (multiAbs α)) *
          Real.exp ((1 / 2) * Real.sqrt (multiAbs α))) := by ring
    _ = C₁ * C₂ * C₃ * ((1 + (multiAbs α : ℝ)) ^ 0 *
          Real.exp (-(1 / 2) * Real.sqrt (multiAbs α))) := by
        rw [← Real.exp_add, pow_zero, one_mul]; congr 2; ring

/-- The Bargmann kernel `y ↦ 𝔄_d(z, y)` as an element of `𝓢(ℝᵈ, ℂ)`. -/
def bargmannKernelSchwartz (d : ℕ) (z : Fin d → ℂ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ∑' α : Fin d → ℕ,
    ((∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)) •
      SchwartzMap.hermitePiSchwartz d α

theorem hermiteCoeffCLM_bargmannKernelSchwartz (d : ℕ) (z : Fin d → ℂ) (α : Fin d → ℕ) :
    SchwartzMap.hermiteCoeffCLM d α (bargmannKernelSchwartz d z) =
      (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α) := by
  have hsum := ((SchwartzMap.hermiteCoeffCLM d α).hasSum
    (summable_bargmannKernel_schwartz d z).hasSum).congr_fun fun β ↦ by
      rw [map_smul, SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
  have hsingle : (∑' β : Fin d → ℕ,
      ((∏ j : Fin d, (z j) ^ (β j)) / Real.sqrt (multiFactorial β)) •
        if α = β then (1 : ℂ) else 0) =
      (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α) :=
    (tsum_eq_single α fun β hβ ↦ by simp [Ne.symm hβ]).trans (by simp)
  exact hsum.tsum_eq.symm.trans hsingle

theorem inPilipovicFlat_bargmannKernelSchwartz (d : ℕ) (z : Fin d → ℂ) :
    InPilipovicFlat d (bargmannKernelSchwartz d z) := by
  let h : ℝ := 1 + ∑ j : Fin d, ‖z j‖
  refine ⟨h, by positivity, 1, fun _ ⟨α, hi⟩ ↦ ?_⟩
  subst hi; dsimp only
  rw [hermiteCoeffCLM_bargmannKernelSchwartz, norm_div, norm_prod, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_mul_cancel₀ _ (Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))).ne',
    div_le_one (pow_pos (by positivity) _), multiAbs_def, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [norm_pow]
  refine prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ pow_nonneg (norm_nonneg _) _) fun j _ ↦ ?_
  gcongr
  linarith [Finset.single_le_sum (fun i _ ↦ norm_nonneg (z i)) (Finset.mem_univ j)]

/-- The Bargmann kernel `y ↦ 𝔄_d(z, y)` as an element of `PilipovicFlat d`. -/
def bargmannKernelPilipovicFlat (d : ℕ) (z : Fin d → ℂ) : PilipovicFlat d :=
  ⟨bargmannKernelSchwartz d z, inPilipovicFlat_bargmannKernelSchwartz d z⟩

theorem hermiteCoeffCLM_bargmannKernelPilipovicFlat (d : ℕ) (z : Fin d → ℂ) (α : Fin d → ℕ) :
    SchwartzMap.hermiteCoeffCLM d α (bargmannKernelPilipovicFlat d z).1 =
      (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α) :=
  hermiteCoeffCLM_bargmannKernelSchwartz d z α

@[simp]
theorem bargmannKernelPilipovicFlat_apply (d : ℕ) (z : Fin d → ℂ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (bargmannKernelPilipovicFlat d z).1 y = bargmannKernel d z y := by
  let ev : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ y).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
  have hev : (bargmannKernelPilipovicFlat d z).1 y =
      ∑' α : Fin d → ℕ, ((∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)) *
        SchwartzMap.hermitePiSchwartz d α y :=
    (ev.hasSum (summable_bargmannKernel_schwartz d z).hasSum).tsum_eq.symm
  rw [hev, bargmannKernel_eq_prod]
  have hpi := hasSum_pi_of_hasSum_coord
    (fun j n ↦ (z j) ^ n / Real.sqrt (n.factorial : ℝ) * (TauCeti.hermiteFunction n (y j) : ℂ))
    _ (fun j ↦ hermiteFunction_generating_hasSum (z j) (y j)) fun j ↦ by
      refine ((summable_hermiteGenerating_term ‖z j‖ (norm_nonneg _) (y j)).of_norm_bounded ?_)
      intro n
      simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), norm_pow, abs_norm, abs_abs]
      ring_nf; rfl
  refine (hpi.congr_fun fun α ↦ ?_).tsum_eq
  rw [SchwartzMap.hermitePiSchwartz_apply, multiFactorial_def,
    Nat.cast_prod, Real.sqrt_prod _ fun _ _ ↦ Nat.cast_nonneg _, Complex.ofReal_prod,
    ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]

@[simp]
theorem bargmannKernelPilipovicFlat_zero (d : ℕ) :
    bargmannKernelPilipovicFlat d 0 =
      ((Real.pi ^ (-(d : ℝ) / 4) : ℝ) : ℂ) • gaussianPilipovicFlat d := by
  apply Subtype.ext; ext y
  rw [bargmannKernelPilipovicFlat_apply, Submodule.coe_smul, smul_apply,
    gaussianPilipovicFlat_apply, bargmannKernel_def, smul_eq_mul]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add, zero_mul, mul_zero, add_zero, Complex.ofReal_pow]

/-! ### Bargmann transform on $\mathcal{H}_\flat'(\mathbf{R}^d)$ and entirety -/

/-- The Bargmann transform `(𝔙_d u)(z) = ⟨u, 𝔄_d(z, ·)⟩` of a Pilipović ultradistribution
`u : PilipovicFlatDual d`. -/
def bargmannTransformPilipovicDual (d : ℕ) (u : PilipovicFlatDual d) (z : Fin d → ℂ) : ℂ :=
  pilipovicDualPairing d u (bargmannKernelPilipovicFlat d z)

theorem bargmannTransformPilipovicDual_def (d : ℕ) (u : PilipovicFlatDual d) (z : Fin d → ℂ) :
    bargmannTransformPilipovicDual d u z =
      pilipovicDualPairing d u (bargmannKernelPilipovicFlat d z) := rfl

theorem bargmannTransformPilipovicDual_eq_tsum (d : ℕ) (u : PilipovicFlatDual d)
    (z : Fin d → ℂ) :
    bargmannTransformPilipovicDual d u z =
      ∑' α : Fin d → ℕ,
        u.coeff α * (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α) := by
  rw [bargmannTransformPilipovicDual_def, pilipovicDualPairing_def]
  exact tsum_congr fun α ↦ by
    rw [hermiteCoeffCLM_bargmannKernelPilipovicFlat, mul_div_assoc]

@[simp]
theorem bargmannTransformPilipovicDual_zero (d : ℕ) (z : Fin d → ℂ) :
    bargmannTransformPilipovicDual d 0 z = 0 := by
  simp [bargmannTransformPilipovicDual_eq_tsum]

@[simp]
theorem bargmannTransformPilipovicDual_add (d : ℕ) (u v : PilipovicFlatDual d) (z : Fin d → ℂ) :
    bargmannTransformPilipovicDual d (u + v) z =
      bargmannTransformPilipovicDual d u z + bargmannTransformPilipovicDual d v z := by
  rw [bargmannTransformPilipovicDual_def, bargmannTransformPilipovicDual_def,
    bargmannTransformPilipovicDual_def]
  exact (pilipovicDualPairingCLMLeft d (bargmannKernelPilipovicFlat d z)).map_add u v

@[simp]
theorem bargmannTransformPilipovicDual_smul (d : ℕ) (c : ℂ) (u : PilipovicFlatDual d)
    (z : Fin d → ℂ) :
    bargmannTransformPilipovicDual d (c • u) z = c * bargmannTransformPilipovicDual d u z := by
  rw [bargmannTransformPilipovicDual_def, bargmannTransformPilipovicDual_def]
  exact (pilipovicDualPairingCLMLeft d (bargmannKernelPilipovicFlat d z)).map_smul c u

/-- For every `u : PilipovicFlatDual d`, `(𝔙_d u)(z)` is an entire function on `Fin d → ℂ`. -/
theorem differentiable_bargmannTransformPilipovicDual (d : ℕ) (u : PilipovicFlatDual d) :
    Differentiable ℂ (bargmannTransformPilipovicDual d u) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  let h : {r : ℝ // 0 < r} := ⟨1 / (2 * R), by positivity⟩
  let M : ℝ := pilipovicDualSeminorm d h u
  have hterm_le : ∀ (α : Fin d → ℕ) (z : Fin d → ℂ), z ∈ Metric.ball z₀ 1 →
      ‖u.coeff α * (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)‖ ≤
        M * (1 / 2 : ℝ) ^ multiAbs α := fun α z hz ↦ by
    have hzR : ∀ j : Fin d, ‖z j‖ ≤ R := fun j ↦ by
      have hd := Metric.mem_ball.1 hz; rw [dist_eq_norm] at hd
      calc ‖z j‖ ≤ ‖z‖ := norm_le_pi_norm z j
        _ ≤ R := by linarith [norm_sub_norm_le z z₀]
    rw [norm_div, norm_mul, norm_prod, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp_rw [norm_pow]
    have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
    have hc := norm_coeff_le_pilipovicDualSeminorm h u α
    have hp : (∏ j : Fin d, ‖z j‖ ^ (α j)) ≤ R ^ multiAbs α := by
      rw [multiAbs_def, ← Finset.prod_pow_eq_pow_sum]
      exact prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ pow_nonneg (norm_nonneg _) _) fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hzR j) _
    rw [div_le_iff₀ hsqrt_pos]
    calc ‖u.coeff α‖ * ∏ j : Fin d, ‖z j‖ ^ (α j)
        ≤ (M * (Real.sqrt (multiFactorial α) * h.1 ^ multiAbs α)) * R ^ multiAbs α :=
          mul_le_mul hc hp (by positivity) (by positivity)
      _ = M * (h.1 * R) ^ multiAbs α * Real.sqrt (multiFactorial α) := by rw [mul_pow]; ring
      _ = M * (1 / 2 : ℝ) ^ multiAbs α * Real.sqrt (multiFactorial α) := by
          have hhr : h.1 * R = 1 / 2 := by simp only [h]; field_simp [hR.ne']
          rw [hhr]
  have hsum_dom : Summable fun α : Fin d → ℕ ↦ M * (1 / 2 : ℝ) ^ multiAbs α :=
    (summable_half_pow_multiAbs d).mul_left M
  have hfun_eq : bargmannTransformPilipovicDual d u =
      fun z ↦ ∑' α : Fin d → ℕ,
        u.coeff α * (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α) :=
    funext (bargmannTransformPilipovicDual_eq_tsum d u)
  rw [hfun_eq]
  have hprod_diff : ∀ (s : Finset (Fin d)) (α : Fin d → ℕ),
      Differentiable ℂ fun z : Fin d → ℂ ↦ ∏ j ∈ s, (z j) ^ (α j) := fun s α ↦ by
    induction s using Finset.induction_on with
    | empty => simp [differentiable_const]
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((differentiable_apply a).pow (α a)).mul ih
  have hterm_diff_all : ∀ α : Fin d → ℕ, Differentiable ℂ fun z : Fin d → ℂ ↦
      u.coeff α * (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α) := fun α z ↦ by
    simp_rw [div_eq_mul_inv]
    exact (((differentiableAt_const (u.coeff α)).fun_mul (hprod_diff Finset.univ α z)).fun_mul
      (differentiableAt_const _))
  have hcont : ContinuousOn (fun z : Fin d → ℂ ↦
      ∑' α : Fin d → ℕ, u.coeff α * (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α))
      (Metric.ball z₀ 1) :=
    (tendstoUniformlyOn_tsum hsum_dom hterm_le).tendstoLocallyUniformlyOn.continuousOn
      ((Eventually.of_forall fun s ↦
        (Differentiable.continuous fun z ↦ DifferentiableAt.fun_sum fun α _ ↦
          hterm_diff_all α z).continuousOn).frequently)
  have hsep : ∀ z ∈ Metric.ball z₀ 1, ∀ j : Fin d,
      DifferentiableAt ℂ (fun x : ℂ ↦
        ∑' α : Fin d → ℕ,
          u.coeff α * (∏ i : Fin d, (Function.update z j x i) ^ (α i)) /
            Real.sqrt (multiFactorial α)) (z j) := fun z hz j ↦ by
    let U : Set ℂ := {x : ℂ | Function.update z j x ∈ Metric.ball z₀ 1}
    have hupd_cont : Continuous fun x : ℂ ↦ Function.update z j x :=
      continuous_const.update j continuous_id
    have hupd_diff : Differentiable ℂ fun x : ℂ ↦ Function.update z j x :=
      differentiable_pi.2 fun i ↦ by
        by_cases h : i = j <;> simp [h, differentiable_const]
    have hU : IsOpen U := Metric.isOpen_ball.preimage hupd_cont
    have hzj : z j ∈ U := by simpa [U] using hz
    have hdiff_U : DifferentiableOn ℂ (fun x : ℂ ↦
        ∑' α : Fin d → ℕ,
          u.coeff α * (∏ i : Fin d, (Function.update z j x i) ^ (α i)) /
            Real.sqrt (multiFactorial α)) U := by
      refine differentiableOn_tsum_of_summable_norm hsum_dom (fun α ↦ ?_) hU
        (fun α x hx ↦ hterm_le α _ hx)
      exact ((hterm_diff_all α).comp hupd_diff).differentiableOn
    exact hdiff_U.differentiableAt (hU.mem_nhds hzj)
  have hana : AnalyticAt ℂ (fun z : Fin d → ℂ ↦
      ∑' α : Fin d → ℕ, u.coeff α * (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α))
      z₀ :=
    hcont.analyticAt_of_differentiableAt_update (Metric.ball_mem_nhds z₀ zero_lt_one) hsep
  exact hana.differentiableAt

theorem analyticOnNhd_bargmannTransformPilipovicDual (d : ℕ) (u : PilipovicFlatDual d) :
    AnalyticOnNhd ℂ (bargmannTransformPilipovicDual d u) Set.univ :=
  (TauCeti.analyticOnNhd_iff_differentiableOn_of_finiteDimensional isOpen_univ).2
    (differentiable_bargmannTransformPilipovicDual d u).differentiableOn

end Papers.arxiv_2407_08435
