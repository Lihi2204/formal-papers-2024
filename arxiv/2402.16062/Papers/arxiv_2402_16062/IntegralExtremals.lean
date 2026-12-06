module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Sharp pointwise estimate of
   $\alpha-$harmonic functions", arXiv:2402.16062, https://arxiv.org/abs/2402.16062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16062.Basic
public import Papers.arxiv_2402_16062.MobiusChange
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.SpecialFunctions.CosinePower
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extremal Cosine-Weighted Poisson Integrals (Lemmas 2.1 and 2.2)

This module proves the sharp angular and radial extremal inequalities for weighted Poisson
integrals used in David Kalaj, *Sharp pointwise estimate of $\alpha$-harmonic functions*
(`arXiv:2402.16062`), entirely under standard Lean axioms:

1. Angular extremals (`weightedCosIntegral`, Lemma 2.1): symmetries ($\pi$-periodicity, evenness,
   reflection about $\pi/2$), exact derivative folding formula `hasDerivAt_weightedCosIntegral`,
   dominated convergence as $r \to 1^-$ for $m > -1/2$, and sharp maxima over $y \in \mathbb{R}$
   at $y = \pi/2$ for $0 \le m \le 1$ and at $y = 0$ for $m \ge 1$ or $-1/2 < m \le 0$.
2. Radial-and-angular extremals (`weightedCosIntegralB`, Lemma 2.2): Poisson integral mean
   inequality for the holomorphic map $w \mapsto (1 + R e^{ib} w)^m$ combined with Cauchy–Schwarz,
   Fubini's theorem, Lemma 2.1, and the boundary limit $R \to 1^-$ to bound $B(r, x)$ by the
   boundary extremals $B(1, \pi/2)$ ($0 \le m \le 1$) and $B(1, 0)$ ($m \ge 1$ or
   $-1/2 < m \le 0$).

## Main declarations

* `Papers.arxiv_2402_16062.weightedCosIntegral`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_def`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_eq_neg_pi_pi`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_eq_neg_pi_pi_add`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_eq_shift_add`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_eq_shift_sub`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_periodic`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_neg`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_pi_sub`.
* `Papers.arxiv_2402_16062.hasDerivAt_weightedCosIntegral`,
  `Papers.arxiv_2402_16062.tendsto_weightedCosIntegral_one`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_le_pi_div_two`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_le_zero_of_one_le`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_le_zero_of_neg`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_le_zero_of_lt_one`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_eq_const_of_m_eq_one`,
  `Papers.arxiv_2402_16062.weightedCosIntegral_eq_const_of_m_eq_zero`.
* `Papers.arxiv_2402_16062.weightedCosIntegralB`,
  `Papers.arxiv_2402_16062.weightedCosIntegralB_def`,
  `Papers.arxiv_2402_16062.weightedCosIntegralB_eq_weightedCosIntegral`,
  `Papers.arxiv_2402_16062.weightedCosIntegralB_le_one_pi_div_two`,
  `Papers.arxiv_2402_16062.weightedCosIntegralB_le_one_zero_of_one_le`,
  `Papers.arxiv_2402_16062.weightedCosIntegralB_le_one_zero_of_neg`,
  `Papers.arxiv_2402_16062.exists_weightedCosIntegralB_le_boundary`.

## Source correspondence

* `main.tex` (`arXiv:2402.16062`):
  - Section 2, Lemma 2.1: `weightedCosIntegral`,
    `hasDerivAt_weightedCosIntegral`, `weightedCosIntegral_le_pi_div_two`,
    `weightedCosIntegral_le_zero_of_one_le`, `weightedCosIntegral_le_zero_of_neg`,
    `weightedCosIntegral_eq_const_of_m_eq_one`, `weightedCosIntegral_eq_const_of_m_eq_zero`.
  - Section 2, Lemma 2.2: `weightedCosIntegralB`,
    `weightedCosIntegralB_le_one_pi_div_two`, `weightedCosIntegralB_le_one_zero_of_one_le`,
    `weightedCosIntegralB_le_one_zero_of_neg`, `exists_weightedCosIntegralB_le_boundary`.

## Formalization Notes

In Lemma 2.1 and Lemma 2.2, for negative exponents $m < 0$
the leading factor $m$ in $H'(y)$ reverses the sign on $(0, \pi/2)$, so the maximum is attained
at $y = 0$ rather than $y = \pi/2$, and finiteness of the boundary integral at $r = 1$ requires
$m > -1/2$. All sharp cases are stated and proved here.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_2402_16062

/-! ### 1. Weighted Cosine Integral and Symmetries -/

section WeightedCosIntegralBasic

/-- Cosine-weighted Poisson integral
$$H(y) = \int_0^{2\pi} |\cos x|^q (1 + r^2 + 2 r \cos(x - y))^m\,dx.$$ -/
def weightedCosIntegral (q m r y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * π), |Real.cos x| ^ q * (1 + r ^ 2 + 2 * r * Real.cos (x - y)) ^ m

/-- Definitional expansion of `weightedCosIntegral`. -/
theorem weightedCosIntegral_def (q m r y : ℝ) :
    weightedCosIntegral q m r y =
      ∫ x in (0 : ℝ)..(2 * π),
        |Real.cos x| ^ q * (1 + r ^ 2 + 2 * r * Real.cos (x - y)) ^ m := by
  rfl

private lemma periodic_weightedCos_integrand (q m r y : ℝ) :
    Function.Periodic
      (fun b : ℝ ↦ |Real.cos (b + y)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m) (2 * π) := by
  intro b
  dsimp only
  have h1 : b + 2 * π + y = (b + y) + 2 * π := by ring
  rw [h1, Real.cos_add_two_pi, Real.cos_add_two_pi]

private lemma periodic_weightedCos_integrand_sub (q m r y : ℝ) :
    Function.Periodic
      (fun b : ℝ ↦ |Real.cos (b - y)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m) (2 * π) := by
  intro b
  dsimp only
  have h1 : b + 2 * π - y = (b - y) + 2 * π := by ring
  rw [h1, Real.cos_add_two_pi, Real.cos_add_two_pi]

/-- Shifted representation of `weightedCosIntegral` on $[0, 2\pi]$ with $\cos(b + y)$. -/
theorem weightedCosIntegral_eq_shift_add (q m r y : ℝ) :
    weightedCosIntegral q m r y =
      ∫ b in (0 : ℝ)..(2 * π),
        |Real.cos (b + y)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m := by
  rw [weightedCosIntegral_def]
  have hper : Function.Periodic
      (fun x : ℝ ↦ |Real.cos x| ^ q * (1 + r ^ 2 + 2 * r * Real.cos (x - y)) ^ m) (2 * π) := by
    intro x
    dsimp only
    have h1 : x + 2 * π - y = (x - y) + 2 * π := by ring
    rw [Real.cos_add_two_pi, h1, Real.cos_add_two_pi]
  have hshift := integral_zero_two_pi_add_shift hper y
  simpa [add_sub_cancel_right] using hshift.symm

/-- Shifted representation of `weightedCosIntegral` on $[0, 2\pi]$ with $\cos(b - y)$. -/
theorem weightedCosIntegral_eq_shift_sub (q m r y : ℝ) :
    weightedCosIntegral q m r y =
      ∫ b in (0 : ℝ)..(2 * π),
        |Real.cos (b - y)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m := by
  rw [weightedCosIntegral_eq_shift_add]
  have hneg := integral_zero_two_pi_neg (periodic_weightedCos_integrand q m r y)
  rw [← hneg]
  refine intervalIntegral.integral_congr fun b _ ↦ ?_
  have hcos : |Real.cos (-b + y)| = |Real.cos (b - y)| := by
    rw [show -b + y = -(b - y) by ring, Real.cos_neg]
  rw [hcos, Real.cos_neg]

/-- Representation of `weightedCosIntegral` on $[-\pi, \pi]$ with $\cos(b - y)$. -/
theorem weightedCosIntegral_eq_neg_pi_pi (q m r y : ℝ) :
    weightedCosIntegral q m r y =
      ∫ b in (-π)..π, |Real.cos (b - y)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m := by
  rw [weightedCosIntegral_eq_shift_sub]
  have hper := (periodic_weightedCos_integrand_sub q m r y).intervalIntegral_add_eq (-π) 0
  simpa [zero_add, show -π + 2 * π = π by ring] using hper.symm

/-- Representation of `weightedCosIntegral` on $[-\pi, \pi]$ with $\cos(b + y)$. -/
theorem weightedCosIntegral_eq_neg_pi_pi_add (q m r y : ℝ) :
    weightedCosIntegral q m r y =
      ∫ b in (-π)..π, |Real.cos (b + y)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m := by
  rw [weightedCosIntegral_eq_shift_add]
  have hper := (periodic_weightedCos_integrand q m r y).intervalIntegral_add_eq (-π) 0
  simpa [zero_add, show -π + 2 * π = π by ring] using hper.symm

/-- `weightedCosIntegral` is $\pi$-periodic in the angular variable $y$. -/
theorem weightedCosIntegral_periodic (q m r : ℝ) :
    Function.Periodic (weightedCosIntegral q m r) π := by
  intro y
  rw [weightedCosIntegral_eq_shift_add, weightedCosIntegral_eq_shift_add]
  refine intervalIntegral.integral_congr fun b _ ↦ ?_
  rw [show b + (y + π) = (b + y) + π by ring, Real.cos_add_pi, abs_neg]

/-- `weightedCosIntegral` is even in the angular variable $y$. -/
theorem weightedCosIntegral_neg (q m r y : ℝ) :
    weightedCosIntegral q m r (-y) = weightedCosIntegral q m r y := by
  rw [weightedCosIntegral_eq_shift_add, weightedCosIntegral_eq_shift_sub]
  simp only [← sub_eq_add_neg]

/-- `weightedCosIntegral` is symmetric about $\pi / 2$. -/
theorem weightedCosIntegral_pi_sub (q m r y : ℝ) :
    weightedCosIntegral q m r (π - y) = weightedCosIntegral q m r y := by
  rw [show π - y = -y + π by ring, weightedCosIntegral_periodic, weightedCosIntegral_neg]

private lemma exists_mem_Icc_zero_pi_div_two_eq (q m r y : ℝ) :
    ∃ u ∈ Icc (0 : ℝ) (π / 2), weightedCosIntegral q m r y = weightedCosIntegral q m r u := by
  set k : ℤ := ⌊y / π⌋
  set v : ℝ := y - k * π
  have hpi : 0 < π := Real.pi_pos
  have hv0 : 0 ≤ v := by
    have hk : (k : ℝ) ≤ y / π := Int.floor_le (y / π)
    have hmul : (k : ℝ) * π ≤ y := (le_div_iff₀ hpi).mp hk
    linarith
  have hvpi : v < π := by
    have hk : y / π < (k : ℝ) + 1 := Int.lt_floor_add_one (y / π)
    have hmul : y < ((k : ℝ) + 1) * π := (div_lt_iff₀ hpi).mp hk
    linarith
  have hyv : weightedCosIntegral q m r y = weightedCosIntegral q m r v := by
    have hper := (weightedCosIntegral_periodic q m r).int_mul k v
    have heq : v + (k : ℝ) * π = y := by dsimp only [v]; ring
    simpa [heq] using hper
  by_cases hhalf : v ≤ π / 2
  · exact ⟨v, ⟨hv0, hhalf⟩, hyv⟩
  · refine ⟨π - v, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hyv, weightedCosIntegral_pi_sub]

/-- At $m = 0$, `weightedCosIntegral` is independent of $y$. -/
theorem weightedCosIntegral_eq_const_of_m_eq_zero (q r y : ℝ) :
    weightedCosIntegral q 0 r y = weightedCosIntegral q 0 r 0 := by
  simp [weightedCosIntegral_def]

/-- At $m = 1$ and $q \ge 0$, `weightedCosIntegral` is independent of $y$. -/
theorem weightedCosIntegral_eq_const_of_m_eq_one {q : ℝ} (hq : 0 ≤ q) (r y : ℝ) :
    weightedCosIntegral q 1 r y = weightedCosIntegral q 1 r 0 := by
  have hcont_abs : Continuous fun x : ℝ ↦ |Real.cos x| ^ q :=
    (continuous_abs.comp Real.continuous_cos).rpow_const fun _ ↦ Or.inr hq
  have hvanish : ∀ t : ℝ, ∫ x in (0 : ℝ)..(2 * π), |Real.cos x| ^ q * Real.cos (x - t) = 0 := by
    intro t
    have hcont : Continuous fun x : ℝ ↦ |Real.cos x| ^ q * Real.cos (x - t) :=
      hcont_abs.mul (Real.continuous_cos.comp (continuous_id.sub continuous_const))
    have h1 : IntervalIntegrable (fun x : ℝ ↦ |Real.cos x| ^ q * Real.cos (x - t)) volume 0 π :=
      hcont.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun x : ℝ ↦ |Real.cos x| ^ q * Real.cos (x - t))
        volume π (2 * π) :=
      hcont.intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hshift : ∫ x in π..(2 * π), |Real.cos x| ^ q * Real.cos (x - t) =
        -(∫ x in (0 : ℝ)..π, |Real.cos x| ^ q * Real.cos (x - t)) := by
      have hc := intervalIntegral.integral_comp_add_right
        (fun x : ℝ ↦ |Real.cos x| ^ q * Real.cos (x - t)) π (a := (0 : ℝ)) (b := π)
      simp only [zero_add, show π + π = 2 * π by ring] at hc
      rw [← hc]
      have hneg : ∀ x : ℝ, |Real.cos (x + π)| ^ q * Real.cos (x + π - t) =
          -(|Real.cos x| ^ q * Real.cos (x - t)) := fun x ↦ by
        rw [Real.cos_add_pi, abs_neg, show x + π - t = (x - t) + π by ring, Real.cos_add_pi]
        ring
      simp_rw [hneg, intervalIntegral.integral_neg]
    linarith
  have heval : ∀ t : ℝ, weightedCosIntegral q 1 r t =
      (1 + r ^ 2) * ∫ x in (0 : ℝ)..(2 * π), |Real.cos x| ^ q := fun t ↦ by
    rw [weightedCosIntegral_def]
    have hsplit : ∀ x : ℝ,
        |Real.cos x| ^ q * (1 + r ^ 2 + 2 * r * Real.cos (x - t)) ^ (1 : ℝ) =
          (1 + r ^ 2) * |Real.cos x| ^ q + (2 * r) * (|Real.cos x| ^ q * Real.cos (x - t)) := by
      intro x; rw [Real.rpow_one]; ring
    simp_rw [hsplit]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ (1 + r ^ 2) * |Real.cos x| ^ q) volume 0 (2 * π) :=
      (continuous_const.mul hcont_abs).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun x : ℝ ↦ (2 * r) * (|Real.cos x| ^ q * Real.cos (x - t))) volume 0 (2 * π) :=
      (continuous_const.mul (hcont_abs.mul
        (Real.continuous_cos.comp (continuous_id.sub continuous_const)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hvanish t, mul_zero, add_zero]
  rw [heval y, heval 0]

end WeightedCosIntegralBasic

/-! ### 2. Derivative Folding Formula and Monotonicity on $[0, \pi / 2]$ -/

section WeightedCosIntegralDeriv

private lemma poisson_base_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    0 < 1 + r ^ 2 + 2 * r * Real.cos t := by
  have hcos : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  nlinarith

private lemma poisson_base_ge_sub_sq {r : ℝ} (hr0 : 0 ≤ r) (t : ℝ) :
    (1 - r) ^ 2 ≤ 1 + r ^ 2 + 2 * r * Real.cos t := by
  have hcos : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  nlinarith

private lemma poisson_base_le_add_sq {r : ℝ} (hr0 : 0 ≤ r) (t : ℝ) :
    1 + r ^ 2 + 2 * r * Real.cos t ≤ (1 + r) ^ 2 := by
  have hcos : Real.cos t ≤ 1 := Real.cos_le_one t
  nlinarith

private lemma poisson_base_sin_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    0 < 1 + r ^ 2 - 2 * r * Real.sin x := by
  have hsin : Real.sin x ≤ 1 := Real.sin_le_one x
  nlinarith

private lemma poisson_base_add_sin_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    0 < 1 + r ^ 2 + 2 * r * Real.sin x := by
  have hsin : -1 ≤ Real.sin x := Real.neg_one_le_sin x
  nlinarith

/-- Exact folded derivative formula for `weightedCosIntegral` when $q \ge 0$ and $0 \le r < 1$,
obtained by differentiating under the integral sign and folding the interval $[0, 2\pi]$ onto
$[0, \pi / 2]$. -/
theorem hasDerivAt_weightedCosIntegral {q : ℝ} (m : ℝ) {r : ℝ} (hq : 0 ≤ q) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (y : ℝ) :
    HasDerivAt (weightedCosIntegral q m r)
      (2 * m * r * ∫ x in (0 : ℝ)..(π / 2),
        (|Real.sin (y + x)| ^ q - |Real.sin (y - x)| ^ q) *
          ((1 + r ^ 2 - 2 * r * Real.sin x) ^ (m - 1) -
            (1 + r ^ 2 + 2 * r * Real.sin x) ^ (m - 1)) * Real.cos x) y := by
  let F : ℝ → ℝ → ℝ := fun t x ↦
    |Real.cos x| ^ q * (1 + r ^ 2 + 2 * r * Real.cos (x - t)) ^ m
  let F' : ℝ → ℝ → ℝ := fun t x ↦
    |Real.cos x| ^ q * (2 * m * r * (1 + r ^ 2 + 2 * r * Real.cos (x - t)) ^ (m - 1) *
      Real.sin (x - t))
  have hcont_abs : Continuous fun x : ℝ ↦ |Real.cos x| ^ q :=
    (continuous_abs.comp Real.continuous_cos).rpow_const fun _ ↦ Or.inr hq
  have hcont_F : ∀ t : ℝ, Continuous (F t) := fun t ↦
    hcont_abs.mul
      ((continuous_const.add (continuous_const.mul
        (Real.continuous_cos.comp (continuous_id.sub continuous_const)))).rpow_const
          fun x ↦ Or.inl (poisson_base_pos hr0 hr1 (x - t)).ne')
  have hcont_F' : ∀ t : ℝ, Continuous (F' t) := fun t ↦
    hcont_abs.mul
      (((continuous_const.mul
        ((continuous_const.add (continuous_const.mul
          (Real.continuous_cos.comp (continuous_id.sub continuous_const)))).rpow_const
            fun x ↦ Or.inl (poisson_base_pos hr0 hr1 (x - t)).ne')).mul
        (Real.continuous_sin.comp (continuous_id.sub continuous_const))))
  let C : ℝ :=
    |2 * m * r| * max (((1 - r) ^ 2) ^ (m - 1)) (((1 + r) ^ 2) ^ (m - 1))
  have hderiv_pt : ∀ x : ℝ, ∀ t : ℝ, HasDerivAt (fun u ↦ F u x) (F' t x) t := by
    intro x t
    have hsub : HasDerivAt (fun u : ℝ ↦ x - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (x - u)) (Real.sin (x - t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (x - t)).comp t hsub
    have hbase : HasDerivAt (fun u : ℝ ↦ 1 + r ^ 2 + 2 * r * Real.cos (x - u))
        (2 * r * Real.sin (x - t)) t := by
      simpa using (hcos.const_mul (2 * r)).const_add (1 + r ^ 2)
    have hrpow := hbase.rpow_const (p := m) (Or.inl (poisson_base_pos hr0 hr1 (x - t)).ne')
    have hmul := hrpow.const_mul (|Real.cos x| ^ q)
    convert hmul using 1
    dsimp only [F']
    ring
  have hbound : ∀ x : ℝ, ∀ t : ℝ, ‖F' t x‖ ≤ C := by
    intro x t
    rw [Real.norm_eq_abs]
    have habs_cos : |Real.cos x| ^ q ≤ 1 := by
      calc |Real.cos x| ^ q ≤ (1 : ℝ) ^ q :=
            Real.rpow_le_rpow (abs_nonneg _) (Real.abs_cos_le_one x) hq
        _ = 1 := Real.one_rpow q
    have hpow_le : (1 + r ^ 2 + 2 * r * Real.cos (x - t)) ^ (m - 1) ≤
        max (((1 - r) ^ 2) ^ (m - 1)) (((1 + r) ^ 2) ^ (m - 1)) := by
      have hlo : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
      by_cases hm : 0 ≤ m - 1
      · exact (Real.rpow_le_rpow (poisson_base_pos hr0 hr1 _).le
          (poisson_base_le_add_sq hr0 _) hm).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hlo
          (poisson_base_ge_sub_sq hr0 _) (le_of_not_ge hm)).trans (le_max_left _ _)
    have hpow_nonneg : 0 ≤ (1 + r ^ 2 + 2 * r * Real.cos (x - t)) ^ (m - 1) :=
      Real.rpow_nonneg (poisson_base_pos hr0 hr1 _).le _
    dsimp only [F', C]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg hpow_nonneg]
    have hsin : |Real.sin (x - t)| ≤ 1 := Real.abs_sin_le_one _
    have hmax_nonneg : 0 ≤ max (((1 - r) ^ 2) ^ (m - 1)) (((1 + r) ^ 2) ^ (m - 1)) :=
      hpow_nonneg.trans hpow_le
    calc |Real.cos x| ^ q *
            (|2 * m * r| * (1 + r ^ 2 + 2 * r * Real.cos (x - t)) ^ (m - 1) * |Real.sin (x - t)|)
        ≤ 1 * (|2 * m * r| * max (((1 - r) ^ 2) ^ (m - 1)) (((1 + r) ^ 2) ^ (m - 1)) * 1) := by
          gcongr
      _ = |2 * m * r| * max (((1 - r) ^ 2) ^ (m - 1)) (((1 + r) ^ 2) ^ (m - 1)) := by ring
  have hraw := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 2 * π) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t ↦ (hcont_F t).aestronglyMeasurable)
    ((hcont_F y).intervalIntegrable _ _)
    (hcont_F' y).aestronglyMeasurable
    (Eventually.of_forall fun x _ t _ ↦ hbound x t)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ t _ ↦ hderiv_pt x t)).2
  have hfun_eq : (fun t ↦ ∫ x in (0 : ℝ)..(2 * π), F t x) = weightedCosIntegral q m r := by
    ext t; exact (weightedCosIntegral_def q m r t).symm
  rw [hfun_eq] at hraw
  -- Fold the derivative integral `∫_0^{2π} F' y x dx` down to `[0, π / 2]`.
  suffices hfold : ∫ x in (0 : ℝ)..(2 * π), F' y x =
      2 * m * r * ∫ x in (0 : ℝ)..(π / 2),
        (|Real.sin (y + x)| ^ q - |Real.sin (y - x)| ^ q) *
          ((1 + r ^ 2 - 2 * r * Real.sin x) ^ (m - 1) -
            (1 + r ^ 2 + 2 * r * Real.sin x) ^ (m - 1)) * Real.cos x by
    rwa [hfold] at hraw
  have hpull : ∫ x in (0 : ℝ)..(2 * π), F' y x =
      2 * m * r * ∫ x in (0 : ℝ)..(2 * π),
        |Real.cos x| ^ q * (1 + r ^ 2 + 2 * r * Real.cos (x - y)) ^ (m - 1) *
          Real.sin (x - y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [F']
    ring
  rw [hpull]
  congr 1
  -- Step 1: shift `x ↦ u + y` by `2π`-periodicity.
  have hper_g : Function.Periodic
      (fun x : ℝ ↦ |Real.cos x| ^ q * (1 + r ^ 2 + 2 * r * Real.cos (x - y)) ^ (m - 1) *
        Real.sin (x - y)) (2 * π) := by
    intro x
    dsimp only
    have h1 : x + 2 * π - y = (x - y) + 2 * π := by ring
    rw [Real.cos_add_two_pi, h1, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hstep1 : ∫ x in (0 : ℝ)..(2 * π),
        |Real.cos x| ^ q * (1 + r ^ 2 + 2 * r * Real.cos (x - y)) ^ (m - 1) *
          Real.sin (x - y) =
      ∫ u in (0 : ℝ)..(2 * π),
        |Real.cos (u + y)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos u) ^ (m - 1) * Real.sin u := by
    simpa [add_sub_cancel_right] using (integral_zero_two_pi_add_shift hper_g y).symm
  rw [hstep1]
  -- Step 2: split `[0, 2π]` into `[0, π]` and `[π, 2π]` and fold `[π, 2π]` via `u ↦ u + π`.
  let g1 : ℝ → ℝ := fun u ↦
    |Real.cos (u + y)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos u) ^ (m - 1) * Real.sin u
  have hg1_cont : Continuous g1 :=
    ((continuous_abs.comp (Real.continuous_cos.comp
        (continuous_id.add continuous_const))).rpow_const fun _ ↦ Or.inr hq).mul
      ((continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
        fun u ↦ Or.inl (poisson_base_pos hr0 hr1 u).ne') |>.mul Real.continuous_sin
  have hstep2 : ∫ u in (0 : ℝ)..(2 * π), g1 u =
      ∫ u in (0 : ℝ)..π,
        |Real.cos (u + y)| ^ q *
          ((1 + r ^ 2 + 2 * r * Real.cos u) ^ (m - 1) -
            (1 + r ^ 2 - 2 * r * Real.cos u) ^ (m - 1)) * Real.sin u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg1_cont.intervalIntegrable 0 π) (hg1_cont.intervalIntegrable π (2 * π))]
    have hpi_shift : ∫ u in π..(2 * π), g1 u =
        ∫ u in (0 : ℝ)..π, -(|Real.cos (u + y)| ^ q *
          (1 + r ^ 2 - 2 * r * Real.cos u) ^ (m - 1) * Real.sin u) := by
      have hc := intervalIntegral.integral_comp_add_right g1 π (a := (0 : ℝ)) (b := π)
      simp only [zero_add, show π + π = 2 * π by ring] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [g1]
      rw [show u + π + y = (u + y) + π by ring, Real.cos_add_pi, abs_neg, Real.cos_add_pi,
        Real.sin_add_pi, show 1 + r ^ 2 + 2 * r * -Real.cos u = 1 + r ^ 2 - 2 * r * Real.cos u by
          ring]
      ring
    rw [hpi_shift]
    have hi_sub : IntervalIntegrable
        (fun u : ℝ ↦ -(|Real.cos (u + y)| ^ q * (1 + r ^ 2 - 2 * r * Real.cos u) ^ (m - 1) *
          Real.sin u)) volume 0 π := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact (((((continuous_abs.comp (Real.continuous_cos.comp
          (continuous_id.add continuous_const))).rpow_const fun _ ↦ Or.inr hq).mul
        ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).rpow_const
          fun u ↦ Or.inl (by
            dsimp only [Pi.sub_apply, Pi.mul_apply]
            have h1 : 1 + r ^ 2 - 2 * r * Real.cos u = 1 + r ^ 2 + 2 * r * Real.cos (u + π) := by
              rw [Real.cos_add_pi]; ring
            rw [h1]; exact (poisson_base_pos hr0 hr1 _).ne'))).mul Real.continuous_sin).neg)
    rw [← intervalIntegral.integral_add (hg1_cont.intervalIntegrable 0 π) hi_sub]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [g1]
    ring
  change ∫ u in (0 : ℝ)..(2 * π), g1 u = _
  rw [hstep2]
  -- Step 3: shift `u = x + π / 2` to integrate over `[-π / 2, π / 2]`.
  let S : ℝ → ℝ := fun x ↦
    (1 + r ^ 2 - 2 * r * Real.sin x) ^ (m - 1) - (1 + r ^ 2 + 2 * r * Real.sin x) ^ (m - 1)
  have hstep3 : ∫ u in (0 : ℝ)..π,
        |Real.cos (u + y)| ^ q *
          ((1 + r ^ 2 + 2 * r * Real.cos u) ^ (m - 1) -
            (1 + r ^ 2 - 2 * r * Real.cos u) ^ (m - 1)) * Real.sin u =
      ∫ x in (-π / 2)..(π / 2), |Real.sin (y + x)| ^ q * S x * Real.cos x := by
    have hc := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ |Real.cos (u + y)| ^ q *
        ((1 + r ^ 2 + 2 * r * Real.cos u) ^ (m - 1) -
          (1 + r ^ 2 - 2 * r * Real.cos u) ^ (m - 1)) * Real.sin u)
      (π / 2) (a := -π / 2) (b := π / 2)
    have ha : -π / 2 + π / 2 = (0 : ℝ) := by ring
    have hb : π / 2 + π / 2 = π := by ring
    rw [ha, hb] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hcos_xy : |Real.cos (x + π / 2 + y)| = |Real.sin (y + x)| := by
      rw [show x + π / 2 + y = (y + x) + π / 2 by ring, Real.cos_add_pi_div_two, abs_neg]
    rw [hcos_xy, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    dsimp only [S]
    ring_nf
  rw [hstep3]
  -- Step 4: split `[-π / 2, π / 2]` at `0` and fold `[-π / 2, 0]` via `x ↦ -x`.
  have hS_cont : Continuous S :=
    ((continuous_const.sub (continuous_const.mul Real.continuous_sin)).rpow_const
        fun x ↦ Or.inl (poisson_base_sin_pos hr0 hr1 x).ne').sub
      ((continuous_const.add (continuous_const.mul Real.continuous_sin)).rpow_const
        fun x ↦ Or.inl (poisson_base_add_sin_pos hr0 hr1 x).ne')
  have hg2_cont : Continuous fun x : ℝ ↦ |Real.sin (y + x)| ^ q * S x * Real.cos x :=
    (((continuous_abs.comp (Real.continuous_sin.comp
        (continuous_const.add continuous_id))).rpow_const fun _ ↦ Or.inr hq).mul hS_cont).mul
      Real.continuous_cos
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg2_cont.intervalIntegrable (-π / 2) 0) (hg2_cont.intervalIntegrable 0 (π / 2))]
  have hfold_neg : ∫ x in (-π / 2)..0, |Real.sin (y + x)| ^ q * S x * Real.cos x =
      ∫ x in (0 : ℝ)..(π / 2), -(|Real.sin (y - x)| ^ q * S x * Real.cos x) := by
    have hc := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ |Real.sin (y + x)| ^ q * S x * Real.cos x) (a := (0 : ℝ)) (b := π / 2)
    simp only [neg_zero] at hc
    rw [show -π / 2 = -(π / 2) by ring, ← hc]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hS_neg : S (-x) = -S x := by
      dsimp only [S]
      rw [Real.sin_neg]
      ring_nf
    rw [show y + -x = y - x by ring, hS_neg, Real.cos_neg]
    ring
  rw [hfold_neg, add_comm]
  have hi_neg : IntervalIntegrable
      (fun x : ℝ ↦ -(|Real.sin (y - x)| ^ q * S x * Real.cos x)) volume 0 (π / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact ((((continuous_abs.comp (Real.continuous_sin.comp
        (continuous_const.sub continuous_id))).rpow_const fun _ ↦ Or.inr hq).mul hS_cont).mul
      Real.continuous_cos).neg
  rw [← intervalIntegral.integral_add (hg2_cont.intervalIntegrable 0 (π / 2)) hi_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp only [S]
  ring

private lemma abs_sin_sub_le_abs_sin_add {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (π / 2)) (hy : y ∈ Icc (0 : ℝ) (π / 2)) :
    |Real.sin (y - x)| ≤ |Real.sin (y + x)| := by
  have hsq : Real.sin (y - x) ^ 2 ≤ Real.sin (y + x) ^ 2 := by
    have hdiff : Real.sin (y + x) ^ 2 - Real.sin (y - x) ^ 2 =
        4 * Real.sin y * Real.cos y * Real.sin x * Real.cos x := by
      rw [Real.sin_add, Real.sin_sub]
      ring
    have hpi : 0 < π := Real.pi_pos
    have hsy : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2])
    have hcy : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], hy.2⟩
    have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
    have hcx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩
    have hprod : 0 ≤ 4 * Real.sin y * Real.cos y * Real.sin x * Real.cos x := by positivity
    linarith
  exact sq_le_sq.mp hsq

private lemma folded_integral_nonneg_of_le_one {q m r y : ℝ} (hq : 0 ≤ q) (hm : m ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : y ∈ Icc (0 : ℝ) (π / 2)) :
    0 ≤ ∫ x in (0 : ℝ)..(π / 2),
      (|Real.sin (y + x)| ^ q - |Real.sin (y - x)| ^ q) *
        ((1 + r ^ 2 - 2 * r * Real.sin x) ^ (m - 1) -
          (1 + r ^ 2 + 2 * r * Real.sin x) ^ (m - 1)) * Real.cos x := by
  have hpi : 0 < π := Real.pi_pos
  refine intervalIntegral.integral_nonneg (by positivity) fun x hx ↦ ?_
  have hsin_x : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
  have hcos_x : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩
  have h1 : 0 ≤ |Real.sin (y + x)| ^ q - |Real.sin (y - x)| ^ q :=
    sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _) (abs_sin_sub_le_abs_sin_add hx hy) hq)
  have h2 : 0 ≤ (1 + r ^ 2 - 2 * r * Real.sin x) ^ (m - 1) -
      (1 + r ^ 2 + 2 * r * Real.sin x) ^ (m - 1) := by
    refine sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (poisson_base_sin_pos hr0 hr1 x) ?_
      (by linarith))
    nlinarith
  positivity

private lemma folded_integral_nonpos_of_one_le {q m r y : ℝ} (hq : 0 ≤ q) (hm : 1 ≤ m)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : y ∈ Icc (0 : ℝ) (π / 2)) :
    ∫ x in (0 : ℝ)..(π / 2),
      (|Real.sin (y + x)| ^ q - |Real.sin (y - x)| ^ q) *
        ((1 + r ^ 2 - 2 * r * Real.sin x) ^ (m - 1) -
          (1 + r ^ 2 + 2 * r * Real.sin x) ^ (m - 1)) * Real.cos x ≤ 0 := by
  have hpi : 0 < π := Real.pi_pos
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_nonneg (by positivity) fun x hx ↦ ?_
  have hsin_x : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
  have hcos_x : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩
  have h1 : 0 ≤ |Real.sin (y + x)| ^ q - |Real.sin (y - x)| ^ q :=
    sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _) (abs_sin_sub_le_abs_sin_add hx hy) hq)
  have h2 : (1 + r ^ 2 - 2 * r * Real.sin x) ^ (m - 1) -
      (1 + r ^ 2 + 2 * r * Real.sin x) ^ (m - 1) ≤ 0 := by
    refine sub_nonpos.mpr (Real.rpow_le_rpow (poisson_base_sin_pos hr0 hr1 x).le ?_ (by linarith))
    nlinarith
  have h12 : (|Real.sin (y + x)| ^ q - |Real.sin (y - x)| ^ q) *
      ((1 + r ^ 2 - 2 * r * Real.sin x) ^ (m - 1) -
        (1 + r ^ 2 + 2 * r * Real.sin x) ^ (m - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1 h2
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h12 hcos_x)

private lemma weightedCosIntegral_le_pi_div_two_of_lt_one {q m r : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hq : 0 ≤ q) (hr0 : 0 ≤ r) (hr1 : r < 1) (y : ℝ) :
    weightedCosIntegral q m r y ≤ weightedCosIntegral q m r (π / 2) := by
  obtain ⟨u, hu, heq⟩ := exists_mem_Icc_zero_pi_div_two_eq q m r y
  rw [heq]
  have hmono : MonotoneOn (weightedCosIntegral q m r) (Icc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2)) ?_ ?_ ?_
    · exact Continuous.continuousOn (Differentiable.continuous fun t ↦
        (hasDerivAt_weightedCosIntegral m hq hr0 hr1 t).differentiableAt)
    · exact fun t _ ↦ (hasDerivAt_weightedCosIntegral m hq hr0 hr1 t).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      rw [(hasDerivAt_weightedCosIntegral m hq hr0 hr1 t).deriv]
      have htIcc : t ∈ Icc (0 : ℝ) (π / 2) := interior_subset ht
      exact mul_nonneg (by positivity)
        (folded_integral_nonneg_of_le_one hq hm1 hr0 hr1 htIcc)
  exact hmono hu ⟨by positivity, le_rfl⟩ hu.2

private lemma weightedCosIntegral_le_zero_of_one_le_of_lt_one {q m r : ℝ} (hm : 1 ≤ m)
    (hq : 0 ≤ q) (hr0 : 0 ≤ r) (hr1 : r < 1) (y : ℝ) :
    weightedCosIntegral q m r y ≤ weightedCosIntegral q m r 0 := by
  obtain ⟨u, hu, heq⟩ := exists_mem_Icc_zero_pi_div_two_eq q m r y
  rw [heq]
  have hanti : AntitoneOn (weightedCosIntegral q m r) (Icc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2)) ?_ ?_ ?_
    · exact Continuous.continuousOn (Differentiable.continuous fun t ↦
        (hasDerivAt_weightedCosIntegral m hq hr0 hr1 t).differentiableAt)
    · exact fun t _ ↦ (hasDerivAt_weightedCosIntegral m hq hr0 hr1 t).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      rw [(hasDerivAt_weightedCosIntegral m hq hr0 hr1 t).deriv]
      have htIcc : t ∈ Icc (0 : ℝ) (π / 2) := interior_subset ht
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (folded_integral_nonpos_of_one_le hq hm hr0 hr1 htIcc)
  exact hanti ⟨le_rfl, by positivity⟩ hu hu.1

/-- For negative exponents $m \le 0$, $q \ge 0$, and $r \in [0, 1)$, no lower bound on $m$ is
needed and `weightedCosIntegral q m r y` is maximized over $y \in \mathbb{R}$ at $y = 0$. -/
theorem weightedCosIntegral_le_zero_of_lt_one {q m r : ℝ} (hm : m ≤ 0) (hq : 0 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (y : ℝ) :
    weightedCosIntegral q m r y ≤ weightedCosIntegral q m r 0 := by
  obtain ⟨u, hu, heq⟩ := exists_mem_Icc_zero_pi_div_two_eq q m r y
  rw [heq]
  have hanti : AntitoneOn (weightedCosIntegral q m r) (Icc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2)) ?_ ?_ ?_
    · exact Continuous.continuousOn (Differentiable.continuous fun t ↦
        (hasDerivAt_weightedCosIntegral m hq hr0 hr1 t).differentiableAt)
    · exact fun t _ ↦ (hasDerivAt_weightedCosIntegral m hq hr0 hr1 t).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      rw [(hasDerivAt_weightedCosIntegral m hq hr0 hr1 t).deriv]
      have htIcc : t ∈ Icc (0 : ℝ) (π / 2) := interior_subset ht
      have hcoeff : 2 * m * r ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg hcoeff
        (folded_integral_nonneg_of_le_one hq (by linarith) hr0 hr1 htIcc)
  exact hanti ⟨le_rfl, by positivity⟩ hu hu.1

end WeightedCosIntegralDeriv

/-! ### 3. Boundary Limit $r \to 1^-$ and Full Lemma 2.1 -/

section WeightedCosIntegralBoundaryLimit

private lemma intervalIntegrable_abs_cos_half_rpow {m : ℝ} (hm : -1 / 2 < m) :
    IntervalIntegrable (fun b : ℝ ↦ |Real.cos (b / 2)| ^ (2 * m)) volume 0 (2 * π) := by
  have h2m : -1 < 2 * m := by linarith
  have hpi2 : 0 ≤ π / 2 := by positivity
  have hq1 : IntervalIntegrable (fun u : ℝ ↦ |Real.cos u| ^ (2 * m)) volume 0 (π / 2) := by
    have hbase : IntervalIntegrable (fun u : ℝ ↦ (Real.cos u) ^ (2 * m)) volume 0 (π / 2) :=
      Real.intervalIntegrable_cos_rpow h2m ⟨by linarith, hpi2⟩ ⟨by linarith, le_rfl⟩
    refine hbase.congr fun u hu ↦ ?_
    rw [uIoc_of_le hpi2] at hu
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩)]
  have hq2 : IntervalIntegrable (fun u : ℝ ↦ |Real.cos u| ^ (2 * m)) volume (π / 2) π := by
    have hc := hq1.comp_sub_left π
    have hsub : (fun x : ℝ ↦ |Real.cos (π - x)| ^ (2 * m)) =
        fun x : ℝ ↦ |Real.cos x| ^ (2 * m) := by
      ext x; simp [Real.cos_pi_sub]
    rw [show π - 0 = π by ring, show π - π / 2 = π / 2 by ring] at hc
    exact (by simpa [hsub] using hc.symm)
  have hpi : IntervalIntegrable (fun u : ℝ ↦ |Real.cos u| ^ (2 * m)) volume 0 π := hq1.trans hq2
  have hcomp := hpi.comp_mul_left (c := (1 / 2 : ℝ))
  have h0 : (0 : ℝ) / (1 / 2) = 0 := by norm_num
  have h1 : π / (1 / 2) = 2 * π := by ring
  rw [h0, h1] at hcomp
  simpa [div_eq_mul_inv, mul_comm] using hcomp

private lemma poisson_base_eq_half_angle (r b : ℝ) :
    1 + r ^ 2 + 2 * r * Real.cos b = (1 - r) ^ 2 + 4 * r * Real.cos (b / 2) ^ 2 := by
  have hc := Real.cos_two_mul (b / 2)
  rw [show 2 * (b / 2) = b by ring] at hc
  nlinarith

private lemma two_add_two_cos_pos_of_ne_pi {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) (2 * π)) (hne : b ≠ π) :
    0 < 1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos b := by
  rw [poisson_base_eq_half_angle]
  have hcos_ne : Real.cos (b / 2) ≠ 0 := by
    intro hzero
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < Real.cos (b / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1], by linarith⟩
      linarith
    · have hneg : Real.cos (b / 2) < 0 := by
        have hpos : 0 < Real.cos (π - b / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.2], by linarith⟩
        rw [Real.cos_pi_sub] at hpos
        linarith
      linarith
  have hsq : 0 < Real.cos (b / 2) ^ 2 := sq_pos_of_ne_zero hcos_ne
  nlinarith

/-- Dominated convergence boundary limit as $r \to 1^-$ for `weightedCosIntegral` whenever
$q \ge 0$ and $m > -1/2$. -/
theorem tendsto_weightedCosIntegral_one {q m : ℝ} (hq : 0 ≤ q) (hm : -1 / 2 < m) (y : ℝ) :
    Tendsto (fun r : ℝ ↦ weightedCosIntegral q m r y) (𝓝[<] 1)
      (𝓝 (weightedCosIntegral q m 1 y)) := by
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  simp_rw [weightedCosIntegral_eq_shift_add, intervalIntegral.integral_of_le h2pi]
  let G : ℝ → ℝ → ℝ := fun r b ↦
    |Real.cos (b + y)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m
  have hIoo : Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have hmeas : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      AEStronglyMeasurable (G r) (volume.restrict (Ioc 0 (2 * π))) := by
    filter_upwards [hIoo] with r hr
    refine Continuous.aestronglyMeasurable ?_
    exact ((continuous_abs.comp (Real.continuous_cos.comp
        (continuous_id.add continuous_const))).rpow_const fun _ ↦ Or.inr hq).mul
      ((continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
        fun b ↦ Or.inl (poisson_base_pos (by linarith [hr.1]) hr.2 b).ne')
  have hae_ne : ∀ᵐ b ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))),
      b ∈ Ioc (0 : ℝ) (2 * π) ∧ b ≠ π := by
    have hmem : ∀ᵐ b ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))), b ∈ Ioc (0 : ℝ) (2 * π) :=
      ae_restrict_mem measurableSet_Ioc
    have hne : ∀ᵐ b ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))), b ≠ π := by
      rw [ae_iff]
      have hsub : {b : ℝ | ¬b ≠ π} = {π} := by ext b; simp
      rw [hsub]
      have hle : volume.restrict (Ioc (0 : ℝ) (2 * π)) {π} ≤ volume {π} :=
        Measure.restrict_apply_le _ _
      simp only [Real.volume_singleton] at hle
      exact nonpos_iff_eq_zero.mp hle
    filter_upwards [hmem, hne] with b hb1 hb2 using ⟨hb1, hb2⟩
  have hlim : ∀ᵐ b ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))),
      Tendsto (fun r : ℝ ↦ G r b) (𝓝[<] 1) (𝓝 (G 1 b)) := by
    filter_upwards [hae_ne] with b ⟨hb, hne⟩
    have hpos1 : 0 < 1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos b := two_add_two_cos_pos_of_ne_pi hb hne
    have hbase : ContinuousAt (fun r : ℝ ↦ 1 + r ^ 2 + 2 * r * Real.cos b) 1 := by fun_prop
    have hrpow : ContinuousAt (fun r : ℝ ↦ (1 + r ^ 2 + 2 * r * Real.cos b) ^ m) 1 :=
      hbase.rpow_const (Or.inl hpos1.ne')
    exact ((continuousAt_const.mul hrpow).tendsto).mono_left nhdsWithin_le_nhds
  by_cases hm0 : 0 ≤ m
  · refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ (4 : ℝ) ^ m) hmeas ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hlim
    filter_upwards [hIoo] with r hr
    refine Eventually.of_forall fun b ↦ ?_
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hpos : 0 < 1 + r ^ 2 + 2 * r * Real.cos b := poisson_base_pos hr0 hr.2 b
    have hle4 : 1 + r ^ 2 + 2 * r * Real.cos b ≤ 4 := by
      have h1 := poisson_base_le_add_sq hr0 b
      nlinarith [hr.2]
    have habs_le : |Real.cos (b + y)| ^ q ≤ 1 := by
      calc |Real.cos (b + y)| ^ q ≤ (1 : ℝ) ^ q :=
            Real.rpow_le_rpow (abs_nonneg _) (Real.abs_cos_le_one _) hq
        _ = 1 := Real.one_rpow q
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hpos.le _))]
    calc |Real.cos (b + y)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m
        ≤ 1 * (4 : ℝ) ^ m := mul_le_mul habs_le (Real.rpow_le_rpow hpos.le hle4 hm0)
          (Real.rpow_nonneg hpos.le _) zero_le_one
      _ = (4 : ℝ) ^ m := one_mul _
  · have hm_neg : m ≤ 0 := le_of_not_ge hm0
    let bound : ℝ → ℝ := fun b ↦ (2 : ℝ) ^ m * |Real.cos (b / 2)| ^ (2 * m)
    have hbound_int : Integrable bound (volume.restrict (Ioc 0 (2 * π))) := by
      have hint := (intervalIntegrable_abs_cos_half_rpow hm).const_mul ((2 : ℝ) ^ m)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi).mp hint
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      bound hmeas ?_ hbound_int hlim
    filter_upwards [hIoo] with r hr
    filter_upwards [hae_ne] with b ⟨hb, hne⟩
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hpos : 0 < 1 + r ^ 2 + 2 * r * Real.cos b := poisson_base_pos hr0 hr.2 b
    have hpos_half : 0 < 2 * |Real.cos (b / 2)| ^ 2 := by
      have h1 := two_add_two_cos_pos_of_ne_pi hb hne
      rw [poisson_base_eq_half_angle] at h1
      rw [sq_abs]
      nlinarith
    have hge : 2 * |Real.cos (b / 2)| ^ 2 ≤ 1 + r ^ 2 + 2 * r * Real.cos b := by
      rw [poisson_base_eq_half_angle, sq_abs]
      have hsq : 0 ≤ Real.cos (b / 2) ^ 2 := sq_nonneg _
      have hr2 : 2 ≤ 4 * r := by linarith [hr.1]
      nlinarith [sq_nonneg (1 - r)]
    have habs_le : |Real.cos (b + y)| ^ q ≤ 1 := by
      calc |Real.cos (b + y)| ^ q ≤ (1 : ℝ) ^ q :=
            Real.rpow_le_rpow (abs_nonneg _) (Real.abs_cos_le_one _) hq
        _ = 1 := Real.one_rpow q
    have hrpow_le : (1 + r ^ 2 + 2 * r * Real.cos b) ^ m ≤ bound b := by
      calc (1 + r ^ 2 + 2 * r * Real.cos b) ^ m
          ≤ (2 * |Real.cos (b / 2)| ^ 2) ^ m :=
            Real.rpow_le_rpow_of_nonpos hpos_half hge hm_neg
        _ = (2 : ℝ) ^ m * (|Real.cos (b / 2)| ^ 2) ^ m :=
            Real.mul_rpow two_pos.le (sq_nonneg _)
        _ = (2 : ℝ) ^ m * |Real.cos (b / 2)| ^ (2 * m) := by
            rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hpos.le _))]
    calc |Real.cos (b + y)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m
        ≤ 1 * bound b := mul_le_mul habs_le hrpow_le (Real.rpow_nonneg hpos.le _) zero_le_one
      _ = bound b := one_mul _

/-- For $q \ge 0$, $0 \le m \le 1$, and $r \in [0, 1]$, `weightedCosIntegral q m r y` is
maximized at $y = \pi / 2$. -/
theorem weightedCosIntegral_le_pi_div_two {q m r : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hq : 0 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : ℝ) :
    weightedCosIntegral q m r y ≤ weightedCosIntegral q m r (π / 2) := by
  rcases hr1.lt_or_eq with hlt | rfl
  · exact weightedCosIntegral_le_pi_div_two_of_lt_one hm0 hm1 hq hr0 hlt y
  · have hm' : -1 / 2 < m := by linarith
    refine le_of_tendsto_of_tendsto
      (tendsto_weightedCosIntegral_one hq hm' y)
      (tendsto_weightedCosIntegral_one hq hm' (π / 2)) ?_
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hIoo] with s hs
    exact weightedCosIntegral_le_pi_div_two_of_lt_one hm0 hm1 hq hs.1.le hs.2 y

/-- For $q \ge 0$, $m \ge 1$, and $r \in [0, 1]$, `weightedCosIntegral q m r y` is
maximized at $y = 0$. -/
theorem weightedCosIntegral_le_zero_of_one_le {q m r : ℝ} (hm : 1 ≤ m) (hq : 0 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : ℝ) :
    weightedCosIntegral q m r y ≤ weightedCosIntegral q m r 0 := by
  rcases hr1.lt_or_eq with hlt | rfl
  · exact weightedCosIntegral_le_zero_of_one_le_of_lt_one hm hq hr0 hlt y
  · have hm' : -1 / 2 < m := by linarith
    refine le_of_tendsto_of_tendsto
      (tendsto_weightedCosIntegral_one hq hm' y)
      (tendsto_weightedCosIntegral_one hq hm' 0) ?_
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hIoo] with s hs
    exact weightedCosIntegral_le_zero_of_one_le_of_lt_one hm hq hs.1.le hs.2 y

/-- For $q \ge 0$, $-1/2 < m \le 0$, and $r \in [0, 1]$, `weightedCosIntegral q m r y` is
maximized at $y = 0$. -/
theorem weightedCosIntegral_le_zero_of_neg {q m r : ℝ} (hm0 : -1 / 2 < m) (hm1 : m ≤ 0)
    (hq : 0 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : ℝ) :
    weightedCosIntegral q m r y ≤ weightedCosIntegral q m r 0 := by
  rcases hr1.lt_or_eq with hlt | rfl
  · exact weightedCosIntegral_le_zero_of_lt_one hm1 hq hr0 hlt y
  · refine le_of_tendsto_of_tendsto
      (tendsto_weightedCosIntegral_one hq hm0 y)
      (tendsto_weightedCosIntegral_one hq hm0 0) ?_
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hIoo] with s hs
    exact weightedCosIntegral_le_zero_of_lt_one hm1 hq hs.1.le hs.2 y

end WeightedCosIntegralBoundaryLimit

/-! ### 4. Radial Subharmonic Mean Inequality and Lemma 2.2 -/

section WeightedCosIntegralBSection

/-- Cosine-weighted Poisson integral on $[-\pi, \pi]$:
$$B(r, x) = \int_{-\pi}^{\pi} |\cos(b - x)|^k (1 + r^2 + 2 r \cos b)^m\,db.$$ -/
def weightedCosIntegralB (k m r x : ℝ) : ℝ :=
  ∫ b in (-π)..π, |Real.cos (b - x)| ^ k * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m

/-- Definitional expansion of `weightedCosIntegralB`. -/
theorem weightedCosIntegralB_def (k m r x : ℝ) :
    weightedCosIntegralB k m r x =
      ∫ b in (-π)..π, |Real.cos (b - x)| ^ k * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m := by
  rfl

/-- `weightedCosIntegralB` coincides with `weightedCosIntegral`. -/
theorem weightedCosIntegralB_eq_weightedCosIntegral (k m r x : ℝ) :
    weightedCosIntegralB k m r x = weightedCosIntegral k m r x :=
  (weightedCosIntegral_eq_neg_pi_pi k m r x).symm

private lemma one_sub_mul_ne_zero_of_mem_closedUnitDisk {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {z : ℂ} (hz : z ∈ closedUnitDisk) :
    (1 : ℂ) - (ρ : ℂ) * z ≠ 0 := by
  have hz1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
  have hnorm : ‖(ρ : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0]
    nlinarith
  intro h
  have heq : (1 : ℂ) = (ρ : ℂ) * z := sub_eq_zero.mp h
  have := congrArg norm heq
  simp only [norm_one] at this
  linarith

private lemma one_sub_mul_star_ne_zero_of_mem_unitCircleSet {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) :
    (1 : ℂ) - (ρ : ℂ) * star ζ ≠ 0 := by
  refine one_sub_mul_ne_zero_of_mem_closedUnitDisk hρ0 hρ1 ?_
  rw [mem_closedUnitDisk_iff, norm_star, mem_unitCircleSet_iff.mp hζ]

private lemma poissonKernel_complex_split {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) :
    (((1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * star ζ‖ ^ 2 : ℝ) : ℂ) =
      (1 - (ρ : ℂ) * star ζ)⁻¹ + ((ρ : ℂ) * ζ) / (1 - (ρ : ℂ) * ζ) := by
  have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
  have hζ_mul : star ζ * ζ = 1 := by
    rw [star_eq_inv_of_mem_unitCircleSet hζ, inv_mul_cancel₀ (by
      intro h0; rw [h0, norm_zero] at hζ1; norm_num at hζ1)]
  have h1 : (1 : ℂ) - (ρ : ℂ) * star ζ ≠ 0 :=
    one_sub_mul_star_ne_zero_of_mem_unitCircleSet hρ0 hρ1 hζ
  have h2 : (1 : ℂ) - (ρ : ℂ) * ζ ≠ 0 :=
    one_sub_mul_ne_zero_of_mem_closedUnitDisk hρ0 hρ1 (by rw [mem_closedUnitDisk_iff, hζ1])
  have hdenom : ((‖(1 : ℂ) - (ρ : ℂ) * star ζ‖ ^ 2 : ℝ) : ℂ) =
      (1 - (ρ : ℂ) * star ζ) * (1 - (ρ : ℂ) * ζ) := by
    have hconj : star ((1 : ℂ) - (ρ : ℂ) * star ζ) = 1 - (ρ : ℂ) * ζ := by
      simp [star_sub, star_mul, mul_comm]
    calc ((‖(1 : ℂ) - (ρ : ℂ) * star ζ‖ ^ 2 : ℝ) : ℂ)
        = ((1 : ℂ) - (ρ : ℂ) * star ζ) * star ((1 : ℂ) - (ρ : ℂ) * star ζ) := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = (1 - (ρ : ℂ) * star ζ) * (1 - (ρ : ℂ) * ζ) := by rw [hconj]
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, hdenom]
  field_simp [h1, h2]
  linear_combination (ρ : ℂ) ^ 2 * hζ_mul

private lemma poisson_integral_of_continuousOn_closedUnitDisk {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {F : ℂ → ℂ} (hc : ContinuousOn F closedUnitDisk) (hd : DifferentiableOn ℂ F openUnitDisk) :
    ∫ ζ, (((1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * star ζ‖ ^ 2 : ℝ) : ℂ) * F ζ ∂unitCircleMeasure =
      F (ρ : ℂ) := by
  have hF : IsInUnitDiskHardy F := isInUnitDiskHardy_of_continuousOn_closedBall hc hd
  let G : ℂ → ℂ := fun z ↦ ((ρ : ℂ) * z / (1 - (ρ : ℂ) * z)) * F z
  have hG_cont : ContinuousOn G closedUnitDisk := by
    refine ContinuousOn.mul ?_ hc
    exact (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun z hz ↦ one_sub_mul_ne_zero_of_mem_closedUnitDisk hρ0 hρ1 hz
  have hG_diff : DifferentiableOn ℂ G openUnitDisk := by
    refine DifferentiableOn.mul ?_ hd
    exact (differentiableOn_const _ |>.mul differentiableOn_id).div
      (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul differentiableOn_id))
      fun z hz ↦ one_sub_mul_ne_zero_of_mem_closedUnitDisk hρ0 hρ1
        (mem_closedUnitDisk_iff.mpr (mem_openUnitDisk_iff.mp hz).le)
  have hG : IsInUnitDiskHardy G := isInUnitDiskHardy_of_continuousOn_closedBall hG_cont hG_diff
  have hae : (fun ζ : ℂ ↦ (((1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * star ζ‖ ^ 2 : ℝ) : ℂ) * F ζ) =ᵐ[
      unitCircleMeasure]
      fun ζ : ℂ ↦ (1 - (ρ : ℂ) * star ζ)⁻¹ • F ζ + G ζ := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    rw [poissonKernel_complex_split hρ0 hρ1 hζ, add_mul, smul_eq_mul]
  have hint1 : Integrable (fun ζ : ℂ ↦ (1 - (ρ : ℂ) * star ζ)⁻¹ • F ζ) unitCircleMeasure := by
    refine hF.integrable_smul_unitCircleMeasure ?_
    exact (continuousOn_const.sub
      (continuousOn_const.mul continuous_star.continuousOn)).inv₀
      fun ζ hζ ↦ one_sub_mul_star_ne_zero_of_mem_unitCircleSet hρ0 hρ1 hζ
  have hint2 : Integrable G unitCircleMeasure := hG.integrable_unitCircleMeasure
  have hρ_norm : ‖(ρ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0]; exact hρ1
  rw [integral_congr_ae hae, integral_add hint1 hint2,
    integral_inv_one_sub_mul_star_smul_unitCircleMeasure hF hρ_norm,
    integral_unitCircleMeasure_disk hG]
  simp [G]

private lemma poissonKernel_integral_eq_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ ζ, ((1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * star ζ‖ ^ 2 : ℝ) ∂unitCircleMeasure = 1 := by
  have h1 := poisson_integral_of_continuousOn_closedUnitDisk hρ0 hρ1
    (F := fun _ : ℂ ↦ (1 : ℂ)) continuousOn_const (differentiableOn_const 1)
  simp only [mul_one] at h1
  have hp_cont : ContinuousOn
      (fun ζ : ℂ ↦ (((1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * star ζ‖ ^ 2 : ℝ) : ℂ)) unitCircleSet :=
    Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_const.div
        ((continuousOn_const.sub
          (continuousOn_const.mul continuous_star.continuousOn)).norm.pow 2)
        fun ζ hζ ↦ pow_ne_zero 2
          (norm_ne_zero_iff.mpr (one_sub_mul_star_ne_zero_of_mem_unitCircleSet hρ0 hρ1 hζ)))
      (mapsTo_univ _ _)
  have hint : Integrable
      (fun ζ : ℂ ↦ (((1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * star ζ‖ ^ 2 : ℝ) : ℂ))
      unitCircleMeasure :=
    integrable_unitCircleMeasure_iff.mpr <|
      (hp_cont.comp continuous_unitCircleParam.continuousOn
        fun θ _ ↦ unitCircleParam_mem_unitCircleSet θ).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have hre := Complex.reCLM.integral_comp_comm hint
  rw [h1] at hre
  simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.one_re] at hre
  exact hre

private lemma norm_sq_one_sub_mul_star_unitCircleParam (ρ φ : ℝ) :
    ‖(1 : ℂ) - (ρ : ℂ) * star (unitCircleParam φ)‖ ^ 2 = 1 + ρ ^ 2 - 2 * ρ * Real.cos φ := by
  rw [star_unitCircleParam, unitCircleParam_def, mul_comm I, Complex.exp_mul_I]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im, Complex.cos_ofReal_im,
    Complex.sin_ofReal_im, Real.cos_neg, Real.sin_neg]
  have hcs := Real.cos_sq_add_sin_sq φ
  nlinarith

private lemma norm_sq_one_add_mul_unitCircleParam (R t : ℝ) :
    ‖(1 : ℂ) + (R : ℂ) * unitCircleParam t‖ ^ 2 = 1 + R ^ 2 + 2 * R * Real.cos t := by
  rw [unitCircleParam_def, mul_comm I, Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.one_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have hcs := Real.cos_sq_add_sin_sq t
  nlinarith

private lemma poissonKernel_intervalIntegral_eq_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π),
      (1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos φ) = 1 := by
  have h1 := poissonKernel_integral_eq_one hρ0 hρ1
  rw [integral_unitCircleMeasure_eq, smul_eq_mul] at h1
  simpa only [norm_sq_one_sub_mul_star_unitCircleParam] using h1

private lemma rpow_one_add_sq_add_two_mul_cos_le_poisson_integral (m : ℝ) {r R : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hR1 : R < 1) (b : ℝ) :
    (1 + r ^ 2 + 2 * r * Real.cos b) ^ m ≤
      (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π),
        ((1 - (r / R) ^ 2) / (1 + (r / R) ^ 2 - 2 * (r / R) * Real.cos φ)) *
          (1 + R ^ 2 + 2 * R * Real.cos (b + φ)) ^ m := by
  have hR0 : 0 < R := lt_of_le_of_lt hr0 hrR
  set ρ : ℝ := r / R
  have hρ0 : 0 ≤ ρ := div_nonneg hr0 hR0.le
  have hρ1 : ρ < 1 := (div_lt_one hR0).mpr hrR
  let a : ℂ := (R : ℂ) * unitCircleParam b
  have ha_norm : ‖a‖ = R := by
    simp [a, Complex.norm_real, Real.norm_of_nonneg hR0.le, norm_unitCircleParam]
  have hslit : ∀ z ∈ closedUnitDisk, 1 + a * z ∈ Complex.slitPlane := by
    intro z hz
    refine Or.inl ?_
    have hnorm : ‖a * z‖ ≤ R := by
      rw [norm_mul, ha_norm]
      calc R * ‖z‖ ≤ R * 1 := mul_le_mul_of_nonneg_left (mem_closedUnitDisk_iff.mp hz) hR0.le
        _ = R := mul_one R
    have hre_le : -(a * z).re ≤ R := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hnorm)
    simp only [Complex.add_re, Complex.one_re]
    linarith
  let F : ℂ → ℂ := fun z ↦ (1 + a * z) ^ (m : ℂ)
  have hF_diff_closed : ∀ z ∈ closedUnitDisk, DifferentiableAt ℂ F z := fun z hz ↦
    (differentiableAt_const (1 : ℂ) |>.add
      (differentiableAt_const a |>.mul differentiableAt_id)).cpow_const (hslit z hz)
  have hF_cont : ContinuousOn F closedUnitDisk := fun z hz ↦
    (hF_diff_closed z hz).continuousAt.continuousWithinAt
  have hF_diff : DifferentiableOn ℂ F openUnitDisk := fun z hz ↦
    (hF_diff_closed z
      (mem_closedUnitDisk_iff.mpr (mem_openUnitDisk_iff.mp hz).le)).differentiableWithinAt
  let p : ℂ → ℝ := fun ζ ↦ (1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * star ζ‖ ^ 2
  have hp_nonneg : ∀ ζ : ℂ, 0 ≤ p ζ := fun ζ ↦
    div_nonneg (by nlinarith) (sq_nonneg _)
  have hp_cont : ContinuousOn p unitCircleSet :=
    continuousOn_const.div
      ((continuousOn_const.sub
        (continuousOn_const.mul continuous_star.continuousOn)).norm.pow 2)
      fun ζ hζ ↦ pow_ne_zero 2
        (norm_ne_zero_iff.mpr (one_sub_mul_star_ne_zero_of_mem_unitCircleSet hρ0 hρ1 hζ))
  have hF_circ : ContinuousOn F unitCircleSet :=
    hF_cont.mono fun ζ hζ ↦ mem_closedUnitDisk_iff.mpr (mem_unitCircleSet_iff.mp hζ).le
  have hpois := poisson_integral_of_continuousOn_closedUnitDisk hρ0 hρ1 hF_cont hF_diff
  have hint_p : Integrable p unitCircleMeasure :=
    integrable_unitCircleMeasure_iff.mpr <|
      (hp_cont.comp continuous_unitCircleParam.continuousOn
        fun θ _ ↦ unitCircleParam_mem_unitCircleSet θ).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have hint_pF : Integrable (fun ζ ↦ p ζ * ‖F ζ‖) unitCircleMeasure :=
    integrable_unitCircleMeasure_iff.mpr <|
      ((hp_cont.mul hF_circ.norm).comp continuous_unitCircleParam.continuousOn
        fun θ _ ↦ unitCircleParam_mem_unitCircleSet θ).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have hint_pF2 : Integrable (fun ζ ↦ p ζ * ‖F ζ‖ ^ 2) unitCircleMeasure :=
    integrable_unitCircleMeasure_iff.mpr <|
      ((hp_cont.mul (hF_circ.norm.pow 2)).comp continuous_unitCircleParam.continuousOn
        fun θ _ ↦ unitCircleParam_mem_unitCircleSet θ).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  -- Norm bound from Poisson integral and Cauchy–Schwarz via quadratic discriminant.
  have hnorm_le : ‖F (ρ : ℂ)‖ ≤ ∫ ζ, p ζ * ‖F ζ‖ ∂unitCircleMeasure := by
    rw [← hpois]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only [p]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nonneg ζ)]
  set c : ℝ := ∫ ζ, p ζ * ‖F ζ‖ ∂unitCircleMeasure
  have hc_sq : c ^ 2 ≤ ∫ ζ, p ζ * ‖F ζ‖ ^ 2 ∂unitCircleMeasure := by
    have hnonneg : 0 ≤ ∫ ζ, p ζ * (‖F ζ‖ - c) ^ 2 ∂unitCircleMeasure :=
      integral_nonneg fun ζ ↦ mul_nonneg (hp_nonneg ζ) (sq_nonneg _)
    have hexp : ∀ ζ : ℂ, p ζ * (‖F ζ‖ - c) ^ 2 =
        (p ζ * ‖F ζ‖ ^ 2 - (2 * c) * (p ζ * ‖F ζ‖)) + c ^ 2 * p ζ := fun ζ ↦ by ring
    simp_rw [hexp] at hnonneg
    have hint_sub : Integrable (fun ζ ↦ p ζ * ‖F ζ‖ ^ 2 - (2 * c) * (p ζ * ‖F ζ‖))
        unitCircleMeasure := hint_pF2.sub (hint_pF.const_mul (2 * c))
    rw [integral_add hint_sub (hint_p.const_mul (c ^ 2)),
      integral_sub hint_pF2 (hint_pF.const_mul (2 * c)),
      integral_const_mul, integral_const_mul,
      poissonKernel_integral_eq_one hρ0 hρ1] at hnonneg
    dsimp only [c] at hnonneg ⊢
    nlinarith
  have hF_sq_le : ‖F (ρ : ℂ)‖ ^ 2 ≤ ∫ ζ, p ζ * ‖F ζ‖ ^ 2 ∂unitCircleMeasure := by
    have h1 : ‖F (ρ : ℂ)‖ ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    exact h1.trans hc_sq
  have hnorm_F : ∀ z ∈ closedUnitDisk, ‖F z‖ ^ 2 = (‖1 + a * z‖ ^ 2) ^ m := by
    intro z hz
    have hne : 1 + a * z ≠ 0 := Complex.slitPlane_ne_zero (hslit z hz)
    dsimp only [F]
    rw [Complex.norm_cpow_of_ne_zero hne, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      Real.exp_zero, div_one, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_comm m 2,
      Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  have hlhs : ‖F (ρ : ℂ)‖ ^ 2 = (1 + r ^ 2 + 2 * r * Real.cos b) ^ m := by
    rw [hnorm_F (ρ : ℂ) (mem_closedUnitDisk_iff.mpr (by
      rw [Complex.norm_real, Real.norm_of_nonneg hρ0]; exact hρ1.le))]
    have haρ : a * (ρ : ℂ) = (r : ℂ) * unitCircleParam b := by
      dsimp only [a, ρ]
      rw [mul_comm ((R : ℂ) * unitCircleParam b), ← mul_assoc, ← Complex.ofReal_mul,
        div_mul_cancel₀ r hR0.ne']
    rw [haρ, norm_sq_one_add_mul_unitCircleParam]
  rw [hlhs, integral_unitCircleMeasure_eq, smul_eq_mul] at hF_sq_le
  refine hF_sq_le.trans_eq ?_
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  have hmem : unitCircleParam φ ∈ closedUnitDisk :=
    mem_closedUnitDisk_iff.mpr (norm_unitCircleParam φ).le
  rw [hnorm_F _ hmem]
  have haφ : a * unitCircleParam φ = (R : ℂ) * unitCircleParam (b + φ) := by
    dsimp only [a]
    rw [mul_assoc, unitCircleParam_def, unitCircleParam_def, unitCircleParam_def,
      ← Complex.exp_add, Complex.ofReal_add, mul_add]
  rw [haφ, norm_sq_one_add_mul_unitCircleParam]
  dsimp only [p]
  rw [norm_sq_one_sub_mul_star_unitCircleParam]

private lemma weightedCosIntegral_le_of_lt_lt_one {k m r R : ℝ} (hk : 0 ≤ k)
    (hr0 : 0 ≤ r) (hrR : r < R) (hR1 : R < 1) (x y : ℝ)
    (hy : ∀ t : ℝ, weightedCosIntegral k m R t ≤ weightedCosIntegral k m R y) :
    weightedCosIntegral k m r x ≤ weightedCosIntegral k m R y := by
  have hR0 : 0 < R := lt_of_le_of_lt hr0 hrR
  set ρ : ℝ := r / R
  have hρ0 : 0 ≤ ρ := div_nonneg hr0 hR0.le
  have hρ1 : ρ < 1 := (div_lt_one hR0).mpr hrR
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  let K : ℝ → ℝ := fun φ ↦ (1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos φ)
  have hK_pos : ∀ φ : ℝ, 0 < 1 + ρ ^ 2 - 2 * ρ * Real.cos φ := fun φ ↦ by
    have hcos : Real.cos φ ≤ 1 := Real.cos_le_one φ
    nlinarith
  have hK_nonneg : ∀ φ : ℝ, 0 ≤ K φ := fun φ ↦ div_nonneg (by nlinarith) (hK_pos φ).le
  have hK_cont : Continuous K :=
    continuous_const.div (continuous_const.sub (continuous_const.mul Real.continuous_cos))
      fun φ ↦ (hK_pos φ).ne'
  let Ψ : ℝ → ℝ → ℝ := fun b φ ↦
    |Real.cos (b - x)| ^ k * (K φ * (1 + R ^ 2 + 2 * R * Real.cos (b + φ)) ^ m)
  have hΨ_cont : Continuous Ψ.uncurry := by
    have h1 : Continuous fun z : ℝ × ℝ ↦ |Real.cos (z.1 - x)| ^ k :=
      (continuous_abs.comp (Real.continuous_cos.comp
        (continuous_fst.sub continuous_const))).rpow_const fun _ ↦ Or.inr hk
    have h2 : Continuous fun z : ℝ × ℝ ↦ K z.2 := hK_cont.comp continuous_snd
    have h3 : Continuous fun z : ℝ × ℝ ↦ (1 + R ^ 2 + 2 * R * Real.cos (z.1 + z.2)) ^ m :=
      (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp
        (continuous_fst.add continuous_snd)))).rpow_const
          fun z ↦ Or.inl (poisson_base_pos hR0.le hR1 (z.1 + z.2)).ne'
    exact h1.mul (h2.mul h3)
  -- Step 1: integrate the pointwise Poisson inequality in `b ∈ [0, 2π]`.
  have hpt : ∀ b ∈ Icc (0 : ℝ) (2 * π),
      |Real.cos (b - x)| ^ k * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m ≤
        (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), Ψ b φ := fun b _ ↦ by
    have h1 := rpow_one_add_sq_add_two_mul_cos_le_poisson_integral m hr0 hrR hR1 b
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (abs_nonneg (Real.cos (b - x))) k)
    refine h2.trans_eq ?_
    rw [← mul_assoc, mul_comm (|Real.cos (b - x)| ^ k), mul_assoc,
      ← intervalIntegral.integral_const_mul]
  have hint_lhs : IntervalIntegrable
      (fun b : ℝ ↦ |Real.cos (b - x)| ^ k * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m)
      volume 0 (2 * π) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact ((continuous_abs.comp (Real.continuous_cos.comp
        (continuous_id.sub continuous_const))).rpow_const fun _ ↦ Or.inr hk).mul
      ((continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
        fun b ↦ Or.inl (poisson_base_pos hr0 (hrR.trans hR1) b).ne')
  have hΨ_int : IntegrableOn Ψ.uncurry (uIoc (0 : ℝ) (2 * π) ×ˢ uIoc (0 : ℝ) (2 * π)) := by
    have hcomp : IsCompact (uIcc (0 : ℝ) (2 * π) ×ˢ uIcc (0 : ℝ) (2 * π)) :=
      isCompact_uIcc.prod isCompact_uIcc
    exact (hΨ_cont.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hint_rhs : IntervalIntegrable
      (fun b : ℝ ↦ (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), Ψ b φ) volume 0 (2 * π) := by
    have hcont_in : Continuous fun b : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * π), Ψ b φ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΨ_cont 0 (2 * π)
    exact (continuous_const.mul hcont_in).intervalIntegrable _ _
  have hstep1 : weightedCosIntegral k m r x ≤
      (2 * π)⁻¹ * ∫ b in (0 : ℝ)..(2 * π), ∫ φ in (0 : ℝ)..(2 * π), Ψ b φ := by
    rw [weightedCosIntegral_eq_shift_sub, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h2pi hint_lhs hint_rhs hpt
  -- Step 2: swap integration order via Fubini and recognize `weightedCosIntegral k m R (x + φ)`.
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hΨ_int] at hstep1
  have hinner : ∀ φ : ℝ, ∫ b in (0 : ℝ)..(2 * π), Ψ b φ =
      K φ * weightedCosIntegral k m R (x + φ) := by
    intro φ
    dsimp only [Ψ]
    have hmul : ∀ b : ℝ, |Real.cos (b - x)| ^ k *
        (K φ * (1 + R ^ 2 + 2 * R * Real.cos (b + φ)) ^ m) =
        K φ * (|Real.cos (b - x)| ^ k * (1 + R ^ 2 + 2 * R * Real.cos (b + φ)) ^ m) := by
      intro b; ring
    simp_rw [hmul, intervalIntegral.integral_const_mul]
    congr 1
    rw [weightedCosIntegral_eq_shift_sub]
    have hper : Function.Periodic
        (fun u : ℝ ↦ |Real.cos (u - (x + φ))| ^ k * (1 + R ^ 2 + 2 * R * Real.cos u) ^ m)
        (2 * π) := periodic_weightedCos_integrand_sub k m R (x + φ)
    have hshift := integral_zero_two_pi_add_shift hper φ
    simpa [show ∀ b : ℝ, b + φ - (x + φ) = b - x by intro b; ring] using hshift
  simp_rw [hinner] at hstep1
  -- Step 3: bound `weightedCosIntegral k m R (x + φ)` by `weightedCosIntegral k m R y`.
  have hint_prod : IntervalIntegrable
      (fun φ : ℝ ↦ K φ * weightedCosIntegral k m R (x + φ)) volume 0 (2 * π) := by
    have hcont_w : Continuous fun φ : ℝ ↦ weightedCosIntegral k m R (x + φ) := by
      have hdiff : Differentiable ℝ (weightedCosIntegral k m R) := fun t ↦
        (hasDerivAt_weightedCosIntegral m hk hR0.le hR1 t).differentiableAt
      exact hdiff.continuous.comp (continuous_const.add continuous_id)
    exact (hK_cont.mul hcont_w).intervalIntegrable _ _
  have hint_top : IntervalIntegrable
      (fun φ : ℝ ↦ K φ * weightedCosIntegral k m R y) volume 0 (2 * π) :=
    (hK_cont.mul continuous_const).intervalIntegrable _ _
  have hstep3 : (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), K φ * weightedCosIntegral k m R (x + φ) ≤
      (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), K φ * weightedCosIntegral k m R y := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact intervalIntegral.integral_mono_on h2pi hint_prod hint_top fun φ _ ↦
      mul_le_mul_of_nonneg_left (hy (x + φ)) (hK_nonneg φ)
  calc weightedCosIntegral k m r x
      ≤ (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), K φ * weightedCosIntegral k m R (x + φ) := hstep1
    _ ≤ (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), K φ * weightedCosIntegral k m R y := hstep3
    _ = ((2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), K φ) * weightedCosIntegral k m R y := by
        rw [intervalIntegral.integral_mul_const]; ring
    _ = 1 * weightedCosIntegral k m R y := by
        rw [poissonKernel_intervalIntegral_eq_one hρ0 hρ1]
    _ = weightedCosIntegral k m R y := one_mul _

/-- For $k \ge 0$, $0 \le m \le 1$, $r \in [0, 1]$, and $x \in \mathbb{R}$,
$$B(r, x) \le B(1, \pi / 2).$$ -/
theorem weightedCosIntegralB_le_one_pi_div_two {k m r : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hk : 0 ≤ k) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : ℝ) :
    weightedCosIntegralB k m r x ≤ weightedCosIntegralB k m 1 (π / 2) := by
  rw [weightedCosIntegralB_eq_weightedCosIntegral, weightedCosIntegralB_eq_weightedCosIntegral]
  rcases hr1.lt_or_eq with hlt | rfl
  · have hm' : -1 / 2 < m := by linarith
    refine ge_of_tendsto (tendsto_weightedCosIntegral_one hk hm' (π / 2)) ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with R hR
    exact weightedCosIntegral_le_of_lt_lt_one hk hr0 hR.1 hR.2 x (π / 2) fun t ↦
      weightedCosIntegral_le_pi_div_two_of_lt_one hm0 hm1 hk (hr0.trans hR.1.le) hR.2 t
  · exact weightedCosIntegral_le_pi_div_two hm0 hm1 hk zero_le_one le_rfl x

/-- For $k \ge 0$, $m \ge 1$, $r \in [0, 1]$, and $x \in \mathbb{R}$,
$$B(r, x) \le B(1, 0).$$ -/
theorem weightedCosIntegralB_le_one_zero_of_one_le {k m r : ℝ} (hm : 1 ≤ m) (hk : 0 ≤ k)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : ℝ) :
    weightedCosIntegralB k m r x ≤ weightedCosIntegralB k m 1 0 := by
  rw [weightedCosIntegralB_eq_weightedCosIntegral, weightedCosIntegralB_eq_weightedCosIntegral]
  rcases hr1.lt_or_eq with hlt | rfl
  · have hm' : -1 / 2 < m := by linarith
    refine ge_of_tendsto (tendsto_weightedCosIntegral_one hk hm' 0) ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with R hR
    exact weightedCosIntegral_le_of_lt_lt_one hk hr0 hR.1 hR.2 x 0 fun t ↦
      weightedCosIntegral_le_zero_of_one_le_of_lt_one hm hk (hr0.trans hR.1.le) hR.2 t
  · exact weightedCosIntegral_le_zero_of_one_le hm hk zero_le_one le_rfl x

/-- For $k \ge 0$, $-1/2 < m \le 0$, $r \in [0, 1]$, and $x \in \mathbb{R}$,
$$B(r, x) \le B(1, 0).$$ -/
theorem weightedCosIntegralB_le_one_zero_of_neg {k m r : ℝ} (hm0 : -1 / 2 < m) (hm1 : m ≤ 0)
    (hk : 0 ≤ k) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : ℝ) :
    weightedCosIntegralB k m r x ≤ weightedCosIntegralB k m 1 0 := by
  rw [weightedCosIntegralB_eq_weightedCosIntegral, weightedCosIntegralB_eq_weightedCosIntegral]
  rcases hr1.lt_or_eq with hlt | rfl
  · refine ge_of_tendsto (tendsto_weightedCosIntegral_one hk hm0 0) ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with R hR
    exact weightedCosIntegral_le_of_lt_lt_one hk hr0 hR.1 hR.2 x 0 fun t ↦
      weightedCosIntegral_le_zero_of_lt_one hm1 hk (hr0.trans hR.1.le) hR.2 t
  · exact weightedCosIntegral_le_zero_of_neg hm0 hm1 hk zero_le_one le_rfl x

/-- Boundary dominance for `weightedCosIntegralB`: for all $m > -1/2$, $k \ge 0$, $r \in [0, 1]$,
and $x \in \mathbb{R}$, there exists $x' \in \mathbb{R}$ such that $B(r, x) \le B(1, x')$. -/
theorem exists_weightedCosIntegralB_le_boundary {k m r : ℝ} (hm : -1 / 2 < m) (hk : 0 ≤ k)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : ℝ) :
    ∃ x' : ℝ, weightedCosIntegralB k m r x ≤ weightedCosIntegralB k m 1 x' := by
  by_cases hm0 : 0 ≤ m
  · by_cases hm1 : m ≤ 1
    · exact ⟨π / 2, weightedCosIntegralB_le_one_pi_div_two hm0 hm1 hk hr0 hr1 x⟩
    · exact ⟨0, weightedCosIntegralB_le_one_zero_of_one_le (le_of_not_ge hm1) hk hr0 hr1 x⟩
  · exact ⟨0, weightedCosIntegralB_le_one_zero_of_neg hm (le_of_not_ge hm0) hk hr0 hr1 x⟩

end WeightedCosIntegralBSection

end Papers.arxiv_2402_16062
