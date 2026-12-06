module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.ErrorEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Function.Holder

/-!
# Nonlinear Coupling Contraction Estimates and `C¹` Nemytskii Operators

Nonlinear coupling operators `\mathcal{N}_1, \mathcal{N}_2`, Riesz-inverse operators
`\mathcal{N}_1^*, \mathcal{N}_2^*`, projected operator `\mathbf{N}_*^\perp`, Lemma
`\ref{L.linearCoupling}` (contraction and ball-to-ball bounds), and `C¹` critical positive-part
Nemytskii operators on `\dot{H}^1(ℝ³)` for Fernández–Medina–Pistoia (*Blowing-up solutions to
competitive critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.nCoupling`, `N1`, `N2`, `N1Star`, `N2Star`, `NPerpStar`,
  `N1Star_mem_Xk`, `N2Star_mem_Xk`, `NPerpStar_mem_prod`:
  nonlinear coupling terms and their `(-Δ)⁻¹` representatives in `X_k` and `X_k × K_{k,t}^\perp`.
* `norm_toLp_nCoupling_sub_le`, `norm_N1Star_N2Star_sub_le`, `lemma_linearCoupling_contraction`,
  `lemma_linearCoupling_ball`:
  reusable `L^{6/5}` coupling contraction bound and Lemma `\ref{L.linearCoupling}`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * `\eqref{E.nonlinearCoupling}`, `\eqref{E.equationPiPerp}`, L762–764, L918–924:
    `N1`, `N2`, `N1Star`, `N2Star`, `NPerpStar`.
  * Lemma `\ref{L.linearCoupling}` (L1157–1226):
    `lemma_linearCoupling_ball`, `lemma_linearCoupling_contraction`.

## Formalization Notes

None in this module (see `SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`,
`\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open EuclideanGeometry Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Pointwise Positive-Part Taylor Bounds and `δ_β` Asymptotic Helpers -/

private lemma fact_dual_ce : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
  ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩

private lemma rpow_neg_natCast_ce {x : ℝ} (hx : 0 < x) (n : ℕ) : x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma kelvinTransform_three_ce {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    kelvinTransform f x = ‖x‖⁻¹ * f (inversion 0 1 x) := by
  rw [kelvinTransform_of_ne_zero _ hx, finrank_euclideanSpace_fin, smul_eq_mul,
    show (2 : ℝ) - (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

private lemma kelvinDualTransform_three_ce {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Sobolev.kelvinDualTransform f x = (‖x‖⁻¹) ^ 5 * f (inversion 0 1 x) := by
  rw [Sobolev.kelvinDualTransform_of_ne_zero _ hx, finrank_euclideanSpace_fin,
    show -((3 : ℕ) : ℝ) - 2 = -((5 : ℕ) : ℝ) by norm_num,
    rpow_neg_natCast_ce (norm_pos_iff.mpr hx), inv_pow]

/-- Differentiability `HasDerivAt` of `x ↦ max x 0 ^ n` for `n ≥ 2`. -/
theorem hasDerivAt_posPart_pow {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ max x 0 ^ n) (n * max s 0 ^ (n - 1)) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [max_eq_right hs.le, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (isOpen_Iio.mem_nhds hs) fun x hx ↦ by rw [max_eq_right (le_of_lt hx), zero_pow (by omega)])
  · rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (lt_min hε zero_lt_one)) fun y hy ↦ ?_
    have hy_abs : |y| < min ε 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hy
    have hpow : |y| ^ (n - 1) ≤ |y| := by
      simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg y)
        (hy_abs.le.trans (min_le_right _ _)) (by omega : 1 ≤ n - 1)
    rw [zero_add, max_self, zero_pow (by omega), smul_zero, sub_zero, sub_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_max_right y 0) _),
      show max y 0 ^ n = max y 0 ^ (n - 1) * max y 0 by
        rw [← pow_succ, show n - 1 + 1 = n by omega]]
    calc max y 0 ^ (n - 1) * max y 0 ≤ |y| ^ (n - 1) * |y| := mul_le_mul
          (pow_le_pow_left₀ (le_max_right y 0) (max_le (le_abs_self y) (abs_nonneg y)) _)
          (max_le (le_abs_self y) (abs_nonneg y)) (le_max_right _ _) (by positivity)
      _ ≤ min ε 1 * |y| := by gcongr; exact hpow.trans hy_abs.le
      _ ≤ ε * |y| := by gcongr; exact min_le_left _ _
  · rw [max_eq_left hs.le]
    exact (hasDerivAt_pow n s).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (isOpen_Ioi.mem_nhds hs) fun x hx ↦ by rw [max_eq_left (le_of_lt hx)])

/-- Mean value theorem difference bound from an open-interval derivative bound. -/
theorem abs_sub_le_of_hasDerivAt_le {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x)
    {u v M : ℝ} (hbd : ∀ x ∈ Ioo (min u v) (max u v), |g' x| ≤ M) :
    |g u - g v| ≤ M * |u - v| := by
  rcases eq_or_ne u v with rfl | huv; · simp
  wlog h : u < v generalizing u v with H
  · rw [abs_sub_comm (g u), abs_sub_comm u]
    exact H (fun x hx ↦ hbd x (by rwa [min_comm, max_comm])) huv.symm
      (lt_of_le_of_ne (not_lt.mp h) huv.symm)
  obtain ⟨c, hc, hsq⟩ := exists_hasDerivAt_eq_slope g g' h
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
  rw [show g u - g v = g' c * (u - v) by rw [hsq]; field_simp [(sub_pos.mpr h).ne']; ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (hbd c (by rwa [min_eq_left h.le, max_eq_right h.le]))
    (abs_nonneg _)

/-- Bound `|d| ≤ |d₁| + |d₂|` for `d ∈ (min d₁ d₂, max d₁ d₂)`. -/
theorem abs_mem_Ioo_min_max_le {d₁ d₂ d : ℝ} (hd : d ∈ Ioo (min d₁ d₂) (max d₁ d₂)) :
    |d| ≤ |d₁| + |d₂| := abs_le.mpr
  ⟨by rcases min_le_iff.mp hd.1.le with h | h <;> linarith [neg_abs_le d₁, neg_abs_le d₂,
    abs_nonneg d₁, abs_nonneg d₂],
  by rcases le_max_iff.mp hd.2.le with h | h <;> linarith [le_abs_self d₁, le_abs_self d₂,
    abs_nonneg d₁, abs_nonneg d₂]⟩

/-- Lipschitz difference bound for `u ↦ max (a + u) 0 ^ n` (`n ≥ 2`, `a ≥ 0`). -/
theorem abs_posPart_pow_sub_le {n : ℕ} (hn : 2 ≤ n) {a u₁ u₂ : ℝ} (ha : 0 ≤ a) :
    |max (a + u₁) 0 ^ n - max (a + u₂) 0 ^ n| ≤
      (n : ℝ) * (a + |u₁| + |u₂|) ^ (n - 1) * |u₁ - u₂| := by
  refine abs_sub_le_of_hasDerivAt_le (fun u ↦ ((hasDerivAt_posPart_pow hn (a + u)).comp u
    ((hasDerivAt_id u).const_add a)).congr_deriv (mul_one _)) fun u hu ↦ ?_
  have hmax : max (a + u) 0 ≤ a + |u₁| + |u₂| :=
    max_le (by linarith [(le_abs_self u).trans (abs_mem_Ioo_min_max_le hu)]) (by positivity)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (pow_nonneg (le_max_right _ _) _)]
  gcongr

private lemma abs_posPart_five_sub_lin_le {a u₁ u₂ : ℝ} (ha : 0 ≤ a) :
    |(max (a + u₁) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * u₁) -
      (max (a + u₂) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * u₂)| ≤
      20 * (|u₁| + |u₂|) * (a + |u₁| + |u₂|) ^ 3 * |u₁ - u₂| := by
  have hd (d : ℝ) : HasDerivAt (fun x ↦ max (a + x) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * x)
      (5 * (max (a + d) 0 ^ 4 - a ^ 4)) d := by
    have h1 := ((hasDerivAt_posPart_pow (n := 5) (by omega) (a + d)).comp d
      ((hasDerivAt_id d).const_add a)).sub_const (a ^ 5)
    refine (h1.sub ((hasDerivAt_id d).const_mul (5 * a ^ 4))).congr_deriv ?_; push_cast; ring
  refine abs_sub_le_of_hasDerivAt_le hd (u := u₁) (v := u₂) fun d hd_mem ↦ ?_
  have hdP := abs_mem_Ioo_min_max_le hd_mem
  have h4 := abs_posPart_pow_sub_le (n := 4) (by omega) ha (u₁ := d) (u₂ := 0)
  rw [add_zero, max_eq_left ha, abs_zero, add_zero] at h4; norm_num at h4
  have h4' : |max (a + d) 0 ^ 4 - a ^ 4| ≤ 4 * (a + |u₁| + |u₂|) ^ 3 * (|u₁| + |u₂|) :=
    h4.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith [hdP]) 3) (by norm_num)) hdP (abs_nonneg _) (by positivity))
  rw [abs_mul, abs_of_pos (by norm_num)]
  exact (mul_le_mul_of_nonneg_left h4' (by norm_num)).trans_eq (by ring)

private lemma abs_sq_mul_cube_sub_le {a b x₁ x₂ y₁ y₂ P Q du dv : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 ≤ P) (haQ : a ≤ Q) (hbQ : b ≤ Q) (hPQ : P ≤ Q)
    (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hdu : 0 ≤ du) (hdv : 0 ≤ dv)
    (hx2_le : x₂ ≤ a + P) (hy1_le : y₁ ≤ b + P)
    (hdx : |x₁ ^ 2 - x₂ ^ 2| ≤ 2 * (a + P) * du) (hdy : |y₁ ^ 3 - y₂ ^ 3| ≤ 3 * (b + P) ^ 2 * dv) :
    |x₁ ^ 2 * y₁ ^ 3 - x₂ ^ 2 * y₂ ^ 3| ≤
      2 * a * b ^ 3 * du + 3 * a ^ 2 * b ^ 2 * dv + 45 * (P * Q ^ 3 * (du + dv)) := by
  have hQ : 0 ≤ Q := ha.trans haQ
  have sq_bd {z : ℝ} (hz : z ≤ Q) : (z + P) ^ 2 ≤ z ^ 2 + 3 * P * Q := by nlinarith
  have hy13 : y₁ ^ 3 ≤ b ^ 3 + 7 * P * Q ^ 2 := by
    have : 3 * b ^ 2 + 3 * b * P + P ^ 2 ≤ 7 * Q ^ 2 := by
      nlinarith [pow_le_pow_left₀ hb hbQ 2, pow_le_pow_left₀ hP hPQ 2, mul_le_mul hbQ hPQ hP hQ]
    calc y₁ ^ 3 ≤ (b + P) ^ 3 := pow_le_pow_left₀ hy₁ hy1_le 3
      _ = b ^ 3 + P * (3 * b ^ 2 + 3 * b * P + P ^ 2) := by ring
      _ ≤ b ^ 3 + 7 * P * Q ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left this hP]
  have h1 : |(x₁ ^ 2 - x₂ ^ 2) * y₁ ^ 3| ≤ (2 * a * b ^ 3 + 30 * P * Q ^ 3) * du := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hy₁ 3)]
    have h30 : (14 * a * Q ^ 2 + 2 * b ^ 3 + 14 * P * Q ^ 2) * P ≤ 30 * P * Q ^ 3 := by
      have : 14 * a * Q ^ 2 + 2 * b ^ 3 + 14 * P * Q ^ 2 ≤ 30 * Q ^ 3 := by
        nlinarith [pow_le_pow_left₀ hb hbQ 3, sq_nonneg Q]
      nlinarith [mul_le_mul_of_nonneg_right this hP]
    calc |x₁ ^ 2 - x₂ ^ 2| * y₁ ^ 3 ≤ (2 * (a + P) * du) * (b ^ 3 + 7 * P * Q ^ 2) :=
          mul_le_mul hdx hy13 (pow_nonneg hy₁ 3) (by positivity)
      _ = (2 * a * b ^ 3 + (14 * a * Q ^ 2 + 2 * b ^ 3 + 14 * P * Q ^ 2) * P) * du := by ring
      _ ≤ (2 * a * b ^ 3 + 30 * P * Q ^ 3) * du := by nlinarith
  have h2 : |x₂ ^ 2 * (y₁ ^ 3 - y₂ ^ 3)| ≤ (3 * a ^ 2 * b ^ 2 + 45 * P * Q ^ 3) * dv := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx₂ 2)]
    have h45 : (9 * a ^ 2 * Q + 9 * b ^ 2 * Q + 27 * P * Q ^ 2) * P ≤ 45 * P * Q ^ 3 := by
      have : 9 * a ^ 2 * Q + 9 * b ^ 2 * Q + 27 * P * Q ^ 2 ≤ 45 * Q ^ 3 := by
        nlinarith [pow_le_pow_left₀ ha haQ 2, pow_le_pow_left₀ hb hbQ 2, sq_nonneg Q]
      nlinarith [mul_le_mul_of_nonneg_right this hP]
    calc x₂ ^ 2 * |y₁ ^ 3 - y₂ ^ 3| ≤ (a ^ 2 + 3 * P * Q) * (3 * (b ^ 2 + 3 * P * Q) * dv) :=
          mul_le_mul ((pow_le_pow_left₀ hx₂ hx2_le 2).trans (sq_bd haQ))
            (hdy.trans (by gcongr; exact sq_bd hbQ)) (abs_nonneg _) (by positivity)
      _ = (3 * a ^ 2 * b ^ 2 + (9 * a ^ 2 * Q + 9 * b ^ 2 * Q + 27 * P * Q ^ 2) * P) * dv := by
          ring
      _ ≤ (3 * a ^ 2 * b ^ 2 + 45 * P * Q ^ 3) * dv := by nlinarith
  rw [show x₁ ^ 2 * y₁ ^ 3 - x₂ ^ 2 * y₂ ^ 3 =
    (x₁ ^ 2 - x₂ ^ 2) * y₁ ^ 3 + x₂ ^ 2 * (y₁ ^ 3 - y₂ ^ 3) by ring]
  have hsum := (abs_add_le _ _).trans (add_le_add h1 h2)
  linarith [mul_nonneg (mul_nonneg hP (pow_nonneg hQ 3)) hdu,
    mul_nonneg (mul_nonneg hP (pow_nonneg hQ 3)) hdv]

private lemma abs_nCoupling_pt_diff_le {β a b u₁ u₂ v₁ v₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(max (a + u₁) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * u₁ +
        β * max (a + u₁) 0 ^ 2 * max (b + v₁) 0 ^ 3 - β * a ^ 2 * b ^ 3) -
      (max (a + u₂) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * u₂ +
        β * max (a + u₂) 0 ^ 2 * max (b + v₂) 0 ^ 3 - β * a ^ 2 * b ^ 3)| ≤
      (20 + 45 * |β|) * ((|u₁| + |u₂| + |v₁| + |v₂|) *
        (a + b + (|u₁| + |u₂| + |v₁| + |v₂|)) ^ 3 * (|u₁ - u₂| + |v₁ - v₂|)) +
      2 * |β| * (a * b ^ 3 * |u₁ - u₂|) + 3 * |β| * (a ^ 2 * b ^ 2 * |v₁ - v₂|) := by
  let P := |u₁| + |u₂| + |v₁| + |v₂|; let Q := a + b + P
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hPu : |u₁| + |u₂| ≤ P := by dsimp only [P]; linarith [abs_nonneg v₁, abs_nonneg v₂]
  have hPv : |v₁| + |v₂| ≤ P := by dsimp only [P]; linarith [abs_nonneg u₁, abs_nonneg u₂]
  have haQ : a ≤ Q := by dsimp only [Q]; linarith
  have hbQ : b ≤ Q := by dsimp only [Q]; linarith
  have hPQ : P ≤ Q := by dsimp only [Q]; linarith
  have haPu : a + |u₁| + |u₂| ≤ Q := by dsimp only [Q]; linarith
  have h5 : |(max (a + u₁) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * u₁) -
      (max (a + u₂) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * u₂)| ≤
      20 * (P * Q ^ 3 * (|u₁ - u₂| + |v₁ - v₂|)) := calc
    _ ≤ 20 * (|u₁| + |u₂|) * (a + |u₁| + |u₂|) ^ 3 * |u₁ - u₂| := abs_posPart_five_sub_lin_le ha
    _ ≤ 20 * P * Q ^ 3 * (|u₁ - u₂| + |v₁ - v₂|) := by gcongr; linarith [abs_nonneg (v₁ - v₂)]
    _ = _ := by ring
  have hdx : |max (a + u₁) 0 ^ 2 - max (a + u₂) 0 ^ 2| ≤ 2 * (a + P) * |u₁ - u₂| := by
    have h0 := abs_posPart_pow_sub_le (n := 2) (by omega) ha (u₁ := u₁) (u₂ := u₂)
    norm_num at h0; rw [add_assoc a] at h0; exact h0.trans (by gcongr)
  have hdy : |max (b + v₁) 0 ^ 3 - max (b + v₂) 0 ^ 3| ≤ 3 * (b + P) ^ 2 * |v₁ - v₂| := by
    have h0 := abs_posPart_pow_sub_le (n := 3) (by omega) hb (u₁ := v₁) (u₂ := v₂)
    norm_num at h0; rw [add_assoc b] at h0; exact h0.trans (by gcongr)
  have h23 := abs_sq_mul_cube_sub_le (du := |u₁ - u₂|) (dv := |v₁ - v₂|) ha hb hP haQ hbQ hPQ
    (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (abs_nonneg _)
    (max_le (by linarith [le_abs_self u₂, abs_nonneg u₁, hPu]) (by positivity))
    (max_le (by linarith [le_abs_self v₁, abs_nonneg v₂, hPv]) (by positivity)) hdx hdy
  rw [show (max (a + u₁) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * u₁ +
      β * max (a + u₁) 0 ^ 2 * max (b + v₁) 0 ^ 3 - β * a ^ 2 * b ^ 3) -
      (max (a + u₂) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * u₂ +
        β * max (a + u₂) 0 ^ 2 * max (b + v₂) 0 ^ 3 - β * a ^ 2 * b ^ 3) =
      ((max (a + u₁) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * u₁) -
        (max (a + u₂) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * u₂)) +
      β * (max (a + u₁) 0 ^ 2 * max (b + v₁) 0 ^ 3 -
        max (a + u₂) 0 ^ 2 * max (b + v₂) 0 ^ 3) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul]
  exact (add_le_add h5 (mul_le_mul_of_nonneg_left h23 (abs_nonneg β))).trans_eq
    (by dsimp only [P, Q]; ring)

/-- For `β < -√2`, one has `1 < |β|`. -/
theorem one_lt_abs_of_lt_neg_sqrt_two {β : ℝ} (hβ : β < -Real.sqrt 2) : 1 < |β| := by
  rw [abs_of_neg (hβ.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos)))]
  linarith [Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2), Real.sqrt_one]

/-- Asymptotic bound `δ_β (1 + |β|) ≤ 1 / |log δ_β|` for `β < -√2`. -/
theorem deltaBeta_mul_one_add_abs_le {β : ℝ} (hβ : β < -Real.sqrt 2) :
    deltaBeta β * (1 + |β|) ≤ 1 / |Real.log (deltaBeta β)| := by
  have h1β := one_lt_abs_of_lt_neg_sqrt_two hβ; have hδ := deltaBeta_pos hβ
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
  have hsqrt_lt : Real.sqrt (deltaBeta β) < 1 / 2 := by
    have hlt := Real.sqrt_lt_sqrt hδ.le (deltaBeta_lt_exp_neg_two hβ)
    rw [show Real.sqrt (Real.exp (-2)) = 1 / Real.exp 1 by
      rw [one_div, Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (by positivity), inv_pow, sq,
        ← Real.exp_add, ← Real.exp_neg]; ring_nf] at hlt
    exact hlt.trans (by
      rw [div_lt_div_iff₀ (Real.exp_pos 1) two_pos]; linarith [Real.exp_one_gt_d9])
  calc deltaBeta β * (1 + |β|) ≤ 2 * (deltaBeta β * |β|) := by nlinarith
    _ = 2 * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) := by rw [deltaBeta_mul_abs_eq hβ]
    _ ≤ 2 * ((1 / 2) / |Real.log (deltaBeta β)|) := by gcongr
    _ = 1 / |Real.log (deltaBeta β)| := by ring

/-- Asymptotic bound `|β| δ_β |log δ_β|^{2/3} ≤ 8 / |log δ_β|` for `β < -√2`. -/
theorem abs_mul_deltaBeta_mul_rpow_log_le {β : ℝ} (hβ : β < -Real.sqrt 2) :
    |β| * deltaBeta β * |Real.log (deltaBeta β)| ^ (2 / 3 : ℝ) ≤ 8 / |Real.log (deltaBeta β)| := by
  have hδ := deltaBeta_pos hβ; set y := |Real.log (deltaBeta β)|
  have hy2 := two_lt_abs_log_deltaBeta hβ; have hy_pos : 0 < y := by linarith
  have hexp : Real.exp (-y) = deltaBeta β := by
    rw [show -y = Real.log (deltaBeta β) by
      rw [show y = -Real.log (deltaBeta β) from abs_log_deltaBeta_eq_neg_log hβ]; ring,
      Real.exp_log hδ]
  have h_sqrt_eq : Real.sqrt (deltaBeta β) = (Real.exp (y / 2))⁻¹ := by
    rw [← hexp, Real.exp_neg, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      inv_pow, ← Real.exp_nat_mul]; ring_nf
  have hexp_ge : y ^ 2 / 8 ≤ Real.exp (y / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ y / 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at h; linarith
  have hsqrt_le : Real.sqrt (deltaBeta β) ≤ 8 / y ^ 2 := by
    rw [h_sqrt_eq, show 8 / y ^ 2 = (y ^ 2 / 8)⁻¹ by ring]; exact inv_anti₀ (by positivity) hexp_ge
  have hpow_eq : y ^ (2 / 3 : ℝ) / y = (y ^ (1 / 3 : ℝ))⁻¹ := by
    conv_lhs => rhs; rw [← Real.rpow_one y]
    rw [← Real.rpow_sub hy_pos, show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num,
      Real.rpow_neg hy_pos.le]
  calc |β| * deltaBeta β * y ^ (2 / 3 : ℝ) = (deltaBeta β * |β|) * y ^ (2 / 3 : ℝ) := by ring
    _ = Real.sqrt (deltaBeta β) * (y ^ (1 / 3 : ℝ))⁻¹ := by
        rw [deltaBeta_mul_abs_eq hβ, ← hpow_eq]; ring
    _ ≤ (8 / y ^ 2) * 1 := mul_le_mul hsqrt_le (inv_le_one_of_one_le₀
        (Real.one_le_rpow (by linarith) (by norm_num))) (by positivity) (by positivity)
    _ ≤ 8 / y := by rw [mul_one]; gcongr; nlinarith

/-! ### 2. Nonlinear Coupling Operators and Lemma `L.linearCoupling` -/

/-- General pointwise coupling template
`max (u + φ) 0 ^ 5 - u ^ 5 - 5 u ^ 4 φ + β max (u + φ) 0 ^ 2 max (v + ψ) 0 ^ 3 - β u ^ 2 v ^ 3`. -/
def nCoupling (β : ℝ) (u v φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max (u x + φ x) 0 ^ 5 - u x ^ 5 - 5 * u x ^ 4 * φ x +
    β * max (u x + φ x) 0 ^ 2 * max (v x + ψ x) 0 ^ 3 - β * u x ^ 2 * v x ^ 3

/-- Unfolding lemma for `nCoupling`. -/
theorem nCoupling_def (β : ℝ) (u v φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    nCoupling β u v φ ψ x =
      max (u x + φ x) 0 ^ 5 - u x ^ 5 - 5 * u x ^ 4 * φ x +
        β * max (u x + φ x) 0 ^ 2 * max (v x + ψ x) 0 ^ 3 - β * u x ^ 2 * v x ^ 3 := by rfl

/-- Membership `nCoupling β u v φ ψ ∈ L^{6/5}(ℝ³)` for `u, v, φ, ψ ∈ L⁶(ℝ³)`. -/
theorem memLp_nCoupling {β : ℝ} {u v φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemLp u 6 volume) (hv : MemLp v 6 volume)
    (hφ : MemLp φ 6 volume) (hψ : MemLp ψ 6 volume) :
    MemLp (nCoupling β u v φ ψ) (Sobolev.sobolevDualExp 3) volume :=
  (((memLp_comb5_of_memLp_six 1 β (memLp_posPart_six (hu.add hφ))
    (memLp_posPart_six (hv.add hψ))).sub (memLp_comb5_of_memLp_six 1 β hu hv)).sub
    ((memLp_dual_of_five_memLp_six hu hu hu hu hφ).const_mul 5)).ae_eq (ae_of_all _ fun _ ↦ by
      dsimp only [nCoupling, Pi.sub_apply, Pi.add_apply]; ring)

/-- First nonlinear coupling term `(U+φ)_+^5 - U^5 - 5 U^4 φ + β (U+φ)_+^2 (V+ψ)_+^3 - β U^2 V^3`
from `\eqref{E.nonlinearCoupling}`. -/
def N1 (k : ℕ) (t β : ℝ) (φ ψ : DotH1) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  nCoupling β U (V k t β) (embVal φ) (embVal ψ) x

/-- Unfolding lemma for `N1`. -/
theorem N1_def (k : ℕ) (t β : ℝ) (φ ψ : DotH1) (x : EuclideanSpace ℝ (Fin 3)) :
    N1 k t β φ ψ x =
      max (U x + embVal φ x) 0 ^ 5 - U x ^ 5 - 5 * U x ^ 4 * embVal φ x +
        β * max (U x + embVal φ x) 0 ^ 2 * max (V k t β x + embVal ψ x) 0 ^ 3 -
        β * U x ^ 2 * V k t β x ^ 3 := by rfl

/-- Second nonlinear coupling term `(V+ψ)_+^5 - V^5 - 5 V^4 ψ + β (V+ψ)_+^2 (U+φ)_+^3 - β V^2 U^3`
from `\eqref{E.nonlinearCoupling}`. -/
def N2 (k : ℕ) (t β : ℝ) (φ ψ : DotH1) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  nCoupling β (V k t β) U (embVal ψ) (embVal φ) x

/-- Unfolding lemma for `N2`. -/
theorem N2_def (k : ℕ) (t β : ℝ) (φ ψ : DotH1) (x : EuclideanSpace ℝ (Fin 3)) :
    N2 k t β φ ψ x =
      max (V k t β x + embVal ψ x) 0 ^ 5 - V k t β x ^ 5 - 5 * V k t β x ^ 4 * embVal ψ x +
        β * max (V k t β x + embVal ψ x) 0 ^ 2 * max (U x + embVal φ x) 0 ^ 3 -
        β * V k t β x ^ 2 * U x ^ 3 := by rfl

/-- Membership `N1 k t β φ ψ ∈ L^{6/5}(ℝ³)` for `t > 0`, `β < -√2`. -/
theorem memLp_N1 {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) (φ ψ : DotH1) :
    MemLp (N1 k t β φ ψ) (Sobolev.sobolevDualExp 3) volume :=
  memLp_nCoupling memLp_U (memLp_V (k := k) ht hβ) (memLp_embVal φ) (memLp_embVal ψ)

/-- Membership `N2 k t β φ ψ ∈ L^{6/5}(ℝ³)` for `t > 0`, `β < -√2`. -/
theorem memLp_N2 {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) (φ ψ : DotH1) :
    MemLp (N2 k t β φ ψ) (Sobolev.sobolevDualExp 3) volume :=
  memLp_nCoupling (memLp_V (k := k) ht hβ) memLp_U (memLp_embVal ψ) (memLp_embVal φ)

/-- First Riesz-inverse nonlinear coupling operator `(-Δ)⁻¹ N1(φ, ψ)` in `\dot{H}^1(ℝ³)`. -/
def N1Star (k : ℕ) (t β : ℝ) (φ ψ : DotH1) : DotH1 :=
  if ht : 0 < t then
    if hβ : β < -Real.sqrt 2 then rieszInv ((memLp_N1 ht hβ φ ψ).toLp (N1 k t β φ ψ)) else 0
  else 0

/-- Unfolding lemma for `N1Star`. -/
theorem N1Star_def (k : ℕ) (t β : ℝ) (φ ψ : DotH1) :
    N1Star k t β φ ψ = if ht : 0 < t then
      if hβ : β < -Real.sqrt 2 then rieszInv ((memLp_N1 ht hβ φ ψ).toLp (N1 k t β φ ψ)) else 0
    else 0 := by rfl

/-- Evaluation of `N1Star` for `0 < t` and `β < -√2`. -/
@[simp]
theorem N1Star_of_pos (k : ℕ) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) (φ ψ : DotH1) :
    N1Star k t β φ ψ = rieszInv ((memLp_N1 ht hβ φ ψ).toLp (N1 k t β φ ψ)) := by
  simp only [N1Star_def, ht, hβ, ↓reduceDIte]

/-- Second Riesz-inverse nonlinear coupling operator `(-Δ)⁻¹ N2(φ, ψ)` in `\dot{H}^1(ℝ³)`. -/
def N2Star (k : ℕ) (t β : ℝ) (φ ψ : DotH1) : DotH1 :=
  if ht : 0 < t then
    if hβ : β < -Real.sqrt 2 then rieszInv ((memLp_N2 ht hβ φ ψ).toLp (N2 k t β φ ψ)) else 0
  else 0

/-- Unfolding lemma for `N2Star`. -/
theorem N2Star_def (k : ℕ) (t β : ℝ) (φ ψ : DotH1) :
    N2Star k t β φ ψ = if ht : 0 < t then
      if hβ : β < -Real.sqrt 2 then rieszInv ((memLp_N2 ht hβ φ ψ).toLp (N2 k t β φ ψ)) else 0
    else 0 := by rfl

/-- Evaluation of `N2Star` for `0 < t` and `β < -√2`. -/
@[simp]
theorem N2Star_of_pos (k : ℕ) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) (φ ψ : DotH1) :
    N2Star k t β φ ψ = rieszInv ((memLp_N2 ht hβ φ ψ).toLp (N2 k t β φ ψ)) := by
  simp only [N2Star_def, ht, hβ, ↓reduceDIte]

/-- Projected nonlinear coupling operator `(N1Star, Π_{K_{k,t}^⊥} N2Star)`
from `\eqref{E.equationPiPerp}`–`\eqref{E.nonlinearProjected}`. -/
def NPerpStar (k : ℕ) (t β : ℝ) (φ ψ : DotH1) : DotH1 × DotH1 :=
  (N1Star k t β φ ψ, (KktPerp k t β).starProjection (N2Star k t β φ ψ))

/-- Unfolding lemma for `NPerpStar`. -/
theorem NPerpStar_def (k : ℕ) (t β : ℝ) (φ ψ : DotH1) :
    NPerpStar k t β φ ψ =
      (N1Star k t β φ ψ, (KktPerp k t β).starProjection (N2Star k t β φ ψ)) := by rfl

private lemma rieszInv_nCoupling_zero {β : ℝ} {u v : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x)
    (hm : MemLp (nCoupling β u v (embVal 0) (embVal 0)) (Sobolev.sobolevDualExp 3) volume) :
    rieszInv (hm.toLp _) = 0 := by
  let _ := fact_dual_ce
  have h0 : hm.toLp _ = 0 := Lp.ext <| by
    filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero ℝ (Sobolev.sobolevDualExp 3) volume,
      embVal_zero_ae] with x hx1 hx2 hx0
    simp only [Pi.zero_apply] at hx2 hx0; rw [hx1, hx2]; dsimp only [nCoupling]
    rw [hx0, add_zero, add_zero, max_eq_left (hu_nn x), max_eq_left (hv_nn x)]; ring
  rw [h0, map_zero]

/-- `N1Star k t β 0 0 = 0`. -/
@[simp]
theorem N1Star_zero (k : ℕ) (t β : ℝ) : N1Star k t β 0 0 = 0 := by
  by_cases ht : 0 < t <;> by_cases hβ : β < -Real.sqrt 2
  · rw [N1Star_of_pos k ht hβ]
    exact rieszInv_nCoupling_zero U_nonneg (fun x ↦ V_nonneg (k := k) ht.le hβ x)
      (memLp_N1 ht hβ 0 0)
  all_goals simp only [N1Star_def, ht, hβ, ↓reduceDIte]

/-- `N2Star k t β 0 0 = 0`. -/
@[simp]
theorem N2Star_zero (k : ℕ) (t β : ℝ) : N2Star k t β 0 0 = 0 := by
  by_cases ht : 0 < t <;> by_cases hβ : β < -Real.sqrt 2
  · rw [N2Star_of_pos k ht hβ]
    exact rieszInv_nCoupling_zero (fun x ↦ V_nonneg (k := k) ht.le hβ x) U_nonneg
      (memLp_N2 ht hβ 0 0)
  all_goals simp only [N2Star_def, ht, hβ, ↓reduceDIte]

/-- `NPerpStar k t β 0 0 = 0`. -/
@[simp]
theorem NPerpStar_zero (k : ℕ) (t β : ℝ) : NPerpStar k t β 0 0 = 0 := by
  simp only [NPerpStar_def, N1Star_zero, N2Star_zero, map_zero, Prod.mk_zero_zero]

/-- Symmetry invariance of `(-Δ)⁻¹ (nCoupling β u v φf ψf)` under `X_k`. -/
theorem rieszInv_nCoupling_mem_Xk {k : ℕ} {β : ℝ}
    {u v φf ψf : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : MemLp (nCoupling β u v φf ψf) (Sobolev.sobolevDualExp 3) volume)
    (hu : XkSymmFn k u) (hv : XkSymmFn k v) (hφ : XkSymmFn k φf) (hψ : XkSymmFn k ψf) :
    rieszInv (hm.toLp _) ∈ Xk k := by
  rw [xkSymmFn_def] at hu hv hφ hψ
  have hsym (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (h1 : (fun x ↦ u (T x)) =ᵐ[volume] u) (h2 : (fun x ↦ v (T x)) =ᵐ[volume] v)
      (h3 : (fun x ↦ φf (T x)) =ᵐ[volume] φf) (h4 : (fun x ↦ ψf (T x)) =ᵐ[volume] ψf) :
      (fun x ↦ nCoupling β u v φf ψf (T x)) =ᵐ[volume] nCoupling β u v φf ψf := by
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    simp only [nCoupling, hx1, hx2, hx3, hx4]
  have hK : Sobolev.kelvinDualTransform (nCoupling β u v φf ψf) =ᵐ[volume]
      nCoupling β u v φf ψf := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3))),
      hu.2.2.2, hv.2.2.2, hφ.2.2.2, hψ.2.2.2] with x hx0 hux hvx hφx hψx
    have hmax (r : ℝ) : ‖x‖⁻¹ * max r 0 = max (‖x‖⁻¹ * r) 0 := by
      rw [mul_max_of_nonneg r 0 (inv_nonneg.mpr (norm_nonneg x)), mul_zero]
    rw [kelvinDualTransform_three_ce hx0]; dsimp only [nCoupling]
    rw [show (‖x‖⁻¹) ^ 5 * (max (u _ + φf _) 0 ^ 5 - u _ ^ 5 - 5 * u _ ^ 4 * φf _ +
        β * max (u _ + φf _) 0 ^ 2 * max (v _ + ψf _) 0 ^ 3 - β * u _ ^ 2 * v _ ^ 3) =
      max (kelvinTransform u x + kelvinTransform φf x) 0 ^ 5 - kelvinTransform u x ^ 5 -
        5 * kelvinTransform u x ^ 4 * kelvinTransform φf x +
        β * max (kelvinTransform u x + kelvinTransform φf x) 0 ^ 2 *
          max (kelvinTransform v x + kelvinTransform ψf x) 0 ^ 3 -
        β * kelvinTransform u x ^ 2 * kelvinTransform v x ^ 3 by
      rw [kelvinTransform_three_ce hx0 u, kelvinTransform_three_ce hx0 v,
        kelvinTransform_three_ce hx0 φf, kelvinTransform_three_ce hx0 ψf,
        ← mul_add, ← mul_add, ← hmax, ← hmax]; ring, hux, hvx, hφx, hψx]
  exact rieszInv_mem_Xk_of_symm hm (hsym _ hu.1 hv.1 hφ.1 hψ.1)
    (hsym _ hu.2.1 hv.2.1 hφ.2.1 hψ.2.1) (hsym _ hu.2.2.1 hv.2.2.1 hφ.2.2.1 hψ.2.2.1) hK

/-- Symmetry `N1Star k t β φ ψ ∈ Xk k` whenever `2 ≤ k`, `t * δ_β ≤ 1`, and `φ, ψ ∈ Xk k`. -/
theorem N1Star_mem_Xk {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (htδ : t * deltaBeta β ≤ 1)
    {φ ψ : DotH1} (hφ : φ ∈ Xk k) (hψ : ψ ∈ Xk k) : N1Star k t β φ ψ ∈ Xk k := by
  by_cases ht : 0 < t <;> by_cases hβ : β < -Real.sqrt 2
  · rw [N1Star_of_pos k ht hβ]
    exact rieszInv_nCoupling_mem_Xk (memLp_N1 ht hβ φ ψ)
      (symm_of_embVal_ae_mem_Xk embVal_U_D1p0_ae (U_D1p0_mem_Xk k))
      (symm_of_embVal_ae_mem_Xk (embVal_VD1p0_ae ht hβ) (VD1p0_mem_Xk hk ht hβ htδ))
      (symm_of_embVal_ae_mem_Xk (ae_eq_refl _) hφ) (symm_of_embVal_ae_mem_Xk (ae_eq_refl _) hψ)
  all_goals simp only [N1Star_def, ht, hβ, ↓reduceDIte]; exact (Xk k).zero_mem

/-- Symmetry `N2Star k t β φ ψ ∈ Xk k` whenever `2 ≤ k`, `t * δ_β ≤ 1`, and `φ, ψ ∈ Xk k`. -/
theorem N2Star_mem_Xk {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (htδ : t * deltaBeta β ≤ 1)
    {φ ψ : DotH1} (hφ : φ ∈ Xk k) (hψ : ψ ∈ Xk k) : N2Star k t β φ ψ ∈ Xk k := by
  by_cases ht : 0 < t <;> by_cases hβ : β < -Real.sqrt 2
  · rw [N2Star_of_pos k ht hβ]
    exact rieszInv_nCoupling_mem_Xk (memLp_N2 ht hβ φ ψ)
      (symm_of_embVal_ae_mem_Xk (embVal_VD1p0_ae ht hβ) (VD1p0_mem_Xk hk ht hβ htδ))
      (symm_of_embVal_ae_mem_Xk embVal_U_D1p0_ae (U_D1p0_mem_Xk k))
      (symm_of_embVal_ae_mem_Xk (ae_eq_refl _) hψ) (symm_of_embVal_ae_mem_Xk (ae_eq_refl _) hφ)
  all_goals simp only [N2Star_def, ht, hβ, ↓reduceDIte]; exact (Xk k).zero_mem

/-- Range invariance `NPerpStar k t β φ ψ ∈ Xk k × KktPerp k t β` when `φ, ψ ∈ Xk k`. -/
theorem NPerpStar_mem_prod {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (htδ : t * deltaBeta β ≤ 1)
    {φ ψ : DotH1} (hφ : φ ∈ Xk k) (hψ : ψ ∈ Xk k) :
    (NPerpStar k t β φ ψ).1 ∈ Xk k ∧ (NPerpStar k t β φ ψ).2 ∈ KktPerp k t β :=
  ⟨N1Star_mem_Xk hk htδ hφ hψ, Submodule.starProjection_apply_mem (KktPerp k t β) _⟩

/-- Triangle inequality in `L⁶(ℝ³)` for `.toReal` seminorms. -/
theorem eLpNorm_six_add_toReal_le {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 6 volume) (hg : MemLp g 6 volume) {A B : ℝ}
    (hA : (eLpNorm f 6 volume).toReal ≤ A) (hB : (eLpNorm g 6 volume).toReal ≤ B) :
    (eLpNorm (fun x ↦ f x + g x) 6 volume).toReal ≤ A + B :=
  ((ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f) (g := g) (by norm_num))).trans_eq
    (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)).trans (add_le_add hA hB)

/-- Sobolev bound `‖|embVal u - embVal v|‖_6 ≤ S_{3,2} ‖u - v‖`. -/
theorem eLpNorm_six_abs_sub_le (u v : DotH1) :
    (eLpNorm (fun x ↦ |embVal u x - embVal v x|) 6 volume).toReal ≤
      TauCeti.sharpSobolevConst 3 2 * ‖u - v‖ := by
  have heq : (fun x ↦ |embVal u x - embVal v x|) =ᵐ[volume] fun x ↦ ‖embVal (u - v) x‖ :=
    (embVal_sub_ae u v).mono fun _ hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs]
  rw [eLpNorm_congr_ae heq, eLpNorm_norm _ (memLp_embVal (u - v)).aestronglyMeasurable]
  exact eLpNorm_six_embVal_toReal_le (u - v)

/-- Reusable `L^{6/5}` Lipschitz contraction bound for `nCoupling β (u t β) (v t β)`. -/
theorem norm_toLp_nCoupling_sub_le {D a b Cu Cv C₁ C₂ : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {u v : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_nn : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → ∀ x, 0 ≤ u t β x)
    (hv_nn : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → ∀ x, 0 ≤ v t β x)
    (hu6 : ∀ {t β}, 0 < t → β < -Real.sqrt 2 →
      MemLp (u t β) 6 volume ∧ (eLpNorm (u t β) 6 volume).toReal ≤ Cu)
    (hv6 : ∀ {t β}, 0 < t → β < -Real.sqrt 2 →
      MemLp (v t β) 6 volume ∧ (eLpNorm (v t β) 6 volume).toReal ≤ Cv)
    (huv3 : ∀ {β}, β < -Real.sqrt 2 → ∀ {t}, t ∈ Set.Icc a b →
      MemLp (fun x ↦ u t β x * v t β x ^ 3) (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
        (eLpNorm (fun x ↦ u t β x * v t β x ^ 3) (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal ≤
          C₁ * Real.sqrt (deltaBeta β))
    (hu2v2 : ∀ {β}, β < -Real.sqrt 2 → ∀ {t}, t ∈ Set.Icc a b →
      MemLp (fun x ↦ u t β x ^ 2 * v t β x ^ 2) (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
        (eLpNorm (fun x ↦ u t β x ^ 2 * v t β x ^ 2) (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal ≤
          C₂ * deltaBeta β * |Real.log (deltaBeta β)| ^ (2 / 3 : ℝ)) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∀ {φ₁ ψ₁ φ₂ ψ₂ : DotH1}, ‖φ₁‖ + ‖ψ₁‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖φ₂‖ + ‖ψ₂‖ ≤ D * deltaBeta β * (1 + |β|) →
        ∀ hm : MemLp (fun x ↦ nCoupling β (u t β) (v t β) (embVal φ₁) (embVal ψ₁) x -
            nCoupling β (u t β) (v t β) (embVal φ₂) (embVal ψ₂) x)
          (Sobolev.sobolevDualExp 3) volume,
          ‖hm.toLp _‖ ≤ (C / |Real.log (deltaBeta β)|) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
  let _ := fact_dual_ce; set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  let MQ : ℝ := Cu + Cv + 4 * S * D
  let K : ℝ := 65 * (4 * S * D) * MQ ^ 3 * S + 2 * C₁ * S + 24 * C₂ * S
  refine ⟨K + 1, by dsimp only [K, MQ]; positivity,
    fun {β} hβ {t} htIcc {φ₁ ψ₁ φ₂ ψ₂} h₁ h₂ hm ↦ ?_⟩
  have ht : 0 < t := ha.trans_le htIcc.1; have hδ := deltaBeta_pos hβ
  set L := |Real.log (deltaBeta β)|; have hL : 0 < L := by linarith [two_lt_abs_log_deltaBeta hβ]
  set B := D * deltaBeta β * (1 + |β|)
  have hB_log : B ≤ D / L :=
    ((by dsimp only [B]; ring : B = D * (deltaBeta β * (1 + |β|))).trans_le
      (mul_le_mul_of_nonneg_left (deltaBeta_mul_one_add_abs_le hβ) hD.le)).trans_eq (by ring)
  have hB_one : B ≤ D :=
    hB_log.trans (div_le_self hD.le (by linarith [two_lt_abs_log_deltaBeta hβ]))
  have hβB_log : |β| * B ≤ D / L := by
    have h1β := one_lt_abs_of_lt_neg_sqrt_two hβ
    have hprod : deltaBeta β * |β| ^ 2 = 1 / L ^ 2 := by
      rw [show deltaBeta β * |β| ^ 2 = (Real.sqrt (deltaBeta β) * |β|) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hδ.le], sqrt_deltaBeta_mul_abs_eq hβ]; ring
    have h2L : 2 / L ^ 2 ≤ 1 / L := by
      rw [div_le_div_iff₀ (pow_pos hL 2) hL]; nlinarith [two_lt_abs_log_deltaBeta hβ]
    have hβ1 : |β| * (1 + |β|) ≤ 2 * |β| ^ 2 := by nlinarith
    calc |β| * B = D * deltaBeta β * (|β| * (1 + |β|)) := by dsimp only [B]; ring
      _ ≤ D * deltaBeta β * (2 * |β| ^ 2) := by gcongr
      _ = D * (2 / L ^ 2) := by
          rw [show D * deltaBeta β * (2 * |β| ^ 2) = 2 * D * (deltaBeta β * |β| ^ 2) by ring,
            hprod]
          ring
      _ ≤ D * (1 / L) := by gcongr
      _ = D / L := by ring
  obtain ⟨hu_m, hu_n⟩ := hu6 ht hβ; obtain ⟨hv_m, hv_n⟩ := hv6 ht hβ
  obtain ⟨huv3_m, huv3_n⟩ := huv3 hβ htIcc; obtain ⟨hu2v2_m, hu2v2_n⟩ := hu2v2 hβ htIcc
  let abs6 (w : DotH1) : MemLp (fun x ↦ |embVal w x|) 6 volume :=
    (memLp_embVal w).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have eabs6 (w : DotH1) : (eLpNorm (fun x ↦ |embVal w x|) 6 volume).toReal ≤ S * ‖w‖ := by
    simpa only [← Real.norm_eq_abs, eLpNorm_norm _ (memLp_embVal w).aestronglyMeasurable] using
      eLpNorm_six_embVal_toReal_le w
  let P := fun x ↦ |embVal φ₁ x| + |embVal φ₂ x| + |embVal ψ₁ x| + |embVal ψ₂ x|
  let Q := fun x ↦ u t β x + v t β x + P x
  let dφ := fun x ↦ |embVal φ₁ x - embVal φ₂ x|; let dψ := fun x ↦ |embVal ψ₁ x - embVal ψ₂ x|
  let d := fun x ↦ dφ x + dψ x
  have hP_m : MemLp P 6 volume := (((abs6 φ₁).add (abs6 φ₂)).add (abs6 ψ₁)).add (abs6 ψ₂)
  have hQ_m : MemLp Q 6 volume := (hu_m.add hv_m).add hP_m
  have hdφ : MemLp dφ 6 volume :=
    ((memLp_embVal φ₁).sub (memLp_embVal φ₂)).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hdψ : MemLp dψ 6 volume :=
    ((memLp_embVal ψ₁).sub (memLp_embVal ψ₂)).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hd_m : MemLp d 6 volume := hdφ.add hdψ
  have hP_B : (eLpNorm P 6 volume).toReal ≤ 4 * S * B := by
    have h12 := eLpNorm_six_add_toReal_le (abs6 φ₁) (abs6 φ₂) (eabs6 φ₁) (eabs6 φ₂)
    have h123 := eLpNorm_six_add_toReal_le ((abs6 φ₁).add (abs6 φ₂)) (abs6 ψ₁) h12 (eabs6 ψ₁)
    have h1234 := eLpNorm_six_add_toReal_le (((abs6 φ₁).add (abs6 φ₂)).add (abs6 ψ₁))
      (abs6 ψ₂) h123 (eabs6 ψ₂)
    have hB_nn : 0 ≤ B := by linarith [norm_nonneg φ₁, norm_nonneg ψ₁]
    calc (eLpNorm P 6 volume).toReal ≤ S * ‖φ₁‖ + S * ‖φ₂‖ + S * ‖ψ₁‖ + S * ‖ψ₂‖ := h1234
      _ = S * ((‖φ₁‖ + ‖ψ₁‖) + (‖φ₂‖ + ‖ψ₂‖)) := by ring
      _ ≤ S * (B + B) := by gcongr
      _ ≤ 4 * S * B := by linarith [mul_nonneg hS.le hB_nn]
  have hQ_n : (eLpNorm Q 6 volume).toReal ≤ MQ := eLpNorm_six_add_toReal_le (hu_m.add hv_m) hP_m
    (eLpNorm_six_add_toReal_le hu_m hv_m hu_n hv_n) (hP_B.trans (by gcongr))
  have hd_n : (eLpNorm d 6 volume).toReal ≤ S * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) :=
    (eLpNorm_six_add_toReal_le hdφ hdψ (eLpNorm_six_abs_sub_le φ₁ φ₂)
      (eLpNorm_six_abs_sub_le ψ₁ ψ₂)).trans_eq (by ring)
  let g1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (20 + 45 * |β|) * (P x * Q x * Q x * Q x * d x)
  let g2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 * |β| * (u t β x * v t β x ^ 3 * dφ x)
  let g3 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 3 * |β| * (u t β x ^ 2 * v t β x ^ 2 * dψ x)
  have hm1 : MemLp g1 (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six hP_m hQ_m hQ_m hQ_m hd_m).const_mul _
  have hm2 : MemLp g2 (Sobolev.sobolevDualExp 3) volume :=
    ((memLp_dual_of_three_halves_six huv3_m hdφ).const_mul _).ae_eq (ae_of_all _ fun _ ↦ rfl)
  have hm3 : MemLp g3 (Sobolev.sobolevDualExp 3) volume :=
    ((memLp_dual_of_three_halves_six hu2v2_m hdψ).const_mul _).ae_eq (ae_of_all _ fun _ ↦ rfl)
  have hP_nn (x) : 0 ≤ P x := by dsimp only [P]; positivity
  have hQ_nn (x) : 0 ≤ Q x := add_nonneg (add_nonneg (hu_nn ht hβ x) (hv_nn ht hβ x)) (hP_nn x)
  have hd_nn (x) : 0 ≤ d x := by dsimp only [d, dφ, dψ]; positivity
  have hm1_le :
      ‖hm1.toLp g1‖ ≤ 65 * (4 * S * D) * MQ ^ 3 * S / L * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
    have hb := norm_toLp_dual_le_mul_five_six hm1 hP_m hQ_m hQ_m hQ_m hd_m (c := 20 + 45 * |β|)
      (by positivity) (ae_of_all _ fun x ↦ by
        have hg1_nn : 0 ≤ g1 x := by
          dsimp only [g1]; have := hP_nn x; have := hQ_nn x; have := hd_nn x; positivity
        rw [abs_of_nonneg hg1_nn, abs_of_nonneg (hP_nn x), abs_of_nonneg (hQ_nn x),
          abs_of_nonneg (hd_nn x)]
        exact (by dsimp only [g1]; ring :
          g1 x = (20 + 45 * |β|) * P x * Q x * Q x * Q x * d x).le)
    have hMQ_nn : 0 ≤ MQ := by
      have := ENNReal.toReal_nonneg.trans hv_n; dsimp only [MQ]; positivity
    have hcoeff : (20 + 45 * |β|) * B ≤ 65 * (D / L) := by
      have := mul_le_mul_of_nonneg_left hB_log (by norm_num : (0 : ℝ) ≤ 20)
      have := mul_le_mul_of_nonneg_left hβB_log (by norm_num : (0 : ℝ) ≤ 45); linarith
    calc ‖hm1.toLp g1‖
        ≤ (20 + 45 * |β|) * (eLpNorm P 6 volume).toReal * (eLpNorm Q 6 volume).toReal *
            (eLpNorm Q 6 volume).toReal * (eLpNorm Q 6 volume).toReal *
            (eLpNorm d 6 volume).toReal := hb
      _ ≤ (20 + 45 * |β|) * (4 * S * B) * MQ * MQ * MQ *
            (S * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖)) := by gcongr
      _ = ((20 + 45 * |β|) * B) * (4 * S) * MQ ^ 3 * S * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by ring
      _ ≤ (65 * (D / L)) * (4 * S) * MQ ^ 3 * S * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by gcongr
      _ = 65 * (4 * S * D) * MQ ^ 3 * S / L * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by ring
  have h32_bd {kc : ℝ} (hkc : 0 ≤ kc) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
      (hf_nn : ∀ x, 0 ≤ f x) (hf_m : MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) volume) {Bf : ℝ}
      (hf_n : (eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal ≤ Bf)
      {w₁ w₂ : DotH1} (hw_le : ‖w₁ - w₂‖ ≤ ‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖)
      (hmw : MemLp (fun x ↦ kc * |β| * (f x * |embVal w₁ x - embVal w₂ x|))
        (Sobolev.sobolevDualExp 3) volume) :
      ‖hmw.toLp _‖ ≤ kc * S * (|β| * Bf) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
    have hdw : MemLp (fun x ↦ |embVal w₁ x - embVal w₂ x|) 6 volume :=
      ((memLp_embVal w₁).sub (memLp_embVal w₂)).norm.ae_eq
        (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
    have hb := norm_toLp_dual_le_mul_three_halves_six hmw hf_m hdw (c := kc * |β|) (by positivity)
      (ae_of_all _ fun x ↦ by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (hf_nn x) (abs_nonneg _))),
          abs_of_nonneg (hf_nn x), abs_abs]; exact le_of_eq (by ring))
    have hBf := ENNReal.toReal_nonneg.trans hf_n
    exact (hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hf_n (by positivity))
      (eLpNorm_six_abs_sub_le w₁ w₂) ENNReal.toReal_nonneg (by positivity))).trans
      ((by ring : kc * |β| * Bf * (S * ‖w₁ - w₂‖) = kc * S * (|β| * Bf) * ‖w₁ - w₂‖).trans_le
        (by gcongr))
  have hm2_le : ‖hm2.toLp g2‖ ≤ (2 * C₁ * S) / L * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
    have hβ_sqrt : |β| * Real.sqrt (deltaBeta β) = 1 / L := by
      rw [mul_comm, sqrt_deltaBeta_mul_abs_eq hβ]
    exact (h32_bd (by norm_num) (fun x ↦ mul_nonneg (hu_nn ht hβ x) (pow_nonneg (hv_nn ht hβ x) 3))
      huv3_m huv3_n (le_add_of_nonneg_right (norm_nonneg _)) hm2).trans_eq
      (by rw [show |β| * (C₁ * Real.sqrt (deltaBeta β)) =
          C₁ * (|β| * Real.sqrt (deltaBeta β)) by ring, hβ_sqrt]; ring)
  have hm3_le : ‖hm3.toLp g3‖ ≤ (24 * C₂ * S) / L * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
    refine (h32_bd (by norm_num) (fun x ↦ by positivity) hu2v2_m hu2v2_n
      (le_add_of_nonneg_left (norm_nonneg _)) hm3).trans ?_
    have hlog := abs_mul_deltaBeta_mul_rpow_log_le hβ
    have hnn : 0 ≤ ‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖ := by positivity
    calc 3 * S * (|β| * (C₂ * deltaBeta β * L ^ (2 / 3 : ℝ))) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖)
        = 3 * C₂ * S * (|β| * deltaBeta β * L ^ (2 / 3 : ℝ)) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by ring
      _ ≤ 3 * C₂ * S * (8 / L) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by gcongr
      _ = (24 * C₂ * S) / L * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by ring
  have hm12 := hm1.add hm2; have hm_all := hm12.add hm3
  have hpt_all : ∀ᵐ x ∂volume,
      |nCoupling β (u t β) (v t β) (embVal φ₁) (embVal ψ₁) x -
          nCoupling β (u t β) (v t β) (embVal φ₂) (embVal ψ₂) x| ≤ |g1 x + g2 x + g3 x| :=
    ae_of_all _ fun x ↦ by
      have hpt := abs_nCoupling_pt_diff_le (β := β) (u₁ := embVal φ₁ x) (u₂ := embVal φ₂ x)
        (v₁ := embVal ψ₁ x) (v₂ := embVal ψ₂ x) (hu_nn ht hβ x) (hv_nn ht hβ x)
      rw [abs_of_nonneg (show 0 ≤ g1 x + g2 x + g3 x from by
        have := hP_nn x; have := hQ_nn x; have := hd_nn x
        have := hu_nn ht hβ x; have := hv_nn ht hβ x
        dsimp only [g1, g2, g3, dφ, dψ]; positivity)]
      exact hpt.trans_eq (by dsimp only [g1, g2, g3, P, Q, d, dφ, dψ]; ring)
  have h12 := norm_toLp_dual_le_add hm12 hm1 hm2 (ae_of_all _ fun _ ↦ abs_add_le _ _)
  have hall := norm_toLp_dual_le_add hm_all hm12 hm3 (ae_of_all _ fun _ ↦ abs_add_le _ _)
  have hK_le : K / L * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) ≤ (K + 1) / L * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
    have : 0 ≤ ‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖ := by positivity
    gcongr; linarith
  exact ((norm_toLp_dual_le_of_mono hm hm_all hpt_all).trans
    (hall.trans (add_le_add h12 le_rfl))).trans
    (((add_le_add (add_le_add hm1_le hm2_le) hm3_le).trans_eq
      (by dsimp only [K]; ring)).trans hK_le)

/-- `(-Δ)⁻¹` difference norm bound from `L^{6/5}` difference norm. -/
theorem norm_rieszInv_sub_le {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm₁ : MemLp f₁ (Sobolev.sobolevDualExp 3) volume)
    (hm₂ : MemLp f₂ (Sobolev.sobolevDualExp 3) volume)
    (hm : MemLp (fun x ↦ f₁ x - f₂ x) (Sobolev.sobolevDualExp 3) volume) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    ‖rieszInv (hm₁.toLp f₁) - rieszInv (hm₂.toLp f₂)‖ ≤
      TauCeti.sharpSobolevConst 3 2 * ‖hm.toLp (fun x ↦ f₁ x - f₂ x)‖ := by
  let _ := fact_dual_ce
  have htoLp : hm₁.toLp f₁ - hm₂.toLp f₂ = hm.toLp (fun x ↦ f₁ x - f₂ x) := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub (hm₁.toLp f₁) (hm₂.toLp f₂), hm₁.coeFn_toLp, hm₂.coeFn_toLp,
      hm.coeFn_toLp] with x hxs hx1 hx2 hxm; rw [hxs, Pi.sub_apply, hx1, hx2, hxm]
  rw [← map_sub, htoLp]; exact norm_rieszInv_le _

/-- Unprojected Lipschitz contraction estimate for `(N1Star, N2Star)` in `\dot{H}^1(ℝ³)`. -/
theorem norm_N1Star_N2Star_sub_le (k : ℕ) (hk : 2 ≤ k) {D a b : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∀ {φ₁ ψ₁ φ₂ ψ₂ : DotH1},
        ‖φ₁‖ + ‖ψ₁‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖φ₂‖ + ‖ψ₂‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖N1Star k t β φ₁ ψ₁ - N1Star k t β φ₂ ψ₂‖ +
          ‖N2Star k t β φ₁ ψ₁ - N2Star k t β φ₂ ψ₂‖ ≤
          (C / |Real.log (deltaBeta β)|) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  obtain ⟨C₁a, hC1a, huv3_a⟩ := eLpNorm_U_V_cubed_le k hk ha hab
  obtain ⟨C₁b, hC1b, huv3_b⟩ := eLpNorm_U_cubed_V_le k hk ha hab
  obtain ⟨C₂, hC2, hu2v2⟩ := eLpNorm_U_sq_V_sq_le k hk ha hab
  obtain ⟨CN1, _, hbd1⟩ := norm_toLp_nCoupling_sub_le (u := fun _ _ ↦ U) (v := fun t β ↦ V k t β)
    hD ha (by positivity) (by positivity) hC1a.le hC2.le
    (fun _ _ ↦ U_nonneg) (fun ht hβ ↦ V_nonneg (k := k) ht.le hβ)
    (fun _ _ ↦ ⟨memLp_U, le_of_eq eLpNorm_six_U_toReal⟩)
    (fun ht hβ ↦ ⟨memLp_V (k := k) ht hβ, eLpNorm_six_V_toReal_le ht hβ⟩)
    (fun {β} hβ {t} ht ↦ ⟨memLp_U_V_cubed (ha.trans_le ht.1) hβ, huv3_a hβ ht⟩)
    (fun {β} hβ {t} ht ↦ ⟨memLp_U_sq_V_sq (ha.trans_le ht.1) hβ, hu2v2 hβ ht⟩)
  obtain ⟨CN2, _, hbd2⟩ := norm_toLp_nCoupling_sub_le (u := fun t β ↦ V k t β) (v := fun _ _ ↦ U)
    hD ha (by positivity) (by positivity) hC1b.le hC2.le
    (fun ht hβ ↦ V_nonneg (k := k) ht.le hβ) (fun _ _ ↦ U_nonneg)
    (fun ht hβ ↦ ⟨memLp_V (k := k) ht hβ, eLpNorm_six_V_toReal_le ht hβ⟩)
    (fun _ _ ↦ ⟨memLp_U, le_of_eq eLpNorm_six_U_toReal⟩)
    (fun {β} hβ {t} ht ↦ ⟨(memLp_U_cubed_V (ha.trans_le ht.1) hβ).ae_eq
        (ae_of_all _ fun _ ↦ by ring), by
      rw [show (fun x ↦ V k t β x * U x ^ 3) = fun x ↦ U x ^ 3 * V k t β x from
        funext fun _ ↦ mul_comm _ _]; exact huv3_b hβ ht⟩)
    (fun {β} hβ {t} ht ↦ ⟨(memLp_U_sq_V_sq (ha.trans_le ht.1) hβ).ae_eq
        (ae_of_all _ fun _ ↦ by ring), by
      rw [show (fun x ↦ V k t β x ^ 2 * U x ^ 2) = fun x ↦ U x ^ 2 * V k t β x ^ 2 from
        funext fun _ ↦ mul_comm _ _]; exact hu2v2 hβ ht⟩)
  refine ⟨S * (CN1 + CN2), by positivity, fun {β} hβ {t} htIcc {φ₁ ψ₁ φ₂ ψ₂} h₁ h₂ ↦ ?_⟩
  have ht : 0 < t := ha.trans_le htIcc.1
  have h1_sub : ‖N1Star k t β φ₁ ψ₁ - N1Star k t β φ₂ ψ₂‖ ≤
      (S * CN1 / |Real.log (deltaBeta β)|) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
    rw [N1Star_of_pos k ht hβ, N1Star_of_pos k ht hβ]
    have hm1 : MemLp (fun x ↦ N1 k t β φ₁ ψ₁ x - N1 k t β φ₂ ψ₂ x)
        (Sobolev.sobolevDualExp 3) volume :=
      (memLp_N1 (k := k) ht hβ φ₁ ψ₁).sub (memLp_N1 (k := k) ht hβ φ₂ ψ₂)
    exact (norm_rieszInv_sub_le _ _ hm1).trans
      ((mul_le_mul_of_nonneg_left (hbd1 hβ htIcc h₁ h₂ hm1) hS.le).trans_eq (by ring))
  have h2_sub : ‖N2Star k t β φ₁ ψ₁ - N2Star k t β φ₂ ψ₂‖ ≤
      (S * CN2 / |Real.log (deltaBeta β)|) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
    rw [N2Star_of_pos k ht hβ, N2Star_of_pos k ht hβ]
    have hm2 : MemLp (fun x ↦ N2 k t β φ₁ ψ₁ x - N2 k t β φ₂ ψ₂ x)
        (Sobolev.sobolevDualExp 3) volume :=
      (memLp_N2 (k := k) ht hβ φ₁ ψ₁).sub (memLp_N2 (k := k) ht hβ φ₂ ψ₂)
    exact (norm_rieszInv_sub_le _ _ hm2).trans ((mul_le_mul_of_nonneg_left
      ((hbd2 hβ htIcc (by linarith) (by linarith) hm2).trans_eq (by rw [add_comm ‖ψ₁ - ψ₂‖]))
      hS.le).trans_eq (by ring))
  exact (add_le_add h1_sub h2_sub).trans_eq (by ring)

/-- Lemma `\ref{L.linearCoupling}` contraction estimate (`arXiv:2411.07951`,
`\eqref{E.contraction}`, L1157–1167). -/
theorem lemma_linearCoupling_contraction (k : ℕ) (hk : 2 ≤ k) {D a b : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∀ {φ₁ ψ₁ φ₂ ψ₂ : DotH1},
        ‖φ₁‖ + ‖ψ₁‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖φ₂‖ + ‖ψ₂‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖(NPerpStar k t β φ₁ ψ₁).1 - (NPerpStar k t β φ₂ ψ₂).1‖ +
          ‖(NPerpStar k t β φ₁ ψ₁).2 - (NPerpStar k t β φ₂ ψ₂).2‖ ≤
          (C / |Real.log (deltaBeta β)|) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖) := by
  obtain ⟨C, hC, h⟩ := norm_N1Star_N2Star_sub_le k hk hD ha hab
  refine ⟨C, hC, fun {β} hβ {t} htIcc {φ₁ ψ₁ φ₂ ψ₂} h₁ h₂ ↦ ?_⟩
  have hproj : ‖(KktPerp k t β).starProjection (N2Star k t β φ₁ ψ₁) -
      (KktPerp k t β).starProjection (N2Star k t β φ₂ ψ₂)‖ ≤
      ‖N2Star k t β φ₁ ψ₁ - N2Star k t β φ₂ ψ₂‖ := by
    rw [← map_sub]; exact Submodule.norm_starProjection_apply_le (KktPerp k t β) _
  exact (add_le_add_right hproj _).trans (h hβ htIcc h₁ h₂)

/-- Lemma `\ref{L.linearCoupling}` ball-to-ball estimate (`arXiv:2411.07951`,
`\eqref{E.balltoball}`, L1157–1167). -/
theorem lemma_linearCoupling_ball (k : ℕ) (hk : 2 ≤ k) {D a b : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∀ {φ₀ ψ₀ : DotH1}, ‖φ₀‖ + ‖ψ₀‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖(NPerpStar k t β φ₀ ψ₀).1‖ + ‖(NPerpStar k t β φ₀ ψ₀).2‖ ≤
          (C / |Real.log (deltaBeta β)|) * (‖φ₀‖ + ‖ψ₀‖) := by
  obtain ⟨C, hC, h⟩ := lemma_linearCoupling_contraction k hk hD ha hab
  refine ⟨C, hC, fun {β} hβ {t} htIcc {φ₀ ψ₀} h₀ ↦ ?_⟩
  have h0_le : ‖(0 : DotH1)‖ + ‖(0 : DotH1)‖ ≤ D * deltaBeta β * (1 + |β|) := by
    simp only [norm_zero, add_zero]; have := deltaBeta_pos hβ; positivity
  simpa only [NPerpStar_zero, Prod.fst_zero, Prod.snd_zero, sub_zero] using h hβ htIcc h₀ h0_le

end Papers.arxiv_2411_07951
