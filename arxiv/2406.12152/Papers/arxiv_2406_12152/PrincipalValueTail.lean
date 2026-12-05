module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonatan Gomez, "On the Stieltjes
   Approximation Error to the Logarithmic Integral", arXiv:2406.12152 (v4),
   https://arxiv.org/abs/2406.12152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12152.Defs

import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Principal-Value Integral Representation, Positivity, and Vanishing Limit of the Stieltjes Error

This module establishes the exact integral representation, unconditional strict positivity, and
vanishing asymptotic limit of the discrete Stieltjes approximation error sequence
$\varepsilon_k = \mathrm{li}_*(e^k) - \mathrm{li}(e^k)$ ($k \ge 1$) of `arXiv:2406.12152v4`:

- **Exact principal-value and tail integral representation (`stieltjesSeqError_eq_integral`)**:
  combining the Laplace integral representation of the $k$-term asymptotic sum $\mathrm{li}_k(e^k)$
  with the symmetric Cauchy principal-value limit for $\mathrm{Ei}(k) = \mathrm{li}(e^k)$ around
  the singularity yields, for every $k \ge 1$,
  $$\varepsilon_k = \int_0^1 \frac{((1 + t) e^{-t})^k - ((1 - t) e^t)^k}{t}\,dt
    + \int_2^\infty \frac{(u e^{1 - u})^k}{u - 1}\,du.$$
- **Unconditional strict positivity (`stieltjesSeqError_pos`)**: on $(0, 1]$, the difference
  $((1 + t) e^{-t})^n - ((1 - t) e^t)^n$ is strictly positive and $O(t^3)$ near $t = 0$, while the
  tail integrand on $(2, \infty)$ is nonnegative, giving $0 < \varepsilon_n$ for every $n \ge 1$.
- **Vanishing limit at infinity (`tendsto_stieltjesSeqError_atTop_zero`)**: the quadratic
  exponential bound $(1 + t) e^{-t} \le e^{-t^2 / 4}$ on $[0, 1]$ and the exponential decay bound
  $u e^{1 - u} \le 2 e^{-u / 2} \le 8 / 9$ on $[2, \infty)$ imply $\lim_{k \to \infty}
  \varepsilon_k = 0$.

## Main declarations

- `stieltjesSeqError_eq_integral`: exact decomposition of $\varepsilon_k$ ($k \ge 1$) into a
  desingularized principal-value integral on $[0, 1]$ and an exponential tail integral on
  $(2, \infty)$.
- `stieltjesSeqError_pos`: strict positivity $0 < \varepsilon_n$ for all $n \ge 1$.
- `tendsto_stieltjesSeqError_atTop_zero`: limit $\lim_{k \to \infty} \varepsilon_k = 0$.

## Source correspondence

- `section2.tex`:
  `stieltjesSeqError_eq_integral`, `stieltjesSeqError_pos` ($0 < \varepsilon_n$ for all $n \ge 1$),
  and `tendsto_stieltjesSeqError_atTop_zero` ($\lim_{k \to \infty} \varepsilon_k = 0$, used in the
  telescoping proof of Theorem `\label{thm:varepsilon_n}`).
-/

public section

namespace Papers.arxiv_2406_12152

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### 1. Elementary exponential and power bounds on $[0, 1]$ and $(2, \infty)$ -/

private lemma one_add_mul_exp_neg_le_one (t : ℝ) : (1 + t) * exp (-t) ≤ 1 := by
  have h : 1 + t ≤ exp t := by linarith [add_one_le_exp t]
  calc (1 + t) * exp (-t)
    _ ≤ exp t * exp (-t) := mul_le_mul_of_nonneg_right h (exp_nonneg _)
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

private lemma one_add_mul_exp_neg_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (1 + t) * exp (-t) :=
  mul_nonneg (by linarith) (exp_nonneg _)

private lemma one_sub_mul_exp_nonneg {t : ℝ} (ht : t ≤ 1) : 0 ≤ (1 - t) * exp t :=
  mul_nonneg (sub_nonneg.mpr ht) (exp_nonneg _)

private lemma hasDerivAt_pv_diff_base (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 + x) * exp (-x) - (1 - x) * exp x)
      (t * (exp t - exp (-t))) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ exp (-x)) (-exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h3 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
  exact ((h1.mul h2).sub (h3.mul (hasDerivAt_exp t))).congr_deriv (by ring)

private lemma pv_diff_base_pos {t : ℝ} (ht : 0 < t) :
    (1 - t) * exp t < (1 + t) * exp (-t) := by
  let f : ℝ → ℝ := fun x ↦ (1 + x) * exp (-x) - (1 - x) * exp x
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hasDerivAt_pv_diff_base x).deriv]
    exact mul_pos hx (sub_pos.mpr (exp_lt_exp.mpr (by linarith [mem_Ioi.mp hx])))
  have h0 : f 0 < f t := hmono (le_refl 0) ht.le ht
  have hf0 : f 0 = 0 := by simp [f]
  linarith

private lemma exp_sub_exp_neg_le_nine_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    exp x - exp (-x) ≤ 9 * x := by
  have half_le : 1 / 2 ≤ exp (-(1 / 2 : ℝ)) := by
    linarith [add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : exp (x / 2) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right half_le (by positivity : 0 ≤ 2 * exp (1 / 2))
    have hprod : exp (-(1 / 2 : ℝ)) * (2 * exp (1 / 2)) = 2 := by
      calc exp (-(1 / 2 : ℝ)) * (2 * exp (1 / 2))
        _ = 2 * (exp (-(1 / 2 : ℝ)) * exp (1 / 2)) := by ring
        _ = 2 * exp (-(1 / 2 : ℝ) + 1 / 2) := by rw [← exp_add]
        _ = 2 := by rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by ring, exp_zero, mul_one]
    have hle12 : exp (x / 2) ≤ exp (1 / 2) := exp_le_exp.mpr (by linarith)
    linarith
  have hexp_le : exp x ≤ 4 := by
    have hsum : exp x = exp (x / 2) * exp (x / 2) := by
      rw [← exp_add]; ring_nf
    rw [hsum]
    nlinarith [exp_pos (x / 2)]
  have h1m_nonneg : 0 ≤ 1 - exp (-2 * x) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have h1m_le : 1 - exp (-2 * x) ≤ 2 * x := by
    linarith [add_one_le_exp (-2 * x)]
  have hfact : exp x - exp (-x) = exp x * (1 - exp (-2 * x)) := by
    rw [mul_sub, mul_one, ← exp_add]
    congr 2
    ring
  rw [hfact]
  nlinarith [exp_pos x]

private lemma pv_diff_base_le_three_mul_cube {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) * exp (-t) - (1 - t) * exp t ≤ 3 * t ^ 3 := by
  let g : ℝ → ℝ := fun x ↦ 3 * x ^ 3 - ((1 + x) * exp (-x) - (1 - x) * exp x)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (9 * x ^ 2 - x * (exp x - exp (-x))) x := by
    intro x
    have hpow : HasDerivAt (fun u : ℝ ↦ 3 * u ^ 3) (9 * x ^ 2) x :=
      (((hasDerivAt_id' x).pow 3).const_mul 3).congr_deriv (by push_cast; ring)
    exact hpow.sub (hasDerivAt_pv_diff_base x)
  have hmono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (Continuous.continuousOn (by fun_prop))
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hg_deriv x).deriv]
    have hbd := exp_sub_exp_neg_le_nine_mul hx.1.le hx.2.le
    nlinarith [hx.1]
  have hle : g 0 ≤ g t := hmono (left_mem_Icc.mpr zero_le_one) ⟨ht0, ht1⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  linarith

private lemma pow_succ_sub_pow_succ_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (m : ℕ) :
    a ^ (m + 1) - b ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * a ^ m * (a - b) := by
  have ha : 0 ≤ a := hb.trans hab
  have hsub : 0 ≤ a - b := sub_nonneg.mpr hab
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h1 : a * (a ^ (m + 1) - b ^ (m + 1)) ≤
        a * (((m + 1 : ℕ) : ℝ) * a ^ m * (a - b)) :=
      mul_le_mul_of_nonneg_left ih ha
    have h2 : b ^ (m + 1) * (a - b) ≤ a ^ (m + 1) * (a - b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hab (m + 1)) hsub
    have hid : a ^ (m + 2) - b ^ (m + 2) =
        a * (a ^ (m + 1) - b ^ (m + 1)) + b ^ (m + 1) * (a - b) := by ring
    have hrhs : a * (((m + 1 : ℕ) : ℝ) * a ^ m * (a - b)) + a ^ (m + 1) * (a - b) =
        ((m + 2 : ℕ) : ℝ) * a ^ (m + 1) * (a - b) := by
      push_cast
      ring
    linarith

private lemma pow_sub_pow_le_mul_sub {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    a ^ k - b ^ k ≤ (k : ℝ) * a ^ (k - 1) * (a - b) := by
  have h := pow_succ_sub_pow_succ_le hb hab (k - 1)
  rwa [Nat.sub_add_cancel hk] at h

private lemma one_add_mul_exp_neg_le_exp_neg_sq_div_four {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) * exp (-t) ≤ exp (-t ^ 2 / 4) := by
  let q : ℝ → ℝ := fun x ↦ (1 + x) * exp (-x + x ^ 2 / 4)
  have hq_deriv : ∀ x : ℝ, HasDerivAt q (-x * (1 - x) / 2 * exp (-x + x ^ 2 / 4)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 x := (hasDerivAt_id' x).const_add 1
    have h2 : HasDerivAt (fun u : ℝ ↦ -u + u ^ 2 / 4) (-1 + x / 2) x := by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 4) (2 * x / 4) x :=
        (((hasDerivAt_id' x).pow 2).div_const 4).congr_deriv (by push_cast; ring)
      exact ((hasDerivAt_neg x).add hp).congr_deriv (by ring)
    exact (h1.mul h2.exp).congr_deriv (by ring)
  have hanti : AntitoneOn q (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (Continuous.continuousOn (by fun_prop))
      (fun x _ ↦ (hq_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hq_deriv x).deriv]
    have hxp : 0 < exp (-x + x ^ 2 / 4) := exp_pos _
    have hquad : -x * (1 - x) / 2 ≤ 0 := by nlinarith [hx.1, hx.2]
    exact mul_nonpos_of_nonpos_of_nonneg hquad hxp.le
  have hle : q t ≤ q 0 := hanti (left_mem_Icc.mpr zero_le_one) ⟨ht0, ht1⟩ ht0
  have hq0 : q 0 = 1 := by simp [q]
  rw [hq0] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (exp_nonneg (-t ^ 2 / 4))
  have hlhs : q t * exp (-t ^ 2 / 4) = (1 + t) * exp (-t) := by
    dsimp [q]
    rw [mul_assoc, ← exp_add, show -t + t ^ 2 / 4 + -t ^ 2 / 4 = -t by ring]
  rw [hlhs, one_mul] at hmul
  exact hmul

private lemma pvInnerIntegrand_pos {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    0 < (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t := by
  have hlt := pv_diff_base_pos ht.1
  have hb := one_sub_mul_exp_nonneg ht.2
  have hpow : ((1 - t) * exp t) ^ k < ((1 + t) * exp (-t)) ^ k :=
    pow_lt_pow_left₀ hlt hb (by omega)
  exact div_pos (sub_pos.mpr hpow) ht.1

private lemma pvInnerIntegrand_le {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t ≤
      3 * (k : ℝ) * ((1 + t) * exp (-t)) ^ (k - 1) * t ^ 2 := by
  have hb := one_sub_mul_exp_nonneg ht.2
  have hab := (pv_diff_base_pos ht.1).le
  have ha := one_add_mul_exp_neg_nonneg ht.1.le
  have hpow := pow_sub_pow_le_mul_sub hb hab hk
  have hcube := pv_diff_base_le_three_mul_cube ht.1.le ht.2
  have hnum : ((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k ≤
      (k : ℝ) * ((1 + t) * exp (-t)) ^ (k - 1) * (3 * t ^ 3) :=
    hpow.trans (mul_le_mul_of_nonneg_left hcube (by positivity))
  rw [div_le_iff₀ ht.1]
  linarith [show (k : ℝ) * ((1 + t) * exp (-t)) ^ (k - 1) * (3 * t ^ 3) =
    3 * (k : ℝ) * ((1 + t) * exp (-t)) ^ (k - 1) * t ^ 2 * t by ring]

private lemma intervalIntegrable_pvInnerIntegrand {k : ℕ} (hk : 1 ≤ k) :
    IntervalIntegrable
      (fun t : ℝ ↦ (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrableOn_const (C := 3 * (k : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hpos := pvInnerIntegrand_pos hk ht
  rw [Real.norm_of_nonneg hpos.le]
  have hle := pvInnerIntegrand_le hk ht
  have ha1 : ((1 + t) * exp (-t)) ^ (k - 1) ≤ 1 :=
    pow_le_one₀ (one_add_mul_exp_neg_nonneg ht.1.le) (one_add_mul_exp_neg_le_one t)
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
  have hprod : ((1 + t) * exp (-t)) ^ (k - 1) * t ^ 2 ≤ 1 := by
    simpa only [mul_one] using mul_le_mul ha1 ht2 (sq_nonneg t) zero_le_one
  calc (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t
    _ ≤ 3 * (k : ℝ) * (((1 + t) * exp (-t)) ^ (k - 1) * t ^ 2) := by linarith
    _ ≤ 3 * (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 3 * (k : ℝ) := mul_one _

private lemma two_mul_exp_neg_one_le : 2 * exp (-1) ≤ 8 / 9 := by
  have hhalf : (3 : ℝ) / 2 ≤ exp (1 / 2) := by
    linarith [add_one_le_exp (1 / 2 : ℝ)]
  have hexp1 : (9 : ℝ) / 4 ≤ exp 1 := by
    have hsq : ((3 : ℝ) / 2) * ((3 : ℝ) / 2) ≤ exp (1 / 2) * exp (1 / 2) :=
      mul_le_mul hhalf hhalf (by norm_num) (exp_nonneg _)
    have heq : exp (1 / 2 : ℝ) * exp (1 / 2) = exp 1 := by
      rw [← exp_add]; norm_num
    linarith
  have hmul := mul_le_mul_of_nonneg_right hexp1 (exp_nonneg (-1))
  have hprod : exp (1 : ℝ) * exp (-1) = 1 := by rw [← exp_add]; simp
  linarith

private lemma mul_exp_one_sub_le (u : ℝ) :
    u * exp (1 - u) ≤ 2 * exp (-(1 / 2) * u) := by
  have h1 : u / 2 ≤ exp ((u - 2) / 2) := by
    linarith [add_one_le_exp ((u - 2) / 2)]
  have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * exp (1 - u))
  have hrhs : exp ((u - 2) / 2) * (2 * exp (1 - u)) = 2 * exp (-(1 / 2) * u) := by
    calc exp ((u - 2) / 2) * (2 * exp (1 - u))
      _ = 2 * (exp ((u - 2) / 2) * exp (1 - u)) := by ring
      _ = 2 * exp ((u - 2) / 2 + (1 - u)) := by rw [← exp_add]
      _ = 2 * exp (-(1 / 2) * u) := by congr 2; ring
  have hlhs : u / 2 * (2 * exp (1 - u)) = u * exp (1 - u) := by ring
  linarith

private lemma mul_exp_one_sub_le_eight_ninths {u : ℝ} (hu : 2 ≤ u) :
    u * exp (1 - u) ≤ 8 / 9 := by
  calc u * exp (1 - u)
    _ ≤ 2 * exp (-(1 / 2) * u) := mul_exp_one_sub_le u
    _ ≤ 2 * exp (-1) := by
      gcongr
      linarith
    _ ≤ 8 / 9 := two_mul_exp_neg_one_le

private lemma pvTailIntegrand_bounds {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : u ∈ Ioi (2 : ℝ)) :
    0 ≤ (u * exp (1 - u)) ^ k / (u - 1) ∧
      (u * exp (1 - u)) ^ k / (u - 1) ≤ (8 / 9 : ℝ) ^ (k - 1) * (2 * exp (-(1 / 2) * u)) := by
  have hu2 : 2 ≤ u := hu.le
  have hu_pos : 0 < u := by linarith [mem_Ioi.mp hu]
  have hu1 : 1 ≤ u - 1 := by linarith
  have hbase_nn : 0 ≤ u * exp (1 - u) := mul_nonneg hu_pos.le (exp_nonneg _)
  refine ⟨div_nonneg (pow_nonneg hbase_nn k) (by linarith), ?_⟩
  have hdiv : (u * exp (1 - u)) ^ k / (u - 1) ≤ (u * exp (1 - u)) ^ k :=
    div_le_self (pow_nonneg hbase_nn k) hu1
  have hsplit : (u * exp (1 - u)) ^ k = (u * exp (1 - u)) ^ (k - 1) * (u * exp (1 - u)) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hpow : (u * exp (1 - u)) ^ (k - 1) ≤ (8 / 9 : ℝ) ^ (k - 1) :=
    pow_le_pow_left₀ hbase_nn (mul_exp_one_sub_le_eight_ninths hu2) (k - 1)
  calc (u * exp (1 - u)) ^ k / (u - 1)
    _ ≤ (u * exp (1 - u)) ^ (k - 1) * (u * exp (1 - u)) := by linarith
    _ ≤ (8 / 9 : ℝ) ^ (k - 1) * (2 * exp (-(1 / 2) * u)) :=
      mul_le_mul hpow (mul_exp_one_sub_le u) hbase_nn (by positivity)

private lemma integrableOn_pvTailIntegrand {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun u : ℝ ↦ (u * exp (1 - u)) ^ k / (u - 1)) (Ioi 2) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ (8 / 9 : ℝ) ^ (k - 1) * (2 * exp (-(1 / 2) * u)))
      (Ioi 2) := by
    have h1 := ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 2).const_mul 2).const_mul
      ((8 / 9 : ℝ) ^ (k - 1))
    exact h1
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hb := pvTailIntegrand_bounds hk hu
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

/-! ### 2. Laplace integral and Cauchy principal-value decomposition -/

private lemma stieltjesSeqError_eq_logIntegralTrunc_sub {k : ℕ} (hk : 1 ≤ k) :
    stieltjesSeqError k = logIntegralTrunc k (exp (k : ℝ)) - cauchyExpIntegral (k : ℝ) := by
  rw [stieltjesSeqError_apply, stieltjesApproxError_def, stieltjesLogIntegral_exp_nat hk,
    pvLogIntegral_eq_cauchyExpIntegral_log, log_exp]

private lemma logIntegralTrunc_exp_eq_integral_Ioi {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun u : ℝ ↦ (∑ j ∈ Finset.range k, u ^ j) * exp ((k : ℝ) * (1 - u))) (Ioi 0) ∧
      logIntegralTrunc k (exp (k : ℝ)) =
        ∫ u in Ioi (0 : ℝ), (∑ j ∈ Finset.range k, u ^ j) * exp ((k : ℝ) * (1 - u)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let term : ℕ → ℝ → ℝ := fun j u ↦ exp (k : ℝ) * (u ^ j * exp (-((k : ℝ) * u)))
  have hterm_eq : ∀ j : ℕ, ∀ u : ℝ, term j u = u ^ j * exp ((k : ℝ) * (1 - u)) := by
    intro j u
    dsimp [term]
    calc exp (k : ℝ) * (u ^ j * exp (-((k : ℝ) * u)))
      _ = u ^ j * (exp (k : ℝ) * exp (-((k : ℝ) * u))) := by ring
      _ = u ^ j * exp ((k : ℝ) + -((k : ℝ) * u)) := by rw [← exp_add]
      _ = u ^ j * exp ((k : ℝ) * (1 - u)) := by congr 2; ring
  have hterm_int : ∀ j ∈ Finset.range k, Integrable (term j) (volume.restrict (Ioi 0)) := by
    intro j _
    exact (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi j hk_pos).const_mul (exp (k : ℝ))
  have hsum_eq : (fun u : ℝ ↦ (∑ j ∈ Finset.range k, u ^ j) * exp ((k : ℝ) * (1 - u))) =
      fun u : ℝ ↦ ∑ j ∈ Finset.range k, term j u := by
    ext u
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (hterm_eq j u).symm
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, hsum_eq]
    exact integrable_finsetSum (Finset.range k) hterm_int
  · rw [hsum_eq, integral_finsetSum (Finset.range k) hterm_int]
    have heval : ∀ j ∈ Finset.range k,
        (∫ u in Ioi (0 : ℝ), term j u) = exp (k : ℝ) * ((j.factorial : ℝ) / (k : ℝ) ^ (j + 1)) := by
      intro j _
      dsimp [term]
      rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi j hk_pos]
    rw [Finset.sum_congr rfl heval, ← Finset.mul_sum, logIntegralTrunc_def, log_exp]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, div_mul_div_comm, mul_comm (k : ℝ), mul_div_assoc]

private lemma integrableOn_neg_exp_div_Ioi_delta {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ -exp (-((k : ℝ) * t)) / t) (Ioi δ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdom : IntegrableOn (fun t : ℝ ↦ δ⁻¹ * exp (-(k : ℝ) * t)) (Ioi δ) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk_pos) δ).const_mul δ⁻¹
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : δ < t)
  have ht_pos : 0 < t := hδ.trans ht
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (exp_pos _), abs_of_pos ht_pos, neg_mul]
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ ht.le) (exp_nonneg _)

private lemma integral_Ioi_one_eq_Ioi_two (k : ℕ) :
    ∫ t in Ioi (1 : ℝ), -exp (-((k : ℝ) * t)) / t =
      ∫ u in Ioi (2 : ℝ), -exp ((k : ℝ) * (1 - u)) / (u - 1) := by
  have hA : MeasurableEmbedding (fun u : ℝ ↦ u + (-1)) :=
    (Homeomorph.addRight (-1 : ℝ)).isClosedEmbedding.measurableEmbedding
  have hmap := hA.setIntegral_map (μ := volume) (fun t : ℝ ↦ -exp (-((k : ℝ) * t)) / t) (Ioi 1)
  rw [map_add_right_eq_self] at hmap
  have hpre : (fun u : ℝ ↦ u + (-1)) ⁻¹' Ioi (1 : ℝ) = Ioi (2 : ℝ) := by
    ext u
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [hpre] at hmap
  rw [hmap]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [show u + -1 = u - 1 by ring]
  congr 3
  ring

private lemma integrableOn_neg_exp_div_Ioi_two {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun u : ℝ ↦ -exp ((k : ℝ) * (1 - u)) / (u - 1)) (Ioi 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdom : IntegrableOn (fun u : ℝ ↦ exp (k : ℝ) * exp (-(k : ℝ) * u)) (Ioi 2) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk_pos) 2).const_mul (exp (k : ℝ))
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 2 < u)
  have hu1 : 1 < u - 1 := by linarith
  have hu1_pos : 0 < u - 1 := zero_lt_one.trans hu1
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (exp_pos _), abs_of_pos hu1_pos]
  have hexp : exp ((k : ℝ) * (1 - u)) = exp (k : ℝ) * exp (-(k : ℝ) * u) := by
    rw [← exp_add]; congr 1; ring
  rw [hexp]
  exact div_le_self (by positivity) hu1.le

private lemma cauchyPV_scaled_eq {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∫ t in Ioi ((k : ℝ) * δ), -exp (-t) / t) + ∫ t in ((k : ℝ) * δ)..(k : ℝ), exp t / t =
      (∫ t in δ..1, (exp ((k : ℝ) * t) - exp (-((k : ℝ) * t))) / t) +
        ∫ u in Ioi (2 : ℝ), -exp ((k : ℝ) * (1 - u)) / (u - 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hpart1 : ∫ x in Ioi ((k : ℝ) * δ), -exp (-x) / x =
      (∫ t in δ..1, -exp (-((k : ℝ) * t)) / t) +
        ∫ u in Ioi (2 : ℝ), -exp ((k : ℝ) * (1 - u)) / (u - 1) := by
    rw [← integral_comp_mul_left_Ioi' (fun x : ℝ ↦ -exp (-x) / x) δ hk_pos, smul_eq_mul,
      ← integral_const_mul]
    have hcongr : ∫ t in Ioi δ, (k : ℝ) * (-exp (-((k : ℝ) * t)) / ((k : ℝ) * t)) =
        ∫ t in Ioi δ, -exp (-((k : ℝ) * t)) / t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      field_simp [hk_ne]
    rw [hcongr]
    have hint := integrableOn_neg_exp_div_Ioi_delta hk hδ0
    rw [← Ioc_union_Ioi_eq_Ioi hδ1.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hδ1.le)),
      ← intervalIntegral.integral_of_le hδ1.le, integral_Ioi_one_eq_Ioi_two k]
  have hpart2 : ∫ x in ((k : ℝ) * δ)..(k : ℝ), exp x / x =
      ∫ t in δ..1, exp ((k : ℝ) * t) / t := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_left (a := δ) (b := 1)
      (fun x : ℝ ↦ exp x / x) (k : ℝ)
    rw [mul_one, smul_eq_mul, ← intervalIntegral.integral_const_mul] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    field_simp [hk_ne]
  have hint_neg : IntervalIntegrable (fun t : ℝ ↦ -exp (-((k : ℝ) * t)) / t) volume δ 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hδ1.le]
    exact (Continuous.continuousOn (by fun_prop)).div continuousOn_id
      fun t ht ↦ (hδ0.trans_le ht.1).ne'
  have hint_pos : IntervalIntegrable (fun t : ℝ ↦ exp ((k : ℝ) * t) / t) volume δ 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hδ1.le]
    exact (Continuous.continuousOn (by fun_prop)).div continuousOn_id
      fun t ht ↦ (hδ0.trans_le ht.1).ne'
  rw [hpart1, hpart2, add_right_comm, ← intervalIntegral.integral_add hint_neg hint_pos]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

private lemma pv_inner_algebra (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (∑ j ∈ Finset.range k, (1 - t) ^ j) * exp ((k : ℝ) * t) +
        (∑ j ∈ Finset.range k, (1 + t) ^ j) * exp (-((k : ℝ) * t)) -
        (exp ((k : ℝ) * t) - exp (-((k : ℝ) * t))) / t =
      (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t := by
  have hm := geom_sum_mul (1 - t) k
  have hp := geom_sum_mul (1 + t) k
  have hm' : (∑ j ∈ Finset.range k, (1 - t) ^ j) * t = 1 - (1 - t) ^ k := by linarith
  have hp' : (∑ j ∈ Finset.range k, (1 + t) ^ j) * t = (1 + t) ^ k - 1 := by linarith
  have hexp_pos : ((1 - t) * exp t) ^ k = (1 - t) ^ k * exp ((k : ℝ) * t) := by
    rw [mul_pow, ← exp_nat_mul]
  have hexp_neg : ((1 + t) * exp (-t)) ^ k = (1 + t) ^ k * exp (-((k : ℝ) * t)) := by
    rw [mul_pow, ← exp_nat_mul, mul_neg]
  rw [hexp_pos, hexp_neg, eq_div_iff ht]
  calc ((∑ j ∈ Finset.range k, (1 - t) ^ j) * exp ((k : ℝ) * t) +
        (∑ j ∈ Finset.range k, (1 + t) ^ j) * exp (-((k : ℝ) * t)) -
        (exp ((k : ℝ) * t) - exp (-((k : ℝ) * t))) / t) * t
    _ = ((∑ j ∈ Finset.range k, (1 - t) ^ j) * t) * exp ((k : ℝ) * t) +
        ((∑ j ∈ Finset.range k, (1 + t) ^ j) * t) * exp (-((k : ℝ) * t)) -
        (exp ((k : ℝ) * t) - exp (-((k : ℝ) * t))) / t * t := by ring
    _ = (1 - (1 - t) ^ k) * exp ((k : ℝ) * t) +
        ((1 + t) ^ k - 1) * exp (-((k : ℝ) * t)) -
        (exp ((k : ℝ) * t) - exp (-((k : ℝ) * t))) := by
      rw [hm', hp', div_mul_cancel₀ _ ht]
    _ = (1 + t) ^ k * exp (-((k : ℝ) * t)) - (1 - t) ^ k * exp ((k : ℝ) * t) := by ring

private lemma pv_tail_algebra (k : ℕ) {u : ℝ} (hu : u ≠ 1) :
    (∑ j ∈ Finset.range k, u ^ j) * exp ((k : ℝ) * (1 - u)) -
        (-exp ((k : ℝ) * (1 - u)) / (u - 1)) =
      (u * exp (1 - u)) ^ k / (u - 1) := by
  have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have hg := geom_sum_mul u k
  have hexp : (u * exp (1 - u)) ^ k = u ^ k * exp ((k : ℝ) * (1 - u)) := by
    rw [mul_pow, ← exp_nat_mul]
  rw [hexp, eq_div_iff hne]
  calc ((∑ j ∈ Finset.range k, u ^ j) * exp ((k : ℝ) * (1 - u)) -
        (-exp ((k : ℝ) * (1 - u)) / (u - 1))) * (u - 1)
    _ = ((∑ j ∈ Finset.range k, u ^ j) * (u - 1)) * exp ((k : ℝ) * (1 - u)) +
        exp ((k : ℝ) * (1 - u)) / (u - 1) * (u - 1) := by ring
    _ = (u ^ k - 1) * exp ((k : ℝ) * (1 - u)) + exp ((k : ℝ) * (1 - u)) := by
      rw [hg, div_mul_cancel₀ _ hne]
    _ = u ^ k * exp ((k : ℝ) * (1 - u)) := by ring

private lemma tendsto_intervalIntegral_left_nhdsGT_zero {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hint : IntervalIntegrable f volume 0 b) :
    Tendsto (fun δ : ℝ ↦ ∫ t in δ..b, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..b, f t)) := by
  have hIcc : IntegrableOn f (uIcc 0 b) volume := by
    rw [uIcc_of_le hb.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hint).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hIcc
  have hsub : Ioo 0 b ⊆ uIcc 0 b := by rw [uIcc_of_le hb.le]; exact Ioo_subset_Icc_self
  have h1 := (hcont 0 left_mem_uIcc).mono_left (nhdsWithin_mono 0 hsub)
  exact h1.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hb))

/-- Exact integral representation of the $k$-th discrete Stieltjes approximation error ($k \ge 1$):
$$\varepsilon_k = \int_0^1 \frac{((1 + t) e^{-t})^k - ((1 - t) e^t)^k}{t}\,dt
  + \int_2^\infty \frac{(u e^{1 - u})^k}{u - 1}\,du.$$ -/
theorem stieltjesSeqError_eq_integral {k : ℕ} (hk : 1 ≤ k) :
    stieltjesSeqError k =
      (∫ t in (0 : ℝ)..1, (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t) +
        ∫ u in Set.Ioi (2 : ℝ), (u * exp (1 - u)) ^ k / (u - 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let P : ℝ → ℝ := fun u ↦ (∑ j ∈ Finset.range k, u ^ j) * exp ((k : ℝ) * (1 - u))
  have hP_cont : Continuous P := by fun_prop
  obtain ⟨hP_int, htrunc⟩ := logIntegralTrunc_exp_eq_integral_Ioi hk
  let Cpv : ℝ → ℝ := fun ε ↦ (∫ t in Ioi ε, -exp (-t) / t) + ∫ t in ε..(k : ℝ), exp t / t
  have hmul_tendsto : Tendsto (fun δ : ℝ ↦ (k : ℝ) * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun δ : ℝ ↦ (k : ℝ) * δ) (𝓝 0) (𝓝 ((k : ℝ) * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) using mul_pos hk_pos hδ
  have hlim_lhs : Tendsto (fun δ : ℝ ↦ logIntegralTrunc k (exp (k : ℝ)) - Cpv ((k : ℝ) * δ))
      (𝓝[>] 0) (𝓝 (stieltjesSeqError k)) := by
    rw [stieltjesSeqError_eq_logIntegralTrunc_sub hk]
    exact tendsto_const_nhds.sub ((tendsto_cauchyPV_expIntegral hk_pos).comp hmul_tendsto)
  have hmid_zero : Tendsto (fun δ : ℝ ↦ ∫ u in (1 - δ)..(1 + δ), P u) (𝓝[>] 0) (𝓝 0) := by
    have hprim : Continuous (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, P u) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hP_cont.intervalIntegrable a b) 0
    have hdiff : Continuous (fun δ : ℝ ↦ (∫ u in (0 : ℝ)..(1 + δ), P u) -
        ∫ u in (0 : ℝ)..(1 - δ), P u) :=
      (hprim.comp (continuous_const.add continuous_id)).sub
        (hprim.comp (continuous_const.sub continuous_id))
    have h0 : Tendsto (fun δ : ℝ ↦ (∫ u in (0 : ℝ)..(1 + δ), P u) -
        ∫ u in (0 : ℝ)..(1 - δ), P u) (𝓝[>] 0) (𝓝 0) := by
      have ht := hdiff.tendsto 0
      simp only [add_zero, sub_zero, sub_self] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    refine h0.congr fun δ ↦ ?_
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hP_cont.intervalIntegrable (μ := volume) 0 (1 - δ))
      (hP_cont.intervalIntegrable (μ := volume) (1 - δ) (1 + δ))]
  have hinner_lim := tendsto_intervalIntegral_left_nhdsGT_zero zero_lt_one
    (intervalIntegrable_pvInnerIntegrand hk)
  have hlim_rhs : Tendsto
      (fun δ : ℝ ↦ (∫ u in (1 - δ)..(1 + δ), P u) +
        (∫ t in δ..1, (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t) +
        ∫ u in Ioi (2 : ℝ), (u * exp (1 - u)) ^ k / (u - 1))
      (𝓝[>] 0)
      (𝓝 ((∫ t in (0 : ℝ)..1, (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t) +
        ∫ u in Set.Ioi (2 : ℝ), (u * exp (1 - u)) ^ k / (u - 1))) := by
    simpa [zero_add] using (hmid_zero.add hinner_lim).add tendsto_const_nhds
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  have hP_split : logIntegralTrunc k (exp (k : ℝ)) =
      (∫ u in (0 : ℝ)..(1 - δ), P u) + (∫ u in (1 - δ)..(1 + δ), P u) +
        (∫ u in (1 + δ)..2, P u) + ∫ u in Ioi (2 : ℝ), P u := by
    rw [htrunc, ← Ioc_union_Ioi_eq_Ioi (zero_le_two : (0 : ℝ) ≤ 2),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hP_int.mono_set Ioc_subset_Ioi_self) (hP_int.mono_set (Ioi_subset_Ioi zero_le_two)),
      ← intervalIntegral.integral_of_le zero_le_two]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hP_cont.intervalIntegrable (μ := volume) 0 (1 - δ))
      (hP_cont.intervalIntegrable (μ := volume) (1 - δ) 2)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hP_cont.intervalIntegrable (μ := volume) (1 - δ) (1 + δ))
      (hP_cont.intervalIntegrable (μ := volume) (1 + δ) 2)
    linarith
  have hsub_left : ∫ u in (0 : ℝ)..(1 - δ), P u = ∫ t in δ..1, P (1 - t) := by
    have h := intervalIntegral.integral_comp_sub_left P (a := δ) (b := 1) 1
    rw [sub_self] at h
    exact h.symm
  have hsub_right : ∫ u in (1 + δ)..2, P u = ∫ t in δ..1, P (1 + t) := by
    have h := intervalIntegral.integral_comp_add_left P (a := δ) (b := 1) 1
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
    exact h.symm
  have hint_P1 : IntervalIntegrable (fun t : ℝ ↦ P (1 - t)) volume δ 1 :=
    (hP_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable δ 1
  have hint_P2 : IntervalIntegrable (fun t : ℝ ↦ P (1 + t)) volume δ 1 :=
    (hP_cont.comp (continuous_const.add continuous_id)).intervalIntegrable δ 1
  have hint_pv : IntervalIntegrable
      (fun t : ℝ ↦ (exp ((k : ℝ) * t) - exp (-((k : ℝ) * t))) / t) volume δ 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hδ.2.le]
    exact (Continuous.continuousOn (by fun_prop)).div continuousOn_id
      fun t ht ↦ (hδ.1.trans_le ht.1).ne'
  have hinner_eq : (∫ t in δ..1, P (1 - t)) + (∫ t in δ..1, P (1 + t)) -
      (∫ t in δ..1, (exp ((k : ℝ) * t) - exp (-((k : ℝ) * t))) / t) =
      ∫ t in δ..1, (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t := by
    rw [← intervalIntegral.integral_add hint_P1 hint_P2,
      ← intervalIntegral.integral_sub (hint_P1.add hint_P2) hint_pv]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hδ.2.le] at ht
    have ht_ne : t ≠ 0 := (hδ.1.trans_le ht.1).ne'
    dsimp [P]
    rw [show (1 : ℝ) - (1 - t) = t by ring, show (1 : ℝ) - (1 + t) = -t by ring, mul_neg]
    exact pv_inner_algebra k ht_ne
  have htail_eq : (∫ u in Ioi (2 : ℝ), P u) -
      (∫ u in Ioi (2 : ℝ), -exp ((k : ℝ) * (1 - u)) / (u - 1)) =
      ∫ u in Ioi (2 : ℝ), (u * exp (1 - u)) ^ k / (u - 1) := by
    rw [← integral_sub (hP_int.mono_set (Ioi_subset_Ioi zero_le_two))
      (integrableOn_neg_exp_div_Ioi_two hk)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 2 < u) ↦ ?_
    exact pv_tail_algebra k (by linarith)
  dsimp [Cpv]
  rw [hP_split, hsub_left, hsub_right, cauchyPV_scaled_eq hk hδ.1 hδ.2]
  linarith

/-! ### 3. Unconditional strict positivity and vanishing limit as $k \to \infty$ -/

/-- Strict positivity of the discrete Stieltjes approximation error: $0 < \varepsilon_n$ for every
$n \ge 1$. -/
theorem stieltjesSeqError_pos {n : ℕ} (hn : 1 ≤ n) : 0 < stieltjesSeqError n := by
  rw [stieltjesSeqError_eq_integral hn]
  have hinner : 0 < ∫ t in (0 : ℝ)..1,
      (((1 + t) * exp (-t)) ^ n - ((1 - t) * exp t) ^ n) / t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_pvInnerIntegrand hn)
      (fun t ht ↦ pvInnerIntegrand_pos hn (Ioo_subset_Ioc_self ht)) zero_lt_one
  have htail : 0 ≤ ∫ u in Set.Ioi (2 : ℝ), (u * exp (1 - u)) ^ n / (u - 1) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦ (pvTailIntegrand_bounds hn hu).1
  linarith

/-- Vanishing asymptotic limit of the discrete Stieltjes approximation error:
$\lim_{k \to \infty} \varepsilon_k = 0$. -/
theorem tendsto_stieltjesSeqError_atTop_zero :
    Filter.Tendsto stieltjesSeqError Filter.atTop (nhds 0) := by
  let B : ℕ → ℝ := fun k ↦
    12 * Gamma (3 / 2) * ((k : ℝ) / 8) ^ (-(1 / 2 : ℝ)) +
      (9 / 2 * exp (-1)) * (8 / 9 : ℝ) ^ k
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (k : ℝ) / 8) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
    have hrpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) / 8) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hdiv
    have hpow : Tendsto (fun k : ℕ ↦ (8 / 9 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [B] using
      ((hrpow.const_mul (12 * Gamma (3 / 2))).add (hpow.const_mul (9 / 2 * exp (-1))))
  refine squeeze_zero' ?_ ?_ hB_lim
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (stieltjesSeqError_pos hk).le
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk1 : 1 ≤ k := by omega
    rw [stieltjesSeqError_eq_integral hk1]
    let b : ℝ := ((k - 1 : ℕ) : ℝ) / 4
    have hb_pos : 0 < b := by
      dsimp [b]
      have hkm1 : 1 ≤ k - 1 := by omega
      positivity
    have hinner_le : (∫ t in (0 : ℝ)..1,
        (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t) ≤
        12 * Gamma (3 / 2) * ((k : ℝ) / 8) ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hdom_Ioi : IntegrableOn
          (fun t : ℝ ↦ 3 * (k : ℝ) * (t ^ (2 : ℝ) * exp (-b * t ^ (2 : ℝ)))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 2) zero_lt_two
          hb_pos).const_mul (3 * (k : ℝ))
      have hint_Ioc : IntegrableOn
          (fun t : ℝ ↦ (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegrable_pvInnerIntegrand hk1)
      have h1 : (∫ t in Ioc (0 : ℝ) 1,
          (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t) ≤
          ∫ t in Ioc (0 : ℝ) 1, 3 * (k : ℝ) * (t ^ (2 : ℝ) * exp (-b * t ^ (2 : ℝ))) := by
        refine setIntegral_mono_on hint_Ioc (hdom_Ioi.mono_set Ioc_subset_Ioi_self)
          measurableSet_Ioc fun t ht ↦ ?_
        have hle1 := pvInnerIntegrand_le hk1 ht
        have hq := one_add_mul_exp_neg_le_exp_neg_sq_div_four ht.1.le ht.2
        have hpow : ((1 + t) * exp (-t)) ^ (k - 1) ≤ exp (-b * t ^ (2 : ℝ)) := by
          calc ((1 + t) * exp (-t)) ^ (k - 1)
            _ ≤ (exp (-t ^ 2 / 4)) ^ (k - 1) :=
              pow_le_pow_left₀ (one_add_mul_exp_neg_nonneg ht.1.le) hq (k - 1)
            _ = exp (-b * t ^ (2 : ℝ)) := by
              rw [← exp_nat_mul, rpow_two]
              congr 1
              dsimp [b]
              ring
        have ht2 : t ^ 2 = t ^ (2 : ℝ) := (rpow_two t).symm
        calc (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t
          _ ≤ 3 * (k : ℝ) * (((1 + t) * exp (-t)) ^ (k - 1) * t ^ 2) := by linarith
          _ ≤ 3 * (k : ℝ) * (exp (-b * t ^ (2 : ℝ)) * t ^ (2 : ℝ)) := by
            rw [ht2]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (rpow_nonneg ht.1.le 2)) (by positivity)
          _ = 3 * (k : ℝ) * (t ^ (2 : ℝ) * exp (-b * t ^ (2 : ℝ))) := by ring
      have h2 : (∫ t in Ioc (0 : ℝ) 1,
          3 * (k : ℝ) * (t ^ (2 : ℝ) * exp (-b * t ^ (2 : ℝ)))) ≤
          ∫ t in Ioi (0 : ℝ), 3 * (k : ℝ) * (t ^ (2 : ℝ) * exp (-b * t ^ (2 : ℝ))) :=
        setIntegral_mono_set hdom_Ioi
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity)
          (Eventually.of_forall Ioc_subset_Ioi_self)
      have heval : ∫ t in Ioi (0 : ℝ),
          3 * (k : ℝ) * (t ^ (2 : ℝ) * exp (-b * t ^ (2 : ℝ))) =
          3 * (k : ℝ) * (b ^ (-(3 / 2 : ℝ)) * (1 / 2) * Gamma (3 / 2)) := by
        rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow zero_lt_two
          (by norm_num : (-1 : ℝ) < 2) hb_pos]
        norm_num
      have hk_le_8b : (k : ℝ) ≤ 8 * b := by
        dsimp [b]
        rw [Nat.cast_sub hk1, Nat.cast_one]
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hgam_pos : 0 < Gamma (3 / 2) := Gamma_pos_of_pos (by norm_num)
      have hb_rpow : b * b ^ (-(3 / 2 : ℝ)) = b ^ (-(1 / 2 : ℝ)) := by
        nth_rw 1 [← rpow_one b]
        rw [← rpow_add hb_pos]
        norm_num
      have hstep : 3 * (k : ℝ) * (b ^ (-(3 / 2 : ℝ)) * (1 / 2) * Gamma (3 / 2)) ≤
          12 * Gamma (3 / 2) * b ^ (-(1 / 2 : ℝ)) := by
        calc 3 * (k : ℝ) * (b ^ (-(3 / 2 : ℝ)) * (1 / 2) * Gamma (3 / 2))
          _ ≤ 3 * (8 * b) * (b ^ (-(3 / 2 : ℝ)) * (1 / 2) * Gamma (3 / 2)) := by
            gcongr
          _ = 12 * Gamma (3 / 2) * (b * b ^ (-(3 / 2 : ℝ))) := by ring
          _ = 12 * Gamma (3 / 2) * b ^ (-(1 / 2 : ℝ)) := by rw [hb_rpow]
      have hb_ge : (k : ℝ) / 8 ≤ b := by linarith
      have hrpow_le : b ^ (-(1 / 2 : ℝ)) ≤ ((k : ℝ) / 8) ^ (-(1 / 2 : ℝ)) :=
        rpow_le_rpow_of_nonpos (by positivity) hb_ge (by norm_num)
      have hfinal : 12 * Gamma (3 / 2) * b ^ (-(1 / 2 : ℝ)) ≤
          12 * Gamma (3 / 2) * ((k : ℝ) / 8) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      linarith
    have htail_le : (∫ u in Set.Ioi (2 : ℝ), (u * exp (1 - u)) ^ k / (u - 1)) ≤
        (9 / 2 * exp (-1)) * (8 / 9 : ℝ) ^ k := by
      have hdom : IntegrableOn
          (fun u : ℝ ↦ (8 / 9 : ℝ) ^ (k - 1) * (2 * exp (-(1 / 2) * u))) (Ioi 2) :=
        ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 2).const_mul 2).const_mul
          ((8 / 9 : ℝ) ^ (k - 1))
      have hmono : (∫ u in Set.Ioi (2 : ℝ), (u * exp (1 - u)) ^ k / (u - 1)) ≤
          ∫ u in Set.Ioi (2 : ℝ), (8 / 9 : ℝ) ^ (k - 1) * (2 * exp (-(1 / 2) * u)) :=
        setIntegral_mono_on (integrableOn_pvTailIntegrand hk1) hdom measurableSet_Ioi
          fun u hu ↦ (pvTailIntegrand_bounds hk1 hu).2
      have heval : (∫ u in Set.Ioi (2 : ℝ),
          (8 / 9 : ℝ) ^ (k - 1) * (2 * exp (-(1 / 2) * u))) =
          (9 / 2 * exp (-1)) * (8 / 9 : ℝ) ^ k := by
        have hrew : (fun u : ℝ ↦ (8 / 9 : ℝ) ^ (k - 1) * (2 * exp (-(1 / 2) * u))) =
            fun u : ℝ ↦ ((8 / 9 : ℝ) ^ (k - 1) * 2) * exp (-(1 / 2) * u) := by
          ext u; ring
        rw [hrew, integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 2]
        have hk_pow : (8 / 9 : ℝ) ^ k = (8 / 9 : ℝ) ^ (k - 1) * (8 / 9) := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        rw [hk_pow, show -(1 / 2 : ℝ) * 2 = -1 by norm_num]
        ring
      linarith
    dsimp [B]
    linarith

end Papers.arxiv_2406_12152
end
