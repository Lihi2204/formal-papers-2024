module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2410_00214.Params

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analysis of `W(x)` and Threshold Sequence `m_*(n)` for Theorem 2

Analytic properties of `W(x) = x + 2 \lambda \log x + (\lambda / x) \log(2\pi x)` and the
implicit threshold `m_*(x)` solving `W(m_*(x)) = R(x) = 4 \lambda \log x + 2 \lambda + 1` in
Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214`).

## Main declarations

- Derivatives and monotonicity: `lamWDeriv`, `hasDerivAt_lamW`, `lamWDeriv_lower_bound`,
  `one_lt_lamWDeriv`, `lamWDeriv2`, `hasDerivAt_lamWDeriv`, `lamWDeriv2_neg`,
  `strictAntiOn_lamWDeriv`, `strictMonoOn_lamW`, `lamWDeriv_le_one`.
- Limits and endpoint comparisons: `tendsto_lamW_div_id`, `tendsto_lamW_atTop`,
  `tendsto_lamWDeriv_atTop`, `lamW_one_lt_lamR_one`.
- Implicit solution `mStarReal` and `mStar`: `mStarReal_spec`, `mStarReal_eq`,
  `mStarReal_ge_one`, `mStar_spec`, `mStar_eq`, `mStar_ge_one`, `strictMonoOn_mStarReal`.
- Asymptotics and Appendix A lemmas: `tendsto_mStar_atTop`, `tendsto_mStar_div_log`,
  `lamW_mStar_sub_floor_bounds`, `tendsto_floor_mStar_div_log`, `tendsto_floor_mStar_atTop`,
  `isBigO_floor_mStar_log`, `isBigO_log_sub_div_four_lam`, `eventually_log_gt_linear_add`,
  `eventually_log_gt_linear_add_littleO`, `isBigO_mStar_sub_approx`,
  `tendsto_ceil_mStar_div_log`, `tendsto_ceil_mStar_atTop`, `isBigO_ceil_mStar_log`,
  `lamW_ceil_sub_mStar_ge`.

## Formalization Notes

- In `isomphasetr_arxivV2.tex` L3353–3355, the proof prose writes `\log(\pi^2) - 3/2` inside
  `W''(x)` whereas the true second derivative and numerical value `0.337877067 < 1` use
  `\log(2\pi) - 3/2`. `lamWDeriv2` uses the exact derivative `\log(2\pi)`.
-/

public section

namespace Papers.arxiv_2410_00214

open Filter Set
open scoped Asymptotics Topology

/-! ### Elementary Numerical & Logarithm Bounds -/

private theorem two_mul_pi_lt_exp_two : 2 * Real.pi < Real.exp 2 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

private theorem log_two_mul_pi_lt_two : Real.log (2 * Real.pi) < 2 := by
  calc
    Real.log (2 * Real.pi) < Real.log (Real.exp 2) :=
      Real.log_lt_log (mul_pos two_pos Real.pi_pos) two_mul_pi_lt_exp_two
    _ = 2 := Real.log_exp 2

private theorem two_mul_pi_mul_exp_neg_two_lt_one : 2 * Real.pi * Real.exp (-2) < 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]
  exact two_mul_pi_lt_exp_two

private theorem abs_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |Real.log (1 - t)| ≤ 2 * t := by
  have h1t_pos : 0 < 1 - t := by linarith
  rw [abs_of_nonpos (Real.log_nonpos h1t_pos.le (by linarith)), ← Real.log_inv]
  have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
  have hmul : ((1 - t)⁻¹ - 1) * (1 - t) = t := by field_simp [h1t_pos.ne']; ring
  have hnn : 0 ≤ (1 - t)⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ h1t_pos).mpr (by linarith))
  nlinarith

/-! ### Derivatives, Concavity, and Monotonicity of `W` -/

/-- First derivative `W'(x) = 1 + (\lambda / x)(2 + 1 / x - \log(2\pi x) / x)`. -/
@[expose] noncomputable def lamWDeriv (p q x : ℝ) : ℝ :=
  1 + (lam p q / x) * (2 + 1 / x - Real.log (2 * Real.pi * x) / x)

/-- Unfolding lemma for `lamWDeriv`. -/
theorem lamWDeriv_def (p q x : ℝ) :
    lamWDeriv p q x = 1 + (lam p q / x) * (2 + 1 / x - Real.log (2 * Real.pi * x) / x) := rfl

/-- `lamW p q` has derivative `lamWDeriv p q x` at every `x > 0`. -/
theorem hasDerivAt_lamW {p q x : ℝ} (hx : 0 < x) :
    HasDerivAt (lamW p q) (lamWDeriv p q x) x := by
  have hfun : lamW p q = fun y : ℝ ↦
      y + 2 * lam p q * Real.log y + (lam p q * y⁻¹) * Real.log (2 * Real.pi * y) := by
    ext y; rw [lamW_def, div_eq_mul_inv]
  rw [hfun]
  have h1 := hasDerivAt_id x
  have h2 := (Real.hasDerivAt_log hx.ne').const_mul (2 * lam p q)
  have h3a := (hasDerivAt_inv hx.ne').const_mul (lam p q)
  have h2pix : 2 * Real.pi * x ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx.ne'
  have h3b := ((hasDerivAt_id x).const_mul (2 * Real.pi)).log h2pix
  convert (h1.add h2).add (h3a.mul h3b) using 1
  · ext y; simp
  · simp only [id_eq]
    rw [lamWDeriv_def]
    field_simp [hx.ne', Real.pi_ne_zero]
    ring

/-- Lower bound `\label{Wprime}`: `W'(x) \ge 1 + (\lambda / x)(2 - 2\pi e^{-2})` for `x > 0`. -/
theorem lamWDeriv_lower_bound {p q x : ℝ} (hlam : 0 < lam p q) (hx : 0 < x) :
    1 + (lam p q / x) * (2 - 2 * Real.pi * Real.exp (-2)) ≤ lamWDeriv p q x := by
  have hpos : 0 < 2 * Real.pi * x * Real.exp (-2) :=
    mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hx) (Real.exp_pos (-2))
  have hlog := Real.log_le_sub_one_of_pos hpos
  have h2pix : 2 * Real.pi * x ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx.ne'
  rw [Real.log_mul h2pix (Real.exp_pos (-2)).ne', Real.log_exp] at hlog
  have hdiv : Real.log (2 * Real.pi * x) / x - 1 / x ≤ 2 * Real.pi * Real.exp (-2) := by
    rw [← sub_div, div_le_iff₀ hx]; linarith
  have hbr : 2 - 2 * Real.pi * Real.exp (-2) ≤ 2 + 1 / x - Real.log (2 * Real.pi * x) / x := by
    linarith
  rw [lamWDeriv_def]
  linarith [mul_le_mul_of_nonneg_left hbr (div_nonneg hlam.le hx.le)]

/-- Strict lower bound `1 < W'(x)` for `0 < \lambda` and `0 < x`. -/
theorem one_lt_lamWDeriv {p q x : ℝ} (hlam : 0 < lam p q) (hx : 0 < x) :
    1 < lamWDeriv p q x := by
  have hpos : 0 < (lam p q / x) * (2 - 2 * Real.pi * Real.exp (-2)) :=
    mul_pos (div_pos hlam hx) (by linarith [two_mul_pi_mul_exp_neg_two_lt_one])
  linarith [lamWDeriv_lower_bound hlam hx]

/-- Second derivative `W''(x) = (2\lambda / x^3)(\log x - x + \log(2\pi) - 3 / 2)`.
Note: source `isomphasetr_arxivV2.tex` L3353–3355 writes `\log(\pi^2)` in prose whereas the true
second derivative and numerical value `0.337877067 < 1` use `\log(2\pi)`. -/
@[expose] noncomputable def lamWDeriv2 (p q x : ℝ) : ℝ :=
  (2 * lam p q / x ^ 3) * (Real.log x - x + Real.log (2 * Real.pi) - 3 / 2)

/-- Unfolding lemma for `lamWDeriv2`. -/
theorem lamWDeriv2_def (p q x : ℝ) :
    lamWDeriv2 p q x =
      (2 * lam p q / x ^ 3) * (Real.log x - x + Real.log (2 * Real.pi) - 3 / 2) := rfl

/-- `lamWDeriv p q` has derivative `lamWDeriv2 p q x` at every `x > 0`. -/
theorem hasDerivAt_lamWDeriv {p q x : ℝ} (hx : 0 < x) :
    HasDerivAt (lamWDeriv p q) (lamWDeriv2 p q x) x := by
  have hfun : lamWDeriv p q = fun y : ℝ ↦
      1 + 2 * lam p q * y⁻¹ + lam p q * (y ^ 2)⁻¹ -
        lam p q * (Real.log (2 * Real.pi * y) * (y ^ 2)⁻¹) := by
    ext y; rw [lamWDeriv_def]; ring
  rw [hfun]
  have h1 := hasDerivAt_const x (1 : ℝ)
  have h2 := (hasDerivAt_inv hx.ne').const_mul (2 * lam p q)
  have hpow2 := (hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx.ne')
  have h2pix : 2 * Real.pi * x ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx.ne'
  have hlog := ((hasDerivAt_id x).const_mul (2 * Real.pi)).log h2pix
  convert ((h1.add h2).add (hpow2.const_mul (lam p q))).sub
    ((hlog.mul hpow2).const_mul (lam p q)) using 1
  · ext y; simp
  · simp only [id_eq, Pi.inv_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [lamWDeriv2_def, Real.log_mul (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx.ne']
    field_simp [hx.ne', Real.pi_ne_zero]
    ring

/-- Strict negativity `W''(x) < 0` for `0 < \lambda` and `0 < x`. -/
theorem lamWDeriv2_neg {p q x : ℝ} (hlam : 0 < lam p q) (hx : 0 < x) :
    lamWDeriv2 p q x < 0 := by
  have h1 : Real.log x - x ≤ -1 := by linarith [Real.log_le_sub_one_of_pos hx]
  have hneg : Real.log x - x + Real.log (2 * Real.pi) - 3 / 2 < 0 := by
    linarith [log_two_mul_pi_lt_two]
  rw [lamWDeriv2_def]
  exact mul_neg_of_pos_of_neg (div_pos (by linarith) (pow_pos hx 3)) hneg

/-- `W'(x)` is strictly antitone on `(0, \infty)`. -/
theorem strictAntiOn_lamWDeriv {p q : ℝ} (hlam : 0 < lam p q) :
    StrictAntiOn (lamWDeriv p q) (Set.Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0) (f' := lamWDeriv2 p q) ?_ ?_ ?_
  · exact fun x hx ↦ (hasDerivAt_lamWDeriv hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; exact fun x hx ↦ (hasDerivAt_lamWDeriv hx).hasDerivWithinAt
  · rw [interior_Ioi]; exact fun x hx ↦ lamWDeriv2_neg hlam hx

/-- `W(x)` is strictly monotone on `(0, \infty)`. -/
theorem strictMonoOn_lamW {p q : ℝ} (hlam : 0 < lam p q) :
    StrictMonoOn (lamW p q) (Set.Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0) (f' := lamWDeriv p q) ?_ ?_ ?_
  · exact fun x hx ↦ (hasDerivAt_lamW hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; exact fun x hx ↦ (hasDerivAt_lamW hx).hasDerivWithinAt
  · rw [interior_Ioi]; exact fun x hx ↦ by linarith [one_lt_lamWDeriv hlam hx]

/-- For `1 \le x`, `W'(x) \le W'(1)`. -/
theorem lamWDeriv_le_one {p q x : ℝ} (hlam : 0 < lam p q) (hx : 1 ≤ x) :
    lamWDeriv p q x ≤ lamWDeriv p q 1 :=
  (strictAntiOn_lamWDeriv hlam).antitoneOn (Set.mem_Ioi.mpr one_pos)
    (Set.mem_Ioi.mpr (by linarith)) hx

/-- For `1 < x`, `W'(x) < W'(1)`. -/
theorem lamWDeriv_lt_at_one {p q x : ℝ} (hlam : 0 < lam p q) (hx : 1 < x) :
    lamWDeriv p q x < lamWDeriv p q 1 :=
  strictAntiOn_lamWDeriv hlam (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by linarith)) hx

/-- Mean-value lower bound: `b - a < W(b) - W(a)` for `0 < a < b`. -/
theorem sub_lt_lamW_sub {p q a b : ℝ} (hlam : 0 < lam p q) (ha : 0 < a) (hab : a < b) :
    b - a < lamW p q b - lamW p q a := by
  have hcont : ContinuousOn (lamW p q) (Icc a b) :=
    fun y hy ↦ (hasDerivAt_lamW (lt_of_lt_of_le ha hy.1)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (lamW p q) (lamWDeriv p q) hab hcont
    fun y hy ↦ hasDerivAt_lamW (lt_trans ha hy.1)
  have hdiff : lamW p q b - lamW p q a = lamWDeriv p q ξ * (b - a) := by
    rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
  nlinarith [one_lt_lamWDeriv hlam (lt_trans ha hξ.1)]

/-- For `0 < a, b`, `|a - b| \le |W(a) - W(b)|`. -/
theorem abs_sub_le_abs_lamW_sub {p q a b : ℝ} (hlam : 0 < lam p q) (ha : 0 < a) (hb : 0 < b) :
    |a - b| ≤ |lamW p q a - lamW p q b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hlt := sub_lt_lamW_sub hlam ha hab
    rw [abs_sub_comm a b, abs_sub_comm (lamW p q a) (lamW p q b),
      abs_of_pos (sub_pos.mpr hab), abs_of_pos (by linarith)]
    exact hlt.le
  · simp
  · have hlt := sub_lt_lamW_sub hlam hb hba
    rw [abs_of_pos (sub_pos.mpr hba), abs_of_pos (by linarith)]
    exact hlt.le

/-! ### Limits and Value at `x = 1` -/

private theorem tendsto_log_two_mul_pi_mul_div_id :
    Tendsto (fun x : ℝ ↦ Real.log (2 * Real.pi * x) / x) atTop (𝓝 0) := by
  have hsum : Tendsto (fun x : ℝ ↦ Real.log (2 * Real.pi) / x + Real.log x / x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.log_mul (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx.ne', add_div]

/-- `W(x) / x \to 1` as `x \to \infty`. -/
theorem tendsto_lamW_div_id (p q : ℝ) :
    Tendsto (fun x : ℝ ↦ lamW p q x / x) atTop (𝓝 1) := by
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlim : Tendsto (fun x : ℝ ↦
      1 + 2 * lam p q * (Real.log x / x) +
        lam p q * (Real.log (2 * Real.pi * x) / x) * x⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hlog.const_mul (2 * lam p q))).add
      ((tendsto_log_two_mul_pi_mul_div_id.const_mul (lam p q)).mul tendsto_inv_atTop_zero)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [lamW_def]; field_simp [hx.ne']

/-- `W(x) \to \infty` as `x \to \infty`. -/
theorem tendsto_lamW_atTop (p q : ℝ) : Tendsto (lamW p q) atTop atTop := by
  refine ((tendsto_lamW_div_id p q).pos_mul_atTop zero_lt_one tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact div_mul_cancel₀ _ hx.ne'

/-- `W'(x) \to 1` as `x \to \infty`. -/
theorem tendsto_lamWDeriv_atTop (p q : ℝ) : Tendsto (lamWDeriv p q) atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦
      1 + (lam p q * x⁻¹) * (2 + x⁻¹ - Real.log (2 * Real.pi * x) / x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_atTop_zero.const_mul (lam p q)).mul
        (((tendsto_const_nhds (x := (2 : ℝ))).add tendsto_inv_atTop_zero).sub
          tendsto_log_two_mul_pi_mul_div_id))
  exact hlim.congr fun x ↦ by rw [lamWDeriv_def]; ring

/-- Value `W(1) = 1 + \lambda \log(2\pi)`. -/
theorem lamW_at_one (p q : ℝ) : lamW p q 1 = 1 + lam p q * Real.log (2 * Real.pi) := by
  rw [lamW_def]; simp

/-- Value `R(1) = 2\lambda + 1`. -/
theorem lamR_at_one (p q : ℝ) : lamR p q 1 = 2 * lam p q + 1 := by
  rw [lamR_def]; simp

/-- `W(1) < R(1)` whenever `0 < \lambda(p, q)`. -/
theorem lamW_one_lt_lamR_one {p q : ℝ} (hlam : 0 < lam p q) : lamW p q 1 < lamR p q 1 := by
  rw [lamW_at_one, lamR_at_one]
  nlinarith [log_two_mul_pi_lt_two]

/-! ### Implicit Threshold `mStarReal` and `mStar` -/

private theorem exists_lamW_eq_lamR {p q x : ℝ} (hlam : 0 < lam p q) (hx : 1 ≤ x) :
    ∃ y : ℝ, 1 ≤ y ∧ lamW p q y = lamR p q x := by
  have hR1_le : lamR p q 1 ≤ lamR p q x := by
    rw [lamR_at_one, lamR_def]; nlinarith [Real.log_nonneg hx]
  have hW1_lt : lamW p q 1 < lamR p q x := lt_of_lt_of_le (lamW_one_lt_lamR_one hlam) hR1_le
  obtain ⟨b, hbW, hb1⟩ :=
    (((tendsto_lamW_atTop p q).eventually_ge_atTop (lamR p q x)).and
      (eventually_ge_atTop (1 : ℝ))).exists
  have hcont : ContinuousOn (lamW p q) (Icc 1 b) :=
    fun y hy ↦ (hasDerivAt_lamW (by linarith [hy.1])).continuousAt.continuousWithinAt
  obtain ⟨y, hy, hyEq⟩ := intermediate_value_Icc hb1 hcont ⟨hW1_lt.le, hbW⟩
  exact ⟨y, hy.1, hyEq⟩

/-- Real-valued implicit threshold `m_*(x)` solving `W(m_*(x)) = R(x)` on `[1, \infty)`,
defaulting to `1` outside `0 < \lambda(p, q) \land 1 \le x`. -/
noncomputable def mStarReal (p q x : ℝ) : ℝ :=
  if h : 0 < lam p q ∧ 1 ≤ x then Classical.choose (exists_lamW_eq_lamR h.1 h.2) else 1

/-- Defining property of `mStarReal`: `1 \le m_*(x)` and `W(m_*(x)) = R(x)`. -/
theorem mStarReal_spec {p q x : ℝ} (hlam : 0 < lam p q) (hx : 1 ≤ x) :
    1 ≤ mStarReal p q x ∧ lamW p q (mStarReal p q x) = lamR p q x := by
  rw [mStarReal]
  split_ifs with h
  · exact Classical.choose_spec (exists_lamW_eq_lamR h.1 h.2)
  · exact absurd ⟨hlam, hx⟩ h

/-- Implicit equation `W(m_*(x)) = R(x)` for `0 < \lambda(p, q)` and `1 \le x`. -/
theorem mStarReal_eq {p q x : ℝ} (hlam : 0 < lam p q) (hx : 1 ≤ x) :
    lamW p q (mStarReal p q x) = lamR p q x :=
  (mStarReal_spec hlam hx).2

/-- Unconditional lower bound `1 \le mStarReal p q x`. -/
theorem mStarReal_ge_one (p q x : ℝ) : 1 ≤ mStarReal p q x := by
  by_cases h : 0 < lam p q ∧ 1 ≤ x
  · exact (mStarReal_spec h.1 h.2).1
  · simp [mStarReal, h]

/-- Strict lower bound `1 < mStarReal p q x` for `0 < \lambda(p, q)` and `1 \le x`. -/
theorem one_lt_mStarReal {p q x : ℝ} (hlam : 0 < lam p q) (hx : 1 ≤ x) :
    1 < mStarReal p q x := by
  refine lt_of_le_of_ne (mStarReal_ge_one p q x) fun h1 ↦ ?_
  have heq : lamW p q 1 = lamR p q x := h1 ▸ mStarReal_eq hlam hx
  have hR1 : lamR p q 1 ≤ lamR p q x := by
    rw [lamR_at_one, lamR_def]; nlinarith [Real.log_nonneg hx]
  linarith [lamW_one_lt_lamR_one hlam]

/-- Uniqueness characterization of `mStarReal p q x` on `(0, \infty)`. -/
theorem mStarReal_eq_iff {p q x y : ℝ} (hlam : 0 < lam p q) (hx : 1 ≤ x) (hy : 0 < y) :
    mStarReal p q x = y ↔ lamW p q y = lamR p q x := by
  refine ⟨fun h ↦ h ▸ mStarReal_eq hlam hx, fun heq ↦ ?_⟩
  exact (strictMonoOn_lamW hlam).injOn (Set.mem_Ioi.mpr (by linarith [mStarReal_ge_one p q x]))
    (Set.mem_Ioi.mpr hy) (by rw [mStarReal_eq hlam hx, heq])

/-- `mStarReal p q` is strictly monotone on `[1, \infty)`. -/
theorem strictMonoOn_mStarReal {p q : ℝ} (hlam : 0 < lam p q) :
    StrictMonoOn (mStarReal p q) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hR : lamR p q x < lamR p q y := by
    rw [lamR_def, lamR_def]
    nlinarith [Real.log_lt_log (by linarith [Set.mem_Ici.mp hx]) hxy]
  have hW : lamW p q (mStarReal p q x) < lamW p q (mStarReal p q y) := by
    rwa [mStarReal_eq hlam hx, mStarReal_eq hlam hy]
  exact ((strictMonoOn_lamW hlam).lt_iff_lt
    (Set.mem_Ioi.mpr (by linarith [mStarReal_ge_one p q x]))
    (Set.mem_Ioi.mpr (by linarith [mStarReal_ge_one p q y]))).mp hW

/-- Sequence `m_*(n) = mStarReal p q n` for `n : \mathbb{N}`. -/
@[expose] noncomputable def mStar (p q : ℝ) (n : ℕ) : ℝ := mStarReal p q n

/-- Unfolding lemma for `mStar`. -/
theorem mStar_def (p q : ℝ) (n : ℕ) : mStar p q n = mStarReal p q n := rfl

/-- Defining property of `mStar` for `n \ge 1`. -/
theorem mStar_spec {p q : ℝ} (hlam : 0 < lam p q) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ mStar p q n ∧ lamW p q (mStar p q n) = lamR p q n :=
  mStarReal_spec hlam (by exact_mod_cast hn)

/-- Implicit equation `W(m_*(n)) = R(n)` for `0 < \lambda(p, q)` and `n \ge 1`. -/
theorem mStar_eq {p q : ℝ} (hlam : 0 < lam p q) {n : ℕ} (hn : 1 ≤ n) :
    lamW p q (mStar p q n) = lamR p q n :=
  (mStar_spec hlam hn).2

/-- Unconditional lower bound `1 \le mStar p q n`. -/
theorem mStar_ge_one (p q : ℝ) (n : ℕ) : 1 ≤ mStar p q n := mStarReal_ge_one p q n

/-- Strict lower bound `1 < mStar p q n` for `0 < \lambda(p, q)` and `n \ge 1`. -/
theorem one_lt_mStar {p q : ℝ} (hlam : 0 < lam p q) {n : ℕ} (hn : 1 ≤ n) : 1 < mStar p q n :=
  one_lt_mStarReal hlam (by exact_mod_cast hn)

/-! ### Asymptotics of `m_*(n)` and Appendix A Lemmas -/

private theorem tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_lamR_atTop {p q : ℝ} (hlam : 0 < lam p q) :
    Tendsto (lamR p q) atTop atTop := by
  have hfun : lamR p q = fun x : ℝ ↦ (4 * lam p q) * Real.log x + (2 * lam p q + 1) := by
    ext x; rw [lamR_def]; ring
  rw [hfun]
  exact (Real.tendsto_log_atTop.const_mul_atTop (by linarith)).atTop_add tendsto_const_nhds

/-- `mStarReal p q x \to \infty` as `x \to \infty`. -/
theorem tendsto_mStarReal_atTop {p q : ℝ} (hlam : 0 < lam p q) :
    Tendsto (mStarReal p q) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set M' : ℝ := max M 1
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_lamR_atTop hlam)) (lamW p q M' + 1)
  refine ⟨max N 1, fun x hx ↦ ?_⟩
  have hW_lt : lamW p q M' < lamW p q (mStarReal p q x) := by
    rw [mStarReal_eq hlam (le_trans (le_max_right N 1) hx)]
    linarith [hN x (le_trans (le_max_left N 1) hx)]
  have hlt := ((strictMonoOn_lamW hlam).lt_iff_lt (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by linarith [mStarReal_ge_one p q x]))).mp hW_lt
  exact le_trans (le_max_left M 1) hlt.le

/-- `m_*(n) \to \infty` as `n \to \infty`. -/
theorem tendsto_mStar_atTop {p q : ℝ} (hlam : 0 < lam p q) :
    Tendsto (mStar p q) atTop atTop :=
  (tendsto_mStarReal_atTop hlam).comp tendsto_natCast_atTop_atTop

private theorem tendsto_mStar_sub_atTop {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ mStar p q n - C n / Real.log n) atTop atTop := by
  simpa [sub_eq_add_neg] using (tendsto_mStar_atTop hlam).atTop_add hC_div.neg

/-- Equation `\label{4lambda}`: `m_*(n) / \log n \to 4 \lambda` as `n \to \infty`. -/
theorem tendsto_mStar_div_log {p q : ℝ} (hlam : 0 < lam p q) :
    Tendsto (fun n : ℕ ↦ mStar p q n / Real.log n) atTop (𝓝 (4 * lam p q)) := by
  have hR_div : Tendsto (fun n : ℕ ↦ lamR p q n / Real.log n) atTop (𝓝 (4 * lam p q)) := by
    have hlim : Tendsto (fun n : ℕ ↦ 4 * lam p q + (2 * lam p q + 1) / Real.log n)
        atTop (𝓝 (4 * lam p q)) := by
      simpa using (tendsto_const_nhds (x := 4 * lam p q)).add
        (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
    refine hlim.congr' ?_
    filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hn
    rw [lamR_def]; field_simp [hn.ne']; ring
  have hW_div := (tendsto_lamW_div_id p q).comp (tendsto_mStar_atTop hlam)
  have hquot : Tendsto (fun n : ℕ ↦
      (lamR p q n / Real.log n) / (lamW p q (mStar p q n) / mStar p q n))
      atTop (𝓝 (4 * lam p q)) := by
    simpa [Pi.div_def] using hR_div.div hW_div one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hm_pos : 0 < mStar p q n := by linarith [mStar_ge_one p q n]
  have hR_pos : 0 < lamR p q n := by
    rw [lamR_def]
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  rw [mStar_eq hlam (by omega)]
  field_simp [hm_pos.ne', hR_pos.ne']

/-- Lemma `\label{applem}`: for `m(n) = \lfloor m_*(n) - C_n / \log n \rfloor`, eventually
`1 \le m(n)` and `C_n / \log n < W(m_*(n)) - W(m(n)) < W'(1) (1 + C_n / \log n)`. -/
theorem lamW_mStar_sub_floor_bounds {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.floor (mStar p q n - C n / Real.log n)
    ∀ᶠ n in atTop,
      1 ≤ m n ∧
      C n / Real.log n < lamW p q (mStar p q n) - lamW p q (m n) ∧
      lamW p q (mStar p q n) - lamW p q (m n) < lamWDeriv p q 1 * (1 + C n / Real.log n) := by
  intro m
  filter_upwards [(tendsto_mStar_sub_atTop hlam hC_div).eventually_ge_atTop 2,
    hC_top.eventually_gt_atTop 0, tendsto_log_nat_atTop.eventually_gt_atTop 0]
    with n hge2 hC_pos hlog_pos
  have hCD_pos : 0 < C n / Real.log n := div_pos hC_pos hlog_pos
  have hm_ge2 : 2 ≤ m n := Nat.le_floor hge2
  have hm_le : (m n : ℝ) ≤ mStar p q n - C n / Real.log n := Nat.floor_le (by linarith)
  have hm_lt : mStar p q n - C n / Real.log n < (m n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_lt_star : (m n : ℝ) < mStar p q n := by linarith
  have hm_pos : (0 : ℝ) < m n := by exact_mod_cast (by omega : 0 < m n)
  have hcont : ContinuousOn (lamW p q) (Icc (m n : ℝ) (mStar p q n)) :=
    fun y hy ↦ (hasDerivAt_lamW (lt_of_lt_of_le hm_pos hy.1)).continuousAt.continuousWithinAt
  obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (lamW p q) (lamWDeriv p q) hm_lt_star
    hcont fun y hy ↦ hasDerivAt_lamW (lt_trans hm_pos hy.1)
  have hW_eq : lamW p q (mStar p q n) - lamW p q (m n) =
      lamWDeriv p q η * (mStar p q n - (m n : ℝ)) := by
    rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hm_lt_star).ne']
  have hW'_gt1 : 1 < lamWDeriv p q η := one_lt_lamWDeriv hlam (lt_trans hm_pos hη.1)
  have hW'_lt1 : lamWDeriv p q η < lamWDeriv p q 1 :=
    lamWDeriv_lt_at_one hlam (lt_trans (by exact_mod_cast hm_ge2) hη.1)
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : C n / Real.log n ≤ mStar p q n - (m n : ℝ) := by linarith
    nlinarith [hW_eq]
  · nlinarith [hW_eq]

/-- `m(n) / \log n \to 4 \lambda` for `m(n) = \lfloor m_*(n) - C_n / \log n \rfloor`. -/
theorem tendsto_floor_mStar_div_log {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.floor (mStar p q n - C n / Real.log n)
    Tendsto (fun n ↦ (m n : ℝ) / Real.log n) atTop (𝓝 (4 * lam p q)) := by
  intro m
  have hCD : Tendsto (fun n ↦ (C n / Real.log n) / Real.log n) atTop (𝓝 0) :=
    hC_div.div_atTop tendsto_log_nat_atTop
  have hlo : Tendsto (fun n ↦
      mStar p q n / Real.log n - (C n / Real.log n) / Real.log n - 1 / Real.log n)
      atTop (𝓝 (4 * lam p q)) := by
    simpa using ((tendsto_mStar_div_log hlam).sub hCD).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_nat_atTop)
  have hhi : Tendsto (fun n ↦ mStar p q n / Real.log n - (C n / Real.log n) / Real.log n)
      atTop (𝓝 (4 * lam p q)) := by
    simpa using (tendsto_mStar_div_log hlam).sub hCD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [(tendsto_mStar_sub_atTop hlam hC_div).eventually_ge_atTop 0,
      tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hnn hlog_pos
    have hlt := Nat.lt_floor_add_one (mStar p q n - C n / Real.log n)
    rw [show mStar p q n / Real.log n - (C n / Real.log n) / Real.log n - 1 / Real.log n =
        (mStar p q n - C n / Real.log n - 1) / Real.log n by ring]
    exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  · filter_upwards [(tendsto_mStar_sub_atTop hlam hC_div).eventually_ge_atTop 0,
      tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hnn hlog_pos
    rw [show mStar p q n / Real.log n - (C n / Real.log n) / Real.log n =
        (mStar p q n - C n / Real.log n) / Real.log n by ring]
    exact div_le_div_of_nonneg_right (Nat.floor_le hnn) hlog_pos.le

/-- `(m(n) : \mathbb{R}) \to \infty` as `n \to \infty`. -/
theorem tendsto_floor_mStar_coe_atTop {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.floor (mStar p q n - C n / Real.log n)
    Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := by
  intro m
  refine ((tendsto_floor_mStar_div_log hlam hC_div).pos_mul_atTop (by linarith)
    tendsto_log_nat_atTop).congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ hn.ne'

/-- `m(n) \to \infty` as `n \to \infty`. -/
theorem tendsto_floor_mStar_atTop {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.floor (mStar p q n - C n / Real.log n)
    Tendsto m atTop atTop :=
  tendsto_natCast_atTop_iff.mp (tendsto_floor_mStar_coe_atTop hlam hC_div)

/-- `m(n) = O(\log n)` as `n \to \infty`. -/
theorem isBigO_floor_mStar_log {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.floor (mStar p q n - C n / Real.log n)
    (fun n ↦ (m n : ℝ)) =O[atTop] (fun n ↦ Real.log n) := by
  intro m
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ (4 * lam p q)
    (tendsto_floor_mStar_div_log hlam hC_div)
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hn h0
  exact absurd h0 hn.ne'

/-- Corollary `\label{coroA2}`: `\log n - m(n) / (4 \lambda) = O(\log m(n))`. -/
theorem isBigO_log_sub_div_four_lam {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.floor (mStar p q n - C n / Real.log n)
    (fun n : ℕ ↦ Real.log n - (m n : ℝ) / (4 * lam p q)) =O[atTop] (fun n ↦ Real.log (m n)) := by
  intro m
  have hm_coe_top := tendsto_floor_mStar_coe_atTop hlam hC_div
  have hlogm_top : Tendsto (fun n ↦ Real.log (m n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hm_coe_top
  have hlog2pi_div : Tendsto (fun n ↦ Real.log (2 * Real.pi * m n) / (m n : ℝ)) atTop (𝓝 0) :=
    tendsto_log_two_mul_pi_mul_div_id.comp hm_coe_top
  have htail_ev : ∀ᶠ n in atTop, |Real.log (2 * Real.pi * m n) / (m n : ℝ)| ≤ 1 :=
    (hlog2pi_div.eventually (Metric.ball_mem_nhds 0 one_pos)).mono fun n hn ↦ by
      simpa only [Real.dist_eq, sub_zero] using hn.le
  set K : ℝ := (2 * lamWDeriv p q 1 + (2 * lam p q + 1)) / (4 * lam p q) + 1 / 2 + 1 / 4
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [lamW_mStar_sub_floor_bounds hlam hC_top hC_div, hC_top.eventually_gt_atTop 0,
    tendsto_log_nat_atTop.eventually_gt_atTop 0, hC_div.eventually (gt_mem_nhds one_pos),
    htail_ev, hlogm_top.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with n hbounds hC_pos hlog_pos hC1 htail hlogm1 hn1
  have hm_pos : (0 : ℝ) < m n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hbounds.1)
  have hid : Real.log n - (m n : ℝ) / (4 * lam p q) =
      ((lamW p q (mStar p q n) - lamW p q (m n)) - (2 * lam p q + 1)) / (4 * lam p q) +
        (1 / 2) * Real.log (m n) + (1 / 4) * (Real.log (2 * Real.pi * m n) / (m n : ℝ)) := by
    rw [mStar_eq hlam hn1, lamR_def, lamW_def]; field_simp [hlam.ne', hm_pos.ne']; ring
  have hW'1_pos : 0 < lamWDeriv p q 1 := by linarith [one_lt_lamWDeriv hlam one_pos]
  have hWdiff_pos : 0 < lamW p q (mStar p q n) - lamW p q (m n) :=
    lt_trans (div_pos hC_pos hlog_pos) hbounds.2.1
  have hWdiff_bound : |lamW p q (mStar p q n) - lamW p q (m n)| ≤ 2 * lamWDeriv p q 1 := by
    rw [abs_of_pos hWdiff_pos]; nlinarith [hbounds.2.2]
  have hterm1 : |((lamW p q (mStar p q n) - lamW p q (m n)) - (2 * lam p q + 1)) /
      (4 * lam p q)| ≤ (2 * lamWDeriv p q 1 + (2 * lam p q + 1)) / (4 * lam p q) := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 4 * lam p q)]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    calc
      |(lamW p q (mStar p q n) - lamW p q (m n)) - (2 * lam p q + 1)|
          ≤ |lamW p q (mStar p q n) - lamW p q (m n)| + |2 * lam p q + 1| := abs_sub _ _
      _ ≤ 2 * lamWDeriv p q 1 + (2 * lam p q + 1) := by
        rw [abs_of_pos (by linarith : 0 < 2 * lam p q + 1)]
        linarith [hWdiff_bound]
  have hterm2 : |(1 / 2 : ℝ) * Real.log (m n)| ≤ (1 / 2) * Real.log (m n) := by
    rw [abs_of_nonneg (by positivity)]
  have hterm3 : |(1 / 4 : ℝ) * (Real.log (2 * Real.pi * m n) / (m n : ℝ))| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num)]; nlinarith [htail]
  have hlogm_pos : 0 < Real.log (m n) := by linarith [hlogm1]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogm_pos, hid]
  have hc1 : 0 ≤ (2 * lamWDeriv p q 1 + (2 * lam p q + 1)) / (4 * lam p q) := by positivity
  have hc1_mul : (2 * lamWDeriv p q 1 + (2 * lam p q + 1)) / (4 * lam p q) ≤
      ((2 * lamWDeriv p q 1 + (2 * lam p q + 1)) / (4 * lam p q)) * Real.log (m n) :=
    le_mul_of_one_le_right hc1 hlogm1
  calc
    |((lamW p q (mStar p q n) - lamW p q (m n)) - (2 * lam p q + 1)) / (4 * lam p q) +
        (1 / 2) * Real.log (m n) + (1 / 4) * (Real.log (2 * Real.pi * m n) / (m n : ℝ))|
        ≤ |((lamW p q (mStar p q n) - lamW p q (m n)) - (2 * lam p q + 1)) / (4 * lam p q) +
            (1 / 2) * Real.log (m n)| +
          |(1 / 4 : ℝ) * (Real.log (2 * Real.pi * m n) / (m n : ℝ))| := abs_add_le _ _
    _ ≤ |((lamW p q (mStar p q n) - lamW p q (m n)) - (2 * lam p q + 1)) / (4 * lam p q)| +
          |(1 / 2 : ℝ) * Real.log (m n)| +
          |(1 / 4 : ℝ) * (Real.log (2 * Real.pi * m n) / (m n : ℝ))| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (2 * lamWDeriv p q 1 + (2 * lam p q + 1)) / (4 * lam p q) +
          (1 / 2) * Real.log (m n) + 1 / 4 := by linarith [hterm1, hterm2, hterm3]
    _ ≤ K * Real.log (m n) := by dsimp [K]; linarith

private theorem eventually_log_gt_linear_add_explicit {p q : ℝ} (hlam : 0 < lam p q)
    {C : ℕ → ℝ} (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.floor (mStar p q n - C n / Real.log n)
    ∀ᶠ n in atTop,
      (m n : ℝ) / (4 * lam p q) + (1 / 2) * Real.log (m n) - 1 / 2 - 1 / (4 * lam p q) +
        Real.log (2 * Real.pi * m n) / (4 * (m n : ℝ)) < Real.log n := by
  intro m
  filter_upwards [lamW_mStar_sub_floor_bounds hlam hC_top hC_div, hC_top.eventually_gt_atTop 0,
    tendsto_log_nat_atTop.eventually_gt_atTop 0, eventually_ge_atTop 1]
    with n hbounds hC_pos hlog_pos hn1
  have hm_pos : (0 : ℝ) < m n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hbounds.1)
  have hlt : (m n : ℝ) + 2 * lam p q * Real.log (m n) +
      (lam p q / m n) * Real.log (2 * Real.pi * m n) - 2 * lam p q - 1 <
      4 * lam p q * Real.log n := by
    have h1 := hbounds.2.1
    rw [mStar_eq hlam hn1, lamR_def, lamW_def] at h1
    linarith [div_pos hC_pos hlog_pos]
  have hdiv := (div_lt_iff₀ (by linarith : (0 : ℝ) < 4 * lam p q)).mpr
    (by linarith : (m n : ℝ) + 2 * lam p q * Real.log (m n) +
      (lam p q / m n) * Real.log (2 * Real.pi * m n) - 2 * lam p q - 1 <
      Real.log n * (4 * lam p q))
  convert hdiv using 1
  field_simp [hlam.ne', hm_pos.ne']
  ring

/-- Sharpened Corollary `\label{coroA3}` (dropping the eventually positive `o(1)` term):
`\log n > m(n)/(4\lambda) + (1/2) \log m(n) - 1/2 - 1/(4\lambda)` eventually. -/
theorem eventually_log_gt_linear_add {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.floor (mStar p q n - C n / Real.log n)
    ∀ᶠ n in atTop,
      (m n : ℝ) / (4 * lam p q) + (1 / 2) * Real.log (m n) - 1 / 2 - 1 / (4 * lam p q) <
        Real.log n := by
  intro m
  filter_upwards [eventually_log_gt_linear_add_explicit hlam hC_top hC_div,
    lamW_mStar_sub_floor_bounds hlam hC_top hC_div] with n hlt hbounds
  have hm_ge1 : (1 : ℝ) ≤ m n := by exact_mod_cast hbounds.1
  have hlog2pim_pos : 0 < Real.log (2 * Real.pi * m n) :=
    Real.log_pos (by nlinarith [Real.pi_gt_three])
  have htail_pos : 0 < Real.log (2 * Real.pi * m n) / (4 * (m n : ℝ)) := by positivity
  linarith

/-- Literal Corollary `\label{coroA3}` with explicit `o(1)` remainder:
`\exists \mathrm{err} \to 0` such that eventually
`m(n)/(4\lambda) + (1/2) \log m(n) - 1/2 - 1/(4\lambda) + \mathrm{err}(n) < \log n`. -/
theorem eventually_log_gt_linear_add_littleO {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.floor (mStar p q n - C n / Real.log n)
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (m n : ℝ) / (4 * lam p q) + (1 / 2) * Real.log (m n) - 1 / 2 - 1 / (4 * lam p q) +
        err n < Real.log n := by
  intro m
  refine ⟨fun n ↦ Real.log (2 * Real.pi * m n) / (4 * (m n : ℝ)), ?_,
    eventually_log_gt_linear_add_explicit hlam hC_top hC_div⟩
  have hlim : Tendsto (fun n ↦ (1 / 4 : ℝ) * (Real.log (2 * Real.pi * m n) / (m n : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_log_two_mul_pi_mul_div_id.comp
      (tendsto_floor_mStar_coe_atTop hlam hC_div)).const_mul (1 / 4 : ℝ)
  exact hlim.congr fun n ↦ by ring

/-- Lemma `\label{mstarapprox}` (and `\label{mstarclaim1}`):
`m_*(n) - (R(n) - 2 \lambda \log R(n)) = O(\log\log n / \log n)` as `n \to \infty`. -/
theorem isBigO_mStar_sub_approx {p q : ℝ} (hlam : 0 < lam p q) :
    (fun n : ℕ ↦ mStar p q n - (lamR p q n - 2 * lam p q * Real.log (lamR p q n))) =O[atTop]
      (fun n ↦ Real.log (Real.log n) / Real.log n) := by
  have hloglog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_nat_atTop
  have hR_top : Tendsto (fun n : ℕ ↦ lamR p q n) atTop atTop :=
    (tendsto_lamR_atTop hlam).comp tendsto_natCast_atTop_atTop
  have hlogR_div : Tendsto (fun n : ℕ ↦ 2 * lam p q * Real.log (lamR p q n) / lamR p q n)
      atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hR_top).const_mul (2 * lam p q)
  set K : ℝ := Real.log (6 * lam p q + 1) + 1
  set C : ℝ := 2 * lam p q * K + (1 / 2) * (2 + K)
  have hK_pos : 0 < K := by
    have h6 : 0 ≤ Real.log (6 * lam p q + 1) := Real.log_nonneg (by linarith)
    dsimp [K]; linarith
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1, hloglog_top.eventually_ge_atTop 1,
    hR_top.eventually_ge_atTop 2, hlogR_div.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop 1] with n hlog1 hloglog1 hR2 hu_le hn1
  set R : ℝ := lamR p q n
  set mTilde : ℝ := R - 2 * lam p q * Real.log R
  set u : ℝ := 2 * lam p q * Real.log R / R
  have hR_pos : 0 < R := by linarith
  have hmTilde_eq : mTilde = R * (1 - u) := by dsimp [mTilde, u]; field_simp [hR_pos.ne']
  have hmTilde_ge_half : R / 2 ≤ mTilde := by rw [hmTilde_eq]; nlinarith
  have hmTilde_pos : 0 < mTilde := by linarith
  have hmTilde_le : mTilde ≤ R := by
    dsimp [mTilde]; nlinarith [Real.log_nonneg (by linarith : 1 ≤ R)]
  have hR_ge_4lam : 4 * lam p q * Real.log n ≤ R := by dsimp [R]; rw [lamR_def]; linarith
  have hR_le_mul : R ≤ (6 * lam p q + 1) * Real.log n := by dsimp [R]; rw [lamR_def]; nlinarith
  have hlogR_bound : Real.log R ≤ K * Real.log (Real.log n) := by
    have hlog_le := Real.log_le_log hR_pos hR_le_mul
    rw [Real.log_mul (by linarith) (by linarith)] at hlog_le
    dsimp [K]; nlinarith [Real.log_nonneg (by linarith : 1 ≤ 6 * lam p q + 1)]
  have hinv_R : 1 / R ≤ 1 / (4 * lam p q * Real.log n) :=
    one_div_le_one_div_of_le (by positivity) hR_ge_4lam
  have hterm1 : |2 * lam p q * Real.log (mTilde / R)| ≤
      2 * lam p q * K * (Real.log (Real.log n) / Real.log n) := by
    have hmTilde_div : mTilde / R = 1 - u := by rw [hmTilde_eq]; field_simp [hR_pos.ne']
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
      hR_pos.le
    rw [hmTilde_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * lam p q)]
    have h1 := abs_log_one_sub_le hu_nn hu_le
    have h2 : 2 * lam p q * (2 * u) = (8 * lam p q ^ 2 * Real.log R) * (1 / R) := by
      dsimp [u]; ring
    have h3 : (8 * lam p q ^ 2 * Real.log R) * (1 / R) ≤
        (8 * lam p q ^ 2 * (K * Real.log (Real.log n))) * (1 / (4 * lam p q * Real.log n)) := by
      gcongr
    have h4 : (8 * lam p q ^ 2 * (K * Real.log (Real.log n))) * (1 / (4 * lam p q * Real.log n)) =
        2 * lam p q * K * (Real.log (Real.log n) / Real.log n) := by
      field_simp [hlam.ne', (by linarith : Real.log n ≠ 0)]; ring
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * lam p q)]
  have hterm2 : |(lam p q / mTilde) * Real.log (2 * Real.pi * mTilde)| ≤
      (1 / 2) * (2 + K) * (Real.log (Real.log n) / Real.log n) := by
    have hlog_pos2 : 0 < Real.log (2 * Real.pi * mTilde) :=
      Real.log_pos (by nlinarith [Real.pi_gt_three])
    rw [abs_of_pos (by positivity)]
    have hlog_le2 : Real.log (2 * Real.pi * mTilde) ≤ Real.log (2 * Real.pi) + Real.log R := by
      rw [Real.log_mul (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmTilde_pos.ne']; gcongr
    have hlog_num : Real.log (2 * Real.pi * mTilde) ≤ (2 + K) * Real.log (Real.log n) := by
      nlinarith [log_two_mul_pi_lt_two]
    have hmTilde_inv : lam p q / mTilde ≤ 2 * lam p q / R := by
      rw [div_le_div_iff₀ hmTilde_pos hR_pos]; nlinarith
    have h1 : (lam p q / mTilde) * Real.log (2 * Real.pi * mTilde) ≤
        (2 * lam p q * (2 + K) * Real.log (Real.log n)) * (1 / R) := by
      calc
        (lam p q / mTilde) * Real.log (2 * Real.pi * mTilde)
            ≤ (2 * lam p q / R) * ((2 + K) * Real.log (Real.log n)) := by gcongr
        _ = (2 * lam p q * (2 + K) * Real.log (Real.log n)) * (1 / R) := by ring
    have h2 : (2 * lam p q * (2 + K) * Real.log (Real.log n)) * (1 / R) ≤
        (2 * lam p q * (2 + K) * Real.log (Real.log n)) * (1 / (4 * lam p q * Real.log n)) := by
      gcongr
    have h3 : (2 * lam p q * (2 + K) * Real.log (Real.log n)) * (1 / (4 * lam p q * Real.log n)) =
        (1 / 2) * (2 + K) * (Real.log (Real.log n) / Real.log n) := by
      field_simp [hlam.ne', (by linarith : Real.log n ≠ 0)]; ring
    linarith
  have hm_pos : 0 < mStar p q n := by linarith [mStar_ge_one p q n]
  have hm_diff_le := abs_sub_le_abs_lamW_sub hlam hm_pos hmTilde_pos
  rw [mStar_eq hlam hn1, abs_sub_comm R (lamW p q mTilde)] at hm_diff_le
  have hW_sub_R : lamW p q mTilde - R =
      2 * lam p q * Real.log (mTilde / R) +
        (lam p q / mTilde) * Real.log (2 * Real.pi * mTilde) := by
    rw [lamW_def, Real.log_div hmTilde_pos.ne' hR_pos.ne']; dsimp [mTilde]; ring
  have hdiv_pos : 0 < Real.log (Real.log n) / Real.log n :=
    div_pos (by linarith [hloglog1]) (by linarith [hlog1])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hdiv_pos]
  calc
    |mStar p q n - mTilde|
        ≤ |lamW p q mTilde - R| := hm_diff_le
    _ = |2 * lam p q * Real.log (mTilde / R) +
          (lam p q / mTilde) * Real.log (2 * Real.pi * mTilde)| := by rw [hW_sub_R]
    _ ≤ |2 * lam p q * Real.log (mTilde / R)| +
          |(lam p q / mTilde) * Real.log (2 * Real.pi * mTilde)| := abs_add_le _ _
    _ ≤ 2 * lam p q * K * (Real.log (Real.log n) / Real.log n) +
          (1 / 2) * (2 + K) * (Real.log (Real.log n) / Real.log n) := add_le_add hterm1 hterm2
    _ = C * (Real.log (Real.log n) / Real.log n) := by dsimp [C]; ring

/-! ### Ceiling Threshold Sequence `m_+(n)` Helpers -/

private theorem tendsto_mStar_add_atTop {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ mStar p q n + C n / Real.log n) atTop atTop :=
  (tendsto_mStar_atTop hlam).atTop_add hC_div

/-- `m(n) / \log n \to 4 \lambda` for `m(n) = \lceil m_*(n) + C_n / \log n \rceil`. -/
theorem tendsto_ceil_mStar_div_log {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.ceil (mStar p q n + C n / Real.log n)
    Tendsto (fun n ↦ (m n : ℝ) / Real.log n) atTop (𝓝 (4 * lam p q)) := by
  intro m
  have hCD : Tendsto (fun n ↦ (C n / Real.log n) / Real.log n) atTop (𝓝 0) :=
    hC_div.div_atTop tendsto_log_nat_atTop
  have hlo : Tendsto (fun n ↦ mStar p q n / Real.log n + (C n / Real.log n) / Real.log n)
      atTop (𝓝 (4 * lam p q)) := by
    simpa using (tendsto_mStar_div_log hlam).add hCD
  have hhi : Tendsto (fun n ↦
      mStar p q n / Real.log n + (C n / Real.log n) / Real.log n + 1 / Real.log n)
      atTop (𝓝 (4 * lam p q)) := by
    simpa using ((tendsto_mStar_div_log hlam).add hCD).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_nat_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hlog_pos
    rw [show mStar p q n / Real.log n + (C n / Real.log n) / Real.log n =
        (mStar p q n + C n / Real.log n) / Real.log n by ring]
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) hlog_pos.le
  · filter_upwards [(tendsto_mStar_add_atTop hlam hC_div).eventually_ge_atTop 0,
      tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hnn hlog_pos
    have hlt := Nat.ceil_lt_add_one hnn
    rw [show mStar p q n / Real.log n + (C n / Real.log n) / Real.log n + 1 / Real.log n =
        (mStar p q n + C n / Real.log n + 1) / Real.log n by ring]
    exact div_le_div_of_nonneg_right hlt.le hlog_pos.le

/-- `(m(n) : \mathbb{R}) \to \infty` for `m(n) = \lceil m_*(n) + C_n / \log n \rceil`. -/
theorem tendsto_ceil_mStar_coe_atTop {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.ceil (mStar p q n + C n / Real.log n)
    Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := by
  intro m
  refine ((tendsto_ceil_mStar_div_log hlam hC_div).pos_mul_atTop (by linarith)
    tendsto_log_nat_atTop).congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ hn.ne'

/-- `m(n) \to \infty` for `m(n) = \lceil m_*(n) + C_n / \log n \rceil`. -/
theorem tendsto_ceil_mStar_atTop {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.ceil (mStar p q n + C n / Real.log n)
    Tendsto m atTop atTop :=
  tendsto_natCast_atTop_iff.mp (tendsto_ceil_mStar_coe_atTop hlam hC_div)

/-- `m(n) = O(\log n)` for `m(n) = \lceil m_*(n) + C_n / \log n \rceil`. -/
theorem isBigO_ceil_mStar_log {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.ceil (mStar p q n + C n / Real.log n)
    (fun n ↦ (m n : ℝ)) =O[atTop] (fun n ↦ Real.log n) := by
  intro m
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ (4 * lam p q)
    (tendsto_ceil_mStar_div_log hlam hC_div)
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hn h0
  exact absurd h0 hn.ne'

/-- Lower bound on `W(m(n)) - W(m_*(n))` for `m(n) = \lceil m_*(n) + C_n / \log n \rceil` when
`C_n > 0` eventually. -/
theorem lamW_ceil_sub_mStar_ge {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_pos : ∀ᶠ n in atTop, 0 < C n) :
    let m : ℕ → ℕ := fun n ↦ Nat.ceil (mStar p q n + C n / Real.log n)
    ∀ᶠ n in atTop,
      1 ≤ m n ∧ C n / Real.log n ≤ lamW p q (m n) - lamW p q (mStar p q n) := by
  intro m
  filter_upwards [hC_pos, tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hCn hlog_pos
  have hCD_pos : 0 < C n / Real.log n := div_pos hCn hlog_pos
  have hmStar1 : 1 ≤ mStar p q n := mStar_ge_one p q n
  have hceil : mStar p q n + C n / Real.log n ≤ (m n : ℝ) := Nat.le_ceil _
  have hm_gt1 : (1 : ℝ) < m n := by linarith
  have hm_ge1 : 1 ≤ m n := by
    have : 0 < m n := by exact_mod_cast (lt_trans zero_lt_one hm_gt1)
    omega
  have hlt : mStar p q n < (m n : ℝ) := by linarith
  have hW_gt := sub_lt_lamW_sub hlam (by linarith) hlt
  exact ⟨hm_ge1, by linarith⟩

end Papers.arxiv_2410_00214
