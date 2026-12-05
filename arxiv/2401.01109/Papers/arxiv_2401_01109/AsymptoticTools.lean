module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Övgü Gürel Yılmaz, Sofiya Ostrovska, Mehmet
   Turan, "The impact of the limit $q$-Durrmeyer operator on continuous functions",
   arXiv:2401.01109, https://arxiv.org/abs/2401.01109. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import PaperLib.NumericalAnalysis.FiniteDifference.DividedDifference
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.ProjIcc

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial

/-!
# Asymptotic Tools for the Limit $q$-Durrmeyer Operator

This module establishes the three analytic pillars underlying the entire-function growth estimates
and sharpness theorems for the limit $q$-Durrmeyer operator in Yılmaz, Ostrovska, and Turan
(`arXiv:2401.01109`), proved under standard Lean axioms:

1. **Zeng--Zhang exponential growth bounds and shift asymptotics for $(-r; q)_\infty$**:
   positivity and monotonicity of $r \mapsto (-r; q)_\infty$ on $[0, \infty)$ for $q \in (0, 1)$,
   positivity and finite-prefix upper bounds for $(q; q)_\infty$, super-polynomial growth
   $r^d = o((-r; q)_\infty)$ as $r \to \infty$, the two-sided Zeng--Zhang estimate
   $C_1 \exp(\frac{\ln^2 r}{2 \ln(1/q)} + \frac{\ln r}{2}) \le (-r; q)_\infty \le
   C_2 \exp(\frac{\ln^2 r}{2 \ln(1/q)} + \frac{\ln r}{2})$ for $r \ge 1$, and the resulting shift
   ratio bounds comparing $(-q^\mu r; q)_\infty$ with $(-r; q)_\infty / r^\mu$ for large $r$.
2. **Cauchy contour integral representation and geometric-node decay for divided differences**:
   Lorentz's Cauchy circle integral formula
   $G[a_0; \dots; a_k] = \frac{1}{2\pi i} \oint_{|\zeta| = R}
   \frac{G(\zeta)\,d\zeta}{\prod_{j \in s} (\zeta - a_j)}$ for `FiniteDifference.dividedDiff`, the
   exponential decay estimate $|G[1; q; \dots; q^k]| \le C q^{\lambda k}$ for every
   $\lambda < (\ln R) / \ln(1/q)$ when $G$ is analytic on $\{z : |z| \le R\}$ ($R > 1$), and the
   bridge between `FiniteDifference.dividedDiff (Finset.range (k + 1))` and `Lagrange.dividedDiff`.
3. **Right-hand differentiability at $0$ and Peano's Taylor expansion on $[0, 1]$**:
   the right-hand $m$-fold differentiability predicate `IsRightDifferentiableAtZero m f` for
   $f \in C([0, 1], \mathbb{C})$, sufficient criteria from $C^m$ smoothness on $[0, \delta]$ and
   real or complex analyticity at $0$, and Peano's right-hand Taylor decomposition
   $f(x) = P(x) + S(x)$ with $\deg P \le m$, $S \in C([0, 1], \mathbb{C})$, and $S(x) = o(x^m)$
   as $x \to 0^+$ (hence $S(q^j) = o(q^{m j})$ as $j \to \infty$).

## Main declarations

* `Papers.arxiv_2401_01109.qPochhammerInf_neg_pos`,
  `Papers.arxiv_2401_01109.qPochhammerInf_neg_mono`,
  `Papers.arxiv_2401_01109.qPochhammer_le_qPochhammerInf_self`,
  `Papers.arxiv_2401_01109.qPochhammerInf_self_pos`: positivity and monotonicity of
  `(-r; q)_∞` and `(q; q)_∞` for `0 < q < 1`.
* `Papers.arxiv_2401_01109.isLittleO_rpow_qPochhammerInf_neg`: super-polynomial growth
  `r ^ d = o((-r; q)_∞)` as `r → ∞`.
* `Papers.arxiv_2401_01109.exists_qPochhammerInf_neg_exp_bounds`,
  `Papers.arxiv_2401_01109.exists_qPochhammerInf_neg_mul_rpow_bounds`: Zeng--Zhang two-sided
  exponential growth bounds for `(-r; q)_∞` and shift asymptotics for `(-q ^ μ * r; q)_∞`.
* `Papers.arxiv_2401_01109.dividedDiff_eq_circleIntegral`,
  `Papers.arxiv_2401_01109.exists_norm_dividedDiff_qPow_le`,
  `Papers.arxiv_2401_01109.dividedDiff_range_eq_lagrangeDividedDiff`: Cauchy circle integral
  formula, geometric-node divided-difference decay bound, and bridge to `Lagrange.dividedDiff`.
* `Papers.arxiv_2401_01109.IsRightDifferentiableAtZero`,
  `Papers.arxiv_2401_01109.isRightDifferentiableAtZero_of_contDiffOn`,
  `Papers.arxiv_2401_01109.isRightDifferentiableAtZero_of_analyticAt_real`,
  `Papers.arxiv_2401_01109.isRightDifferentiableAtZero_of_analyticAt_complex`,
  `Papers.arxiv_2401_01109.exists_poly_add_isLittleO_of_isRightDifferentiableAtZero`,
  `Papers.arxiv_2401_01109.isLittleO_qPow_of_isLittleO_IccExtend`: right-hand $m$-fold
  differentiability at $0$ and Peano's right-hand Taylor expansion on $[0, 1]$.

## Source correspondence

* `arXiv:2401.01109` (`main.tex`):
  - Section 3, `\label{growdivi}` (Cauchy integral representation and geometric-node contour
    estimate): `dividedDiff_eq_circleIntegral`, `exists_norm_dividedDiff_qPow_le`,
    `dividedDiff_range_eq_lagrangeDividedDiff`.
  - Section 4, `\label{zz2}` and Zeng--Zhang [17, (2.6)] growth estimate:
    `qPochhammerInf_neg_pos`, `qPochhammerInf_neg_mono`, `qPochhammer_le_qPochhammerInf_self`,
    `qPochhammerInf_self_pos`, `isLittleO_rpow_qPochhammerInf_neg`,
    `exists_qPochhammerInf_neg_exp_bounds`, `exists_qPochhammerInf_neg_mul_rpow_bounds`.
  - Section 2 and Section 4, `\label{teoestinf1}` (right-hand differentiability at `0` and Peano
    Taylor decomposition): `IsRightDifferentiableAtZero`,
    `isRightDifferentiableAtZero_of_contDiffOn`,
    `isRightDifferentiableAtZero_of_analyticAt_real`,
    `isRightDifferentiableAtZero_of_analyticAt_complex`,
    `exists_poly_add_isLittleO_of_isRightDifferentiableAtZero`,
    `isLittleO_qPow_of_isLittleO_IccExtend`.
-/

@[expose] public section

namespace Papers.arxiv_2401_01109

open scoped Topology ContDiff

/-! ### 1. Zeng--Zhang growth bounds and shift asymptotics for `(-r; q)_∞` -/

section QPochhammerAsymptotics

private lemma norm_lt_one_of_pos_of_lt_one {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) : ‖q‖ < 1 := by
  rwa [Real.norm_of_nonneg hq₀.le]

private lemma one_le_qPochhammer_neg {q : ℝ} (hq₀ : 0 < q) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    1 ≤ TauCeti.qPochhammer (-r) q n := by
  rw [TauCeti.qPochhammer_def]
  exact Finset.one_le_prod₀ fun k _ ↦ by linarith [mul_nonneg hr (pow_nonneg hq₀.le k)]

/-- For `0 < q < 1` and `0 ≤ r`, the infinite $q$-Pochhammer symbol `(-r; q)_∞` is at least `1`. -/
theorem one_le_qPochhammerInf_neg {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ TauCeti.qPochhammerInf (-r) q :=
  ge_of_tendsto' (TauCeti.tendsto_qPochhammer (norm_lt_one_of_pos_of_lt_one hq₀ hq₁) (-r))
    (one_le_qPochhammer_neg hq₀ hr)

/-- For `0 < q < 1` and `0 ≤ r`, the infinite $q$-Pochhammer symbol `(-r; q)_∞` is strictly
positive. -/
theorem qPochhammerInf_neg_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {r : ℝ} (hr : 0 ≤ r) :
    0 < TauCeti.qPochhammerInf (-r) q :=
  zero_lt_one.trans_le (one_le_qPochhammerInf_neg hq₀ hq₁ hr)

/-- For `0 < q < 1` and `0 ≤ r`, every finite prefix `(-r; q)_n` is bounded above by `(-r; q)_∞`. -/
theorem qPochhammer_neg_le_qPochhammerInf_neg {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {r : ℝ}
    (hr : 0 ≤ r) (n : ℕ) :
    TauCeti.qPochhammer (-r) q n ≤ TauCeti.qPochhammerInf (-r) q := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul (norm_lt_one_of_pos_of_lt_one hq₀ hq₁) (-r) n,
    neg_mul]
  exact le_mul_of_one_le_right (TauCeti.qPochhammer_pos (by linarith) hq₀.le hq₁.le n).le
    (one_le_qPochhammerInf_neg hq₀ hq₁ (mul_nonneg hr (pow_nonneg hq₀.le n)))

/-- Monotonicity of `r ↦ (-r; q)_∞` on `[0, ∞)` for `0 < q < 1`. -/
theorem qPochhammerInf_neg_mono {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    TauCeti.qPochhammerInf (-r₁) q ≤ TauCeti.qPochhammerInf (-r₂) q := by
  have hq : ‖q‖ < 1 := norm_lt_one_of_pos_of_lt_one hq₀ hq₁
  refine le_of_tendsto_of_tendsto'
    (TauCeti.tendsto_qPochhammer hq (-r₁)) (TauCeti.tendsto_qPochhammer hq (-r₂)) fun n ↦ ?_
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  exact Finset.prod_le_prod₀
    (fun k _ ↦ by linarith [mul_nonneg hr₁ (pow_nonneg hq₀.le k)])
    (fun k _ ↦ by linarith [mul_le_mul_of_nonneg_right hr (pow_nonneg hq₀.le k)])

private lemma qPochhammer_le_one_of_nonneg {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (n : ℕ) : TauCeti.qPochhammer a q n ≤ 1 := by
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_le_one₀ (fun k _ ↦ ?_)
    (fun k _ ↦ by linarith [mul_nonneg ha₀ (pow_nonneg hq₀.le k)])
  linarith [mul_le_mul ha₁.le (pow_le_one₀ hq₀.le hq₁.le) (pow_nonneg hq₀.le k) zero_le_one]

private lemma qPochhammerInf_le_one_of_nonneg {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) : TauCeti.qPochhammerInf a q ≤ 1 :=
  le_of_tendsto' (TauCeti.tendsto_qPochhammer (norm_lt_one_of_pos_of_lt_one hq₀ hq₁) a)
    (qPochhammer_le_one_of_nonneg hq₀ hq₁ ha₀ ha₁)

/-- For `0 < q < 1`, every finite $q$-Pochhammer symbol `(q; q)_n` is at most `1`. -/
theorem qPochhammer_self_le_one {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    TauCeti.qPochhammer q q n ≤ 1 :=
  qPochhammer_le_one_of_nonneg hq₀ hq₁ hq₀.le hq₁ n

/-- For `0 < q < 1` and every `n : ℕ`, the Euler product `(q; q)_∞` is bounded above by `(q; q)_n`.
-/
theorem qPochhammer_le_qPochhammerInf_self {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    TauCeti.qPochhammerInf q q ≤ TauCeti.qPochhammer q q n := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul (norm_lt_one_of_pos_of_lt_one hq₀ hq₁) q n]
  have hqn_lt : q * q ^ n < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_one₀ hq₀.le hq₁.le) hq₀.le).trans_lt (by linarith)
  exact mul_le_of_le_one_right (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).le
    (qPochhammerInf_le_one_of_nonneg hq₀ hq₁ (mul_nonneg hq₀.le (pow_nonneg hq₀.le n)) hqn_lt)

/-- For `0 < q < 1`, the Euler product `(q; q)_∞` is strictly positive. -/
theorem qPochhammerInf_self_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < TauCeti.qPochhammerInf q q := by
  have hq : ‖q‖ < 1 := norm_lt_one_of_pos_of_lt_one hq₀ hq₁
  exact (ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq q) fun m ↦
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le m).le).lt_of_ne'
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

/-- Super-polynomial growth of `(-r; q)_∞` for `0 < q < 1`: for every `d : ℝ`,
`r ^ d = o((-r; q)_∞)` as `r → ∞`. -/
theorem isLittleO_rpow_qPochhammerInf_neg {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (d : ℝ) :
    (fun r : ℝ ↦ r ^ d) =o[Filter.atTop] (fun r : ℝ ↦ TauCeti.qPochhammerInf (-r) q) := by
  obtain ⟨N, hN⟩ := exists_nat_gt d
  let c : ℝ := ∏ j ∈ Finset.range N, q ^ j
  have hc_pos : 0 < c := Finset.prod_pos fun j _ ↦ pow_pos hq₀ j
  have hbig : (fun r : ℝ ↦ r ^ (N : ℝ)) =O[Filter.atTop]
      (fun r : ℝ ↦ TauCeti.qPochhammerInf (-r) q) := by
    refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hr₀ : 0 ≤ r := zero_le_one.trans hr
    have hprod : c * r ^ N ≤ TauCeti.qPochhammer (-r) q N := by
      rw [TauCeti.qPochhammer_def]
      calc c * r ^ N
          = ∏ j ∈ Finset.range N, (r * q ^ j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_comm]
        _ ≤ ∏ j ∈ Finset.range N, (1 - (-r) * q ^ j) :=
            Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg hr₀ (pow_nonneg hq₀.le j))
              fun j _ ↦ by linarith
    have hle : c * r ^ (N : ℝ) ≤ TauCeti.qPochhammerInf (-r) q := by
      rw [Real.rpow_natCast]
      exact hprod.trans (qPochhammer_neg_le_qPochhammerInf_neg hq₀ hq₁ hr₀ N)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr₀ N),
      Real.norm_of_nonneg (qPochhammerInf_neg_pos hq₀ hq₁ hr₀).le]
    exact (le_inv_mul_iff₀ hc_pos).mpr hle
  have hsmall : (fun r : ℝ ↦ r ^ d) =o[Filter.atTop] (fun r : ℝ ↦ r ^ (N : ℝ)) := by
    refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr hzero
      exact absurd hzero (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) _).ne'
    · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hN)).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
      rw [← Real.rpow_sub (zero_lt_one.trans_le hr), neg_sub]
  exact hsmall.trans_isBigO hbig

private lemma sum_range_cast_real (k : ℕ) :
    ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Two-sided Zeng--Zhang exponential growth estimate for `(-r; q)_∞` (`0 < q < 1`): there exist
constants `C₁, C₂ > 0` such that for all `r ≥ 1`,
`C₁ * exp ((log r)^2 / (2 * log (1 / q)) + log r / 2) ≤ (-r; q)_∞` and
`(-r; q)_∞ ≤ C₂ * exp ((log r)^2 / (2 * log (1 / q)) + log r / 2)`. -/
theorem exists_qPochhammerInf_neg_exp_bounds {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ r : ℝ, 1 ≤ r →
      C₁ * Real.exp (Real.log r ^ 2 / (2 * Real.log (1 / q)) + Real.log r / 2) ≤
        TauCeti.qPochhammerInf (-r) q ∧
      TauCeti.qPochhammerInf (-r) q ≤
        C₂ * Real.exp (Real.log r ^ 2 / (2 * Real.log (1 / q)) + Real.log r / 2) := by
  let L : ℝ := Real.log (1 / q)
  have hL_pos : 0 < L := Real.log_pos (one_lt_one_div hq₀ hq₁)
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hlog_q : Real.log q = -L := by simp [L, Real.log_inv]
  have hexp_neg_L : Real.exp (-L) = q := by rw [← hlog_q, Real.exp_log hq₀]
  have hq_norm : ‖q‖ < 1 := norm_lt_one_of_pos_of_lt_one hq₀ hq₁
  have hinf_one_pos : 0 < TauCeti.qPochhammerInf (-1) q :=
    qPochhammerInf_neg_pos hq₀ hq₁ zero_le_one
  have hinf_q_pos : 0 < TauCeti.qPochhammerInf (-q) q := qPochhammerInf_neg_pos hq₀ hq₁ hq₀.le
  have hinf_inv_pos : 0 < TauCeti.qPochhammerInf (-(1 / q)) q :=
    qPochhammerInf_neg_pos hq₀ hq₁ (by positivity)
  let C₁ : ℝ := q * TauCeti.qPochhammerInf (-1) q
  let C₂ : ℝ := TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (-(1 / q)) q
  refine ⟨C₁, mul_pos hq₀ hinf_one_pos, C₂, mul_pos hinf_q_pos hinf_inv_pos, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let k : ℕ := ⌊Real.log r / L⌋₊
  let v : ℝ := Real.log r - (k : ℝ) * L
  have hk_le : (k : ℝ) * L ≤ Real.log r :=
    (le_div_iff₀ hL_pos).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hr) hL_pos.le))
  have hk_lt : Real.log r < ((k : ℝ) + 1) * L :=
    (div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one (Real.log r / L))
  have hv₀ : 0 ≤ v := sub_nonneg.mpr hk_le
  have hvL : v < L := by dsimp only [v]; linarith
  let t : ℝ := r * q ^ k
  have ht_pos : 0 < t := mul_pos hr_pos (pow_pos hq₀ k)
  have ht_eq : t = Real.exp v := by
    have hlog_t : Real.log t = v := by
      rw [Real.log_mul hr_pos.ne' (pow_ne_zero k hq₀.ne'), Real.log_pow, hlog_q]
      dsimp only [v]; ring
    rw [← hlog_t, Real.exp_log ht_pos]
  have ht₁ : 1 ≤ t := by rw [ht_eq]; exact Real.one_le_exp hv₀
  have ht_upper : t ≤ 1 / q :=
    ht_eq ▸ (Real.exp_le_exp.mpr hvL.le).trans_eq (Real.exp_log (by positivity))
  have hsplit : TauCeti.qPochhammerInf (-r) q =
      TauCeti.qPochhammer (-r) q k * TauCeti.qPochhammerInf (-t) q := by
    simpa only [t, neg_mul] using TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm (-r) k
  let S : ℝ := (k : ℝ) * Real.log r - (k : ℝ) * ((k : ℝ) - 1) / 2 * L
  let E : ℝ := Real.log r ^ 2 / (2 * L) + Real.log r / 2
  have hprod_base : ∏ j ∈ Finset.range k, (r * q ^ j) = Real.exp S := by
    have hterm : ∀ j : ℕ, r * q ^ j = Real.exp (Real.log r - (j : ℝ) * L) := fun j ↦ by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hr_pos,
        show -((j : ℝ) * L) = (j : ℝ) * Real.log q by rw [hlog_q]; ring,
        Real.exp_nat_mul, Real.exp_log hq₀]
    simp_rw [hterm, ← Real.exp_sum]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, sum_range_cast_real]
  have hSE : E - S = v ^ 2 / (2 * L) + v / 2 := by
    have hr_log : Real.log r = (k : ℝ) * L + v := by dsimp only [v]; ring
    dsimp only [E, S]; rw [hr_log]; field_simp; ring
  have hS_le_E : S ≤ E := by linarith [show 0 ≤ v ^ 2 / (2 * L) + v / 2 by positivity]
  have hE_sub_L_le_S : E - L ≤ S := by
    have hv_sq : v ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith) hvL.le
    have hdiv : v ^ 2 / (2 * L) ≤ L / 2 :=
      (div_le_div_of_nonneg_right hv_sq (by positivity)).trans_eq (by field_simp)
    linarith
  have hpoch_lower : Real.exp S ≤ TauCeti.qPochhammer (-r) q k := by
    rw [← hprod_base, TauCeti.qPochhammer_def]
    exact Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg hr_pos.le (pow_nonneg hq₀.le j))
      fun j _ ↦ by linarith
  have hpoch_upper : TauCeti.qPochhammer (-r) q k ≤
      Real.exp S * TauCeti.qPochhammerInf (-q) q := by
    have hfac : TauCeti.qPochhammer (-r) q k =
        (∏ j ∈ Finset.range k, (r * q ^ j)) * ∏ j ∈ Finset.range k, (1 + (r * q ^ j)⁻¹) := by
      rw [TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_add, mul_one, mul_inv_cancel₀ (mul_pos hr_pos (pow_pos hq₀ j)).ne']; ring
    have hreflect : ∏ j ∈ Finset.range k, (1 + (r * q ^ j)⁻¹) ≤ TauCeti.qPochhammer (-q) q k := by
      rw [← Finset.prod_range_reflect (fun j ↦ 1 + (r * q ^ j)⁻¹) k, TauCeti.qPochhammer_def]
      refine Finset.prod_le_prod₀ (fun m _ ↦ by positivity) fun m hm ↦ ?_
      have hm_lt : m < k := Finset.mem_range.mp hm
      have hpos : 0 < r * q ^ (k - 1 - m) := mul_pos hr_pos (pow_pos hq₀ _)
      have hinv : (r * q ^ (k - 1 - m))⁻¹ ≤ q ^ (m + 1) := by
        rw [inv_le_iff_one_le_mul₀ hpos, mul_comm (q ^ (m + 1)), mul_assoc, ← pow_add,
          show k - 1 - m + (m + 1) = k by omega]
        exact ht₁
      linarith [show 1 - (-q) * q ^ m = 1 + q ^ (m + 1) by rw [pow_succ']; ring]
    rw [hfac, hprod_base]
    exact mul_le_mul_of_nonneg_left
      (hreflect.trans (qPochhammer_neg_le_qPochhammerInf_neg hq₀ hq₁ hq₀.le k)) (Real.exp_pos S).le
  have htail_lower : TauCeti.qPochhammerInf (-1) q ≤ TauCeti.qPochhammerInf (-t) q :=
    qPochhammerInf_neg_mono hq₀ hq₁ zero_le_one ht₁
  have htail_upper : TauCeti.qPochhammerInf (-t) q ≤ TauCeti.qPochhammerInf (-(1 / q)) q :=
    qPochhammerInf_neg_mono hq₀ hq₁ (zero_le_one.trans ht₁) ht_upper
  change C₁ * Real.exp E ≤ TauCeti.qPochhammerInf (-r) q ∧
    TauCeti.qPochhammerInf (-r) q ≤ C₂ * Real.exp E
  constructor
  · have hC₁_eq : C₁ * Real.exp E = Real.exp (E - L) * TauCeti.qPochhammerInf (-1) q := by
      rw [sub_eq_add_neg, Real.exp_add E (-L), hexp_neg_L]
      change (q * TauCeti.qPochhammerInf (-1) q) * Real.exp E = _; ring
    calc C₁ * Real.exp E
        = Real.exp (E - L) * TauCeti.qPochhammerInf (-1) q := hC₁_eq
      _ ≤ Real.exp S * TauCeti.qPochhammerInf (-1) q :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hE_sub_L_le_S) hinf_one_pos.le
      _ ≤ TauCeti.qPochhammer (-r) q k * TauCeti.qPochhammerInf (-t) q :=
          mul_le_mul hpoch_lower htail_lower hinf_one_pos.le
            (TauCeti.qPochhammer_pos (by linarith) hq₀.le hq₁.le k).le
      _ = TauCeti.qPochhammerInf (-r) q := hsplit.symm
  · calc TauCeti.qPochhammerInf (-r) q
        = TauCeti.qPochhammer (-r) q k * TauCeti.qPochhammerInf (-t) q := hsplit
      _ ≤ (Real.exp S * TauCeti.qPochhammerInf (-q) q) *
            TauCeti.qPochhammerInf (-(1 / q)) q :=
          mul_le_mul hpoch_upper htail_upper
            (qPochhammerInf_neg_pos hq₀ hq₁ (zero_le_one.trans ht₁)).le
            (mul_nonneg (Real.exp_pos S).le hinf_q_pos.le)
      _ ≤ (Real.exp E * TauCeti.qPochhammerInf (-q) q) *
            TauCeti.qPochhammerInf (-(1 / q)) q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hS_le_E) hinf_q_pos.le)
            hinf_inv_pos.le
      _ = C₂ * Real.exp E := by
          change _ = (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (-(1 / q)) q) *
            Real.exp E
          ring

/-- Shift asymptotic bounds for `(-r; q)_∞` (`0 < q < 1`): for every `μ : ℝ`, there exist
`C₁, C₂ > 0` such that eventually as `r → ∞`,
`C₁ * ((-r; q)_∞ / r ^ μ) ≤ (-q ^ μ * r; q)_∞ ≤ C₂ * ((-r; q)_∞ / r ^ μ)`. -/
theorem exists_qPochhammerInf_neg_mul_rpow_bounds {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (μ : ℝ) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ᶠ r : ℝ in Filter.atTop,
      C₁ * (TauCeti.qPochhammerInf (-r) q / r ^ μ) ≤
        TauCeti.qPochhammerInf (-(q ^ μ * r)) q ∧
      TauCeti.qPochhammerInf (-(q ^ μ * r)) q ≤
        C₂ * (TauCeti.qPochhammerInf (-r) q / r ^ μ) := by
  obtain ⟨A₁, hA₁, A₂, hA₂, hA⟩ := exists_qPochhammerInf_neg_exp_bounds hq₀ hq₁
  let L : ℝ := Real.log (1 / q)
  have hL_ne : L ≠ 0 := (Real.log_pos (one_lt_one_div hq₀ hq₁)).ne'
  have hlog_q : Real.log q = -L := by simp [L, Real.log_inv]
  let K : ℝ := Real.exp (μ ^ 2 * L / 2 - μ * L / 2)
  have hK : 0 < K := Real.exp_pos _
  refine ⟨A₁ * K / A₂, by positivity, A₂ * K / A₁, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 1 (q ^ (-μ)))] with r hr
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr₁
  have hr_rpow_pos : 0 < r ^ μ := Real.rpow_pos_of_pos hr_pos μ
  have hqμ_pos : 0 < q ^ μ := Real.rpow_pos_of_pos hq₀ μ
  have hqμr₁ : 1 ≤ q ^ μ * r := by
    calc (1 : ℝ) = q ^ μ * q ^ (-μ) := by rw [← Real.rpow_add hq₀, add_neg_cancel, Real.rpow_zero]
      _ ≤ q ^ μ * r := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hr) hqμ_pos.le
  obtain ⟨hr_lo, hr_hi⟩ := hA r hr₁
  obtain ⟨hs_lo, hs_hi⟩ := hA (q ^ μ * r) hqμr₁
  let E : ℝ → ℝ := fun x ↦ Real.log x ^ 2 / (2 * L) + Real.log x / 2
  have hlog_shift : Real.log (q ^ μ * r) = Real.log r - μ * L := by
    rw [Real.log_mul hqμ_pos.ne' hr_pos.ne', Real.log_rpow hq₀, hlog_q]; ring
  have hE_shift : E (q ^ μ * r) = (E r - μ * Real.log r) + (μ ^ 2 * L / 2 - μ * L / 2) := by
    dsimp only [E]; rw [hlog_shift]; field_simp; ring
  have hexp_shift : Real.exp (E (q ^ μ * r)) = K * (Real.exp (E r) / r ^ μ) := by
    rw [hE_shift, Real.exp_add, Real.exp_sub, Real.rpow_def_of_pos hr_pos, mul_comm (Real.log r) μ]
    dsimp only [K]; ring
  change A₁ * Real.exp (E r) ≤ TauCeti.qPochhammerInf (-r) q at hr_lo
  change TauCeti.qPochhammerInf (-r) q ≤ A₂ * Real.exp (E r) at hr_hi
  change A₁ * Real.exp (E (q ^ μ * r)) ≤ TauCeti.qPochhammerInf (-(q ^ μ * r)) q at hs_lo
  change TauCeti.qPochhammerInf (-(q ^ μ * r)) q ≤ A₂ * Real.exp (E (q ^ μ * r)) at hs_hi
  rw [hexp_shift] at hs_lo hs_hi
  constructor
  · have hstep : TauCeti.qPochhammerInf (-r) q / A₂ ≤ Real.exp (E r) :=
      (div_le_iff₀ hA₂).mpr (by linarith)
    calc A₁ * K / A₂ * (TauCeti.qPochhammerInf (-r) q / r ^ μ)
        = A₁ * (K * ((TauCeti.qPochhammerInf (-r) q / A₂) / r ^ μ)) := by ring
      _ ≤ A₁ * (K * (Real.exp (E r) / r ^ μ)) := by gcongr
      _ ≤ TauCeti.qPochhammerInf (-(q ^ μ * r)) q := hs_lo
  · have hstep : Real.exp (E r) ≤ TauCeti.qPochhammerInf (-r) q / A₁ :=
      (le_div_iff₀ hA₁).mpr (by linarith)
    calc TauCeti.qPochhammerInf (-(q ^ μ * r)) q
        ≤ A₂ * (K * (Real.exp (E r) / r ^ μ)) := hs_hi
      _ ≤ A₂ * (K * ((TauCeti.qPochhammerInf (-r) q / A₁) / r ^ μ)) := by gcongr
      _ = A₂ * K / A₁ * (TauCeti.qPochhammerInf (-r) q / r ^ μ) := by ring

end QPochhammerAsymptotics

/-! ### 2. Cauchy circle integral formula and geometric-node divided-difference decay -/

section DividedDiffContour

/-- Cauchy contour integral representation for Newton divided differences: if `a` is injective on
a nonempty finite set `s`, every node `a j` (`j ∈ s`) lies inside the open disc `Metric.ball 0 R`
(`0 < R`), and `G : ℂ → ℂ` is holomorphic on `Metric.ball 0 R` and continuous on its closure, then
`FiniteDifference.dividedDiff s a G = (2 * π * I)⁻¹ * ∮ ζ in C(0, R), G ζ / ∏ j ∈ s, (ζ - a j)`.
-/
theorem dividedDiff_eq_circleIntegral {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.Nonempty) {a : ι → ℂ} (ha_inj : Set.InjOn a s) {R : ℝ} (hR : 0 < R)
    (ha_ball : ∀ j ∈ s, ‖a j‖ < R) {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G (Metric.ball 0 R)) :
    FiniteDifference.dividedDiff s a G =
      (2 * Real.pi * Complex.I)⁻¹ * (∮ ζ in C(0, R), G ζ / ∏ j ∈ s, (ζ - a j)) := by
  have hne_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ∀ j ∈ s, ζ - a j ≠ 0 := by
    intro ζ hζ j hj hsub
    have hnorm : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    rw [sub_eq_zero.mp hsub] at hnorm; exact (ha_ball j hj).ne hnorm
  have hEqOn : Set.EqOn (fun ζ : ℂ ↦ G ζ / ∏ j ∈ s, (ζ - a j))
      (fun ζ : ℂ ↦ ∑ k ∈ s, FiniteDifference.nodalWeight s a k * ((ζ - a k)⁻¹ * G ζ))
      (Metric.sphere (0 : ℂ) R) := by
    intro ζ hζ
    dsimp only
    have hpart := FiniteDifference.sum_nodalWeight_mul_prod_sub_eq_one hs ha_inj ζ
    have hrewrite : ∑ k ∈ s, FiniteDifference.nodalWeight s a k * ∏ i ∈ s.erase k, (ζ - a i) =
        (∏ j ∈ s, (ζ - a j)) * ∑ k ∈ s, FiniteDifference.nodalWeight s a k * (ζ - a k)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_prod := (Finset.mul_prod_erase s (fun j ↦ ζ - a j) hk).symm
      calc FiniteDifference.nodalWeight s a k * ∏ i ∈ s.erase k, (ζ - a i)
          = FiniteDifference.nodalWeight s a k *
              (((ζ - a k) * ∏ i ∈ s.erase k, (ζ - a i)) * (ζ - a k)⁻¹) := by
            rw [mul_right_comm (ζ - a k), mul_inv_cancel₀ (hne_sphere ζ hζ k hk), one_mul]
        _ = (∏ j ∈ s, (ζ - a j)) * (FiniteDifference.nodalWeight s a k * (ζ - a k)⁻¹) := by
            rw [← hk_prod]; ring
    rw [hrewrite] at hpart
    rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hpart, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hG_cont : ContinuousOn G (Metric.sphere (0 : ℂ) R) :=
    hG.continuousOn_ball.mono Metric.sphere_subset_closedBall
  have hint : ∀ k ∈ s, CircleIntegrable
      (fun ζ : ℂ ↦ FiniteDifference.nodalWeight s a k * ((ζ - a k)⁻¹ * G ζ)) 0 R := fun k hk ↦
    ContinuousOn.circleIntegrable hR.le <| continuousOn_const.mul <|
      ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦ hne_sphere ζ hζ k hk).mul hG_cont
  rw [circleIntegral.integral_congr hR.le hEqOn, circleIntegral.integral_fun_sum hint,
    Finset.mul_sum, FiniteDifference.dividedDiff_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hcauchy :
      (2 * Real.pi * Complex.I)⁻¹ * (∮ ζ in C(0, R), (ζ - a k)⁻¹ * G ζ) = G (a k) := by
    simpa only [smul_eq_mul] using
      hG.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr (ha_ball k hk))
  rw [circleIntegral.integral_const_mul, ← mul_assoc,
    mul_comm (2 * Real.pi * Complex.I)⁻¹ (FiniteDifference.nodalWeight s a k), mul_assoc,
    hcauchy, mul_comm]

/-- Exponential decay of divided differences on geometric nodes `1, q, ..., q ^ k` (`0 < q < 1`):
if `G : ℂ → ℂ` is analytic on a neighborhood of the closed disc `Metric.closedBall 0 R` (`1 < R`),
then for every `lam < log R / log (1 / q)` there exists `C > 0` such that
`‖G[1; q; ...; q ^ k]‖ ≤ C * q ^ (lam * k)` for all `k : ℕ`. -/
theorem exists_norm_dividedDiff_qPow_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {R : ℝ}
    (hR : 1 < R) {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 R)) {lam : ℝ}
    (hlam : lam < Real.log R / Real.log (1 / q)) :
    ∃ C > (0 : ℝ), ∀ k : ℕ,
      ‖FiniteDifference.dividedDiff (Finset.range (k + 1)) (fun j : ℕ ↦ (q : ℂ) ^ j) G‖ ≤
        C * q ^ (lam * (k : ℝ)) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hR_sub_one : 0 < R - 1 := sub_pos.mpr hR
  have hG_diff : DiffContOnCl ℂ G (Metric.ball 0 R) :=
    ⟨fun z hz ↦ (((hG z (Metric.ball_subset_closedBall hz)).contDiffAt (n := 1)).differentiableAt
      one_ne_zero).differentiableWithinAt,
      hG.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hG.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  let L : ℝ := Real.log (1 / q)
  have hL_pos : 0 < L := Real.log_pos (one_lt_one_div hq₀ hq₁)
  have hlog_q : Real.log q = -L := by simp [L, Real.log_inv]
  have hqlam_lt_R : q ^ (-lam) < R := by
    have hmul : lam * L < Real.log R := (lt_div_iff₀ hL_pos).mp hlam
    calc q ^ (-lam) = Real.exp (Real.log q * (-lam)) := Real.rpow_def_of_pos hq₀ (-lam)
      _ = Real.exp (lam * L) := by rw [hlog_q]; ring_nf
      _ < Real.exp (Real.log R) := Real.exp_lt_exp.mpr hmul
      _ = R := Real.exp_log hR_pos
  obtain ⟨m₀, hm₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).eventually
    (gt_mem_nhds (sub_pos.mpr hqlam_lt_R))).exists
  have hm₀_lt : q ^ (-lam) < R - q ^ m₀ := by linarith
  let D : ℝ := max 1 (q ^ (-lam) / (R - 1))
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := zero_lt_one.trans_le hD₁
  have hqlam_pos : 0 < q ^ lam := Real.rpow_pos_of_pos hq₀ lam
  have hqlam_neg_pos : 0 < q ^ (-lam) := Real.rpow_pos_of_pos hq₀ (-lam)
  let C : ℝ := R * M * D ^ m₀ * q ^ lam
  refine ⟨C, by positivity, fun k ↦ ?_⟩
  let a : ℕ → ℂ := fun j ↦ (q : ℂ) ^ j
  have ha_norm : ∀ j : ℕ, ‖a j‖ = q ^ j := fun j ↦ by simp [a, Complex.norm_real, abs_of_pos hq₀]
  have ha_inj : Set.InjOn a (Finset.range (k + 1)) := fun i _ j _ hij ↦
    pow_right_injective₀ hq₀ hq₁.ne (by simpa only [ha_norm] using congr_arg norm hij)
  have ha_ball : ∀ j ∈ Finset.range (k + 1), ‖a j‖ < R := fun j _ ↦
    ha_norm j ▸ (pow_le_one₀ hq₀.le hq₁.le).trans_lt hR
  have hcauchy : FiniteDifference.dividedDiff (Finset.range (k + 1)) a G =
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C(0, R), G ζ / ∏ j ∈ Finset.range (k + 1), (ζ - a j)) :=
    dividedDiff_eq_circleIntegral ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
      ha_inj hR_pos ha_ball hG_diff
  have hprod_pos : 0 < ∏ j ∈ Finset.range (k + 1), (R - q ^ j) :=
    Finset.prod_pos fun j _ ↦ sub_pos.mpr ((pow_le_one₀ hq₀.le hq₁.le).trans_lt hR)
  have hcontour_le : ‖FiniteDifference.dividedDiff (Finset.range (k + 1)) a G‖ ≤
      R * (M * (∏ j ∈ Finset.range (k + 1), (R - q ^ j)⁻¹)) := by
    rw [hcauchy, ← smul_eq_mul]
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR_pos.le
      fun ζ hζ ↦ ?_
    have hζ_norm : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    have hG_le : ‖G ζ‖ ≤ M :=
      (hM₀ ζ (Metric.sphere_subset_closedBall hζ)).trans (le_max_left M₀ 1)
    have hden_ge : ∏ j ∈ Finset.range (k + 1), (R - q ^ j) ≤
        ‖∏ j ∈ Finset.range (k + 1), (ζ - a j)‖ := by
      rw [norm_prod]
      refine Finset.prod_le_prod₀
        (fun j _ ↦ sub_nonneg.mpr ((pow_le_one₀ hq₀.le hq₁.le).trans hR.le)) fun j _ ↦ ?_
      calc R - q ^ j = ‖ζ‖ - ‖a j‖ := by rw [hζ_norm, ha_norm]
        _ ≤ ‖ζ - a j‖ := norm_sub_norm_le ζ (a j)
    rw [norm_div, Finset.prod_inv_distrib, ← div_eq_mul_inv]
    exact div_le_div₀ hM_pos.le hG_le hprod_pos hden_ge
  have hfac_le : ∀ j : ℕ, (R - q ^ j)⁻¹ ≤ (if j < m₀ then D else 1) * q ^ lam := fun j ↦ by
    split_ifs with hj
    · calc (R - q ^ j)⁻¹ ≤ (R - 1)⁻¹ :=
            inv_anti₀ hR_sub_one (sub_le_sub_left (pow_le_one₀ hq₀.le hq₁.le) R)
        _ = (q ^ (-lam) / (R - 1)) * q ^ lam := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add hq₀, neg_add_cancel, Real.rpow_zero, one_div]
        _ ≤ D * q ^ lam := mul_le_mul_of_nonneg_right (le_max_right _ _) hqlam_pos.le
    · have hqj : q ^ j ≤ q ^ m₀ := pow_le_pow_of_le_one hq₀.le hq₁.le (Nat.le_of_not_lt hj)
      calc (R - q ^ j)⁻¹ ≤ (q ^ (-lam))⁻¹ :=
            inv_anti₀ hqlam_neg_pos (hm₀_lt.le.trans (sub_le_sub_left hqj R))
        _ = 1 * q ^ lam := by rw [Real.rpow_neg hq₀.le, inv_inv, one_mul]
  have hprod_inv_le :
      ∏ j ∈ Finset.range (k + 1), (R - q ^ j)⁻¹ ≤ D ^ m₀ * (q ^ lam * q ^ (lam * (k : ℝ))) := by
    calc ∏ j ∈ Finset.range (k + 1), (R - q ^ j)⁻¹
        ≤ ∏ j ∈ Finset.range (k + 1), ((if j < m₀ then D else 1) * q ^ lam) :=
          Finset.prod_le_prod₀
            (fun j _ ↦ inv_nonneg.mpr (sub_nonneg.mpr ((pow_le_one₀ hq₀.le hq₁.le).trans hR.le)))
            (fun j _ ↦ hfac_le j)
      _ = (∏ j ∈ Finset.range (k + 1), (if j < m₀ then D else 1)) *
            ∏ _j ∈ Finset.range (k + 1), q ^ lam := Finset.prod_mul_distrib
      _ ≤ D ^ m₀ * (q ^ lam * q ^ (lam * (k : ℝ))) := by
          refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ hqlam_pos.le)
            (pow_nonneg hD_pos.le m₀)
          · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
            exact pow_le_pow_right₀ hD₁ ((Finset.card_le_card fun j hj ↦
              Finset.mem_range.mpr (Finset.mem_filter.mp hj).2).trans_eq (Finset.card_range m₀))
          · rw [Finset.prod_const, Finset.card_range, pow_succ', ← Real.rpow_natCast,
              ← Real.rpow_mul hq₀.le]
  calc ‖FiniteDifference.dividedDiff (Finset.range (k + 1)) a G‖
      ≤ R * (M * ∏ j ∈ Finset.range (k + 1), (R - q ^ j)⁻¹) := hcontour_le
    _ ≤ R * (M * (D ^ m₀ * (q ^ lam * q ^ (lam * (k : ℝ))))) := by gcongr
    _ = C * q ^ (lam * (k : ℝ)) := by dsimp only [C]; ring

/-- Bridge identifying `FiniteDifference.dividedDiff` on `Finset.range (k + 1)` with
`Lagrange.dividedDiff` on `Fin (k + 1)`. -/
theorem dividedDiff_range_eq_lagrangeDividedDiff {K : Type*} [Field K] (x : ℕ → K)
    (G : K → K) (k : ℕ) :
    FiniteDifference.dividedDiff (Finset.range (k + 1)) x G =
      Lagrange.dividedDiff (fun i : Fin (k + 1) ↦ x i) G := by
  rw [FiniteDifference.dividedDiff_def, Lagrange.dividedDiff_apply]
  refine (Finset.sum_nbij (fun i : Fin (k + 1) ↦ i.val)
    (fun i _ ↦ Finset.mem_range.mpr i.isLt) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_).symm
  congr 1; rw [FiniteDifference.nodalWeight_def]
  refine Finset.prod_nbij (fun j : Fin (k + 1) ↦ j.val)
    (fun j hj ↦ Finset.mem_erase.mpr
      ⟨Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1, Finset.mem_range.mpr j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
  rcases Finset.mem_erase.mp hm with ⟨hmi, hmr⟩
  exact ⟨⟨m, Finset.mem_range.mp hmr⟩,
    Finset.mem_erase.mpr ⟨fun heq ↦ hmi (congr_arg Fin.val heq), Finset.mem_univ _⟩, rfl⟩

end DividedDiffContour

/-! ### 3. Right-hand differentiability at `0` and Peano's Taylor expansion on `[0, 1]` -/

section RightTaylor

/-- Right-hand `m`-fold differentiability of `f ∈ C([0, 1], ℂ)` at `0`: for every `k` with
`k + 1 < m`, the `k`-th iterated derivative within `[0, 1]` is differentiable within `[0, 1]` on a
right-hand neighborhood of `0` in `[0, 1]`, and when `0 < m` the `(m - 1)`-st iterated derivative
within `[0, 1]` is differentiable within `[0, 1]` at `0`. -/
def IsRightDifferentiableAtZero (m : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) : Prop :=
  (∀ k : ℕ, k + 1 < m →
    ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1),
      DifferentiableWithinAt ℝ
        (iteratedDerivWithin k (Set.IccExtend zero_le_one f) (Set.Icc 0 1))
        (Set.Icc 0 1) x) ∧
    (0 < m →
      DifferentiableWithinAt ℝ
        (iteratedDerivWithin (m - 1) (Set.IccExtend zero_le_one f) (Set.Icc 0 1))
        (Set.Icc 0 1) 0)

/-- Unfolding characterization of `IsRightDifferentiableAtZero`. -/
theorem isRightDifferentiableAtZero_def (m : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    IsRightDifferentiableAtZero m f ↔
      (∀ k : ℕ, k + 1 < m →
        ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1),
          DifferentiableWithinAt ℝ
            (iteratedDerivWithin k (Set.IccExtend zero_le_one f) (Set.Icc 0 1))
            (Set.Icc 0 1) x) ∧
        (0 < m →
          DifferentiableWithinAt ℝ
            (iteratedDerivWithin (m - 1) (Set.IccExtend zero_le_one f) (Set.Icc 0 1))
            (Set.Icc 0 1) 0) :=
  Iff.rfl

/-- Every continuous function on `[0, 1]` is `0` times differentiable at `0` from the right. -/
@[simp, grind =]
theorem isRightDifferentiableAtZero_zero (f : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    IsRightDifferentiableAtZero 0 f ↔ True := by
  simp [isRightDifferentiableAtZero_def]

/-- First-order right-hand differentiability at `0` reduces to `DifferentiableWithinAt` of
`Set.IccExtend zero_le_one f` within `Set.Icc 0 1` at `0`. -/
@[simp]
theorem isRightDifferentiableAtZero_one_iff (f : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    IsRightDifferentiableAtZero 1 f ↔
      DifferentiableWithinAt ℝ (Set.IccExtend zero_le_one f) (Set.Icc 0 1) 0 := by
  simp [isRightDifferentiableAtZero_def]

/-- Monotonicity of `IsRightDifferentiableAtZero` in the differentiability order: if `f` is `m`
times right-differentiable at `0` and `n ≤ m`, then `f` is `n` times right-differentiable at `0`.
-/
theorem IsRightDifferentiableAtZero.of_le {n m : ℕ} {f : C(Set.Icc (0 : ℝ) 1, ℂ)}
    (h : IsRightDifferentiableAtZero m f) (hnm : n ≤ m) :
    IsRightDifferentiableAtZero n f := by
  rcases hnm.eq_or_lt with rfl | hlt
  · exact h
  · exact ⟨fun k hk ↦ h.1 k (by omega),
      fun hn ↦ (h.1 (n - 1) (by omega)).self_of_nhdsWithin (Set.left_mem_Icc.mpr zero_le_one)⟩

/-- If `Set.IccExtend zero_le_one f` is `C^m` within `Set.Icc 0 1` at `0`, then `f` is `m` times
right-differentiable at `0`. -/
theorem isRightDifferentiableAtZero_of_contDiffWithinAt {m : ℕ} {f : C(Set.Icc (0 : ℝ) 1, ℂ)}
    (hf : ContDiffWithinAt ℝ m (Set.IccExtend zero_le_one f) (Set.Icc 0 1) 0) :
    IsRightDifferentiableAtZero m f := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1),
      ContDiffWithinAt ℝ m (Set.IccExtend zero_le_one f) (Set.Icc 0 1) x := by
    simpa only [Set.insert_eq_of_mem h0_mem] using hf.eventually (by simp)
  have hdiff : ∀ k : ℕ, k < m →
      ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1),
        DifferentiableWithinAt ℝ
          (iteratedDerivWithin k (Set.IccExtend zero_le_one f) (Set.Icc 0 1))
          (Set.Icc 0 1) x := fun k hk ↦ by
    filter_upwards [hev, eventually_mem_nhdsWithin] with x hx hx_mem
    exact hx.differentiableWithinAt_iteratedDerivWithin (Nat.cast_lt.mpr hk)
      (by rwa [Set.insert_eq_of_mem hx_mem])
  exact ⟨fun k hk ↦ hdiff k (by omega),
    fun hm ↦ (hdiff (m - 1) (by omega)).self_of_nhdsWithin h0_mem⟩

/-- If `Set.IccExtend zero_le_one f` is `C^m` on `[0, δ]` for some `0 < δ ≤ 1`, then `f` is `m`
times right-differentiable at `0`. -/
theorem isRightDifferentiableAtZero_of_contDiffOn {m : ℕ} {f : C(Set.Icc (0 : ℝ) 1, ℂ)}
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hf : ContDiffOn ℝ m (Set.IccExtend zero_le_one f) (Set.Icc 0 δ)) :
    IsRightDifferentiableAtZero m f := by
  have hset : (Set.Icc (0 : ℝ) δ : Set ℝ) =ᶠ[nhds 0] (Set.Icc (0 : ℝ) 1 : Set ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds hδ₀] with x hx
    simp only [Set.mem_Iio, Set.mem_Icc] at hx ⊢
    exact ⟨fun h ↦ ⟨h.1, h.2.trans hδ₁⟩, fun h ↦ ⟨h.1, hx.le⟩⟩
  exact isRightDifferentiableAtZero_of_contDiffWithinAt ((hf 0 ⟨le_rfl, hδ₀.le⟩).congr_set hset)

/-- If `f` agrees on a right-hand neighborhood of `0` in `[0, 1]` with a real-analytic function
`G : ℝ → ℂ` at `0`, then `f` is `m` times right-differentiable at `0` for every `m : ℕ`. -/
theorem isRightDifferentiableAtZero_of_analyticAt_real (m : ℕ) {f : C(Set.Icc (0 : ℝ) 1, ℂ)}
    {G : ℝ → ℂ} (hG : AnalyticAt ℝ G 0)
    (hfG : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1), Set.IccExtend zero_le_one f x = G x) :
    IsRightDifferentiableAtZero m f := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  exact isRightDifferentiableAtZero_of_contDiffWithinAt
    (((hG.contDiffAt (n := m)).contDiffWithinAt).congr_of_eventuallyEq hfG
      (hfG.self_of_nhdsWithin h0))

/-- If `f` agrees on a right-hand neighborhood of `0` in `[0, 1]` with the restriction of a
complex-analytic function `G : ℂ → ℂ` at `0`, then `f` is `m` times right-differentiable at `0`
for every `m : ℕ`. -/
theorem isRightDifferentiableAtZero_of_analyticAt_complex (m : ℕ) {f : C(Set.Icc (0 : ℝ) 1, ℂ)}
    {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0)
    (hfG : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1),
      Set.IccExtend zero_le_one f x = G (x : ℂ)) :
    IsRightDifferentiableAtZero m f := by
  have h1 : ContDiffAt ℝ ω G ((0 : ℝ) : ℂ) :=
    (by simpa only [Complex.ofReal_zero] using hG : AnalyticAt ℂ G ((0 : ℝ) : ℂ)).contDiffAt
      |>.restrict_scalars ℝ
  exact isRightDifferentiableAtZero_of_analyticAt_real m
    (h1.comp 0 Complex.ofRealCLM.contDiff.contDiffAt).analyticAt hfG

private def HasRightPeanoHyp (m : ℕ) (g : ℝ → ℂ) : Prop :=
  ContinuousWithinAt g (Set.Icc 0 1) 0 ∧
    (∀ k : ℕ, k + 1 < m →
      ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1),
        DifferentiableWithinAt ℝ (iteratedDerivWithin k g (Set.Icc 0 1)) (Set.Icc 0 1) x) ∧
    (0 < m →
      DifferentiableWithinAt ℝ (iteratedDerivWithin (m - 1) g (Set.Icc 0 1)) (Set.Icc 0 1) 0)

private lemma exists_poly_isLittleO_of_hasRightPeanoHyp :
    ∀ (m : ℕ) {g : ℝ → ℂ}, HasRightPeanoHyp m g →
      ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
        (fun x : ℝ ↦ g x - P.eval (x : ℂ)) =o[nhdsWithin (0 : ℝ) (Set.Icc 0 1)]
          (fun x : ℝ ↦ x ^ m)
  | 0, g, hg => by
    refine ⟨Polynomial.C (g 0), (Polynomial.natDegree_C _).le, ?_⟩
    simp only [Polynomial.eval_C, pow_zero, Asymptotics.isLittleO_one_iff]
    simpa only [sub_self] using hg.1.tendsto.sub (tendsto_const_nhds (x := g 0))
  | 1, g, hg => by
    have hdiff : DifferentiableWithinAt ℝ g (Set.Icc 0 1) 0 := by
      simpa only [Nat.sub_self, iteratedDerivWithin_zero] using hg.2.2 zero_lt_one
    let P : Polynomial ℂ :=
      Polynomial.C (g 0) + Polynomial.C (derivWithin g (Set.Icc 0 1) 0) * Polynomial.X
    have hdeg : P.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
    refine ⟨P, hdeg, (hasDerivWithinAt_iff_isLittleO.mp hdiff.hasDerivWithinAt).congr'
      (Filter.Eventually.of_forall fun x ↦ ?_) (Filter.Eventually.of_forall fun x ↦ by simp)⟩
    simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      sub_zero, Complex.real_smul]; ring
  | m + 2, g, hg => by
    let g' : ℝ → ℂ := derivWithin g (Set.Icc 0 1)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
    have hg'_part2 : ∀ k : ℕ, k + 1 < m + 1 →
        ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1),
          DifferentiableWithinAt ℝ (iteratedDerivWithin k g' (Set.Icc 0 1)) (Set.Icc 0 1) x :=
      fun k hk ↦ by simpa only [g', ← iteratedDerivWithin_succ'] using hg.2.1 (k + 1) (by omega)
    have hg'_part3 : DifferentiableWithinAt ℝ
        (iteratedDerivWithin m g' (Set.Icc 0 1)) (Set.Icc 0 1) 0 := by
      have hraw : DifferentiableWithinAt ℝ
          (iteratedDerivWithin (m + 1) g (Set.Icc 0 1)) (Set.Icc 0 1) 0 := hg.2.2 (Nat.succ_pos _)
      rwa [iteratedDerivWithin_succ'] at hraw
    have hg'_diff0 : DifferentiableWithinAt ℝ g' (Set.Icc 0 1) 0 := by
      rcases m with _ | m'
      · simpa only [iteratedDerivWithin_zero] using hg'_part3
      · simpa only [iteratedDerivWithin_zero] using
          (hg'_part2 0 (by omega)).self_of_nhdsWithin h0_mem
    obtain ⟨Q, hQ_deg, hQ_o⟩ := exists_poly_isLittleO_of_hasRightPeanoHyp (m + 1)
      ⟨hg'_diff0.continuousWithinAt, hg'_part2, fun _ ↦ hg'_part3⟩
    let P : Polynomial ℂ := Polynomial.C (g 0) + ∑ j ∈ Finset.range (m + 2),
      Polynomial.C (Q.coeff j / ((j : ℂ) + 1)) * Polynomial.X ^ (j + 1)
    have hP_deg : P.natDegree ≤ m + 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
      have hj_lt : j < m + 2 := Finset.mem_range.mp hj
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hP_zero : P.eval (0 : ℂ) = g 0 := by simp [P, Polynomial.eval_finsetSum]
    have hP_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ P.eval (t : ℂ)) (Q.eval (x : ℂ)) x := by
      intro x
      have hterm : ∀ j ∈ Finset.range (m + 2),
          HasDerivAt (fun t : ℝ ↦ (Q.coeff j / ((j : ℂ) + 1)) * (t : ℂ) ^ (j + 1))
            (Q.coeff j * (x : ℂ) ^ j) x := fun j _ ↦ by
        have hpow := (hasDerivAt_pow (j + 1) x).smul_const (Q.coeff j / ((j : ℂ) + 1))
        have heq_fn : (fun t : ℝ ↦ (t ^ (j + 1)) • (Q.coeff j / ((j : ℂ) + 1))) =
            (fun t : ℝ ↦ (Q.coeff j / ((j : ℂ) + 1)) * (t : ℂ) ^ (j + 1)) := by
          ext t; rw [Complex.real_smul, Complex.ofReal_pow, mul_comm]
        rw [heq_fn] at hpow
        refine hpow.congr_deriv ?_
        rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
        have hne : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j; push_cast; field_simp
      have hsum : HasDerivAt
          ((fun _ : ℝ ↦ g 0) + fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 2),
            (Q.coeff j / ((j : ℂ) + 1)) * (t : ℂ) ^ (j + 1)) (Q.eval (x : ℂ)) x :=
        ((hasDerivAt_const x (g 0)).add (HasDerivAt.fun_sum hterm)).congr_deriv
          (by rw [zero_add, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg) (x : ℂ)])
      exact hsum.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp [P, Polynomial.eval_finsetSum])
    have hg_ev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1),
        DifferentiableWithinAt ℝ g (Set.Icc 0 1) x := by
      simpa only [iteratedDerivWithin_zero] using hg.2.1 0 (by omega)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hg_ev
    let δ : ℝ := min (ε / 2) 1
    have hδ₀ : 0 < δ := lt_min (half_pos hε_pos) zero_lt_one
    have hδ₁ : δ ≤ 1 := min_le_right _ _
    have hδ_sub : Set.Icc (0 : ℝ) δ ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hδ₁
    have hderiv_Icc : ∀ x ∈ Set.Icc (0 : ℝ) δ,
        HasDerivWithinAt (fun t : ℝ ↦ g t - P.eval (t : ℂ)) (g' x - Q.eval (x : ℂ))
          (Set.Icc 0 δ) x := fun x hx ↦ by
      rcases Set.mem_Icc.mp hx with ⟨hx₀, hxδ⟩
      have hx_ball : x ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx₀]
        linarith [min_le_left (ε / 2) 1]
      exact (((hε ⟨hx_ball, hδ_sub hx⟩).hasDerivWithinAt).mono hδ_sub).sub
        (hP_deriv x).hasDerivWithinAt
    have hnhds_eq : nhdsWithin (0 : ℝ) (Set.Icc 0 δ) = nhdsWithin (0 : ℝ) (Set.Icc 0 1) := by
      refine nhdsWithin_eq_nhdsWithin hδ₀ isOpen_Iio ?_
      ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio]
      exact ⟨fun ⟨⟨hy₀, hyδ⟩, hylt⟩ ↦ ⟨⟨hy₀, hyδ.trans hδ₁⟩, hylt⟩,
        fun ⟨⟨hy₀, _⟩, hylt⟩ ↦ ⟨⟨hy₀, hylt.le⟩, hylt⟩⟩
    have hQ_o_δ : (fun x : ℝ ↦ g' x - Q.eval (x : ℂ)) =o[nhdsWithin (0 : ℝ) (Set.Icc 0 δ)]
        (fun x : ℝ ↦ (x - 0) ^ (m + 1)) := by simpa only [sub_zero, hnhds_eq] using hQ_o
    refine ⟨P, hP_deg, ?_⟩
    rw [← hnhds_eq]
    simpa only [Complex.ofReal_zero, hP_zero, sub_self, sub_zero] using
      Convex.isLittleO_pow_succ_real (convex_Icc 0 δ) ⟨le_rfl, hδ₀.le⟩ hderiv_Icc hQ_o_δ

/-- **Peano's right-hand Taylor theorem on `[0, 1]`**: if `f ∈ C([0, 1], ℂ)` is `m` times
differentiable at `0` from the right, there exist a complex polynomial `P` of degree at most `m`
and a continuous remainder `S ∈ C([0, 1], ℂ)` such that `f x = P(x) + S x` on `[0, 1]` and
`S(x) = o(x ^ m)` as `x → 0⁺`. -/
theorem exists_poly_add_isLittleO_of_isRightDifferentiableAtZero {m : ℕ}
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (hf : IsRightDifferentiableAtZero m f) :
    ∃ (P : Polynomial ℂ) (S : C(Set.Icc (0 : ℝ) 1, ℂ)),
      P.natDegree ≤ m ∧
      (∀ x : Set.Icc (0 : ℝ) 1, f x = P.eval ((x : ℝ) : ℂ) + S x) ∧
      (fun x : ℝ ↦ Set.IccExtend zero_le_one S x) =o[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        (fun x : ℝ ↦ x ^ m) := by
  obtain ⟨P, hP_deg, hP_o⟩ := exists_poly_isLittleO_of_hasRightPeanoHyp m
    ⟨(continuous_IccExtend_iff.mpr f.continuous).continuousWithinAt, hf.1, hf.2⟩
  let S : C(Set.Icc (0 : ℝ) 1, ℂ) := ⟨fun x ↦ f x - P.eval ((x : ℝ) : ℂ),
    f.continuous.sub (P.continuous.comp (Complex.continuous_ofReal.comp continuous_subtype_val))⟩
  refine ⟨P, S, hP_deg, fun x ↦ by simp [S], ?_⟩
  have hnhds : nhdsWithin (0 : ℝ) (Set.Ioo 0 1) = nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    refine nhdsWithin_eq_nhdsWithin (zero_lt_one : (0 : ℝ) < 1) isOpen_Iio ?_
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio, Set.mem_Ioi]; tauto
  rw [← hnhds]
  refine (hP_o.mono (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)).congr' ?_
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  simp [S, Set.IccExtend_of_mem zero_le_one _ (Set.Ioo_subset_Icc_self hx)]

/-- Geometric-node little-$o$ specialization: if `S ∈ C([0, 1], ℂ)` satisfies `S(x) = o(x ^ m)` as
`x → 0⁺`, then for every `q ∈ (0, 1)`, `S(q ^ j) = o((q ^ m) ^ j)` as `j → ∞`. -/
theorem isLittleO_qPow_of_isLittleO_IccExtend {m : ℕ} {S : C(Set.Icc (0 : ℝ) 1, ℂ)}
    (hS : (fun x : ℝ ↦ Set.IccExtend zero_le_one S x) =o[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun x : ℝ ↦ x ^ m)) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    (fun j : ℕ ↦ S ⟨q ^ j, pow_nonneg hq₀.le j, pow_le_one₀ hq₀.le hq₁.le⟩) =o[Filter.atTop]
      (fun j : ℕ ↦ (q ^ m) ^ j) := by
  have htend : Filter.Tendsto (fun j : ℕ ↦ q ^ j) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁) (Filter.Eventually.of_forall (pow_pos hq₀))
  refine (hS.comp_tendsto htend).congr' (Filter.Eventually.of_forall fun j ↦
    Set.IccExtend_of_mem zero_le_one S ⟨pow_nonneg hq₀.le j, pow_le_one₀ hq₀.le hq₁.le⟩)
    (Filter.Eventually.of_forall fun j ↦ by
      dsimp only [Function.comp_def]; rw [← pow_mul, mul_comm, pow_mul])

end RightTaylor

end Papers.arxiv_2401_01109
