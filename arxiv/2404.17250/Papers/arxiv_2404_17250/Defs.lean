module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.DirichletZeroDensity
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Shared Definitions for Logarithmic Derivatives Near the `1`-Line

This module provides the shared definitions and foundational properties (proved in Lean with
standard axioms) for the formalization of Zhonghua Li and Shengbo Zhao, *Omega Theorems for
Logarithmic Derivatives of Zeta and $L$-Functions Near the $1$-Line* (`arXiv:2404.17250v1`):

1. **Iterated logarithms (`iterLog2`, `iterLog3`)**: the doubly and triply iterated
   natural logarithms $\log_2 x = \log(\log x)$ and $\log_3 x = \log(\log(\log x))$, together with
   positivity, strict monotonicity, continuity, and asymptotic limit lemmas as $x \to \infty$.
2. **Riemann zeta near-$1$-line objects**: the abscissa
   $\sigma_A(T) = 1 - A / \log_2 T$ (`sigmaNearOneZeta`), zero-free rectangle predicate
   `IsZeroFreeRectZeta`, truncated von Mangoldt Dirichlet polynomial `truncVonMangoldtSum`,
   large-value set `largeLogDerivSet` ($\mathcal{M}(T, x)$), measurability and finite-volume
   properties, and unconditional boundedness above
   (`bddAbove_neg_re_logDeriv_riemannZeta_image_Icc`) of $-\mathrm{Re}(\zeta'/\zeta(\sigma + it))$
   on compact vertical segments $[a, b] \subset (0, \infty)$.
3. **Dirichlet $L$-function near-$1$-line objects**: the modulus-indexed
   abscissa $\sigma_A(q) = 1 - A / \log_2 q$ (`sigmaNearOneDirichlet`), zero-free rectangle
   predicate `IsZeroFreeRectDirichlet`, twisted truncated von Mangoldt sum
   `truncVonMangoldtTwistSum`, nonprincipal character finset `nonprincipalFinset` (with
   primitivity for prime moduli via `isPrimitive_of_ne_one_of_prime`), and large-value character
   finset `largeLogDerivFinset` ($\mathcal{N}(q, x)$).

## Main declarations

- `iterLog2`, `iterLog3`, `iterLog2_pos`, `iterLog3_pos`,
  `strictMonoOn_iterLog2`, `strictMonoOn_iterLog3`, `continuousOn_iterLog2`,
  `continuousOn_iterLog3`, `tendsto_iterLog2_atTop`, `tendsto_iterLog3_atTop`,
  `tendsto_iterLog2_div_iterLog3_atTop`, `tendsto_iterLog3_div_iterLog2_div_iterLog3_atTop`.
- `sigmaNearOneZeta`, `IsZeroFreeRectZeta`,
  `isZeroFreeRectZeta_of_riemannHypothesis`, `truncVonMangoldtSum`,
  `re_truncVonMangoldtSum_neg`, `norm_truncVonMangoldtSum_le`,
  `norm_truncVonMangoldtSum_le_of_nonneg`, `largeLogDerivSet`,
  `measurableSet_largeLogDerivSet`, `volume_largeLogDerivSet_lt_top`,
  `bddAbove_neg_re_logDeriv_riemannZeta_image_Icc`.
- `sigmaNearOneDirichlet`, `IsZeroFreeRectDirichlet`,
  `isZeroFreeRectDirichlet_of_hasNoZeroInBox`,
  `isZeroFreeRectDirichlet_of_riemannHypothesis`,
  `truncVonMangoldtTwistSum`,
  `norm_truncVonMangoldtTwistSum_le`,
  `norm_truncVonMangoldtTwistSum_le_of_nonneg`,
  `nonprincipalFinset`, `nonprincipalFinset_nonempty`,
  `isPrimitive_of_ne_one_of_prime`, `largeLogDerivFinset`.

## Source correspondence

- `PNMLB.tex`, Section 1 (`\label{Introduction}`, lines 183–238):
  notations $\log_2$, $\log_3$, $\sigma_A$, $\mathcal{M}(T, x)$, and
  $\mathcal{N}(q, x)$.
- `PNMLB.tex`, Section 2 (`\label{preliminarylemmas}`, lines 245–309): zero-free rectangles and
  truncated von Mangoldt Dirichlet polynomials.

## Formalization Notes

None.
-/

public section

open Filter Set MeasureTheory Finset RiemannZeta DirichletCharacter
open scoped Topology ComplexConjugate

namespace Papers.arxiv_2404_17250

/-! ### 1. Iterated Natural Logarithms -/

/-- Doubly iterated natural logarithm $\log_2 x := \log(\log x)$ on $\mathbb{R}$. -/
noncomputable def iterLog2 (x : ℝ) : ℝ :=
  Real.log (Real.log x)

/-- Triply iterated natural logarithm $\log_3 x := \log(\log(\log x))$ on $\mathbb{R}$. -/
noncomputable def iterLog3 (x : ℝ) : ℝ :=
  Real.log (Real.log (Real.log x))

/-- Definitional expansion of `iterLog2`. -/
theorem iterLog2_def (x : ℝ) : iterLog2 x = Real.log (Real.log x) := by
  rfl

/-- Definitional expansion of `iterLog3`. -/
theorem iterLog3_def (x : ℝ) : iterLog3 x = Real.log (Real.log (Real.log x)) := by
  rfl

/-- `iterLog3` is the natural logarithm of `iterLog2`. -/
theorem iterLog3_eq_log_iterLog2 (x : ℝ) : iterLog3 x = Real.log (iterLog2 x) := by
  rfl

/-- Exponential of `iterLog2 x` recovers `Real.log x` for $x > 1$. -/
theorem exp_iterLog2 {x : ℝ} (hx : 1 < x) : Real.exp (iterLog2 x) = Real.log x :=
  Real.exp_log (Real.log_pos hx)

/-- Strict positivity of `iterLog2 x` for $x > e$. -/
theorem iterLog2_pos {x : ℝ} (hx : Real.exp 1 < x) : 0 < iterLog2 x := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans hx
  exact Real.log_pos ((Real.lt_log_iff_exp_lt hx0).mpr hx)

/-- Nonnegativity of `iterLog2 x` for $x \ge e$. -/
theorem iterLog2_nonneg {x : ℝ} (hx : Real.exp 1 ≤ x) : 0 ≤ iterLog2 x := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  exact Real.log_nonneg ((Real.le_log_iff_exp_le hx0).mpr hx)

/-- Exponential of `iterLog3 x` recovers `iterLog2 x` for $x > e$. -/
theorem exp_iterLog3 {x : ℝ} (hx : Real.exp 1 < x) : Real.exp (iterLog3 x) = iterLog2 x :=
  Real.exp_log (iterLog2_pos hx)

/-- Strict positivity of `iterLog3 x` for $x > e^e$. -/
theorem iterLog3_pos {x : ℝ} (hx : Real.exp (Real.exp 1) < x) : 0 < iterLog3 x := by
  have hx0 : 0 < x := (Real.exp_pos _).trans hx
  have hlog : Real.exp 1 < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hx
  have hlog0 : 0 < Real.log x := (Real.exp_pos 1).trans hlog
  exact Real.log_pos ((Real.lt_log_iff_exp_lt hlog0).mpr hlog)

/-- Nonnegativity of `iterLog3 x` for $x \ge e^e$. -/
theorem iterLog3_nonneg {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) : 0 ≤ iterLog3 x := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hlog : Real.exp 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hlog0 : 0 < Real.log x := (Real.exp_pos 1).trans_le hlog
  exact Real.log_nonneg ((Real.le_log_iff_exp_le hlog0).mpr hlog)

/-- `iterLog2` is strictly monotone on $(e, \infty)$. -/
theorem strictMonoOn_iterLog2 : StrictMonoOn iterLog2 (Set.Ioi (Real.exp 1)) := by
  intro x hx y _ hxy
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hx
  exact Real.log_lt_log (Real.log_pos hx1) (Real.log_lt_log (zero_lt_one.trans hx1) hxy)

/-- Strict monotonicity of `iterLog2` for $e < x < y$. -/
theorem iterLog2_lt_iterLog2 {x y : ℝ} (hx : Real.exp 1 < x) (hxy : x < y) :
    iterLog2 x < iterLog2 y :=
  strictMonoOn_iterLog2 hx (hx.trans hxy) hxy

/-- Monotonicity of `iterLog2` for $e < x \le y$. -/
theorem iterLog2_le_iterLog2 {x y : ℝ} (hx : Real.exp 1 < x) (hxy : x ≤ y) :
    iterLog2 x ≤ iterLog2 y :=
  strictMonoOn_iterLog2.monotoneOn hx (hx.trans_le hxy) hxy

/-- `iterLog3` is strictly monotone on $(e^e, \infty)$. -/
theorem strictMonoOn_iterLog3 : StrictMonoOn iterLog3 (Set.Ioi (Real.exp (Real.exp 1))) := by
  intro x hx y hy hxy
  have he : Real.exp 1 < Real.exp (Real.exp 1) :=
    Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hx' : Real.exp 1 < x := he.trans hx
  have hy' : Real.exp 1 < y := he.trans hy
  exact Real.log_lt_log (iterLog2_pos hx') (strictMonoOn_iterLog2 hx' hy' hxy)

/-- Strict monotonicity of `iterLog3` for $e^e < x < y$. -/
theorem iterLog3_lt_iterLog3 {x y : ℝ} (hx : Real.exp (Real.exp 1) < x) (hxy : x < y) :
    iterLog3 x < iterLog3 y :=
  strictMonoOn_iterLog3 hx (hx.trans hxy) hxy

/-- Monotonicity of `iterLog3` for $e^e < x \le y$. -/
theorem iterLog3_le_iterLog3 {x y : ℝ} (hx : Real.exp (Real.exp 1) < x) (hxy : x ≤ y) :
    iterLog3 x ≤ iterLog3 y :=
  strictMonoOn_iterLog3.monotoneOn hx (hx.trans_le hxy) hxy

/-- Pointwise continuity of `iterLog2` at every $x > 1$. -/
theorem continuousAt_iterLog2 {x : ℝ} (hx : 1 < x) : ContinuousAt iterLog2 x :=
  (Real.continuousAt_log (Real.log_pos hx).ne').comp
    (Real.continuousAt_log (zero_lt_one.trans hx).ne')

/-- `iterLog2` is continuous on $(1, \infty)$. -/
theorem continuousOn_iterLog2 : ContinuousOn iterLog2 (Set.Ioi 1) :=
  fun _ hx ↦ (continuousAt_iterLog2 hx).continuousWithinAt

/-- Pointwise continuity of `iterLog3` at every $x > e$. -/
theorem continuousAt_iterLog3 {x : ℝ} (hx : Real.exp 1 < x) : ContinuousAt iterLog3 x :=
  (Real.continuousAt_log (iterLog2_pos hx).ne').comp
    (continuousAt_iterLog2 ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hx))

/-- `iterLog3` is continuous on $(e, \infty)$. -/
theorem continuousOn_iterLog3 : ContinuousOn iterLog3 (Set.Ioi (Real.exp 1)) :=
  fun _ hx ↦ (continuousAt_iterLog3 hx).continuousWithinAt

/-- `iterLog2 x` tends to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_iterLog2_atTop : Tendsto iterLog2 atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- `iterLog3 x` tends to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_iterLog3_atTop : Tendsto iterLog3 atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_iterLog2_atTop

/-- The ratio $\log_2 T / \log_3 T$ tends to $+\infty$ as $T \to +\infty$. -/
theorem tendsto_iterLog2_div_iterLog3_atTop :
    Tendsto (fun T ↦ iterLog2 T / iterLog3 T) atTop atTop := by
  have hlog_div : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog_div_pos : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog_div
      (eventually_gt_atTop (1 : ℝ) |>.mono fun y hy ↦
        div_pos (Real.log_pos hy) (zero_lt_one.trans hy))
  have hy_div_log : Tendsto (fun y : ℝ ↦ y / Real.log y) atTop atTop := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hlog_div_pos
  exact hy_div_log.comp tendsto_iterLog2_atTop

/-- The ratio $\log_3 T / (\log_2 T / \log_3 T) = (\log_3 T)^2 / \log_2 T$ tends to $0$ as
$T \to +\infty$. -/
theorem tendsto_iterLog3_div_iterLog2_div_iterLog3_atTop :
    Tendsto (fun T ↦ iterLog3 T / (iterLog2 T / iterLog3 T)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun y : ℝ ↦ (Real.log y) ^ 2 / y) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hcomp : Tendsto (fun T : ℝ ↦ (iterLog3 T) ^ 2 / iterLog2 T) atTop (𝓝 0) :=
    hsq.comp tendsto_iterLog2_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with T hT
  rw [div_div_eq_mul_div, sq]

/-- For any real exponent `p` and positive real exponent `r > 0`, `(Real.log x) ^ p / x ^ r → 0`
as `x → +∞`. -/
theorem tendsto_log_rpow_div_rpow_atTop (p : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ p / x ^ r) atTop (𝓝 0) := by
  by_cases hp : p ≤ 0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_neg_atTop hr) ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := zero_lt_one.trans hx
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
      positivity
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
      have hlog_ge1 : 1 ≤ Real.log x := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
      have hnum_le1 : (Real.log x) ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog_ge1 hp
      rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hx_pos.le _) hnum_le1
  · push Not at hp
    set n : ℕ := ⌈p⌉₊
    have hn_pos : 0 < n := Nat.ceil_pos.mpr hp
    have hp_le_n : p ≤ (n : ℝ) := Nat.le_ceil p
    have hbase : Tendsto (fun y : ℝ ↦ (Real.log y) ^ n / y) atTop (𝓝 0) := by
      simpa only [one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
    have hcomp :
        Tendsto (fun x : ℝ ↦ (r⁻¹) ^ n * ((Real.log (x ^ r)) ^ n / x ^ r)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (hbase.comp (tendsto_rpow_atTop hr)).const_mul ((r⁻¹) ^ n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := zero_lt_one.trans hx
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
      positivity
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
      have hlog_ge1 : 1 ≤ Real.log x := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
      have hnum_le : (Real.log x) ^ p ≤ (Real.log x) ^ n := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 hp_le_n
      have hrhs_eq : (r⁻¹) ^ n * ((Real.log (x ^ r)) ^ n / x ^ r) = (Real.log x) ^ n / x ^ r := by
        rw [Real.log_rpow hx_pos, mul_pow, mul_div_assoc', ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hr.ne', one_pow, one_mul]
      rw [hrhs_eq]
      exact div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg hx_pos.le _)

/-! ### 2. Riemann Zeta Near-`1`-Line Definitions and `sSup` Safety -/

/-- Near-$1$-line abscissa $\sigma_A(T) := 1 - A / \log_2 T$ for the Riemann zeta function. -/
noncomputable def sigmaNearOneZeta (A T : ℝ) : ℝ :=
  1 - A / iterLog2 T

/-- Definitional expansion of `sigmaNearOneZeta`. -/
theorem sigmaNearOneZeta_def (A T : ℝ) : sigmaNearOneZeta A T = 1 - A / iterLog2 T := by
  rfl

/-- Distance from the $1$-line: $1 - \sigma_A(T) = A / \log_2 T$. -/
theorem one_sub_sigmaNearOneZeta (A T : ℝ) : 1 - sigmaNearOneZeta A T = A / iterLog2 T :=
  sub_sub_cancel 1 _

/-- For $A > 0$ and $T > e$, the abscissa $\sigma_A(T)$ lies strictly to the left of $1$. -/
theorem sigmaNearOneZeta_lt_one {A T : ℝ} (hA : 0 < A) (hT : Real.exp 1 < T) :
    sigmaNearOneZeta A T < 1 :=
  sub_lt_self 1 (div_pos hA (iterLog2_pos hT))

/-- For fixed $A \in \mathbb{R}$, $\sigma_A(T) \to 1$ as $T \to +\infty$. -/
theorem tendsto_sigmaNearOneZeta_atTop (A : ℝ) :
    Tendsto (sigmaNearOneZeta A) atTop (𝓝 1) := by
  unfold sigmaNearOneZeta
  simpa only [sub_zero] using
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_iterLog2_atTop)

/-- Zero-free rectangle predicate for $\zeta(s)$: $\zeta(s) \neq 0$ for all $s \in \mathbb{C}$
with $\sigma_0 < \mathrm{Re}(s) \le 1$ and $|\mathrm{Im}(s) - t| \le Y + 2$. -/
def IsZeroFreeRectZeta (σ₀ t Y : ℝ) : Prop :=
  ∀ s : ℂ, σ₀ < s.re → s.re ≤ 1 → |s.im - t| ≤ Y + 2 → riemannZeta s ≠ 0

/-- Definitional expansion of `IsZeroFreeRectZeta`. -/
theorem isZeroFreeRectZeta_def (σ₀ t Y : ℝ) :
    IsZeroFreeRectZeta σ₀ t Y =
      ∀ s : ℂ, σ₀ < s.re → s.re ≤ 1 → |s.im - t| ≤ Y + 2 → riemannZeta s ≠ 0 := by
  rfl

@[simp, grind =]
theorem isZeroFreeRectZeta_iff {σ₀ t Y : ℝ} :
    IsZeroFreeRectZeta σ₀ t Y ↔
      ∀ s : ℂ, σ₀ < s.re → s.re ≤ 1 → |s.im - t| ≤ Y + 2 → riemannZeta s ≠ 0 :=
  Iff.rfl

/-- Monotonicity of `IsZeroFreeRectZeta` under shrinking the horizontal or vertical extent
of the rectangle. -/
theorem IsZeroFreeRectZeta.mono {σ₀ σ₀' t Y Y' : ℝ} (h : IsZeroFreeRectZeta σ₀ t Y)
    (hσ : σ₀ ≤ σ₀') (hY : Y' ≤ Y) : IsZeroFreeRectZeta σ₀' t Y' :=
  fun s hlo hhi him ↦ h s (hσ.trans_lt hlo) hhi (him.trans (by linarith))

/-- Under `RiemannHypothesis`, every rectangle $(\sigma_0, 1] \times [t - Y - 2, t + Y + 2]$ with
$\sigma_0 \ge 1 / 2$ and $t \ge Y + 3$ (which avoids the pole at $s = 1$) is zero-free for
$\zeta(s)$. -/
theorem isZeroFreeRectZeta_of_riemannHypothesis (hRH : RiemannHypothesis) {σ₀ t Y : ℝ}
    (hσ₀ : 1 / 2 ≤ σ₀) (ht : Y + 3 ≤ t) : IsZeroFreeRectZeta σ₀ t Y := by
  intro s hlo _ him
  have hs1 : s ≠ 1 := by
    intro hs
    have hsim : s.im = 0 := by simp [hs]
    have hlo_im := (abs_le.mp him).1
    linarith
  exact riemannZeta_ne_zero_of_half_lt_re hRH (hσ₀.trans_lt hlo) hs1

/-- Truncated von Mangoldt Dirichlet polynomial
$\sum_{1 \le n \le \lfloor Y \rfloor} \Lambda(n) n^{-(\sigma + it)}$. -/
noncomputable def truncVonMangoldtSum (Y σ t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)

/-- Definitional expansion of `truncVonMangoldtSum`. -/
theorem truncVonMangoldtSum_def (Y σ t : ℝ) :
    truncVonMangoldtSum Y σ t =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  rfl

/-- Negating the vertical parameter $t$ conjugates `truncVonMangoldtSum`. -/
theorem truncVonMangoldtSum_neg (Y σ t : ℝ) :
    truncVonMangoldtSum Y σ (-t) = conj (truncVonMangoldtSum Y σ t) := by
  rw [truncVonMangoldtSum_def, truncVonMangoldtSum_def, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have harg : ((n : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hn_nn]
    exact Real.pi_ne_zero.symm
  have hconj_exp :
      ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = conj ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    simp
  rw [map_div₀, Complex.conj_ofReal, ← Complex.ofReal_natCast, hconj_exp,
    Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

/-- The real part of `truncVonMangoldtSum` is an even function of $t$. -/
theorem re_truncVonMangoldtSum_neg (Y σ t : ℝ) :
    (truncVonMangoldtSum Y σ (-t)).re = (truncVonMangoldtSum Y σ t).re := by
  rw [truncVonMangoldtSum_neg, Complex.conj_re]

/-- Triangle-inequality bound for `truncVonMangoldtSum` at arbitrary real abscissa $\sigma$. -/
theorem norm_truncVonMangoldtSum_le (Y σ t : ℝ) :
    ‖truncVonMangoldtSum Y σ t‖ ≤
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.norm_natCast_cpow_of_pos hn_pos]
  simp

/-- For $\sigma \ge 0$, `truncVonMangoldtSum Y σ t` is bounded in norm by Chebyshev's summatory
function $\psi(Y)$. -/
theorem norm_truncVonMangoldtSum_le_of_nonneg (Y : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) :
    ‖truncVonMangoldtSum Y σ t‖ ≤ Chebyshev.psi Y := by
  refine (norm_truncVonMangoldtSum_le Y σ t).trans ?_
  rw [Chebyshev.psi_eq_sum_Icc]
  have hsub : Finset.Icc 1 ⌊Y⌋₊ ⊆ Finset.Icc 0 ⌊Y⌋₊ :=
    Finset.Icc_subset_Icc_left (Nat.zero_le 1)
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      ArithmeticFunction.vonMangoldt_nonneg)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1
  exact div_le_self ArithmeticFunction.vonMangoldt_nonneg (Real.one_le_rpow hn1 hσ)

/-- The set $\mathcal{M}(T, x)$ of heights $t \in [T^\beta, T]$ where
$-\mathrm{Re}(\zeta'/\zeta(\sigma_A(T) + it))$ exceeds
$(\log_2 T / \log_3 T)(((e^A - 1)/A) \log_3 T - x)$. -/
noncomputable def largeLogDerivSet (A β T x : ℝ) : Set ℝ :=
  {t : ℝ | t ∈ Set.Icc (T ^ β) T ∧
    (iterLog2 T / iterLog3 T) * ((Real.exp A - 1) / A * iterLog3 T - x) ≤
      -(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re}

/-- Definitional expansion of `largeLogDerivSet`. -/
theorem largeLogDerivSet_def (A β T x : ℝ) :
    largeLogDerivSet A β T x =
      {t : ℝ | t ∈ Set.Icc (T ^ β) T ∧
        (iterLog2 T / iterLog3 T) * ((Real.exp A - 1) / A * iterLog3 T - x) ≤
          -(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re} := by
  rfl

@[simp, grind =]
theorem mem_largeLogDerivSet_iff {A β T x t : ℝ} :
    t ∈ largeLogDerivSet A β T x ↔
      t ∈ Set.Icc (T ^ β) T ∧
        (iterLog2 T / iterLog3 T) * ((Real.exp A - 1) / A * iterLog3 T - x) ≤
          -(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re :=
  Iff.rfl

/-- `largeLogDerivSet A β T x` is contained in the interval $[T^\beta, T]$. -/
theorem largeLogDerivSet_subset_Icc (A β T x : ℝ) :
    largeLogDerivSet A β T x ⊆ Set.Icc (T ^ β) T :=
  fun _ ht ↦ ht.1

/-- Measurability of $t \mapsto \mathrm{logDeriv}\,\zeta(\sigma + it)$ along any vertical line
$t \in \mathbb{R}$. -/
private lemma measurable_logDeriv_riemannZeta_vertical (σ : ℝ) :
    Measurable (fun t : ℝ ↦ logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  set γ : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  have hγ_meas : Measurable γ := by fun_prop
  have hζ₁_c2 : ContDiff ℂ 2 riemannZeta₁ := differentiable_riemannZeta₁.contDiff
  have hζ₁_cont : Continuous riemannZeta₁ := differentiable_riemannZeta₁.continuous
  have hdζ₁_cont : Continuous (deriv riemannZeta₁) :=
    hζ₁_c2.continuous_deriv (by norm_num)
  set v₀ : ℝ → ℂ := fun t ↦ (γ t - 1)⁻¹ * riemannZeta₁ (γ t)
  set v₁ : ℝ → ℂ := fun t ↦
    (-1 / (γ t - 1) ^ 2) * riemannZeta₁ (γ t) + (γ t - 1)⁻¹ * deriv riemannZeta₁ (γ t)
  have hv₀_meas : Measurable v₀ :=
    ((hγ_meas.sub measurable_const).inv).mul (hζ₁_cont.measurable.comp hγ_meas)
  have hv₁_meas : Measurable v₁ :=
    ((measurable_const.div ((hγ_meas.sub measurable_const).pow_const 2)).mul
      (hζ₁_cont.measurable.comp hγ_meas)).add
      (((hγ_meas.sub measurable_const).inv).mul (hdζ₁_cont.measurable.comp hγ_meas))
  have hγ_ne1 : ∀ {t : ℝ}, t ≠ 0 → γ t ≠ 1 := fun ht0 h ↦
    ht0 (by simpa [γ] using congrArg Complex.im h)
  have hu₀_eq : ∀ t : ℝ,
      riemannZeta (γ t) = if t = 0 then riemannZeta (γ 0) else v₀ t := by
    intro t
    split_ifs with ht0
    · rw [ht0]
    · exact riemannZeta_eq_inv_sub_mul (hγ_ne1 ht0)
  have hu₁_eq : ∀ t : ℝ,
      deriv riemannZeta (γ t) = if t = 0 then deriv riemannZeta (γ 0) else v₁ t := by
    intro t
    split_ifs with ht0
    · rw [ht0]
    · have hs1 : γ t ≠ 1 := hγ_ne1 ht0
      have hev : riemannZeta =ᶠ[𝓝 (γ t)] fun z : ℂ ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
        filter_upwards [isOpen_ne.mem_nhds hs1] with z hz using riemannZeta_eq_inv_sub_mul hz
      rw [hev.deriv_eq]
      have hd1 : HasDerivAt (fun z : ℂ ↦ (z - 1)⁻¹) (-1 / (γ t - 1) ^ 2) (γ t) := by
        simpa using ((hasDerivAt_id (γ t)).sub_const (1 : ℂ)).fun_inv (sub_ne_zero.mpr hs1)
      have hd2 : HasDerivAt riemannZeta₁ (deriv riemannZeta₁ (γ t)) (γ t) :=
        (differentiable_riemannZeta₁ (γ t)).hasDerivAt
      exact (hd1.mul hd2).deriv
  have hfn : (fun t : ℝ ↦ logDeriv riemannZeta (γ t)) =
      fun t : ℝ ↦ (if t = 0 then deriv riemannZeta (γ 0) else v₁ t) /
        (if t = 0 then riemannZeta (γ 0) else v₀ t) := by
    ext t
    rw [logDeriv_apply, hu₁_eq t, hu₀_eq t]
  rw [hfn]
  exact (Measurable.ite (measurableSet_singleton 0) measurable_const hv₁_meas).div
    (Measurable.ite (measurableSet_singleton 0) measurable_const hv₀_meas)

/-- `largeLogDerivSet A β T x` is Borel measurable in $\mathbb{R}$. -/
theorem measurableSet_largeLogDerivSet (A β T x : ℝ) :
    MeasurableSet (largeLogDerivSet A β T x) := by
  rw [largeLogDerivSet_def, Set.ofPred_and]
  refine measurableSet_Icc.inter ?_
  have hmeas : Measurable
      (fun t : ℝ ↦
        -(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re) :=
    (Complex.continuous_re.measurable.comp
      (measurable_logDeriv_riemannZeta_vertical (sigmaNearOneZeta A T))).neg
  exact measurableSet_le measurable_const hmeas

/-- `largeLogDerivSet A β T x` has finite Lebesgue volume. -/
theorem volume_largeLogDerivSet_lt_top (A β T x : ℝ) :
    MeasureTheory.volume (largeLogDerivSet A β T x) < ⊤ :=
  (measure_mono (largeLogDerivSet_subset_Icc A β T x)).trans_lt
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- The Lebesgue volume of `largeLogDerivSet A β T x` is not $\top$. -/
theorem volume_largeLogDerivSet_ne_top (A β T x : ℝ) :
    MeasureTheory.volume (largeLogDerivSet A β T x) ≠ ⊤ :=
  (volume_largeLogDerivSet_lt_top A β T x).ne

/-- Local upper bound on $-\mathrm{Re}(\zeta'/\zeta(\sigma + it))$ near any positive height
$t_0 > 0$: even if $\zeta(\sigma + it_0) = 0$ of multiplicity $m \ge 1$, the singular polar term
$m / (i(t - t_0))$ is purely imaginary along the vertical line, so its real part vanishes. -/
private lemma exists_nhds_le_neg_re_logDeriv_riemannZeta (σ : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ U ∈ 𝓝 t₀, ∃ M : ℝ, ∀ t ∈ U,
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤ M := by
  set γ : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  set s₀ : ℂ := γ t₀
  have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ ht₀.ne' (by simpa [s₀, γ] using congrArg Complex.im h)
  obtain ⟨g, hg_an, hg_ne, hfg⟩ :=
    (analyticAt_riemannZeta₁ s₀).analyticOrderAt_ne_top.mp (analyticOrderAt_riemannZeta₁_ne_top s₀)
  set m : ℕ := analyticOrderNatAt riemannZeta₁ s₀
  set h : ℂ → ℂ := fun z ↦ (z - 1)⁻¹ * g z
  have hh_an : AnalyticAt ℂ h s₀ :=
    ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hs₀_ne1)).mul hg_an
  have hh_ne : h s₀ ≠ 0 :=
    mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hs₀_ne1)) hg_ne
  have hζ_ev : riemannZeta =ᶠ[𝓝 s₀] fun z : ℂ ↦ (z - s₀) ^ m * h z := by
    filter_upwards [isOpen_ne.mem_nhds hs₀_ne1, hfg] with z hz1 hzg
    rw [riemannZeta_eq_inv_sub_mul hz1, hzg]
    simp only [h, smul_eq_mul]
    ring
  obtain ⟨W₁, hW₁_sub, hW₁_open, hs₀_W₁⟩ := mem_nhds_iff.mp hζ_ev
  obtain ⟨W₂, hW₂_sub, hW₂_open, hs₀_W₂⟩ :=
    mem_nhds_iff.mp (hh_an.eventually_analyticAt.and (hh_an.continuousAt.eventually_ne hh_ne))
  set W : Set ℂ := W₁ ∩ W₂
  have hW_open : IsOpen W := hW₁_open.inter hW₂_open
  have hs₀_W : s₀ ∈ W := ⟨hs₀_W₁, hs₀_W₂⟩
  have hlogh_cont : ContinuousAt (fun t : ℝ ↦ -(logDeriv h (γ t)).re) t₀ := by
    have hγ_cont : ContinuousAt γ t₀ := by fun_prop
    have hlh : ContinuousAt (logDeriv h) (γ t₀) := by
      have hfn : logDeriv h = fun z ↦ deriv h z / h z := by ext z; exact logDeriv_apply h z
      rw [hfn]
      exact hh_an.deriv.continuousAt.div hh_an.continuousAt hh_ne
    have hlh_comp : ContinuousAt (fun t : ℝ ↦ logDeriv h (γ t)) t₀ :=
      ContinuousAt.comp (f := γ) (g := logDeriv h) hlh hγ_cont
    exact (Complex.continuous_re.continuousAt.comp hlh_comp).neg
  have hlt_lim : -(logDeriv h s₀).re < -(logDeriv h s₀).re + 1 := lt_add_one _
  have hV : ∀ᶠ t : ℝ in 𝓝 t₀, -(logDeriv h (γ t)).re < -(logDeriv h s₀).re + 1 :=
    hlogh_cont.eventually (gt_mem_nhds hlt_lim)
  have hγW : γ ⁻¹' W ∈ 𝓝 t₀ := (by fun_prop : Continuous γ).continuousAt.preimage_mem_nhds
    (hW_open.mem_nhds hs₀_W)
  refine ⟨{t | -(logDeriv h (γ t)).re < -(logDeriv h s₀).re + 1} ∩ γ ⁻¹' W,
    Filter.inter_mem hV hγW,
    max (-(logDeriv riemannZeta s₀).re) (-(logDeriv h s₀).re + 1), ?_⟩
  rintro t ⟨htV, htW⟩
  rcases eq_or_ne t t₀ with rfl | htt₀
  · exact le_max_left _ _
  · refine ( ?_ : -(logDeriv riemannZeta (γ t)).re = -(logDeriv h (γ t)).re).trans_le
      (htV.le.trans (le_max_right _ _))
    have hγt_ne : γ t ≠ s₀ := fun heq ↦ htt₀ (by simpa [s₀, γ] using congrArg Complex.im heq)
    have hev_t : riemannZeta =ᶠ[𝓝 (γ t)] fun z : ℂ ↦ (z - s₀) ^ m * h z :=
      Filter.eventually_of_mem (hW_open.mem_nhds htW) fun z hz ↦ hW₁_sub hz.1
    have hlog_eq : logDeriv riemannZeta (γ t) =
        logDeriv (fun z : ℂ ↦ (z - s₀) ^ m * h z) (γ t) := by
      rw [logDeriv_apply, logDeriv_apply, hev_t.deriv_eq, hW₁_sub htW.1]
    have hpow_ne : (γ t - s₀) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hγt_ne)
    have hht_an : AnalyticAt ℂ h (γ t) := (hW₂_sub htW.2).1
    have hht_ne : h (γ t) ≠ 0 := (hW₂_sub htW.2).2
    have hmul := logDeriv_mul (x := γ t) (f := fun z : ℂ ↦ (z - s₀) ^ m) (g := h)
      hpow_ne hht_ne (by fun_prop) hht_an.differentiableAt
    have hpow_ld : logDeriv (fun z : ℂ ↦ (z - s₀) ^ m) (γ t) = (m : ℂ) / (γ t - s₀) := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · simp [hm0, logDeriv_apply]
      · rw [logDeriv_apply]
        have hd : deriv (fun z : ℂ ↦ (z - s₀) ^ m) (γ t) =
            (m : ℂ) * (γ t - s₀) ^ (m - 1) := by simp
        rw [hd]
        have hsub_ne : γ t - s₀ ≠ 0 := sub_ne_zero.mpr hγt_ne
        have hsplit : (γ t - s₀) ^ m = (γ t - s₀) ^ (m - 1) * (γ t - s₀) := by
          rw [← pow_succ, Nat.sub_add_cancel hm_pos]
        rw [hsplit]
        field_simp [hsub_ne, pow_ne_zero _ hsub_ne]
    have hdiff_im : γ t - s₀ = ((t - t₀ : ℝ) : ℂ) * Complex.I := by
      dsimp only [s₀, γ]
      push_cast
      ring
    have hre_zero : ((m : ℂ) / (γ t - s₀)).re = 0 := by
      rw [hdiff_im, div_mul_eq_div_div, div_eq_mul_inv, Complex.inv_I]
      have him0 : ((m : ℂ) / ((t : ℂ) - (t₀ : ℂ))).im = 0 := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
        exact Complex.ofReal_im _
      simp [him0]
    change -(logDeriv riemannZeta (γ t)).re = -(logDeriv h (γ t)).re
    rw [hlog_eq]
    have hmul' : logDeriv (fun z : ℂ ↦ (z - s₀) ^ m * h z) (γ t) =
        logDeriv (fun z : ℂ ↦ (z - s₀) ^ m) (γ t) + logDeriv h (γ t) := hmul
    rw [hmul', hpow_ld, Complex.add_re, hre_zero, zero_add]

/-- Unconditional boundedness above of $-\mathrm{Re}(\zeta'/\zeta(\sigma + it))$ on any compact
vertical segment $t \in [a, b]$ with $0 < a \le b$, ensuring `sSup` on $[a, b]$ never defaults to
Mathlib's unbounded $0$ value even if $\zeta(s)$ has zeros on the segment. -/
theorem bddAbove_neg_re_logDeriv_riemannZeta_image_Icc (σ : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    BddAbove ((fun t : ℝ ↦ -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re) ''
      Set.Icc a b) := by
  set F : ℝ → ℝ := fun t ↦ -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re
  have hloc : ∀ x : Set.Icc a b, ∃ U : Set ℝ, IsOpen U ∧ (x : ℝ) ∈ U ∧
      ∃ M : ℝ, ∀ t ∈ U, F t ≤ M := by
    intro x
    obtain ⟨V, hV, M, hM⟩ :=
      exists_nhds_le_neg_re_logDeriv_riemannZeta σ (ha.trans_le x.2.1)
    obtain ⟨U, hUV, hU_open, hxU⟩ := mem_nhds_iff.mp hV
    exact ⟨U, hU_open, hxU, M, fun t ht ↦ hM t (hUV ht)⟩
  choose U hU_open hxU M hM using hloc
  obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover U hU_open fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have ha_mem : a ∈ ⋃ i ∈ S, U i := hS_cov (Set.left_mem_Icc.mpr hab)
  obtain ⟨i₀, hi₀, _⟩ := Set.mem_iUnion₂.mp ha_mem
  have hS_ne : S.Nonempty := ⟨i₀, hi₀⟩
  refine ⟨S.sup' hS_ne M, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp (hS_cov ht)
  exact (hM i t hti).trans (Finset.le_sup' M hi)

/-! ### 3. Dirichlet `L`-Function Near-`1`-Line Definitions -/

/-- Near-$1$-line abscissa $\sigma_A(q) := 1 - A / \log_2 q$ for Dirichlet $L$-functions modulo
$q$. -/
noncomputable def sigmaNearOneDirichlet (A : ℝ) (q : ℕ) : ℝ :=
  1 - A / iterLog2 (q : ℝ)

/-- Definitional expansion of `sigmaNearOneDirichlet`. -/
theorem sigmaNearOneDirichlet_def (A : ℝ) (q : ℕ) :
    sigmaNearOneDirichlet A q = 1 - A / iterLog2 (q : ℝ) := by
  rfl

/-- Compatibility between `sigmaNearOneDirichlet` and `sigmaNearOneZeta`. -/
theorem sigmaNearOneDirichlet_eq_zeta (A : ℝ) (q : ℕ) :
    sigmaNearOneDirichlet A q = sigmaNearOneZeta A (q : ℝ) := by
  rfl

/-- Distance from the $1$-line: $1 - \sigma_A(q) = A / \log_2 q$. -/
theorem one_sub_sigmaNearOneDirichlet (A : ℝ) (q : ℕ) :
    1 - sigmaNearOneDirichlet A q = A / iterLog2 (q : ℝ) :=
  sub_sub_cancel 1 _

/-- For $A > 0$ and $q \ge 3$, the abscissa $\sigma_A(q)$ lies strictly to the left of $1$. -/
theorem sigmaNearOneDirichlet_lt_one {A : ℝ} {q : ℕ} (hA : 0 < A) (hq : 3 ≤ q) :
    sigmaNearOneDirichlet A q < 1 := by
  have hq_gt : Real.exp 1 < (q : ℝ) := by
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith [Real.exp_one_lt_d9]
  exact sigmaNearOneZeta_lt_one hA hq_gt

/-- For fixed $A \in \mathbb{R}$, $\sigma_A(q) \to 1$ as $q \to \infty$. -/
theorem tendsto_sigmaNearOneDirichlet_atTop (A : ℝ) :
    Tendsto (sigmaNearOneDirichlet A) atTop (𝓝 1) := by
  have hfn : sigmaNearOneDirichlet A = fun q : ℕ ↦ sigmaNearOneZeta A (q : ℝ) := by
    ext q
    exact sigmaNearOneDirichlet_eq_zeta A q
  rw [hfn]
  exact (tendsto_sigmaNearOneZeta_atTop A).comp tendsto_natCast_atTop_atTop

/-- Zero-free rectangle predicate for $L(s, \chi)$: $L(s, \chi) \neq 0$ for all $s \in \mathbb{C}$
with $\sigma_0 < \mathrm{Re}(s) \le 1$ and $|\mathrm{Im}(s) - t| \le Y + 2$. -/
def IsZeroFreeRectDirichlet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ₀ t Y : ℝ) : Prop :=
  ∀ s : ℂ, σ₀ < s.re → s.re ≤ 1 → |s.im - t| ≤ Y + 2 → χ.LFunction s ≠ 0

/-- Definitional expansion of `IsZeroFreeRectDirichlet`. -/
theorem isZeroFreeRectDirichlet_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ₀ t Y : ℝ) :
    IsZeroFreeRectDirichlet χ σ₀ t Y =
      ∀ s : ℂ, σ₀ < s.re → s.re ≤ 1 → |s.im - t| ≤ Y + 2 → χ.LFunction s ≠ 0 := by
  rfl

@[simp, grind =]
theorem isZeroFreeRectDirichlet_iff {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {σ₀ t Y : ℝ} :
    IsZeroFreeRectDirichlet χ σ₀ t Y ↔
      ∀ s : ℂ, σ₀ < s.re → s.re ≤ 1 → |s.im - t| ≤ Y + 2 → χ.LFunction s ≠ 0 :=
  Iff.rfl

/-- Monotonicity of `IsZeroFreeRectDirichlet` under shrinking the horizontal or vertical
extent of the rectangle. -/
theorem IsZeroFreeRectDirichlet.mono {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {σ₀ σ₀' t Y Y' : ℝ}
    (h : IsZeroFreeRectDirichlet χ σ₀ t Y) (hσ : σ₀ ≤ σ₀') (hY : Y' ≤ Y) :
    IsZeroFreeRectDirichlet χ σ₀' t Y' :=
  fun s hlo hhi him ↦ h s (hσ.trans_lt hlo) hhi (him.trans (by linarith))

/-- A centered zero-free box $[\sigma_0, 1] \times [-H, H]$ with $|t| + Y + 2 \le H$ implies
`IsZeroFreeRectDirichlet χ σ₀ t Y`. -/
theorem isZeroFreeRectDirichlet_of_hasNoZeroInBox {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {σ₀ t Y H : ℝ} (h : PaperLib.DirichletCharacter.HasNoZeroInBox χ σ₀ H)
    (ht : |t| + Y + 2 ≤ H) :
    IsZeroFreeRectDirichlet χ σ₀ t Y := by
  intro s hlo hhi him
  have hsim : |s.im| ≤ H := by
    have htri : |s.im| - |t| ≤ |s.im - t| := abs_sub_abs_le_abs_sub s.im t
    linarith
  exact (PaperLib.DirichletCharacter.hasNoZeroInBox_iff χ σ₀ H).mp h s hlo.le hhi hsim

/-- Under `DirichletCharacter.RiemannHypothesis` for a nonprincipal character $\chi \neq 1$, every
rectangle $(\sigma_0, 1] \times [t - Y - 2, t + Y + 2]$ with $\sigma_0 \ge 1 / 2$ is zero-free for
$L(s, \chi)$. -/
theorem isZeroFreeRectDirichlet_of_riemannHypothesis {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q}
    (hRH : χ.RiemannHypothesis) (hχ : χ ≠ 1) {σ₀ : ℝ} (hσ₀ : 1 / 2 ≤ σ₀) (t Y : ℝ) :
    IsZeroFreeRectDirichlet χ σ₀ t Y :=
  fun _ hlo _ _ ↦ hRH.LFunction_ne_zero_of_half_lt_re_of_ne_one hχ (hσ₀.trans_lt hlo)

/-- Character-twisted truncated von Mangoldt Dirichlet polynomial
$\sum_{1 \le n \le \lfloor Y \rfloor} \Lambda(n) \chi(n) n^{-(\sigma + it)}$. -/
noncomputable def truncVonMangoldtTwistSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (Y σ t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ n / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)

/-- Definitional expansion of `truncVonMangoldtTwistSum`. -/
theorem truncVonMangoldtTwistSum_def {q : ℕ} (χ : DirichletCharacter ℂ q) (Y σ t : ℝ) :
    truncVonMangoldtTwistSum χ Y σ t =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ n /
          (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  rfl

/-- Triangle-inequality bound for `truncVonMangoldtTwistSum` at arbitrary real abscissa $\sigma$. -/
theorem norm_truncVonMangoldtTwistSum_le {q : ℕ} (χ : DirichletCharacter ℂ q) (Y σ t : ℝ) :
    ‖truncVonMangoldtTwistSum χ Y σ t‖ ≤
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.norm_natCast_cpow_of_pos hn_pos]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n))
    (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

/-- For $\sigma \ge 0$, `truncVonMangoldtTwistSum χ Y σ t` is bounded in norm by Chebyshev's
summatory function $\psi(Y)$. -/
theorem norm_truncVonMangoldtTwistSum_le_of_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q)
    (Y : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) :
    ‖truncVonMangoldtTwistSum χ Y σ t‖ ≤ Chebyshev.psi Y := by
  refine (norm_truncVonMangoldtTwistSum_le χ Y σ t).trans ?_
  rw [Chebyshev.psi_eq_sum_Icc]
  have hsub : Finset.Icc 1 ⌊Y⌋₊ ⊆ Finset.Icc 0 ⌊Y⌋₊ :=
    Finset.Icc_subset_Icc_left (Nat.zero_le 1)
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      ArithmeticFunction.vonMangoldt_nonneg)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1
  exact div_le_self ArithmeticFunction.vonMangoldt_nonneg (Real.one_le_rpow hn1 hσ)

/-- Finite set of all nonprincipal complex Dirichlet characters modulo $q$. -/
noncomputable def nonprincipalFinset (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  @Finset.filter (DirichletCharacter ℂ q) (fun χ ↦ χ ≠ 1) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `nonprincipalFinset`. -/
theorem nonprincipalFinset_def (q : ℕ) :
    nonprincipalFinset q =
      @Finset.filter (DirichletCharacter ℂ q) (fun χ ↦ χ ≠ 1) (Classical.decPred _)
        Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_nonprincipalFinset {q : ℕ} {χ : DirichletCharacter ℂ q} :
    χ ∈ nonprincipalFinset q ↔ χ ≠ 1 := by
  simp [nonprincipalFinset]

/-- For every modulus $q \ge 3$, there exists at least one nonprincipal complex Dirichlet character
modulo $q$. -/
theorem nonprincipalFinset_nonempty {q : ℕ} (hq : 3 ≤ q) :
    (nonprincipalFinset q).Nonempty := by
  have hq0 : NeZero q := ⟨by omega⟩
  have hcard : Nat.card (DirichletCharacter ℂ q) = q.totient :=
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have htot_pos : 0 < q.totient := Nat.totient_pos.mpr (by omega)
  have htot_even : _root_.Even q.totient := Nat.totient_even (by omega)
  obtain ⟨k, hk⟩ := htot_even
  have hgt1 : 1 < Nat.card (DirichletCharacter ℂ q) := by omega
  have hnt : Nontrivial (DirichletCharacter ℂ q) := Finite.one_lt_card_iff_nontrivial.mp hgt1
  obtain ⟨χ, hχ⟩ := exists_ne (1 : DirichletCharacter ℂ q)
  exact ⟨χ, mem_nonprincipalFinset.mpr hχ⟩

/-- Every nonprincipal Dirichlet character modulo a prime $q$ is primitive. -/
theorem isPrimitive_of_ne_one_of_prime {q : ℕ} (hq : q.Prime) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have hc_ne1 : χ.conductor ≠ 1 := fun h1 ↦ hχ (by
    have hfac := χ.factorsThrough_conductor
    rw [h1] at hfac
    exact (factorsThrough_one_iff χ).mp hfac)
  have hcq : χ.conductor = q :=
    (hq.eq_one_or_self_of_dvd _ χ.conductor_dvd_level).resolve_left hc_ne1
  exact (isPrimitive_def χ).mpr hcq

/-- The finite set $\mathcal{N}(q, x)$ of Dirichlet characters $\chi$ modulo $q$ for which
$-\mathrm{Re}(L'/L(\sigma_A(q), \chi))$ exceeds
$(\log_2 q / \log_3 q)(((e^A - 1)/A) \log_3 q - x)$. -/
noncomputable def largeLogDerivFinset (A : ℝ) (q : ℕ) [NeZero q] (x : ℝ) :
    Finset (DirichletCharacter ℂ q) :=
  @Finset.filter (DirichletCharacter ℂ q)
    (fun χ ↦ (iterLog2 (q : ℝ) / iterLog3 (q : ℝ)) *
      ((Real.exp A - 1) / A * iterLog3 (q : ℝ) - x) ≤
      -(logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)).re)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `largeLogDerivFinset`. -/
theorem largeLogDerivFinset_def (A : ℝ) (q : ℕ) [NeZero q] (x : ℝ) :
    largeLogDerivFinset A q x =
      @Finset.filter (DirichletCharacter ℂ q)
        (fun χ ↦ (iterLog2 (q : ℝ) / iterLog3 (q : ℝ)) *
          ((Real.exp A - 1) / A * iterLog3 (q : ℝ) - x) ≤
          -(logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)).re)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_largeLogDerivFinset {A : ℝ} {q : ℕ} [NeZero q] {x : ℝ}
    {χ : DirichletCharacter ℂ q} :
    χ ∈ largeLogDerivFinset A q x ↔
      (iterLog2 (q : ℝ) / iterLog3 (q : ℝ)) *
        ((Real.exp A - 1) / A * iterLog3 (q : ℝ) - x) ≤
        -(logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)).re := by
  simp [largeLogDerivFinset]

end Papers.arxiv_2404_17250

end
