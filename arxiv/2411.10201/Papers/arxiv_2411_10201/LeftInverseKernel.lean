module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Shahaf Nitzan, Jan-Fredrik
   Olsen, Eskil Rydhe, "A sharp higher order Sobolev embedding", arXiv:2411.10201v1,
   https://arxiv.org/abs/2411.10201v1, DOI: https://doi.org/10.1112/mtk.70012. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight

/-!
# Explicit Left-Inverse Kernels for Higher-Order Differential Operators

This module constructs and analyzes the explicit two-variable integral kernels $b_k(x, y)$ and
$B_k(x, y)$ associated with $k$ strictly increasing interpolation nodes $y_1 < \dots < y_k$ on
$\mathbb{R}$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_10201.bKernel`: the base piecewise-polynomial kernel $b_k(x, y)$.
- `Papers.arxiv_2411_10201.integral_bKernel_fst`,
  `Papers.arxiv_2411_10201.not_continuousAt_bKernel_zero`: vertical full-line integral
  $\int_{\mathbb{R}} b_k(x, y)\,dx = (-y)^k / k!$ and jump discontinuity across $x = 0$ for
  $y \ne 0$.
- `Papers.arxiv_2411_10201.posMonomial`: truncated monomial
  $f_k(y) = y^{k-1} \mathbf{1}_{y > 0}$.
- `Papers.arxiv_2411_10201.eq_X_pow_or_eq_zero_of_posMonomial_eq_eval`: zero-set rigidity for
  differences between $f_k$ and polynomials of degree at most $k - 1$ at $k + 1$ distinct points.
- `Papers.arxiv_2411_10201.lagrangeBasis`, `Papers.arxiv_2411_10201.BKernel`,
  `Papers.arxiv_2411_10201.BKernelPoly`: the Lagrange-corrected left-inverse kernel $B_k(x, y)$.
- `Papers.arxiv_2411_10201.continuous_BKernel_fst`,
  `Papers.arxiv_2411_10201.BKernel_of_le_first`,
  `Papers.arxiv_2411_10201.BKernel_of_last_le`,
  `Papers.arxiv_2411_10201.BKernel_nonneg_or_nonpos`,
  `Papers.arxiv_2411_10201.factorial_mul_integral_BKernel`,
  `Papers.arxiv_2411_10201.neg_pow_sub_sum_lagrangeBasis_eq_nodal`,
  `Papers.arxiv_2411_10201.BKernel_mul_abs_nodal`: structural, continuity, sign-constancy,
  and nodal vertical-integral identities for $B_k(x, y)$.

## Source correspondence

- `main.tex` (`arXiv:2411.10201v1`), Section 2.1–2.2:
  `\label{proposition:PropertiesOfBp1}` (`\label{vertical}`, `\label{limits}`),
  `\label{lemma:PropertiesOfB}`, `\label{proposition:PropertiesOfB2}` (`\label{horiz_zeros}`,
  `\label{cont_prop}`, `\label{out_of_y1_yk}`, `\label{constant_sign}`), and the nodal integral
  reduction on lines 361–368.

## Formalization notes

At $k = 1$, three boundary/continuity formulas in Section 2.1 require $k \ge 2$ (or a strict
sign guard at $y = 0$):
- At $k = 1, y = 0$, $\lim_{x \to 0^-} b_1(x, 0) = 0 \ne 1 = (-0)^0 / 0!$
  (`tendsto_bKernel_one_zero_nhdsWithin_Iio`, `not_tendsto_bKernel_one_zero_nhdsWithin_Iio_one`).
- At $k = 1, y_1 = 1, y = 2$, $x \mapsto B_1(x, 2)$ has jump discontinuities at $x = 1$ and
  $x = 2$ (`not_continuous_BKernel_one`).
- At $k = 1, y_1 = 1, x = 1, y = 0$, $B_1(1, 0) = 0 \ne 1$ (`BKernel_one_ne_formula_at_first`).
Exterior vanishing outside $[-1, 1]$ and constant sign in $x$ hold for all $k \ge 1$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_10201

open Filter MeasureTheory Polynomial Set

/-! ### Section 1: Base kernel `bKernel` and vertical/limit properties -/

/-- The base two-variable piecewise-polynomial kernel
$b_k(x, y) = \frac{(x - y)^{k - 1}}{(k - 1)!}
(\mathbf{1}_{y < x < 0} - \mathbf{1}_{0 \le x < y})$. -/
noncomputable def bKernel (k : ℕ) (x y : ℝ) : ℝ :=
  ((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
    ((if y < x ∧ x < 0 then (1 : ℝ) else 0) - (if 0 ≤ x ∧ x < y then (1 : ℝ) else 0))

/-- Unapplied function-level formula for `bKernel`. -/
theorem bKernel_def :
    bKernel = fun (k : ℕ) (x y : ℝ) ↦
      ((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        ((if y < x ∧ x < 0 then (1 : ℝ) else 0) - (if 0 ≤ x ∧ x < y then (1 : ℝ) else 0)) := by
  rfl

/-- Pointwise evaluation formula for `bKernel`. -/
@[simp]
theorem bKernel_apply (k : ℕ) (x y : ℝ) :
    bKernel k x y =
      ((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        ((if y < x ∧ x < 0 then (1 : ℝ) else 0) - (if 0 ≤ x ∧ x < y then (1 : ℝ) else 0)) := by
  rfl

private lemma bKernel_of_neg (k : ℕ) {x : ℝ} (hx : x < 0) (y : ℝ) :
    bKernel k x y =
      ((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) * (if y < x then 1 else 0) := by
  have h1 : (y < x ∧ x < 0) ↔ y < x := ⟨And.left, fun h ↦ ⟨h, hx⟩⟩
  have h2 : ¬ (0 ≤ x ∧ x < y) := fun h ↦ not_le_of_gt hx h.1
  simp only [bKernel_apply, h1, h2, ite_false, sub_zero]

private lemma bKernel_of_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    bKernel k x y =
      -((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) * (if x < y then 1 else 0) := by
  have h1 : ¬ (y < x ∧ x < 0) := fun h ↦ not_lt_of_ge hx h.2
  have h2 : (0 ≤ x ∧ x < y) ↔ x < y := ⟨And.right, fun h ↦ ⟨hx, h⟩⟩
  simp only [bKernel_apply, h1, h2, ite_false, zero_sub]
  split_ifs <;> ring

private lemma bKernel_eq_indicator_of_neg (m : ℕ) {y : ℝ} (hy : y < 0) :
    (fun x ↦ bKernel (m + 1) x y) =
      (Ioo y 0).indicator (fun x ↦ (x - y) ^ m / (m.factorial : ℝ)) := by
  ext x
  by_cases hx0 : x < 0
  · rw [bKernel_of_neg _ hx0]
    simp only [Nat.add_sub_cancel, indicator_apply, mem_Ioo]
    by_cases hyx : y < x
    · simp [hyx, hx0]
    · simp [hyx]
  · push Not at hx0
    rw [bKernel_of_nonneg _ hx0]
    have hnot : ¬ x < y := not_lt.mpr (le_trans hy.le hx0)
    have hnotIoo : x ∉ Ioo y 0 := fun h ↦ not_lt_of_ge hx0 h.2
    simp [hnot, hnotIoo]

private lemma bKernel_eq_zero_of_zero_snd (m : ℕ) (x : ℝ) :
    bKernel (m + 1) x 0 = 0 := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [bKernel_of_neg _ hx]
    simp [not_lt.mpr hx.le]
  · rw [bKernel_of_nonneg _ hx]
    simp [not_lt.mpr hx]

private lemma bKernel_eq_indicator_of_pos (m : ℕ) {y : ℝ} (hy : 0 < y) :
    (fun x ↦ bKernel (m + 1) x y) =
      (Ico 0 y).indicator (fun x ↦ -((x - y) ^ m / (m.factorial : ℝ))) := by
  ext x
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [bKernel_of_neg _ hx0]
    have hnot : ¬ y < x := not_lt.mpr (le_trans hx0.le hy.le)
    have hnotIco : x ∉ Ico 0 y := fun h ↦ not_le_of_gt hx0 h.1
    simp [hnot, hnotIco]
  · rw [bKernel_of_nonneg _ hx0]
    simp only [Nat.add_sub_cancel, indicator_apply, mem_Ico]
    by_cases hxy : x < y
    · simp [hx0, hxy]
    · simp [hxy]

/-- For every integer $k \ge 1$ and $y \in \mathbb{R}$, the vertical slice $x \mapsto b_k(x, y)$
is integrable over $\mathbb{R}$ with respect to Lebesgue measure. -/
theorem integrable_bKernel_fst {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    Integrable (fun x ↦ bKernel k x y) volume := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [bKernel_eq_indicator_of_neg m hy, integrable_indicator_iff measurableSet_Ioo]
    have hcont : Continuous (fun x : ℝ ↦ (x - y) ^ m / (m.factorial : ℝ)) := by fun_prop
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · simp only [bKernel_eq_zero_of_zero_snd]
    exact integrable_zero _ _ _
  · rw [bKernel_eq_indicator_of_pos m hy, integrable_indicator_iff measurableSet_Ico]
    have hcont : Continuous (fun x : ℝ ↦ -((x - y) ^ m / (m.factorial : ℝ))) := by fun_prop
    exact hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self

/-- For every integer $k \ge 1$ and $y \in \mathbb{R}$, the full-line integral of
$x \mapsto b_k(x, y)$ equals $(-y)^k / k!$. -/
theorem integral_bKernel_fst {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    (∫ x : ℝ, bKernel k x y) = (-y) ^ k / (k.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [bKernel_eq_indicator_of_neg m hy, integral_indicator measurableSet_Ioo,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hy.le]
    have hint : (∫ x in y..0, (x - y) ^ m / (m.factorial : ℝ)) =
        (∫ x in y..0, (x - y) ^ m) / (m.factorial : ℝ) :=
      intervalIntegral.integral_div (m.factorial : ℝ) (fun x ↦ (x - y) ^ m)
    rw [hint, intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ m) y, sub_self, zero_sub,
      integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, div_div]
  · simp only [bKernel_eq_zero_of_zero_snd, integral_zero, neg_zero,
      zero_pow (Nat.succ_ne_zero m), zero_div]
  · rw [bKernel_eq_indicator_of_pos m hy, integral_indicator measurableSet_Ico,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hy.le]
    have hint : (∫ x in (0 : ℝ)..y, -((x - y) ^ m / (m.factorial : ℝ))) =
        -(∫ x in (0 : ℝ)..y, (x - y) ^ m) / (m.factorial : ℝ) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_div, neg_div]
    rw [hint, intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ m) y, zero_sub, sub_self,
      integral_pow, zero_pow (Nat.succ_ne_zero m), zero_sub, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, ← neg_div, neg_neg, div_div]

/-- Evaluation of $b_k(0, y)$ at the origin $x = 0$. -/
theorem bKernel_zero_fst (k : ℕ) (y : ℝ) :
    bKernel k 0 y = if 0 < y then -((-y) ^ (k - 1) / ((k - 1).factorial : ℝ)) else 0 := by
  rw [bKernel_of_nonneg k (le_refl 0) y, zero_sub]
  split_ifs <;> ring

/-- Right-hand limit $\lim_{x \to 0^+} b_k(x, y)$ for all $k \ge 1$ and $y \in \mathbb{R}$. -/
theorem tendsto_bKernel_nhdsWithin_Ioi_zero {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    Tendsto (fun x ↦ bKernel k x y) (nhdsWithin 0 (Ioi 0))
      (nhds (if 0 < y then -((-y) ^ (k - 1) / ((k - 1).factorial : ℝ)) else 0)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  split_ifs with hy
  · have hcont : Continuous (fun x : ℝ ↦ -((x - y) ^ m / (m.factorial : ℝ))) := by fun_prop
    have hlim : Tendsto (fun x : ℝ ↦ -((x - y) ^ m / (m.factorial : ℝ)))
        (nhdsWithin 0 (Ioi 0)) (nhds (-((-y) ^ m / (m.factorial : ℝ)))) := by
      simpa [zero_sub] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hy] with x hx
    rw [bKernel_of_nonneg _ hx.1.le, Nat.succ_sub_one,
      ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h, mul_one]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [mem_Ioi] at hx
    rw [bKernel_of_nonneg _ hx.le]
    have hnot : ¬ x < y := fun h ↦ hy (lt_trans hx h)
    simp [hnot]

/-- Left-hand limit $\lim_{x \to 0^-} b_k(x, y)$ for all $k \ge 1$ and $y \in \mathbb{R}$,
with the exact boundary split $0 \le y$ versus $y < 0$. -/
theorem tendsto_bKernel_nhdsWithin_Iio_zero {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    Tendsto (fun x ↦ bKernel k x y) (nhdsWithin 0 (Iio 0))
      (nhds (if 0 ≤ y then 0 else (-y) ^ (k - 1) / ((k - 1).factorial : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  split_ifs with hy
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [mem_Iio] at hx
    rw [bKernel_of_neg _ hx]
    have hnot : ¬ y < x := not_lt.mpr (le_trans hx.le hy)
    simp [hnot]
  · push Not at hy
    have hcont : Continuous (fun x : ℝ ↦ (x - y) ^ m / (m.factorial : ℝ)) := by fun_prop
    have hlim : Tendsto (fun x : ℝ ↦ (x - y) ^ m / (m.factorial : ℝ))
        (nhdsWithin 0 (Iio 0)) (nhds ((-y) ^ m / (m.factorial : ℝ))) := by
      simpa [zero_sub] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hy] with x hx
    rw [bKernel_of_neg _ hx.2, Nat.succ_sub_one,
      ite_eq_left_iff.mpr fun h ↦ absurd hx.1 h, mul_one]

/-- Left-hand limit $\lim_{x \to 0^-} b_k(x, y)$ with strict condition $0 < y$ for $k \ge 2$,
where $(-0)^{k - 1} = 0$ makes the two branches agree at $y = 0$. -/
theorem tendsto_bKernel_nhdsWithin_Iio_zero_of_two_le {k : ℕ} (hk : 2 ≤ k) (y : ℝ) :
    Tendsto (fun x ↦ bKernel k x y) (nhdsWithin 0 (Iio 0))
      (nhds (if 0 < y then 0 else (-y) ^ (k - 1) / ((k - 1).factorial : ℝ))) := by
  have heq : (if 0 < y then (0 : ℝ) else (-y) ^ (k - 1) / ((k - 1).factorial : ℝ)) =
      (if 0 ≤ y then 0 else (-y) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
    rcases lt_trichotomy 0 y with hy | rfl | hy
    · split_ifs <;> linarith
    · simp [zero_pow (by omega : k - 1 ≠ 0)]
    · split_ifs <;> linarith
  rw [heq]
  exact tendsto_bKernel_nhdsWithin_Iio_zero (by omega) y

/-- At $k = 1$ and $y = 0$, the left-hand limit $\lim_{x \to 0^-} b_1(x, 0)$ equals $0$. -/
theorem tendsto_bKernel_one_zero_nhdsWithin_Iio :
    Tendsto (fun x ↦ bKernel 1 x 0) (nhdsWithin 0 (Iio 0)) (nhds 0) := by
  simpa using tendsto_bKernel_nhdsWithin_Iio_zero (le_refl 1) 0

/-- Disproof of the unguarded $y \le 0$ left-limit formula at $k = 1, y = 0$:
$\lim_{x \to 0^-} b_1(x, 0) = 0 \ne 1 = (-0)^0 / 0!$. -/
theorem not_tendsto_bKernel_one_zero_nhdsWithin_Iio_one :
    ¬ Tendsto (fun x ↦ bKernel 1 x 0) (nhdsWithin 0 (Iio 0))
        (nhds ((-0 : ℝ) ^ (1 - 1) / ((1 - 1).factorial : ℝ))) := by
  intro h
  have hne : (nhdsWithin (0 : ℝ) (Iio 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by simp [closure_Iio])
  have heq := tendsto_nhds_unique tendsto_bKernel_one_zero_nhdsWithin_Iio h
  norm_num at heq

/-- For every integer $k \ge 1$ and $y \ne 0$, the vertical slice $x \mapsto b_k(x, y)$ has a jump
discontinuity across the $y$-axis at $x = 0$. -/
theorem not_continuousAt_bKernel_zero {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : y ≠ 0) :
    ¬ ContinuousAt (fun x ↦ bKernel k x y) 0 := by
  intro hcont
  have hne : (nhdsWithin (0 : ℝ) (Iio 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by simp [closure_Iio])
  have heq := tendsto_nhds_unique (tendsto_bKernel_nhdsWithin_Iio_zero hk y)
    (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [bKernel_zero_fst] at heq
  have hval_ne : (-y) ^ (k - 1) / ((k - 1).factorial : ℝ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hy))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rcases lt_or_gt_of_ne hy with hylt | hygt
  · simp only [not_le.mpr hylt, not_lt.mpr hylt.le, ite_false] at heq
    exact hval_ne heq
  · simp only [hygt.le, hygt, ite_true] at heq
    exact hval_ne (neg_eq_zero.mp heq.symm)

/-! ### Section 2: Truncated monomial `posMonomial` and zero-set rigidity -/

/-- The truncated monomial $f_k(y) = y^{k - 1} \mathbf{1}_{y > 0}$. -/
noncomputable def posMonomial (k : ℕ) (y : ℝ) : ℝ :=
  if 0 < y then y ^ (k - 1) else 0

/-- Unapplied function-level formula for `posMonomial`. -/
theorem posMonomial_def :
    posMonomial = fun (k : ℕ) (y : ℝ) ↦ if 0 < y then y ^ (k - 1) else 0 := by
  rfl

/-- Pointwise evaluation formula for `posMonomial`. -/
@[simp]
theorem posMonomial_apply (k : ℕ) (y : ℝ) :
    posMonomial k y = if 0 < y then y ^ (k - 1) else 0 := by
  rfl

private lemma hasDerivAt_posMonomial {k : ℕ} (hk : 3 ≤ k) (t : ℝ) :
    HasDerivAt (posMonomial k) (((k - 1 : ℕ) : ℝ) * posMonomial (k - 1) t) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub1 : 3 + m - 1 = m + 2 := by omega
  have hsub2 : m + 2 - 1 = m + 1 := by omega
  rw [hsub1]
  have hpow : posMonomial (3 + m) = fun u : ℝ ↦ if 0 < u then u ^ (m + 2) else 0 := by
    ext u; simp [posMonomial_apply, hsub1]
  rw [hpow, posMonomial_apply, hsub2]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp only [not_lt.mpr ht.le, ite_false, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with u hu
    simp [not_lt.mpr (le_of_lt hu)]
  · simp only [lt_irrefl (0 : ℝ), ite_false, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun h : ℝ ↦ (max h 0) ^ (m + 1)) := by fun_prop
    have hlim : Tendsto (fun h : ℝ ↦ (max h 0) ^ (m + 1))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [mem_compl_singleton_iff] at hh
    simp only [zero_add, lt_irrefl (0 : ℝ), ite_false, sub_zero, smul_eq_mul]
    by_cases hh0 : 0 < h
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hh0 h', max_eq_left hh0.le]
      field_simp [hh]
      ring
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hh0,
        max_eq_right (not_lt.mp hh0), zero_pow (Nat.succ_ne_zero m), mul_zero]
  · simp only [ht, ite_true]
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ (m + 2)) (((m + 2 : ℕ) : ℝ) * t ^ (m + 1)) t := by
      simpa using hasDerivAt_pow (m + 2) t
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    simp [show 0 < u from hu]

private lemma eq_X_or_eq_zero_of_posMonomial_two {Q : Polynomial ℝ} (hQ : Q.natDegree ≤ 1)
    {y : Fin 3 → ℝ} (hy : StrictMono y)
    (heval : ∀ n : Fin 3, posMonomial 2 (y n) = Q.eval (y n)) :
    (Q = Polynomial.X ∧ 0 ≤ y 0) ∨ (Q = 0 ∧ y 2 ≤ 0) := by
  have hy01 : y 0 < y 1 := hy (by decide : (0 : Fin 3) < 1)
  have hy12 : y 1 < y 2 := hy (by decide : (1 : Fin 3) < 2)
  by_cases hy1 : 0 < y 1
  · left
    have hy2 : 0 < y 2 := lt_trans hy1 hy12
    have hcard12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    have hQX : Q = Polynomial.X := by
      apply Polynomial.eq_of_degrees_lt_of_eval_index_eq ({1, 2} : Finset (Fin 3))
        hy.injective.injOn
      · refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
        rw [hcard12]
        exact Nat.cast_lt.mpr (by omega)
      · rw [Polynomial.degree_X, hcard12]
        decide
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · simpa [posMonomial_apply, hy1] using (heval 1).symm
        · simpa [posMonomial_apply, hy2] using (heval 2).symm
    refine ⟨hQX, ?_⟩
    by_contra hy0
    push Not at hy0
    have h0 := heval 0
    rw [hQX, eval_X, posMonomial_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy0.le)] at h0
    linarith
  · right
    have hy0 : ¬ 0 < y 0 := fun h ↦ hy1 (lt_trans h hy01)
    have hcard01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hQ0 : Q = 0 := by
      apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero ({0, 1} : Finset (Fin 3))
        hy.injective.injOn
      · refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
        rw [hcard01]
        exact Nat.cast_lt.mpr (by omega)
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · simpa [posMonomial_apply, hy0] using (heval 0).symm
        · simpa [posMonomial_apply, hy1] using (heval 1).symm
    refine ⟨hQ0, ?_⟩
    by_contra hy2
    push Not at hy2
    have h2 := heval 2
    rw [hQ0, eval_zero, posMonomial_apply, pow_one,
      ite_eq_left_iff.mpr fun h ↦ absurd hy2 h] at h2
    linarith

/-- If a polynomial $Q \in \mathbb{R}[X]$ of degree at most $k - 1$ ($k \ge 1$) agrees with the
truncated monomial $f_k(y) = y^{k - 1} \mathbf{1}_{y > 0}$ at $k + 1$ strictly increasing nodes
$y_0 < y_1 < \dots < y_k$, then either $Q = X^{k - 1}$ with $0 \le y_0$ or $Q = 0$ with
$y_k \le 0$. -/
theorem eq_X_pow_or_eq_zero_of_posMonomial_eq_eval {k : ℕ} (hk : 1 ≤ k)
    {Q : Polynomial ℝ} (hQ : Q.natDegree ≤ k - 1) {y : Fin (k + 1) → ℝ}
    (hy : StrictMono y) (heval : ∀ n : Fin (k + 1), posMonomial k (y n) = Q.eval (y n)) :
    (Q = Polynomial.X ^ (k - 1) ∧ 0 ≤ y ⟨0, by omega⟩) ∨
      (Q = 0 ∧ y ⟨k, by omega⟩ ≤ 0) := by
  induction k, hk using Nat.le_induction generalizing Q with
  | base =>
    simp only [Nat.sub_self, pow_zero] at hQ ⊢
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)] at heval ⊢
    have h0 := heval 0
    have h1 := heval 1
    simp only [posMonomial_apply, Nat.sub_self, pow_zero, eval_C] at h0 h1
    by_cases hy0 : 0 < y 0
    · left
      have hc : Q.coeff 0 = 1 := by simp [hy0] at h0; exact h0.symm
      exact ⟨by rw [hc, map_one], hy0.le⟩
    · right
      have hc : Q.coeff 0 = 0 := by simp [hy0] at h0; exact h0.symm
      have hy1 : ¬ 0 < y 1 := fun hp ↦ by simp [hp, hc] at h1
      exact ⟨by rw [hc, map_zero], not_lt.mp hy1⟩
  | succ m hm ih =>
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simpa using eq_X_or_eq_zero_of_posMonomial_two hQ hy heval
    · -- Inductive case k = m + 1 ≥ 3 (so m ≥ 2)
      have hk3 : 3 ≤ m + 1 := by omega
      let g : ℝ → ℝ := fun t ↦ Q.eval t - posMonomial (m + 1) t
      have hg_deriv : ∀ t : ℝ,
          HasDerivAt g (Q.derivative.eval t - (m : ℝ) * posMonomial m t) t := by
        intro t
        have h1 := Q.hasDerivAt t
        have h2 := hasDerivAt_posMonomial hk3 t
        simp only [Nat.add_sub_cancel] at h2
        exact h1.sub h2
      have hg_zero : ∀ n : Fin (m + 2), g (y n) = 0 := fun n ↦
        sub_eq_zero.mpr (heval n).symm
      have hrolle : ∀ i : Fin (m + 1),
          ∃ c ∈ Ioo (y i.castSucc) (y i.succ), deriv g c = 0 := by
        intro i
        refine exists_deriv_eq_zero (hy i.castSucc_lt_succ) ?_ ?_
        · exact (Differentiable.continuous fun t ↦ (hg_deriv t).differentiableAt).continuousOn
        · rw [hg_zero i.castSucc, hg_zero i.succ]
      choose z hz_mem hz_deriv using hrolle
      have hz_mono : StrictMono z := by
        intro i j hij
        have h1 : z i < y i.succ := (hz_mem i).2
        have h2 : y i.succ ≤ y j.castSucc :=
          hy.monotone (Fin.succ_le_castSucc_iff.mpr hij)
        have h3 : y j.castSucc < z j := (hz_mem j).1
        exact lt_of_lt_of_le h1 (le_trans h2 h3.le)
      let Q' : Polynomial ℝ := Polynomial.C ((m : ℝ)⁻¹) * Q.derivative
      have hQ'_deg : Q'.natDegree ≤ m - 1 := by
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        have h1 : Q.derivative.natDegree ≤ Q.natDegree - 1 :=
          Polynomial.natDegree_derivative_le Q
        omega
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hz_eval : ∀ i : Fin (m + 1), posMonomial m (z i) = Q'.eval (z i) := by
        intro i
        have hd : deriv g (z i) = Q.derivative.eval (z i) - (m : ℝ) * posMonomial m (z i) :=
          (hg_deriv (z i)).deriv
        have h0 : Q.derivative.eval (z i) - (m : ℝ) * posMonomial m (z i) = 0 := by
          rw [← hd, hz_deriv i]
        have h1 : (m : ℝ) * posMonomial m (z i) = Q.derivative.eval (z i) :=
          (sub_eq_zero.mp h0).symm
        simp only [Q', eval_mul, eval_C]
        rw [← h1, inv_mul_cancel_left₀ hm_ne]
      rcases ih hQ'_deg hz_mono hz_eval with ⟨_, hz0⟩ | ⟨_, hzm⟩
      · left
        have hy_pos : ∀ i : Fin (m + 1), 0 < y i.succ := fun i ↦ by
          have h0 : z ⟨0, by omega⟩ ≤ z i := hz_mono.monotone (Fin.zero_le i)
          exact lt_of_le_of_lt (le_trans hz0 h0) (hz_mem i).2
        have hQX : Q = Polynomial.X ^ m := by
          by_contra hne
          have hsub : Q - Polynomial.X ^ m ≠ 0 := sub_ne_zero.mpr hne
          refine hsub (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
            (Q - Polynomial.X ^ m) (hy.injective.comp (Fin.succ_injective (m + 1))) ?_ ?_)
          · intro i
            have hi := heval i.succ
            simp [posMonomial_apply, hy_pos i] at hi
            simp [hi]
          · rw [Fintype.card_fin]
            have hdegX : (Polynomial.X ^ m : Polynomial ℝ).natDegree = m :=
              Polynomial.natDegree_X_pow m
            exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (by omega)
        simp only [Nat.add_sub_cancel]
        refine ⟨hQX, ?_⟩
        by_contra hy0_neg
        push Not at hy0_neg
        have h0 := heval ⟨0, by omega⟩
        simp only [hQX, eval_pow, eval_X, posMonomial_apply,
          not_lt.mpr hy0_neg.le, ite_false] at h0
        exact pow_ne_zero m (ne_of_lt hy0_neg) h0.symm
      · right
        have hy_neg : ∀ i : Fin (m + 1), y i.castSucc < 0 := fun i ↦ by
          have hlast : z i ≤ z ⟨m, by omega⟩ :=
            hz_mono.monotone (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp i.isLt))
          exact lt_of_lt_of_le (hz_mem i).1 (le_trans hlast hzm)
        have hQ0 : Q = 0 := by
          by_contra hne
          refine hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
            (hy.injective.comp (Fin.castSucc_injective (m + 1))) ?_ ?_)
          · intro i
            have hi := heval i.castSucc
            simpa [posMonomial_apply, not_lt.mpr (hy_neg i).le] using hi.symm
          · rw [Fintype.card_fin]
            omega
        refine ⟨hQ0, ?_⟩
        by_contra hlast_pos
        push Not at hlast_pos
        have hlast := heval ⟨m + 1, by omega⟩
        simp only [hQ0, eval_zero, posMonomial_apply, hlast_pos, ite_true,
          Nat.add_sub_cancel] at hlast
        exact (pow_pos hlast_pos m).ne' hlast

/-- Polynomial rigidity projection: if a polynomial $Q$ of degree at most $k - 1$ ($k \ge 1$)
agrees with $f_k$ at $k + 1$ strictly increasing points, then $Q = X^{k - 1}$ or $Q = 0$. -/
theorem posMonomial_eq_eval_eq_X_pow_or_zero {k : ℕ} (hk : 1 ≤ k)
    {Q : Polynomial ℝ} (hQ : Q.natDegree ≤ k - 1) {y : Fin (k + 1) → ℝ}
    (hy : StrictMono y) (heval : ∀ n : Fin (k + 1), posMonomial k (y n) = Q.eval (y n)) :
    Q = Polynomial.X ^ (k - 1) ∨ Q = 0 :=
  (eq_X_pow_or_eq_zero_of_posMonomial_eq_eval hk hQ hy heval).imp And.left And.left

/-- Node-location projection: if a polynomial $Q$ of degree at most $k - 1$ ($k \ge 1$) agrees
with $f_k$ at $k + 1$ strictly increasing points $y_0 < \dots < y_k$, then either $0 \le y_0$ or
$y_k \le 0$. -/
theorem posMonomial_eq_eval_first_nonneg_or_last_nonpos {k : ℕ} (hk : 1 ≤ k)
    {Q : Polynomial ℝ} (hQ : Q.natDegree ≤ k - 1) {y : Fin (k + 1) → ℝ}
    (hy : StrictMono y) (heval : ∀ n : Fin (k + 1), posMonomial k (y n) = Q.eval (y n)) :
    0 ≤ y ⟨0, by omega⟩ ∨ y ⟨k, by omega⟩ ≤ 0 :=
  (eq_X_pow_or_eq_zero_of_posMonomial_eq_eval hk hQ hy heval).imp And.right And.right

/-- Shifted-reflected zero-set rigidity: if a polynomial $Q$ of degree at most $k - 1$ ($k \ge 1$)
satisfies $f_k(x^* - y_n) = Q(y_n)$ at $k + 1$ strictly increasing points $y_0 < \dots < y_k$,
then either $x^* \le y_0$ or $y_k \le x^*$. -/
theorem shifted_posMonomial_eq_eval_le_first_or_last_le {k : ℕ} (hk : 1 ≤ k)
    {Q : Polynomial ℝ} (hQ : Q.natDegree ≤ k - 1) {xStar : ℝ} {y : Fin (k + 1) → ℝ}
    (hy : StrictMono y)
    (heval : ∀ n : Fin (k + 1), posMonomial k (xStar - y n) = Q.eval (y n)) :
    xStar ≤ y ⟨0, by omega⟩ ∨ y ⟨k, by omega⟩ ≤ xStar := by
  let z : Fin (k + 1) → ℝ := fun n ↦ xStar - y n.rev
  have hz : StrictMono z := fun i j hij ↦ sub_lt_sub_left (hy (Fin.rev_lt_rev.mpr hij)) xStar
  let Q' : Polynomial ℝ := Q.comp (Polynomial.C xStar - Polynomial.X)
  have hlin_deg : (Polynomial.C xStar - Polynomial.X).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  have hQ' : Q'.natDegree ≤ k - 1 := by
    refine le_trans Polynomial.natDegree_comp_le ?_
    exact le_trans (Nat.mul_le_mul_left _ hlin_deg) (by omega)
  have heval' : ∀ n : Fin (k + 1), posMonomial k (z n) = Q'.eval (z n) := by
    intro n
    simp only [z, Q', Polynomial.eval_comp, eval_sub, eval_C, eval_X, sub_sub_cancel]
    exact heval n.rev
  rcases posMonomial_eq_eval_first_nonneg_or_last_nonpos hk hQ' hz heval' with h0 | hk'
  · right
    have hrev0 : (⟨0, by omega⟩ : Fin (k + 1)).rev = ⟨k, by omega⟩ := by
      ext; simp [Fin.rev]
    simp only [z, hrev0] at h0
    linarith
  · left
    have hrevk : (⟨k, by omega⟩ : Fin (k + 1)).rev = ⟨0, by omega⟩ := by
      ext; simp [Fin.rev]
    simp only [z, hrevk] at hk'
    linarith

/-! ### Section 3: Lagrange basis, kernel `BKernel`, and structural properties -/

/-- The $n$-th Lagrange interpolation basis polynomial for nodes `yNodes : Fin k → ℝ`. -/
noncomputable def lagrangeBasis {k : ℕ} (yNodes : Fin k → ℝ) (n : Fin k) : Polynomial ℝ :=
  Lagrange.basis Finset.univ yNodes n

/-- Defining formula for `lagrangeBasis` in terms of `Lagrange.basis`. -/
theorem lagrangeBasis_def {k : ℕ} (yNodes : Fin k → ℝ) (n : Fin k) :
    lagrangeBasis yNodes n = Lagrange.basis Finset.univ yNodes n := by
  rfl

/-- Product formula for evaluating the $n$-th Lagrange basis polynomial:
$p_n(y) = \prod_{j \ne n} \frac{y - y_j}{y_n - y_j}$. -/
theorem lagrangeBasis_eval_eq_prod {k : ℕ} (yNodes : Fin k → ℝ) (n : Fin k) (y : ℝ) :
    (lagrangeBasis yNodes n).eval y =
      ∏ j ∈ Finset.univ.erase n, ((y - yNodes j) / (yNodes n - yNodes j)) := by
  rw [lagrangeBasis_def, Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [Lagrange.basisDivisor, div_eq_inv_mul, mul_comm]

/-- For strictly increasing nodes `yNodes : Fin k → ℝ`, each Lagrange basis polynomial has
degree $k - 1$. -/
theorem natDegree_lagrangeBasis {k : ℕ} {yNodes : Fin k → ℝ} (hy : StrictMono yNodes)
    (n : Fin k) : (lagrangeBasis yNodes n).natDegree = k - 1 := by
  rw [lagrangeBasis_def, Lagrange.natDegree_basis hy.injective.injOn (Finset.mem_univ n),
    Finset.card_univ, Fintype.card_fin]

/-- For strictly increasing nodes, the $n$-th Lagrange basis polynomial evaluates to $1$ at
node $y_n$. -/
theorem eval_lagrangeBasis_self {k : ℕ} {yNodes : Fin k → ℝ} (hy : StrictMono yNodes)
    (n : Fin k) : (lagrangeBasis yNodes n).eval (yNodes n) = 1 := by
  exact Lagrange.eval_basis_self hy.injective.injOn (Finset.mem_univ n)

/-- The $n$-th Lagrange basis polynomial evaluates to $0$ at every other node $y_m$
($n \ne m$). -/
theorem eval_lagrangeBasis_of_ne {k : ℕ} (yNodes : Fin k → ℝ) {n m : Fin k} (hnm : n ≠ m) :
    (lagrangeBasis yNodes n).eval (yNodes m) = 0 := by
  exact Lagrange.eval_basis_of_ne hnm (Finset.mem_univ m)

/-- The Lagrange-corrected left-inverse kernel
$B_k(x, y) = b_k(x, y) - \sum_{n = 1}^k p_n(y) b_k(x, y_n)$. -/
noncomputable def BKernel {k : ℕ} (yNodes : Fin k → ℝ) (x y : ℝ) : ℝ :=
  bKernel k x y - ∑ n : Fin k, (lagrangeBasis yNodes n).eval y * bKernel k x (yNodes n)

/-- Unapplied function-level formula for `BKernel`. -/
theorem BKernel_def {k : ℕ} (yNodes : Fin k → ℝ) :
    BKernel yNodes = fun x y ↦
      bKernel k x y - ∑ n : Fin k, (lagrangeBasis yNodes n).eval y * bKernel k x (yNodes n) := by
  rfl

/-- Pointwise evaluation formula for `BKernel`. -/
@[simp]
theorem BKernel_apply {k : ℕ} (yNodes : Fin k → ℝ) (x y : ℝ) :
    BKernel yNodes x y =
      bKernel k x y - ∑ n : Fin k, (lagrangeBasis yNodes n).eval y * bKernel k x (yNodes n) := by
  rfl

/-- The interpolating polynomial $\sum_{n = 1}^k b_k(x, y_n) p_n(Y)$ subtracted from $b_k(x, y)$
to form $B_k(x, y)$. -/
noncomputable def BKernelPoly {k : ℕ} (yNodes : Fin k → ℝ) (x : ℝ) : Polynomial ℝ :=
  ∑ n : Fin k, Polynomial.C (bKernel k x (yNodes n)) * lagrangeBasis yNodes n

/-- Defining sum formula for `BKernelPoly`. -/
theorem BKernelPoly_def {k : ℕ} (yNodes : Fin k → ℝ) (x : ℝ) :
    BKernelPoly yNodes x =
      ∑ n : Fin k, Polynomial.C (bKernel k x (yNodes n)) * lagrangeBasis yNodes n := by
  rfl

private lemma BKernelPoly_eq_interpolate {k : ℕ} (yNodes : Fin k → ℝ) (x : ℝ) :
    BKernelPoly yNodes x =
      Lagrange.interpolate Finset.univ yNodes (fun n ↦ bKernel k x (yNodes n)) := by
  simp [BKernelPoly_def, lagrangeBasis_def, Lagrange.interpolate_apply]

/-- For strictly increasing nodes `yNodes : Fin k → ℝ`, the polynomial `BKernelPoly yNodes x`
has degree strictly less than $k$. -/
theorem degree_BKernelPoly_lt {k : ℕ} {yNodes : Fin k → ℝ} (hy : StrictMono yNodes) (x : ℝ) :
    (BKernelPoly yNodes x).degree < (k : WithBot ℕ) := by
  rw [BKernelPoly_eq_interpolate]
  have h := Lagrange.degree_interpolate_lt (s := Finset.univ)
    (fun n ↦ bKernel k x (yNodes n)) hy.injective.injOn
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- Decomposition $B_k(x, y) = b_k(x, y) - Q_x(y)$ where $Q_x$ is `BKernelPoly yNodes x`. -/
theorem BKernel_eq_bKernel_sub_eval {k : ℕ} (yNodes : Fin k → ℝ) (x y : ℝ) :
    BKernel yNodes x y = bKernel k x y - (BKernelPoly yNodes x).eval y := by
  rw [BKernel_apply, BKernelPoly_def, Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [eval_mul, eval_C, mul_comm]

/-- Horizontal node zeros: $B_k(x, y_n) = 0$ for every node $y_n$ and every $x \in \mathbb{R}$. -/
theorem BKernel_node_eq_zero {k : ℕ} {yNodes : Fin k → ℝ} (hy : StrictMono yNodes)
    (n : Fin k) (x : ℝ) : BKernel yNodes x (yNodes n) = 0 := by
  rw [BKernel_eq_bKernel_sub_eval, BKernelPoly_eq_interpolate,
    Lagrange.eval_interpolate_at_node (fun m ↦ bKernel k x (yNodes m)) hy.injective.injOn
      (Finset.mem_univ n),
    sub_self]

private lemma continuousOn_bKernel_Iio_of_two_le {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    ContinuousOn (fun x ↦ bKernel k x t) (Iio 0) := by
  by_cases ht : t < 0
  · have hcont :
        Continuous (fun x : ℝ ↦ (max (x - t) 0) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
      fun_prop
    refine hcont.continuousOn.congr fun x hx ↦ ?_
    simp only [mem_Iio] at hx
    dsimp only
    rw [bKernel_of_neg _ hx]
    split_ifs with h1
    · rw [max_eq_left (sub_pos.mpr h1).le, mul_one]
    · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h1)), zero_pow (by omega : k - 1 ≠ 0)]
      ring
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    simp only [mem_Iio] at hx
    rw [bKernel_of_neg _ hx]
    have hnot : ¬ t < x := not_lt.mpr (le_trans hx.le (not_lt.mp ht))
    simp [hnot]

private lemma continuousOn_bKernel_Ici_of_two_le {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    ContinuousOn (fun x ↦ bKernel k x t) (Ici 0) := by
  by_cases ht : 0 < t
  · have hcont :
        Continuous (fun x : ℝ ↦ -((min (x - t) 0) ^ (k - 1) / ((k - 1).factorial : ℝ))) := by
      fun_prop
    refine hcont.continuousOn.congr fun x hx ↦ ?_
    simp only [mem_Ici] at hx
    dsimp only
    rw [bKernel_of_nonneg _ hx]
    split_ifs with h2
    · rw [min_eq_left (sub_neg.mpr h2).le, mul_one]
    · rw [min_eq_right (sub_nonneg.mpr (not_lt.mp h2)), zero_pow (by omega : k - 1 ≠ 0)]
      ring
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    simp only [mem_Ici] at hx
    rw [bKernel_of_nonneg _ hx]
    have hnot : ¬ x < t := not_lt.mpr (le_trans (not_lt.mp ht) hx)
    simp [hnot]

private lemma eval_neg_pow_eq_sum_lagrangeBasis {k m : ℕ} (hm : m < k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) (c : ℝ) (y : ℝ) :
    (c - y) ^ m / (m.factorial : ℝ) =
      ∑ n : Fin k,
        (lagrangeBasis yNodes n).eval y * ((c - yNodes n) ^ m / (m.factorial : ℝ)) := by
  let P : Polynomial ℝ :=
    Polynomial.C ((m.factorial : ℝ)⁻¹) * (Polynomial.C c - Polynomial.X) ^ m
  have hPnat : P.natDegree < k := by
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    refine lt_of_le_of_lt Polynomial.natDegree_pow_le ?_
    have hlin : (Polynomial.C c - Polynomial.X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left m hlin) (by omega)
  have hPdeg : P.degree < ((Finset.univ : Finset (Fin k)).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr hPnat)
  have hinterp := Lagrange.eq_interpolate hy.injective.injOn hPdeg
  have heval := congrArg (Polynomial.eval y) hinterp
  simp only [P, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_sub, eval_X, ← lagrangeBasis_def, div_eq_inv_mul] at heval ⊢
  simpa [mul_comm, mul_left_comm, mul_assoc] using heval

/-- For $k \ge 2$ and strictly increasing nodes `yNodes : Fin k → ℝ`, the slice
$x \mapsto B_k(x, y)$ is continuous on all of $\mathbb{R}$ for every $y \in \mathbb{R}$. -/
theorem continuous_BKernel_fst {k : ℕ} (hk : 2 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) (y : ℝ) : Continuous (fun x ↦ BKernel yNodes x y) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have hIio : ContinuousOn (fun x ↦ BKernel yNodes x y) (Iio 0) :=
    (continuousOn_bKernel_Iio_of_two_le hk y).sub
      (continuousOn_finsetSum Finset.univ fun n _ ↦
        continuousOn_const.mul (continuousOn_bKernel_Iio_of_two_le hk (yNodes n)))
  have hIci : ContinuousOn (fun x ↦ BKernel yNodes x y) (Ici 0) :=
    (continuousOn_bKernel_Ici_of_two_le hk y).sub
      (continuousOn_finsetSum Finset.univ fun n _ ↦
        continuousOn_const.mul (continuousOn_bKernel_Ici_of_two_le hk (yNodes n)))
  rcases lt_trichotomy x₀ 0 with hx₀ | rfl | hx₀
  · exact hIio.continuousAt (Iio_mem_nhds hx₀)
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, hIci 0 self_mem_Ici⟩
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt]
    let L : ℝ → ℝ := fun t ↦ if 0 < t then 0 else (-t) ^ (k - 1) / ((k - 1).factorial : ℝ)
    have hlimL : Tendsto (fun x ↦ BKernel yNodes x y) (nhdsWithin 0 (Iio 0))
        (nhds (L y - ∑ n : Fin k, (lagrangeBasis yNodes n).eval y * L (yNodes n))) :=
      (tendsto_bKernel_nhdsWithin_Iio_zero_of_two_le hk y).sub
        (tendsto_finsetSum Finset.univ fun n _ ↦
          (tendsto_bKernel_nhdsWithin_Iio_zero_of_two_le hk (yNodes n)).const_mul _)
    have hdiff : ∀ t : ℝ, L t - bKernel k 0 t = (-t) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
      intro t
      rw [bKernel_zero_fst]
      simp only [L]
      split_ifs <;> ring
    have heq0 : L y - ∑ n : Fin k, (lagrangeBasis yNodes n).eval y * L (yNodes n) =
        BKernel yNodes 0 y := by
      rw [BKernel_apply]
      have hsum : ∑ n : Fin k, (lagrangeBasis yNodes n).eval y * L (yNodes n) -
          ∑ n : Fin k, (lagrangeBasis yNodes n).eval y * bKernel k 0 (yNodes n) =
          ∑ n : Fin k, (lagrangeBasis yNodes n).eval y * ((-yNodes n) ^ (k - 1) /
            ((k - 1).factorial : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← mul_sub, hdiff]
      have hinterp := eval_neg_pow_eq_sum_lagrangeBasis (m := k - 1) (by omega) hy 0 y
      simp only [zero_sub] at hinterp
      have hdiffy := hdiff y
      linarith
    rwa [heq0] at hlimL
  · exact (hIci.mono Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds hx₀)

/-- Disproof of continuity at $k = 1$: for $y_1 = 1$ and $y = 2$, $x \mapsto B_1(x, 2)$ is
discontinuous on $\mathbb{R}$. -/
theorem not_continuous_BKernel_one :
    ¬ Continuous (fun x ↦ BKernel (fun _ : Fin 1 ↦ (1 : ℝ)) x 2) := by
  intro hcont
  have hval : ∀ x ∈ Ioo (0 : ℝ) 1, (0 : ℝ) = BKernel (fun _ : Fin 1 ↦ (1 : ℝ)) x 2 := by
    intro x hx
    rcases hx with ⟨hx0, hx1⟩
    simp only [BKernel_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      lagrangeBasis_def, Lagrange.basis_singleton, eval_one, one_mul]
    rw [bKernel_of_nonneg _ hx0.le, bKernel_of_nonneg _ hx0.le]
    have hx2 : x < 2 := by linarith
    simp [hx1, hx2]
  have h1 : BKernel (fun _ : Fin 1 ↦ (1 : ℝ)) 1 2 = -1 := by
    simp only [BKernel_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      lagrangeBasis_def, Lagrange.basis_singleton, eval_one, one_mul, bKernel_apply,
      Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    norm_num
  have hlim1 : Tendsto (fun x ↦ BKernel (fun _ : Fin 1 ↦ (1 : ℝ)) x 2)
      (nhdsWithin 1 (Ioo 0 1)) (nhds (-1)) := by
    rw [← h1]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (fun x ↦ BKernel (fun _ : Fin 1 ↦ (1 : ℝ)) x 2)
      (nhdsWithin 1 (Ioo 0 1)) (nhds 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall hval)
  have hne : (nhdsWithin (1 : ℝ) (Ioo 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioo (zero_ne_one' ℝ)])
  have heq := tendsto_nhds_unique hlim0 hlim1
  norm_num at heq

/-- Explicit formula for $B_k(x, y)$ to the left of all nodes ($x \le y_1$, $k \ge 2$). -/
theorem BKernel_of_le_first {k : ℕ} (hk : 2 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) {x : ℝ} (hx : x ≤ yNodes ⟨0, by omega⟩) (y : ℝ) :
    BKernel yNodes x y =
      ((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) * (if y < x then 1 else 0) := by
  have hx_all : ∀ n : Fin k, x ≤ yNodes n := fun n ↦
    le_trans hx (hy.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le n.val)))
  by_cases hx0 : x < 0
  · have hnodes0 : ∀ n : Fin k, bKernel k x (yNodes n) = 0 := by
      intro n
      rw [bKernel_of_neg _ hx0, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hx_all n)),
        mul_zero]
    simp only [BKernel_apply, hnodes0, mul_zero, Finset.sum_const_zero, sub_zero]
    exact bKernel_of_neg k hx0 y
  · push Not at hx0
    have hnodes : ∀ n : Fin k,
        bKernel k x (yNodes n) = -((x - yNodes n) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
      intro n
      rw [bKernel_of_nonneg _ hx0]
      rcases eq_or_lt_of_le (hx_all n) with heq | hlt
      · rw [heq, sub_self, zero_pow (by omega : k - 1 ≠ 0)]
        ring
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        ring
    simp only [BKernel_apply, hnodes, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [← eval_neg_pow_eq_sum_lagrangeBasis (m := k - 1) (by omega) hy x y,
      bKernel_of_nonneg _ hx0]
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hyx.le),
        ite_eq_left_iff.mpr fun h ↦ absurd hyx h]
      ring
    · simp [zero_pow (by omega : k - 1 ≠ 0)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hxy.le)]
      ring

/-- Explicit formula for $B_k(x, y)$ to the right of all nodes ($y_k \le x$, $k \ge 2$). -/
theorem BKernel_of_last_le {k : ℕ} (hk : 2 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) {x : ℝ} (hx : yNodes ⟨k - 1, by omega⟩ ≤ x) (y : ℝ) :
    BKernel yNodes x y =
      -(((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) * (if x < y then 1 else 0)) := by
  have hx_all : ∀ n : Fin k, yNodes n ≤ x := fun n ↦
    le_trans (hy.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt n.isLt))) hx
  by_cases hx0 : 0 ≤ x
  · have hnodes0 : ∀ n : Fin k, bKernel k x (yNodes n) = 0 := by
      intro n
      rw [bKernel_of_nonneg _ hx0, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hx_all n)),
        mul_zero]
    simp only [BKernel_apply, hnodes0, mul_zero, Finset.sum_const_zero, sub_zero,
      bKernel_of_nonneg _ hx0, neg_mul]
  · push Not at hx0
    have hnodes : ∀ n : Fin k,
        bKernel k x (yNodes n) = (x - yNodes n) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
      intro n
      rw [bKernel_of_neg _ hx0]
      rcases eq_or_lt_of_le (hx_all n) with heq | hlt
      · rw [heq, sub_self, zero_pow (by omega : k - 1 ≠ 0)]
        ring
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, mul_one]
    rw [BKernel_apply]
    simp_rw [hnodes]
    rw [← eval_neg_pow_eq_sum_lagrangeBasis (m := k - 1) (by omega) hy x y,
      bKernel_of_neg _ hx0]
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyx h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hyx.le)]
      ring
    · simp [zero_pow (by omega : k - 1 ≠ 0)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hxy.le),
        ite_eq_left_iff.mpr fun h ↦ absurd hxy h]
      ring

/-- Disproof of the exterior formula at $k = 1$: at $y_1 = 1, x = 1, y = 0$,
$B_1(1, 0) = 0 \ne 1$. -/
theorem BKernel_one_ne_formula_at_first :
    BKernel (fun _ : Fin 1 ↦ (1 : ℝ)) 1 0 ≠
      ((1 - 0 : ℝ) ^ (1 - 1) / ((1 - 1).factorial : ℝ)) * (if (0 : ℝ) < 1 then 1 else 0) := by
  simp only [BKernel_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    lagrangeBasis_def, Lagrange.basis_singleton, eval_one, one_mul, bKernel_apply]
  norm_num

private lemma bKernel_eq_zero_of_outside_Icc (m : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    {x : ℝ} (hx : x ≤ -1 ∨ 1 < x) : bKernel (m + 1) x t = 0 := by
  rcases ht with ⟨ht1, ht2⟩
  rcases hx with hx1 | hx2
  · rw [bKernel_of_neg _ (by linarith : x < 0),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), mul_zero]
  · rw [bKernel_of_nonneg _ (by linarith : 0 ≤ x),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), mul_zero]

/-- Exterior support vanishing for all $k \ge 1$: when all nodes $y_n$ and $y$ lie in $[-1, 1]$,
$B_k(x, y) = 0$ for every $x \notin [-1, 1]$. -/
theorem BKernel_eq_zero_of_outside_Icc {k : ℕ} (hk : 1 ≤ k) {yNodes : Fin k → ℝ}
    (hNodes : ∀ n, yNodes n ∈ Icc (-1 : ℝ) 1) {y : ℝ} (hyIcc : y ∈ Icc (-1 : ℝ) 1)
    {x : ℝ} (hx : x < -1 ∨ 1 < x) : BKernel yNodes x y = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hx' : x ≤ -1 ∨ 1 < x := hx.imp le_of_lt id
  rw [BKernel_apply, bKernel_eq_zero_of_outside_Icc m hyIcc hx']
  simp_rw [bKernel_eq_zero_of_outside_Icc m (hNodes _) hx', mul_zero, Finset.sum_const_zero,
    sub_zero]

/-! ### Section 4: Interior non-vanishing, constant sign, and vertical nodal integral -/

/-- Strict interior non-vanishing ($k \ge 2$): for $x \in (y_1, y_k)$ and any $y$ distinct from
all nodes $y_1, \dots, y_k$, we have $B_k(x, y) \ne 0$. -/
theorem BKernel_ne_zero_of_mem_Ioo {k : ℕ} (hk : 2 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) {x y : ℝ}
    (hx : x ∈ Ioo (yNodes ⟨0, by omega⟩) (yNodes ⟨k - 1, by omega⟩))
    (hyNot : ∀ n : Fin k, y ≠ yNodes n) :
    BKernel yNodes x y ≠ 0 := by
  intro hzero
  classical
  let S : Finset ℝ := insert y (Finset.univ.image yNodes)
  have hy_notMem : y ∉ Finset.univ.image yNodes := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun n hn ↦ hyNot n hn.symm
  have hcard : S.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hy_notMem, Finset.card_image_of_injective _ hy.injective,
      Finset.card_univ, Fintype.card_fin]
  let z : Fin (k + 1) → ℝ := S.orderEmbOfFin hcard
  have hz_mono : StrictMono z := (S.orderEmbOfFin hcard).strictMono
  have hz_mem : ∀ m : Fin (k + 1), z m ∈ S := Finset.orderEmbOfFin_mem S hcard
  have hz_eval_poly :
      ∀ m : Fin (k + 1), bKernel k x (z m) = (BKernelPoly yNodes x).eval (z m) := by
    intro m
    have hm := hz_mem m
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
    have hz0 : BKernel yNodes x (z m) = 0 := by
      rcases hm with heq | ⟨n, heq⟩
      · rw [heq]; exact hzero
      · rw [← heq]; exact BKernel_node_eq_zero hy n x
    rw [BKernel_eq_bKernel_sub_eval] at hz0
    exact sub_eq_zero.mp hz0
  have hz_first_le : z ⟨0, by omega⟩ ≤ yNodes ⟨0, by omega⟩ := by
    have h0 : z ⟨0, by omega⟩ = S.min' (Finset.card_pos.mp (by omega)) :=
      Finset.orderEmbOfFin_zero hcard (by omega)
    rw [h0]
    refine Finset.min'_le S _ ?_
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hz_last_ge : yNodes ⟨k - 1, by omega⟩ ≤ z ⟨k, by omega⟩ := by
    have hk' : z ⟨k, by omega⟩ = S.max' (Finset.card_pos.mp (by omega)) := by
      simpa using Finset.orderEmbOfFin_last hcard (by omega : 0 < k + 1)
    rw [hk']
    refine Finset.le_max' S _ ?_
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hBdeg : (BKernelPoly yNodes x).natDegree ≤ k - 1 := by
    by_cases h0 : BKernelPoly yNodes x = 0
    · simp [h0]
    · have hlt := degree_BKernelPoly_lt hy x
      rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hlt
      omega
  have hbound : x ≤ z ⟨0, by omega⟩ ∨ z ⟨k, by omega⟩ ≤ x := by
    by_cases hx0 : 0 ≤ x
    · let c : ℝ := -((k - 1).factorial : ℝ) * (-1 : ℝ) ^ (k - 1)
      let Q₁ : Polynomial ℝ :=
        Polynomial.C c * (BKernelPoly yNodes x).comp (Polynomial.X + Polynomial.C x)
      have hQ₁_deg : Q₁.natDegree ≤ k - 1 := by
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        refine le_trans Polynomial.natDegree_comp_le ?_
        have hlin : (Polynomial.X + Polynomial.C x).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_add_le _ _) (by simp)
        exact le_trans (Nat.mul_le_mul hBdeg hlin) (by omega)
      let w : Fin (k + 1) → ℝ := fun m ↦ z m - x
      have hw_mono : StrictMono w := fun i j hij ↦ sub_lt_sub_right (hz_mono hij) x
      have hw_eval : ∀ m : Fin (k + 1), posMonomial k (w m) = Q₁.eval (w m) := by
        intro m
        simp only [Q₁, w, eval_mul, eval_C, eval_comp, eval_add, eval_X, sub_add_cancel,
          ← hz_eval_poly m, bKernel_of_nonneg k hx0 (z m), posMonomial_apply, c]
        have hfac : ((k - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (k - 1).factorial_ne_zero
        have hsign : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1) = 1 := by
          rw [← mul_pow, mul_neg, mul_one, neg_neg, one_pow]
        by_cases hxm : x < z m
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (sub_pos.mpr hxm) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hxm h]
          have hpow : (x - z m) ^ (k - 1) = (-1 : ℝ) ^ (k - 1) * (z m - x) ^ (k - 1) := by
            rw [← mul_pow]; congr 1; ring
          calc
            (z m - x) ^ (k - 1) =
                ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1)) * (z m - x) ^ (k - 1) := by
              rw [hsign, one_mul]
            _ = -((k - 1).factorial : ℝ) * (-1 : ℝ) ^ (k - 1) *
                  (-((x - z m) ^ (k - 1) / ((k - 1).factorial : ℝ)) * 1) := by
              rw [hpow]
              field_simp [hfac]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (sub_pos.mp h) hxm,
            ite_eq_right_iff.mpr fun h ↦ absurd h hxm]
          ring
      rcases posMonomial_eq_eval_first_nonneg_or_last_nonpos (by omega : 1 ≤ k) hQ₁_deg
          hw_mono hw_eval with h0 | hk'
      · left; simp only [w] at h0; linarith
      · right; simp only [w] at hk'; linarith
    · push Not at hx0
      let Q₂ : Polynomial ℝ :=
        Polynomial.C ((k - 1).factorial : ℝ) * BKernelPoly yNodes x
      have hQ₂_deg : Q₂.natDegree ≤ k - 1 :=
        le_trans (Polynomial.natDegree_C_mul_le _ _) hBdeg
      have hz_eval2 : ∀ m : Fin (k + 1), posMonomial k (x - z m) = Q₂.eval (z m) := by
        intro m
        simp only [Q₂, eval_mul, eval_C, ← hz_eval_poly m, bKernel_of_neg k hx0 (z m),
          posMonomial_apply]
        have hfac : ((k - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (k - 1).factorial_ne_zero
        by_cases hmx : z m < x
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (sub_pos.mpr hmx) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hmx h]
          field_simp [hfac]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (sub_pos.mp h) hmx,
            ite_eq_right_iff.mpr fun h ↦ absurd h hmx]
          ring
      exact shifted_posMonomial_eq_eval_le_first_or_last_le (by omega : 1 ≤ k) hQ₂_deg
        hz_mono hz_eval2
  rcases hx with ⟨hx1, hx2⟩
  rcases hbound with hle | hge <;> linarith

private lemma antitone_bKernel_one (x : ℝ) : Antitone (fun t ↦ bKernel 1 x t) := by
  intro t₁ t₂ ht
  rcases lt_or_ge x 0 with hx0 | hx0
  · simp only [bKernel_of_neg 1 hx0, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul]
    split_ifs <;> linarith
  · simp only [bKernel_of_nonneg 1 hx0, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, neg_one_mul]
    split_ifs <;> linarith

private lemma forall_Icc_nonneg_or_nonpos_of_ne_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nz : ∀ x ∈ Ioo a b, f x ≠ 0) :
    (∀ x ∈ Icc a b, 0 ≤ f x) ∨ (∀ x ∈ Icc a b, f x ≤ 0) := by
  let mid : ℝ := (a + b) / 2
  have hmid : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hne_a : (nhdsWithin a (Ioo a b)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hab.ne]; exact left_mem_Icc.mpr hab.le)
  have hne_b : (nhdsWithin b (Ioo a b)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hab.ne]; exact right_mem_Icc.mpr hab.le)
  rcases lt_trichotomy (f mid) 0 with hneg | hzero | hpos
  · right
    have hIoo : ∀ x ∈ Ioo a b, f x < 0 := by
      intro x hx
      by_contra hx_nonneg
      push Not at hx_nonneg
      have hx_pos : 0 < f x := lt_of_le_of_ne hx_nonneg (hf_nz x hx).symm
      have h0_mem : (0 : ℝ) ∈ uIcc (f mid) (f x) :=
        mem_Icc.mpr ⟨min_le_of_left_le hneg.le, le_max_of_le_right hx_pos.le⟩
      obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_uIcc hf_cont.continuousOn h0_mem
      have hc_Ioo : c ∈ Ioo a b := by
        rcases mem_uIcc.mp hc_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le hmid.1 h1, lt_of_le_of_lt h2 hx.2⟩
        · exact ⟨lt_of_lt_of_le hx.1 h1, lt_of_le_of_lt h2 hmid.2⟩
      exact hf_nz c hc_Ioo hfc
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact le_of_tendsto (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hIoo t ht).le)
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact le_of_tendsto (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t ht ↦ (hIoo t ht).le)
      · exact (hIoo x ⟨hax, hxb⟩).le
  · exact absurd hzero (hf_nz mid hmid)
  · left
    have hIoo : ∀ x ∈ Ioo a b, 0 < f x := by
      intro x hx
      by_contra hx_nonpos
      push Not at hx_nonpos
      have hx_neg : f x < 0 := lt_of_le_of_ne hx_nonpos (hf_nz x hx)
      have h0_mem : (0 : ℝ) ∈ uIcc (f x) (f mid) :=
        mem_Icc.mpr ⟨min_le_of_left_le hx_neg.le, le_max_of_le_right hpos.le⟩
      obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_uIcc hf_cont.continuousOn h0_mem
      have hc_Ioo : c ∈ Ioo a b := by
        rcases mem_uIcc.mp hc_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le hx.1 h1, lt_of_le_of_lt h2 hmid.2⟩
        · exact ⟨lt_of_lt_of_le hmid.1 h1, lt_of_le_of_lt h2 hx.2⟩
      exact hf_nz c hc_Ioo hfc
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact ge_of_tendsto (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hIoo t ht).le)
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact ge_of_tendsto (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t ht ↦ (hIoo t ht).le)
      · exact (hIoo x ⟨hax, hxb⟩).le

/-- Constant sign in the vertical variable $x$: for all $k \ge 1$, strictly increasing nodes
`yNodes : Fin k → ℝ`, and $y \in \mathbb{R}$, either $B_k(x, y) \ge 0$ for all $x \in \mathbb{R}$
or $B_k(x, y) \le 0$ for all $x \in \mathbb{R}$. -/
theorem BKernel_nonneg_or_nonpos {k : ℕ} (hk : 1 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) (y : ℝ) :
    (∀ x : ℝ, 0 ≤ BKernel yNodes x y) ∨ (∀ x : ℝ, BKernel yNodes x y ≤ 0) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hform : ∀ x : ℝ, BKernel yNodes x y = bKernel 1 x y - bKernel 1 x (yNodes 0) := by
      intro x
      simp [BKernel_apply, Finset.univ_unique, Fin.default_eq_zero, lagrangeBasis_def]
    rcases le_total y (yNodes 0) with hle | hge
    · left
      intro x
      rw [hform x, sub_nonneg]
      exact antitone_bKernel_one x hle
    · right
      intro x
      rw [hform x, sub_nonpos]
      exact antitone_bKernel_one x hge
  · by_cases hnode : ∃ n : Fin k, y = yNodes n
    · rcases hnode with ⟨n, rfl⟩
      left
      intro x
      rw [BKernel_node_eq_zero hy n x]
    · push Not at hnode
      let a : ℝ := yNodes ⟨0, by omega⟩
      let b : ℝ := yNodes ⟨k - 1, by omega⟩
      have hab : a < b :=
        hy (Fin.mk_lt_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩)
      have hf_right_rewrite : ∀ x ≥ b,
          BKernel yNodes x y =
            (-1 : ℝ) ^ k * ((y - x) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
              (if x < y then 1 else 0) := by
        intro x hbx
        rw [BKernel_of_last_le hk2 hy hbx y]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp only [Nat.succ_sub_one]
        have hpow : (x - y) ^ m = (-1 : ℝ) ^ m * (y - x) ^ m := by
          rw [← mul_pow]; congr 1; ring
        rw [hpow, pow_succ]
        ring
      rcases forall_Icc_nonneg_or_nonpos_of_ne_zero hab (continuous_BKernel_fst hk2 hy y)
          (fun x hx ↦ BKernel_ne_zero_of_mem_Ioo hk2 hy hx hnode) with hIcc_pos | hIcc_neg
      · left
        have hfb_nonneg : 0 ≤ BKernel yNodes b y := hIcc_pos b (right_mem_Icc.mpr hab.le)
        intro x
        rcases le_or_gt x a with hxa | hax
        · rw [BKernel_of_le_first hk2 hy hxa y]
          split_ifs with hyx
          · have hpos : 0 < x - y := sub_pos.mpr hyx
            positivity
          · rw [mul_zero]
        · rcases le_or_gt x b with hxb | hbx
          · exact hIcc_pos x ⟨hax.le, hxb⟩
          · rw [hf_right_rewrite x hbx.le]
            split_ifs with hxy
            · have hby : b < y := lt_trans hbx hxy
              have hfb_eq := hf_right_rewrite b (le_refl b)
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hby h, mul_one] at hfb_eq
              have hsign : 0 ≤ (-1 : ℝ) ^ k := by
                by_contra hsn
                push Not at hsn
                have hfac_pos : 0 < (y - b) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
                  have : 0 < y - b := sub_pos.mpr hby
                  positivity
                have : BKernel yNodes b y < 0 := by
                  rw [hfb_eq]
                  exact mul_neg_of_neg_of_pos hsn hfac_pos
                linarith
              have hpos_x : 0 ≤ (y - x) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
                have : 0 < y - x := sub_pos.mpr hxy
                positivity
              rw [mul_one]
              exact mul_nonneg hsign hpos_x
            · rw [mul_zero]
      · right
        have hfa_nonpos : BKernel yNodes a y ≤ 0 := hIcc_neg a (left_mem_Icc.mpr hab.le)
        have hfb_nonpos : BKernel yNodes b y ≤ 0 := hIcc_neg b (right_mem_Icc.mpr hab.le)
        have hay : a ≤ y := by
          by_contra hya
          push Not at hya
          have hfa_pos : 0 < BKernel yNodes a y := by
            rw [BKernel_of_le_first hk2 hy (le_refl a) y,
              ite_eq_left_iff.mpr fun h ↦ absurd hya h, mul_one]
            have : 0 < a - y := sub_pos.mpr hya
            positivity
          linarith
        intro x
        rcases lt_or_ge x a with hxa | hax
        · rw [BKernel_of_le_first hk2 hy hxa.le y,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_trans hxa.le hay)), mul_zero]
        · rcases le_or_gt x b with hxb | hbx
          · exact hIcc_neg x ⟨hax, hxb⟩
          · rw [hf_right_rewrite x hbx.le]
            split_ifs with hxy
            · have hby : b < y := lt_trans hbx hxy
              have hfb_eq := hf_right_rewrite b (le_refl b)
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hby h, mul_one] at hfb_eq
              have hsign : (-1 : ℝ) ^ k ≤ 0 := by
                by_contra hsp
                push Not at hsp
                have hfac_pos : 0 < (y - b) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
                  have : 0 < y - b := sub_pos.mpr hby
                  positivity
                have : 0 < BKernel yNodes b y := by rw [hfb_eq]; positivity
                linarith
              have hpos_x : 0 ≤ (y - x) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
                have : 0 < y - x := sub_pos.mpr hxy
                positivity
              rw [mul_one]
              exact mul_nonpos_of_nonpos_of_nonneg hsign hpos_x
            · rw [mul_zero]

/-- At $k = 1$ with single node $y_1 = 0$, the kernel $B_1(x, y)$ simplifies to $b_1(x, y)$. -/
theorem BKernel_one_zero_node (x y : ℝ) :
    BKernel (fun _ : Fin 1 ↦ (0 : ℝ)) x y = bKernel 1 x y := by
  rw [BKernel_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    bKernel_eq_zero_of_zero_snd 0 x, mul_zero, sub_zero]

/-- Integrability of the vertical slice $x \mapsto B_k(x, y)$ over $\mathbb{R}$ for $k \ge 1$. -/
theorem integrable_BKernel_fst {k : ℕ} (hk : 1 ≤ k) (yNodes : Fin k → ℝ) (y : ℝ) :
    Integrable (fun x ↦ BKernel yNodes x y) volume := by
  exact (integrable_bKernel_fst hk y).sub
    (integrable_finsetSum Finset.univ fun n _ ↦
      (integrable_bKernel_fst hk (yNodes n)).const_mul _)

/-- Because $x \mapsto B_k(x, y)$ does not change sign, its $L^1(-1, 1)$ vertical norm equals
the absolute value of its vertical integral on $[-1, 1]$. -/
theorem integral_abs_BKernel_eq_abs_integral {k : ℕ} (hk : 1 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) (y : ℝ) :
    (∫ x in (-1 : ℝ)..1, |BKernel yNodes x y|) =
      |∫ x in (-1 : ℝ)..1, BKernel yNodes x y| := by
  rcases BKernel_nonneg_or_nonpos hk hy y with hpos | hneg
  · have heq : (fun x ↦ |BKernel yNodes x y|) = fun x ↦ BKernel yNodes x y :=
      funext fun x ↦ abs_of_nonneg (hpos x)
    rw [heq, abs_of_nonneg]
    exact intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ hpos x
  · have heq : (fun x ↦ |BKernel yNodes x y|) = fun x ↦ -BKernel yNodes x y :=
      funext fun x ↦ abs_of_nonpos (hneg x)
    rw [heq, intervalIntegral.integral_neg, abs_of_nonpos]
    have hpos' : 0 ≤ ∫ x in (-1 : ℝ)..1, -BKernel yNodes x y :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ neg_nonneg.mpr (hneg x)
    rw [intervalIntegral.integral_neg] at hpos'
    linarith

/-- For $k \ge 1$ and nodes $y_1, \dots, y_k \in [-1, 1]$, the scaled vertical integral
$k! \int_{-1}^1 B_k(x, y)\,dx$ equals $(-y)^k - \sum_{n = 1}^k (-y_n)^k p_n(y)$ for all
$y \in [-1, 1]$. -/
theorem factorial_mul_integral_BKernel {k : ℕ} (hk : 1 ≤ k) {yNodes : Fin k → ℝ}
    (hNodes : ∀ n, yNodes n ∈ Icc (-1 : ℝ) 1) {y : ℝ} (hyIcc : y ∈ Icc (-1 : ℝ) 1) :
    (k.factorial : ℝ) * (∫ x in (-1 : ℝ)..1, BKernel yNodes x y) =
      (-y) ^ k - ∑ n : Fin k, (-yNodes n) ^ k * (lagrangeBasis yNodes n).eval y := by
  have hsupp : ∀ x : ℝ, x ∉ Ioc (-1 : ℝ) 1 → BKernel yNodes x y = 0 := by
    intro x hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hx' : x ≤ -1 ∨ 1 < x := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
      exact hx
    rw [BKernel_apply, bKernel_eq_zero_of_outside_Icc m hyIcc hx']
    simp_rw [bKernel_eq_zero_of_outside_Icc m (hNodes _) hx', mul_zero,
      Finset.sum_const_zero, sub_zero]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hint_sub : (∫ x : ℝ, BKernel yNodes x y) =
      (∫ x : ℝ, bKernel k x y) -
        ∑ n : Fin k, (lagrangeBasis yNodes n).eval y * (∫ x : ℝ, bKernel k x (yNodes n)) := by
    simp only [BKernel_apply]
    rw [integral_sub (integrable_bKernel_fst hk y)
      (integrable_finsetSum Finset.univ fun n _ ↦
        (integrable_bKernel_fst hk (yNodes n)).const_mul _),
      integral_finsetSum Finset.univ fun n _ ↦
        (integrable_bKernel_fst hk (yNodes n)).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ integral_const_mul _ _
  rw [hint_sub, integral_bKernel_fst hk y]
  simp_rw [integral_bKernel_fst hk]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [mul_sub, mul_div_cancel₀ _ hfac, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  field_simp [hfac]

/-- Nodal polynomial identity: for strictly increasing nodes `yNodes : Fin k → ℝ`,
$(-y)^k - \sum_{n = 1}^k (-y_n)^k p_n(y) = (-1)^k \prod_{n = 1}^k (y - y_n)$. -/
theorem neg_pow_sub_sum_lagrangeBasis_eq_nodal {k : ℕ} {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) (y : ℝ) :
    (-y) ^ k - ∑ n : Fin k, (-yNodes n) ^ k * (lagrangeBasis yNodes n).eval y =
      (-1 : ℝ) ^ k * ∏ n : Fin k, (y - yNodes n) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · set N : Polynomial ℝ := ∏ n : Fin k, (Polynomial.X - Polynomial.C (yNodes n)) with hN_def
    set R : Polynomial ℝ :=
      ∑ n : Fin k, Polynomial.C ((-yNodes n) ^ k) * lagrangeBasis yNodes n with hR_def
    set D : Polynomial ℝ :=
      Polynomial.C ((-1 : ℝ) ^ k) * (Polynomial.X ^ k - N) - R with hD_def
    have hN_monic : N.Monic :=
      Polynomial.monic_prod_of_monic Finset.univ _ fun n _ ↦ Polynomial.monic_X_sub_C (yNodes n)
    have hN_deg : N.natDegree = k := by
      rw [hN_def, Polynomial.natDegree_prod_of_monic Finset.univ _
        (fun n _ ↦ Polynomial.monic_X_sub_C (yNodes n))]
      simp
    have hD_deg : D.natDegree < Fintype.card (Fin k) := by
      rw [Fintype.card_fin]
      have hle : D.natDegree ≤ k - 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
        have hR_coeff : R.coeff j = 0 := by
          rw [hR_def, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [natDegree_lagrangeBasis hy n]; exact hj), mul_zero]
        have hXN_coeff : (Polynomial.X ^ k - N : Polynomial ℝ).coeff j = 0 := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt (by omega : k - 1 < j)) with hjk | hjk
          · have hjk' : j = k := by omega
            subst hjk'
            simp [← hN_deg, hN_monic.coeff_natDegree]
          · have hne : ¬ j = k := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hN_deg]; omega), sub_zero]
        rw [hD_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hXN_coeff, hR_coeff,
          mul_zero, sub_zero]
      omega
    have hD_eval : ∀ m : Fin k, D.eval (yNodes m) = 0 := by
      intro m
      have hN_m : N.eval (yNodes m) = 0 := by
        rw [hN_def, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
      have hR_m : R.eval (yNodes m) = (-yNodes m) ^ k := by
        rw [hR_def, Polynomial.eval_finsetSum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
        simp only [eval_mul, eval_C, eval_lagrangeBasis_self hy m, mul_one]
        have hrest : ∑ x ∈ Finset.univ.erase m,
            (-yNodes x) ^ k * (lagrangeBasis yNodes x).eval (yNodes m) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [eval_lagrangeBasis_of_ne yNodes (Finset.ne_of_mem_erase hx), mul_zero]
        rw [hrest, add_zero]
      rw [hD_def, eval_sub, eval_mul, eval_C, eval_sub, eval_pow, eval_X, hN_m, sub_zero, hR_m,
        ← mul_pow, neg_one_mul, sub_self]
    have hD0 : D = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero D hy.injective hD_eval hD_deg
    have heval := congrArg (Polynomial.eval y) hD0
    rw [hD_def, eval_sub, eval_mul, eval_C, eval_sub, eval_pow, eval_X, hN_def,
      Polynomial.eval_prod, hR_def, Polynomial.eval_finsetSum, eval_zero] at heval
    have hsum_eq : ∑ x : Fin k, eval y (Polynomial.C ((-yNodes x) ^ k) * lagrangeBasis yNodes x) =
        ∑ n : Fin k, (-yNodes n) ^ k * (lagrangeBasis yNodes n).eval y := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [eval_mul, eval_C]
    have hprod_eq : ∏ x : Fin k, eval y (Polynomial.X - Polynomial.C (yNodes x)) =
        ∏ n : Fin k, (y - yNodes n) := by
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [eval_sub, eval_X, eval_C]
    rw [hsum_eq, hprod_eq] at heval
    have hneg : (-1 : ℝ) ^ k * y ^ k = (-y) ^ k := by
      rw [← mul_pow, neg_one_mul]
    linarith

/-- Pointwise sign-alignment identity between $B_k(x, y)$ and the nodal polynomial
$\prod_{n = 1}^k (y - y_n)$ on $[-1, 1]$. -/
theorem BKernel_mul_abs_nodal {k : ℕ} (hk : 1 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) (hNodes : ∀ n, yNodes n ∈ Icc (-1 : ℝ) 1)
    {x y : ℝ} (hyIcc : y ∈ Icc (-1 : ℝ) 1) :
    BKernel yNodes x y * |∏ n : Fin k, (y - yNodes n)| =
      (-1 : ℝ) ^ k * |BKernel yNodes x y| * ∏ n : Fin k, (y - yNodes n) := by
  let I : ℝ := ∫ t in (-1 : ℝ)..1, BKernel yNodes t y
  have hnodal : (k.factorial : ℝ) * I = (-1 : ℝ) ^ k * ∏ n : Fin k, (y - yNodes n) := by
    rw [factorial_mul_integral_BKernel hk hNodes hyIcc,
      neg_pow_sub_sum_lagrangeBasis_eq_nodal hy y]
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have habs_nodal : |∏ n : Fin k, (y - yNodes n)| = (k.factorial : ℝ) * |I| := by
    have h1 := congrArg abs hnodal
    rw [abs_mul, abs_of_pos hfac_pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
    exact h1.symm
  have hcomm : (-1 : ℝ) ^ k * |BKernel yNodes x y| * ∏ n : Fin k, (y - yNodes n) =
      |BKernel yNodes x y| * ((-1 : ℝ) ^ k * ∏ n : Fin k, (y - yNodes n)) := by
    ring
  rw [habs_nodal, hcomm, ← hnodal]
  rcases BKernel_nonneg_or_nonpos hk hy y with hpos | hneg
  · have hBx : |BKernel yNodes x y| = BKernel yNodes x y := abs_of_nonneg (hpos x)
    have hI : |I| = I :=
      abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ hpos t)
    rw [hBx, hI]
  · have hBx : |BKernel yNodes x y| = -BKernel yNodes x y := abs_of_nonpos (hneg x)
    have hI_nonpos : I ≤ 0 := by
      have hpos' : 0 ≤ ∫ t in (-1 : ℝ)..1, -BKernel yNodes t y :=
        intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ neg_nonneg.mpr (hneg t)
      rw [intervalIntegral.integral_neg] at hpos'
      dsimp [I]
      linarith
    have hI : |I| = -I := abs_of_nonpos hI_nonpos
    rw [hBx, hI]
    ring

end Papers.arxiv_2411_10201
