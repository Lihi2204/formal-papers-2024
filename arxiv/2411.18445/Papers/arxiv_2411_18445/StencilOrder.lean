module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan, Rakesh
   Kumar, "Compact finite-difference scheme for some Sobolev type equations with Dirichlet
   boundary conditions", arXiv:2411.18445, https://arxiv.org/abs/2411.18445v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2411_18445.Defs

import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Polynomial Reproduction and Spatial Truncation Order of Compact6 Stencils

This module proves exact monomial reproduction and Taylor leading-order spatial truncation error
expansions for the interior and one-sided boundary stencils of the sixth-order compact
finite-difference scheme (`Compact6`) from Salian, Rathan, and Kumar (`arXiv:2411.18445`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_18445.compact6First_exact_pow`,
  `Papers.arxiv_2411_18445.compact6Second_exact_pow`: exact monomial reproduction up to degree
  $6$ (first derivative) and degree $7$ (second derivative).
* `Papers.arxiv_2411_18445.compact6FirstLeftBoundary_exact_pow`,
  `Papers.arxiv_2411_18445.compact6FirstRightBoundary_exact_pow`,
  `Papers.arxiv_2411_18445.compact6SecondLeftBoundary_exact_pow`,
  `Papers.arxiv_2411_18445.compact6SecondRightBoundary_exact_pow`: exact monomial reproduction for
  the left and right one-sided boundary stencils up to degrees $5$ and $3$.
* `Papers.arxiv_2411_18445.compact6First_truncation_eq`,
  `Papers.arxiv_2411_18445.compact6First_shifted_truncation_isBigO`,
  `Papers.arxiv_2411_18445.compact6First_truncation_isBigO`: leading Taylor expansion
  $-\frac{1}{1260} u^{(7)}(x) h^6 + O(h^7)$ and $O(h^6)$ bounds for the Compact6 first-derivative
  stencil (`LRRmain.tex:236`).
* `Papers.arxiv_2411_18445.compact6Second_truncation_eq`,
  `Papers.arxiv_2411_18445.compact6Second_shifted_truncation_isBigO`,
  `Papers.arxiv_2411_18445.compact6Second_truncation_isBigO`: leading Taylor expansion
  $-\frac{23}{55440} u^{(8)}(x) h^6 + O(h^7)$ and $O(h^6)$ bounds for the Compact6
  second-derivative stencil (`LRRmain.tex:273`).
* `Papers.arxiv_2411_18445.compact6FirstLeftBoundary_truncation_eq`: leading Taylor expansion
  $\frac{1}{60} u^{(6)}(x) h^5 + O(h^6)$ for the left boundary first-derivative stencil
  (`LRRmain.tex:362`).

## Source correspondence

* `LRRmain.tex:228-236`: Compact6 first-derivative truncation error.
* `LRRmain.tex:265-273`: Compact6 second-derivative truncation error.
* `LRRmain.tex:330-367`, `401-407`: one-sided boundary stencils and orders.
-/

public section

open Filter Topology
open scoped Asymptotics Nat

namespace Papers.arxiv_2411_18445

/-! ### Exact Polynomial Reproduction -/

/-- Exact reproduction of monomials `(· ^ d)` for `d ≤ 6` by the Compact6 first-derivative
stencil (`LRRmain.tex:231-236`) whenever `h ≠ 0`. -/
theorem compact6First_exact_pow {d : ℕ} (hd : d ≤ 6) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    compact6FirstLhs (deriv (fun y : ℝ ↦ y ^ d)) x h =
      compact6FirstRhs (fun y : ℝ ↦ y ^ d) x h := by
  rw [compact6FirstLhs_def, compact6FirstRhs_def]
  have hderiv : deriv (fun y : ℝ ↦ y ^ d) = fun y : ℝ ↦ (d : ℝ) * y ^ (d - 1) :=
    funext fun _ ↦ deriv_pow_field d
  rw [hderiv]
  interval_cases d <;> field_simp [hh] <;> norm_num <;> ring

/-- Exact reproduction of monomials `(· ^ d)` for `d ≤ 7` by the Compact6 second-derivative
stencil (`LRRmain.tex:268-273`) whenever `h ≠ 0`. -/
theorem compact6Second_exact_pow {d : ℕ} (hd : d ≤ 7) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    compact6SecondLhs (iteratedDeriv 2 (fun y : ℝ ↦ y ^ d)) x h =
      compact6SecondRhs (fun y : ℝ ↦ y ^ d) x h := by
  rw [compact6SecondLhs_def, compact6SecondRhs_def]
  have hderiv2 : iteratedDeriv 2 (fun y : ℝ ↦ y ^ d) =
      fun y : ℝ ↦ ((d : ℝ) * ((d : ℝ) - 1)) * y ^ (d - 2) := by
    ext y
    rw [iteratedDeriv_pow]
    rcases d with _ | _ | d
    · simp
    · simp
    · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero]
      simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.mul_one, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      ring
  rw [hderiv2]
  interval_cases d <;> field_simp [hh] <;> norm_num <;> ring

/-- Exact reproduction of monomials `(· ^ d)` for `d ≤ 5` by the left one-sided first-derivative
boundary stencil (`LRRmain.tex:362`) whenever `h ≠ 0`. -/
theorem compact6FirstLeftBoundary_exact_pow {d : ℕ} (hd : d ≤ 5) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    compact6FirstLeftBoundary (fun y : ℝ ↦ y ^ d) x h =
      deriv (fun y : ℝ ↦ y ^ d) x := by
  rw [compact6FirstLeftBoundary_def, deriv_pow_field]
  interval_cases d <;> field_simp [hh] <;> norm_num <;> ring

/-- Exact reproduction of monomials `(· ^ d)` for `d ≤ 5` by the right one-sided first-derivative
boundary stencil (`LRRmain.tex:366`) whenever `h ≠ 0`. -/
theorem compact6FirstRightBoundary_exact_pow {d : ℕ} (hd : d ≤ 5) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    compact6FirstRightBoundary (fun y : ℝ ↦ y ^ d) x h =
      deriv (fun y : ℝ ↦ y ^ d) x := by
  rw [compact6FirstRightBoundary_def, deriv_pow_field]
  interval_cases d <;> field_simp [hh] <;> norm_num <;> ring

/-- Exact reproduction of monomials `(· ^ d)` for `d ≤ 3` by the left one-sided second-derivative
boundary stencil (`LRRmain.tex:404`) whenever `h ≠ 0`. -/
theorem compact6SecondLeftBoundary_exact_pow {d : ℕ} (hd : d ≤ 3) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    compact6SecondLeftBoundary (fun y : ℝ ↦ y ^ d) x h =
      iteratedDeriv 2 (fun y : ℝ ↦ y ^ d) x := by
  rw [compact6SecondLeftBoundary_def, iteratedDeriv_pow]
  interval_cases d <;> field_simp [hh] <;> norm_num [Nat.descFactorial] <;> ring

/-- Exact reproduction of monomials `(· ^ d)` for `d ≤ 3` by the right one-sided second-derivative
boundary stencil (`LRRmain.tex:405`) whenever `h ≠ 0`. -/
theorem compact6SecondRightBoundary_exact_pow {d : ℕ} (hd : d ≤ 3) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    compact6SecondRightBoundary (fun y : ℝ ↦ y ^ d) x h =
      iteratedDeriv 2 (fun y : ℝ ↦ y ^ d) x := by
  rw [compact6SecondRightBoundary_def, iteratedDeriv_pow]
  interval_cases d <;> field_simp [hh] <;> norm_num [Nat.descFactorial] <;> ring

/-! ### Local Taylor Expansion Helpers -/

private lemma contDiffAt_eval_taylor_isBigO {f : ℝ → ℝ} {N : ℕ} {x c : ℝ}
    (hf : ContDiffAt ℝ (N + 1 : ℕ) f x) :
    (fun h : ℝ ↦ f (x + c * h) -
      ∑ r ∈ Finset.range (N + 1), ((r ! : ℝ)⁻¹ * iteratedDeriv r f x) * (c * h) ^ r)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (N + 1)) := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (N + 1 : ℕ) f y := hf.eventually (by simp)
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp hev
  have hcont_at : ContinuousAt (iteratedDeriv (N + 1) f) x := by
    have hcd : ContinuousAt (iteratedFDeriv ℝ (N + 1) f) x :=
      hf.continuousAt_iteratedFDeriv (by simp)
    have hcomp : ContinuousAt
        ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin (N + 1)) ℝ).symm ∘
          iteratedFDeriv ℝ (N + 1) f) x :=
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin (N + 1)) ℝ).symm.continuous.continuousAt.comp
        hcd
    rwa [← iteratedDeriv_eq_equiv_comp] at hcomp
  have hnorm_lt : ∀ᶠ y in 𝓝 x,
      |iteratedDeriv (N + 1) f y| < |iteratedDeriv (N + 1) f x| + 1 := by
    have htend : Tendsto (fun y ↦ |iteratedDeriv (N + 1) f y|) (𝓝 x)
        (𝓝 |iteratedDeriv (N + 1) f x|) :=
      continuous_abs.continuousAt.comp hcont_at |>.tendsto
    exact htend.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hnorm_lt
  set R : ℝ := min r₀ r₁
  have hR_pos : 0 < R := lt_min hr₀_pos hr₁_pos
  set M : ℝ := |iteratedDeriv (N + 1) f x| + 1
  have hM_nonneg : 0 ≤ M := by positivity
  have hC : ∃ δ > 0, ∀ h : ℝ, |h| < δ → |c * h| < R := by
    refine ⟨R / (|c| + 1), div_pos hR_pos (by positivity), fun h hh ↦ ?_⟩
    rw [abs_mul]
    have h1 : |c| * |h| ≤ |c| * (R / (|c| + 1)) := by
      gcongr
    have h2 : |c| * (R / (|c| + 1)) < (|c| + 1) * (R / (|c| + 1)) := by
      gcongr
      linarith
    have h3 : (|c| + 1) * (R / (|c| + 1)) = R := by
      have hne : |c| + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hC
  refine Asymptotics.isBigO_iff.mpr ⟨M * |c| ^ (N + 1) / ((N + 1)! : ℝ), ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  have hch_lt : |c * h| < R := hδ_bound h hh
  have huIcc_sub : Set.uIcc x (x + c * h) ⊆ Metric.ball x R := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq]
    have hle : |y - x| ≤ |(x + c * h) - x| := Set.abs_sub_left_of_mem_uIcc hy
    rw [add_sub_cancel_left] at hle
    exact hle.trans_lt hch_lt
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := N) (M := M) (x₀ := x)
    (x := x + c * h)
    (fun t ht ↦ hr₀_ball ((Metric.ball_subset_ball (min_le_left _ _)) (huIcc_sub ht)))
    (fun t ht ↦ le_of_lt (hr₁_ball ((Metric.ball_subset_ball (min_le_right _ _))
      (huIcc_sub (Set.uIoo_subset_uIcc_self ht)))))
  have hpoly : taylorWithinEval f N Set.univ x (x + c * h) =
      ∑ r ∈ Finset.range (N + 1), ((r ! : ℝ)⁻¹ * iteratedDeriv r f x) * (c * h) ^ r := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [iteratedDerivWithin_univ, add_sub_cancel_left, smul_eq_mul]
    ring
  rw [hpoly, add_sub_cancel_left] at hrem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  rw [abs_mul] at hrem
  calc
    |f (x + c * h) - ∑ r ∈ Finset.range (N + 1),
        ((r ! : ℝ)⁻¹ * iteratedDeriv r f x) * (c * h) ^ r|
      ≤ M * (|c| * |h|) ^ (N + 1) / ((N + 1)! : ℝ) := hrem
    _ = (M * |c| ^ (N + 1) / ((N + 1)! : ℝ)) * |h| ^ (N + 1) := by
      rw [mul_pow]
      ring

private lemma contDiffAt_deriv_eval_taylor_isBigO {f : ℝ → ℝ} {N : ℕ} {x c : ℝ}
    (hf : ContDiffAt ℝ (N + 2 : ℕ) f x) :
    (fun h : ℝ ↦ deriv f (x + c * h) -
      ∑ r ∈ Finset.range (N + 1), ((r ! : ℝ)⁻¹ * iteratedDeriv (r + 1) f x) * (c * h) ^ r)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (N + 1)) := by
  have hf' : ContDiffAt ℝ (N + 1 : ℕ) (deriv f) x :=
    hf.derivWithin (m := (N + 1 : ℕ)) (by norm_cast)
  have h := contDiffAt_eval_taylor_isBigO (f := deriv f) (N := N) (x := x) (c := c) hf'
  refine h.congr_left fun _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [iteratedDeriv_succ']

private lemma isBigO_div_pow_of_isBigO {g : ℝ → ℝ} {k m : ℕ}
    (hg : g =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (k + m))) :
    (fun h : ℝ ↦ g h / h ^ k) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ m) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hg
  obtain ⟨C, hC⟩ := hg.bound
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0, ?_⟩
  filter_upwards [hC] with h hh
  rcases eq_or_ne h 0 with rfl | hh0
  · simp only [zero_pow hk, div_zero, norm_zero]
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hh ⊢
  rw [abs_div, abs_pow, abs_pow]
  have hk_pos : 0 < |h| ^ k := pow_pos (abs_pos.mpr hh0) k
  rw [div_le_iff₀ hk_pos]
  calc
    |g h| ≤ C * |h ^ (k + m)| := hh
    _ = C * (|h| ^ m * |h| ^ k) := by rw [abs_pow, pow_add]; ring
    _ ≤ max C 0 * (|h| ^ m * |h| ^ k) := by
      gcongr
      exact le_max_left C 0
    _ = max C 0 * |h| ^ m * |h| ^ k := by ring

private lemma isBigO_div_id_of_isBigO {g : ℝ → ℝ} {m : ℕ}
    (hg : g =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (1 + m))) :
    (fun h : ℝ ↦ (1 / h) * g h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ m) := by
  have hdiv := isBigO_div_pow_of_isBigO (k := 1) (m := m) hg
  refine hdiv.congr_left fun h ↦ ?_
  ring

private lemma isBigO_div_sq_of_isBigO {g : ℝ → ℝ} {m : ℕ}
    (hg : g =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (2 + m))) :
    (fun h : ℝ ↦ (1 / h ^ 2) * g h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ m) := by
  have hdiv := isBigO_div_pow_of_isBigO (k := 2) (m := m) hg
  refine hdiv.congr_left fun h ↦ ?_
  ring

/-! ### Leading-Order Spatial Truncation Errors -/

/-- Leading-order Taylor truncation error for the Compact6 first-derivative stencil
(`LRRmain.tex:236`): for $u$ of class $C^8$ near $x$,
$$\frac{1}{3} u'(x - h) + u'(x) + \frac{1}{3} u'(x + h)
 - \text{compact6FirstRhs}(u, x, h)
 = -\frac{1}{1260} u^{(7)}(x) h^6 + O(h^7).$$ -/
theorem compact6First_truncation_eq {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 8 u x) :
    (fun h : ℝ ↦ compact6FirstLhs (deriv u) x h - compact6FirstRhs u x h -
      (-(1 / 1260 : ℝ) * iteratedDeriv 7 u x * h ^ 6))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 7) := by
  have h_p1 := contDiffAt_eval_taylor_isBigO (f := u) (N := 7) (x := x) (c := 1) hu
  have h_m1 := contDiffAt_eval_taylor_isBigO (f := u) (N := 7) (x := x) (c := -1) hu
  have h_p2 := contDiffAt_eval_taylor_isBigO (f := u) (N := 7) (x := x) (c := 2) hu
  have h_m2 := contDiffAt_eval_taylor_isBigO (f := u) (N := 7) (x := x) (c := -2) hu
  have h_rhs_num : (fun h : ℝ ↦
      (-(1 / 36 : ℝ) * u (x - 2 * h) - (7 / 9 : ℝ) * u (x - h) +
        (7 / 9 : ℝ) * u (x + h) + (1 / 36 : ℝ) * u (x + 2 * h)) -
      ((5 / 3 : ℝ) * iteratedDeriv 1 u x * h +
        (1 / 3 : ℝ) * iteratedDeriv 3 u x * h ^ 3 +
        (1 / 36 : ℝ) * iteratedDeriv 5 u x * h ^ 5 +
        (13 / 7560 : ℝ) * iteratedDeriv 7 u x * h ^ 7))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 8) := by
    have hcomb := (((h_m2.const_mul_left (-(1 / 36 : ℝ))).add
      (h_m1.const_mul_left (-(7 / 9 : ℝ)))).add
      (h_p1.const_mul_left (7 / 9 : ℝ))).add
      (h_p2.const_mul_left (1 / 36 : ℝ))
    refine hcomb.congr_left fun h ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hx1 : x + (-1 : ℝ) * h = x - h := by ring
    have hx2 : x + (-2 : ℝ) * h = x - 2 * h := by ring
    have hx3 : x + (1 : ℝ) * h = x + h := by ring
    have hx4 : x + (2 : ℝ) * h = x + 2 * h := by ring
    rw [hx1, hx2, hx3, hx4]
    norm_num [Nat.factorial]
    ring
  have h_rhs : (fun h : ℝ ↦ compact6FirstRhs u x h -
      ((5 / 3 : ℝ) * iteratedDeriv 1 u x +
        (1 / 3 : ℝ) * iteratedDeriv 3 u x * h ^ 2 +
        (1 / 36 : ℝ) * iteratedDeriv 5 u x * h ^ 4 +
        (13 / 7560 : ℝ) * iteratedDeriv 7 u x * h ^ 6))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 7) := by
    have hdiv : (fun h : ℝ ↦ (1 / h) *
        ((-(1 / 36 : ℝ) * u (x - 2 * h) - (7 / 9 : ℝ) * u (x - h) +
          (7 / 9 : ℝ) * u (x + h) + (1 / 36 : ℝ) * u (x + 2 * h)) -
        ((5 / 3 : ℝ) * iteratedDeriv 1 u x * h +
          (1 / 3 : ℝ) * iteratedDeriv 3 u x * h ^ 3 +
          (1 / 36 : ℝ) * iteratedDeriv 5 u x * h ^ 5 +
          (13 / 7560 : ℝ) * iteratedDeriv 7 u x * h ^ 7)))
        =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 7) :=
      (isBigO_div_id_of_isBigO (m := 7) h_rhs_num).mono nhdsWithin_le_nhds
    refine hdiv.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [compact6FirstRhs_def]
    field_simp [hh]
  have hd_p1 := contDiffAt_deriv_eval_taylor_isBigO (f := u) (N := 6) (x := x) (c := 1) hu
  have hd_m1 := contDiffAt_deriv_eval_taylor_isBigO (f := u) (N := 6) (x := x) (c := -1) hu
  have h_lhs : (fun h : ℝ ↦ compact6FirstLhs (deriv u) x h -
      ((5 / 3 : ℝ) * iteratedDeriv 1 u x +
        (1 / 3 : ℝ) * iteratedDeriv 3 u x * h ^ 2 +
        (1 / 36 : ℝ) * iteratedDeriv 5 u x * h ^ 4 +
        (1 / 1080 : ℝ) * iteratedDeriv 7 u x * h ^ 6))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 7) := by
    have hcomb := ((hd_m1.const_mul_left (1 / 3 : ℝ)).add
      (hd_p1.const_mul_left (1 / 3 : ℝ))).mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine hcomb.congr_left fun h ↦ ?_
    rw [compact6FirstLhs_def, ← iteratedDeriv_one (f := u)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hx1 : x + (-1 : ℝ) * h = x - h := by ring
    have hx2 : x + (1 : ℝ) * h = x + h := by ring
    rw [hx1, hx2]
    norm_num [Nat.factorial]
    ring
  refine (h_lhs.sub h_rhs).congr_left fun h ↦ ?_
  ring

private lemma contDiffAt_iteratedDeriv2_eval_taylor_isBigO {f : ℝ → ℝ} {N : ℕ} {x c : ℝ}
    (hf : ContDiffAt ℝ (N + 3 : ℕ) f x) :
    (fun h : ℝ ↦ iteratedDeriv 2 f (x + c * h) -
      ∑ r ∈ Finset.range (N + 1), ((r ! : ℝ)⁻¹ * iteratedDeriv (r + 2) f x) * (c * h) ^ r)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (N + 1)) := by
  have hf' : ContDiffAt ℝ (N + 2 : ℕ) (deriv f) x :=
    hf.derivWithin (m := (N + 2 : ℕ)) (by norm_cast)
  have h := contDiffAt_deriv_eval_taylor_isBigO (f := deriv f) (N := N) (x := x) (c := c) hf'
  refine h.congr_left fun h' ↦ ?_
  rw [← iteratedDeriv_one (f := deriv f), iteratedDeriv_succ' (n := 1)]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [iteratedDeriv_succ' (n := r + 1)]

/-- Shifted sixth-order spatial truncation bound at $x + c h$ for the Compact6 first-derivative
stencil under $C^7$ regularity at $x$. -/
theorem compact6First_shifted_truncation_isBigO {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 7 u x) (c : ℝ) :
    (fun h : ℝ ↦ compact6FirstLhs (deriv u) (x + c * h) h -
      compact6FirstRhs u (x + c * h) h)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have h_p1 := contDiffAt_eval_taylor_isBigO (f := u) (N := 6) (x := x) (c := c + 1) hu
  have h_m1 := contDiffAt_eval_taylor_isBigO (f := u) (N := 6) (x := x) (c := c - 1) hu
  have h_p2 := contDiffAt_eval_taylor_isBigO (f := u) (N := 6) (x := x) (c := c + 2) hu
  have h_m2 := contDiffAt_eval_taylor_isBigO (f := u) (N := 6) (x := x) (c := c - 2) hu
  set P_rhs : ℝ → ℝ := fun h ↦
    -(1 / 36 : ℝ) * (∑ r ∈ Finset.range 7,
      ((r ! : ℝ)⁻¹ * iteratedDeriv r u x) * ((c - 2) * h) ^ r) -
    (7 / 9 : ℝ) * (∑ r ∈ Finset.range 7,
      ((r ! : ℝ)⁻¹ * iteratedDeriv r u x) * ((c - 1) * h) ^ r) +
    (7 / 9 : ℝ) * (∑ r ∈ Finset.range 7,
      ((r ! : ℝ)⁻¹ * iteratedDeriv r u x) * ((c + 1) * h) ^ r) +
    (1 / 36 : ℝ) * (∑ r ∈ Finset.range 7,
      ((r ! : ℝ)⁻¹ * iteratedDeriv r u x) * ((c + 2) * h) ^ r)
  have h_rhs_num : (fun h : ℝ ↦
      (-(1 / 36 : ℝ) * u (x + c * h - 2 * h) - (7 / 9 : ℝ) * u (x + c * h - h) +
        (7 / 9 : ℝ) * u (x + c * h + h) + (1 / 36 : ℝ) * u (x + c * h + 2 * h)) - P_rhs h)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 7) := by
    have hcomb := (((h_m2.const_mul_left (-(1 / 36 : ℝ))).add
      (h_m1.const_mul_left (-(7 / 9 : ℝ)))).add
      (h_p1.const_mul_left (7 / 9 : ℝ))).add
      (h_p2.const_mul_left (1 / 36 : ℝ))
    refine hcomb.congr_left fun h ↦ ?_
    have hx1 : x + (c - 1) * h = x + c * h - h := by ring
    have hx2 : x + (c - 2) * h = x + c * h - 2 * h := by ring
    have hx3 : x + (c + 1) * h = x + c * h + h := by ring
    have hx4 : x + (c + 2) * h = x + c * h + 2 * h := by ring
    rw [hx1, hx2, hx3, hx4]
    dsimp only [P_rhs]
    ring
  have h_rhs : (fun h : ℝ ↦ compact6FirstRhs u (x + c * h) h - (1 / h) * P_rhs h)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
    have hdiv := (isBigO_div_id_of_isBigO (m := 6) h_rhs_num).mono
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine hdiv.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [compact6FirstRhs_def]
    ring
  have hd_m1 := contDiffAt_deriv_eval_taylor_isBigO (f := u) (N := 5) (x := x) (c := c - 1) hu
  have hd_0 := contDiffAt_deriv_eval_taylor_isBigO (f := u) (N := 5) (x := x) (c := c) hu
  have hd_p1 := contDiffAt_deriv_eval_taylor_isBigO (f := u) (N := 5) (x := x) (c := c + 1) hu
  set P_lhs : ℝ → ℝ := fun h ↦
    (1 / 3 : ℝ) * (∑ r ∈ Finset.range 6,
      ((r ! : ℝ)⁻¹ * iteratedDeriv (r + 1) u x) * ((c - 1) * h) ^ r) +
    (∑ r ∈ Finset.range 6,
      ((r ! : ℝ)⁻¹ * iteratedDeriv (r + 1) u x) * (c * h) ^ r) +
    (1 / 3 : ℝ) * (∑ r ∈ Finset.range 6,
      ((r ! : ℝ)⁻¹ * iteratedDeriv (r + 1) u x) * ((c + 1) * h) ^ r)
  have h_lhs : (fun h : ℝ ↦ compact6FirstLhs (deriv u) (x + c * h) h - P_lhs h)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
    have hcomb := (((hd_m1.const_mul_left (1 / 3 : ℝ)).add hd_0).add
      (hd_p1.const_mul_left (1 / 3 : ℝ))).mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine hcomb.congr_left fun h ↦ ?_
    rw [compact6FirstLhs_def]
    have hx1 : x + (c - 1) * h = x + c * h - h := by ring
    have hx2 : x + (c + 1) * h = x + c * h + h := by ring
    rw [hx1, hx2]
    dsimp only [P_lhs]
    ring
  refine (h_lhs.sub h_rhs).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  have hpoly : P_lhs h = (1 / h) * P_rhs h := by
    dsimp only [P_lhs, P_rhs]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    field_simp [hh]
    ring
  rw [hpoly]
  ring

/-- Sixth-order asymptotic truncation bound for the Compact6 first-derivative stencil
(`LRRmain.tex:236`) under $C^7$ regularity at $x$. -/
theorem compact6First_truncation_isBigO {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 7 u x) :
    (fun h : ℝ ↦ compact6FirstLhs (deriv u) x h - compact6FirstRhs u x h)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  simpa only [zero_mul, add_zero] using compact6First_shifted_truncation_isBigO hu 0

/-- Leading-order Taylor truncation error for the Compact6 second-derivative stencil
(`LRRmain.tex:273`): for $u$ of class $C^9$ near $x$,
$$\frac{2}{11} u''(x - h) + u''(x) + \frac{2}{11} u''(x + h)
 - \text{compact6SecondRhs}(u, x, h)
 = -\frac{23}{55440} u^{(8)}(x) h^6 + O(h^7).$$ -/
theorem compact6Second_truncation_eq {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 9 u x) :
    (fun h : ℝ ↦ compact6SecondLhs (iteratedDeriv 2 u) x h - compact6SecondRhs u x h -
      (-(23 / 55440 : ℝ) * iteratedDeriv 8 u x * h ^ 6))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 7) := by
  have h_p1 := contDiffAt_eval_taylor_isBigO (f := u) (N := 8) (x := x) (c := 1) hu
  have h_m1 := contDiffAt_eval_taylor_isBigO (f := u) (N := 8) (x := x) (c := -1) hu
  have h_p2 := contDiffAt_eval_taylor_isBigO (f := u) (N := 8) (x := x) (c := 2) hu
  have h_m2 := contDiffAt_eval_taylor_isBigO (f := u) (N := 8) (x := x) (c := -2) hu
  have h_rhs_num : (fun h : ℝ ↦
      ((3 / 44 : ℝ) * u (x - 2 * h) + (12 / 11 : ℝ) * u (x - h) - (51 / 22 : ℝ) * u x +
        (12 / 11 : ℝ) * u (x + h) + (3 / 44 : ℝ) * u (x + 2 * h)) -
      ((15 / 11 : ℝ) * iteratedDeriv 2 u x * h ^ 2 +
        (2 / 11 : ℝ) * iteratedDeriv 4 u x * h ^ 4 +
        (1 / 66 : ℝ) * iteratedDeriv 6 u x * h ^ 6 +
        (17 / 18480 : ℝ) * iteratedDeriv 8 u x * h ^ 8))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 9) := by
    have hcomb := (((h_m2.const_mul_left (3 / 44 : ℝ)).add
      (h_m1.const_mul_left (12 / 11 : ℝ))).add
      (h_p1.const_mul_left (12 / 11 : ℝ))).add
      (h_p2.const_mul_left (3 / 44 : ℝ))
    refine hcomb.congr_left fun h ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero]
    have hx1 : x + (-1 : ℝ) * h = x - h := by ring
    have hx2 : x + (-2 : ℝ) * h = x - 2 * h := by ring
    have hx3 : x + (1 : ℝ) * h = x + h := by ring
    have hx4 : x + (2 : ℝ) * h = x + 2 * h := by ring
    rw [hx1, hx2, hx3, hx4]
    norm_num [Nat.factorial]
    ring
  have h_rhs : (fun h : ℝ ↦ compact6SecondRhs u x h -
      ((15 / 11 : ℝ) * iteratedDeriv 2 u x +
        (2 / 11 : ℝ) * iteratedDeriv 4 u x * h ^ 2 +
        (1 / 66 : ℝ) * iteratedDeriv 6 u x * h ^ 4 +
        (17 / 18480 : ℝ) * iteratedDeriv 8 u x * h ^ 6))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 7) := by
    have hdiv := (isBigO_div_sq_of_isBigO (m := 7) h_rhs_num).mono
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine hdiv.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [compact6SecondRhs_def]
    field_simp [hh]
  have hd2_p1 := contDiffAt_iteratedDeriv2_eval_taylor_isBigO (f := u) (N := 6) (x := x)
    (c := 1) hu
  have hd2_m1 := contDiffAt_iteratedDeriv2_eval_taylor_isBigO (f := u) (N := 6) (x := x)
    (c := -1) hu
  have h_lhs : (fun h : ℝ ↦ compact6SecondLhs (iteratedDeriv 2 u) x h -
      ((15 / 11 : ℝ) * iteratedDeriv 2 u x +
        (2 / 11 : ℝ) * iteratedDeriv 4 u x * h ^ 2 +
        (1 / 66 : ℝ) * iteratedDeriv 6 u x * h ^ 4 +
        (1 / 1980 : ℝ) * iteratedDeriv 8 u x * h ^ 6))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 7) := by
    have hcomb := ((hd2_m1.const_mul_left (2 / 11 : ℝ)).add
      (hd2_p1.const_mul_left (2 / 11 : ℝ))).mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine hcomb.congr_left fun h ↦ ?_
    rw [compact6SecondLhs_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hx1 : x + (-1 : ℝ) * h = x - h := by ring
    have hx2 : x + (1 : ℝ) * h = x + h := by ring
    rw [hx1, hx2]
    norm_num [Nat.factorial]
    ring
  refine (h_lhs.sub h_rhs).congr_left fun h ↦ ?_
  ring

/-- Shifted sixth-order spatial truncation bound at $x + c h$ for the Compact6 second-derivative
stencil under $C^8$ regularity at $x$. -/
theorem compact6Second_shifted_truncation_isBigO {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 8 u x) (c : ℝ) :
    (fun h : ℝ ↦ compact6SecondLhs (iteratedDeriv 2 u) (x + c * h) h -
      compact6SecondRhs u (x + c * h) h)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have h_p1 := contDiffAt_eval_taylor_isBigO (f := u) (N := 7) (x := x) (c := c + 1) hu
  have h_m1 := contDiffAt_eval_taylor_isBigO (f := u) (N := 7) (x := x) (c := c - 1) hu
  have h_0 := contDiffAt_eval_taylor_isBigO (f := u) (N := 7) (x := x) (c := c) hu
  have h_p2 := contDiffAt_eval_taylor_isBigO (f := u) (N := 7) (x := x) (c := c + 2) hu
  have h_m2 := contDiffAt_eval_taylor_isBigO (f := u) (N := 7) (x := x) (c := c - 2) hu
  set P_rhs : ℝ → ℝ := fun h ↦
    (3 / 44 : ℝ) * (∑ r ∈ Finset.range 8,
      ((r ! : ℝ)⁻¹ * iteratedDeriv r u x) * ((c - 2) * h) ^ r) +
    (12 / 11 : ℝ) * (∑ r ∈ Finset.range 8,
      ((r ! : ℝ)⁻¹ * iteratedDeriv r u x) * ((c - 1) * h) ^ r) -
    (51 / 22 : ℝ) * (∑ r ∈ Finset.range 8,
      ((r ! : ℝ)⁻¹ * iteratedDeriv r u x) * (c * h) ^ r) +
    (12 / 11 : ℝ) * (∑ r ∈ Finset.range 8,
      ((r ! : ℝ)⁻¹ * iteratedDeriv r u x) * ((c + 1) * h) ^ r) +
    (3 / 44 : ℝ) * (∑ r ∈ Finset.range 8,
      ((r ! : ℝ)⁻¹ * iteratedDeriv r u x) * ((c + 2) * h) ^ r)
  have h_rhs_num : (fun h : ℝ ↦
      ((3 / 44 : ℝ) * u (x + c * h - 2 * h) + (12 / 11 : ℝ) * u (x + c * h - h) -
        (51 / 22 : ℝ) * u (x + c * h) + (12 / 11 : ℝ) * u (x + c * h + h) +
        (3 / 44 : ℝ) * u (x + c * h + 2 * h)) - P_rhs h)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 8) := by
    have hcomb := ((((h_m2.const_mul_left (3 / 44 : ℝ)).add
      (h_m1.const_mul_left (12 / 11 : ℝ))).sub
      (h_0.const_mul_left (51 / 22 : ℝ))).add
      (h_p1.const_mul_left (12 / 11 : ℝ))).add
      (h_p2.const_mul_left (3 / 44 : ℝ))
    refine hcomb.congr_left fun h ↦ ?_
    have hx1 : x + (c - 1) * h = x + c * h - h := by ring
    have hx2 : x + (c - 2) * h = x + c * h - 2 * h := by ring
    have hx3 : x + (c + 1) * h = x + c * h + h := by ring
    have hx4 : x + (c + 2) * h = x + c * h + 2 * h := by ring
    rw [hx1, hx2, hx3, hx4]
    dsimp only [P_rhs]
    ring
  have h_rhs : (fun h : ℝ ↦ compact6SecondRhs u (x + c * h) h - (1 / h ^ 2) * P_rhs h)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
    have hdiv := (isBigO_div_sq_of_isBigO (m := 6) h_rhs_num).mono
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine hdiv.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [compact6SecondRhs_def]
    ring
  have hd2_m1 := contDiffAt_iteratedDeriv2_eval_taylor_isBigO (f := u) (N := 5) (x := x)
    (c := c - 1) hu
  have hd2_0 := contDiffAt_iteratedDeriv2_eval_taylor_isBigO (f := u) (N := 5) (x := x)
    (c := c) hu
  have hd2_p1 := contDiffAt_iteratedDeriv2_eval_taylor_isBigO (f := u) (N := 5) (x := x)
    (c := c + 1) hu
  set P_lhs : ℝ → ℝ := fun h ↦
    (2 / 11 : ℝ) * (∑ r ∈ Finset.range 6,
      ((r ! : ℝ)⁻¹ * iteratedDeriv (r + 2) u x) * ((c - 1) * h) ^ r) +
    (∑ r ∈ Finset.range 6,
      ((r ! : ℝ)⁻¹ * iteratedDeriv (r + 2) u x) * (c * h) ^ r) +
    (2 / 11 : ℝ) * (∑ r ∈ Finset.range 6,
      ((r ! : ℝ)⁻¹ * iteratedDeriv (r + 2) u x) * ((c + 1) * h) ^ r)
  have h_lhs : (fun h : ℝ ↦ compact6SecondLhs (iteratedDeriv 2 u) (x + c * h) h - P_lhs h)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
    have hcomb := (((hd2_m1.const_mul_left (2 / 11 : ℝ)).add hd2_0).add
      (hd2_p1.const_mul_left (2 / 11 : ℝ))).mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine hcomb.congr_left fun h ↦ ?_
    rw [compact6SecondLhs_def]
    have hx1 : x + (c - 1) * h = x + c * h - h := by ring
    have hx2 : x + (c + 1) * h = x + c * h + h := by ring
    rw [hx1, hx2]
    dsimp only [P_lhs]
    ring
  refine (h_lhs.sub h_rhs).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  have hpoly : P_lhs h = (1 / h ^ 2) * P_rhs h := by
    dsimp only [P_lhs, P_rhs]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    field_simp [hh]
    ring
  rw [hpoly]
  ring

/-- Sixth-order asymptotic truncation bound for the Compact6 second-derivative stencil
(`LRRmain.tex:273`) under $C^8$ regularity at $x$. -/
theorem compact6Second_truncation_isBigO {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 8 u x) :
    (fun h : ℝ ↦ compact6SecondLhs (iteratedDeriv 2 u) x h - compact6SecondRhs u x h)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  simpa only [zero_mul, add_zero] using compact6Second_shifted_truncation_isBigO hu 0

/-- Leading-order Taylor truncation error for the left one-sided first-derivative boundary stencil
(`LRRmain.tex:362`): for $u$ of class $C^7$ near $x$,
$$\text{compact6FirstLeftBoundary}(u, x, h) - u'(x) = \frac{1}{60} u^{(6)}(x) h^5 + O(h^6).$$
Note that the leading term is of order $h^5$, rather than $O(h^6)$ as stated in the paper. -/
theorem compact6FirstLeftBoundary_truncation_eq {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 7 u x) :
    (fun h : ℝ ↦ compact6FirstLeftBoundary u x h - deriv u x -
      (1 / 60 : ℝ) * iteratedDeriv 6 u x * h ^ 5)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have h_m2 := contDiffAt_eval_taylor_isBigO (f := u) (N := 6) (x := x) (c := -2) hu
  have h_m1 := contDiffAt_eval_taylor_isBigO (f := u) (N := 6) (x := x) (c := -1) hu
  have h_p1 := contDiffAt_eval_taylor_isBigO (f := u) (N := 6) (x := x) (c := 1) hu
  have h_p2 := contDiffAt_eval_taylor_isBigO (f := u) (N := 6) (x := x) (c := 2) hu
  have h_p3 := contDiffAt_eval_taylor_isBigO (f := u) (N := 6) (x := x) (c := 3) hu
  have h_num : (fun h : ℝ ↦
      ((1 / 20 : ℝ) * u (x - 2 * h) - (1 / 2 : ℝ) * u (x - h) - (1 / 3 : ℝ) * u x +
        u (x + h) - (1 / 4 : ℝ) * u (x + 2 * h) + (1 / 30 : ℝ) * u (x + 3 * h)) -
      (iteratedDeriv 1 u x * h + (1 / 60 : ℝ) * iteratedDeriv 6 u x * h ^ 6))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 7) := by
    have hcomb := ((((h_m2.const_mul_left (1 / 20 : ℝ)).sub
      (h_m1.const_mul_left (1 / 2 : ℝ))).add h_p1).sub
      (h_p2.const_mul_left (1 / 4 : ℝ))).add
      (h_p3.const_mul_left (1 / 30 : ℝ))
    refine hcomb.congr_left fun h ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero]
    have hx1 : x + (-1 : ℝ) * h = x - h := by ring
    have hx2 : x + (-2 : ℝ) * h = x - 2 * h := by ring
    have hx3 : x + (1 : ℝ) * h = x + h := by ring
    have hx4 : x + (2 : ℝ) * h = x + 2 * h := by ring
    have hx5 : x + (3 : ℝ) * h = x + 3 * h := by ring
    rw [hx1, hx2, hx3, hx4, hx5]
    norm_num [Nat.factorial]
    ring
  have hdiv := (isBigO_div_id_of_isBigO (m := 6) h_num).mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  refine hdiv.congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [compact6FirstLeftBoundary_def, iteratedDeriv_one]
  field_simp [hh]
  ring

end Papers.arxiv_2411_18445
