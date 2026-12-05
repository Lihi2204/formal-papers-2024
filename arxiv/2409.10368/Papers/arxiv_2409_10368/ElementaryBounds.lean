module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryeh Kontorovich, "On the tensorization of
   the variational distance", arXiv:2409.10368, https://arxiv.org/abs/2409.10368, DOI:
   https://doi.org/10.1214/25-ecp680. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Elementary Analytic Bounds and Domain Discrepancy Repair (`arXiv:2409.10368`)

Elementary real-variable identities, logarithmic and exponential inequalities, concavity and
monotonicity estimates for `t ↦ 1 - Real.exp (-(1 / 2 : ℝ) * t)` on `[0, ∞)`, rational
enclosures for `Real.exp (-1 / 2)` and `1 - Real.exp (-1)`, and explicit counterexamples
documenting and repairing the domain omission in `2 * x ≤ Real.log ((1 + x) / (1 - x))`.

## Main declarations

- `Papers.arxiv_2409_10368.min_eq_sqrt_mul_exp_abs_log_div`: exact expression
  `min u v = √(u * v) * Real.exp (-(1 / 2 : ℝ) * |Real.log (u / v)|)` for `0 < u`, `0 < v`.
- `Papers.arxiv_2409_10368.two_mul_le_log_one_add_div_one_sub_counterexample`: counterexample at
  `x = 2` (`1 - x ≠ 0`) refuting `Real.exp (2 * x) ≤ (1 + x) / (1 - x)`,
  `2 * x ≤ Real.log |(1 + x) / (1 - x)|`, and `2 * x ≤ Real.log ((1 + x) / (1 - x))` over the
  unguarded range `0 ≤ x`.
- `Papers.arxiv_2409_10368.two_mul_le_log_one_add_div_one_sub`: sharp repaired bound
  `2 * x ≤ Real.log ((1 + x) / (1 - x))` for `0 ≤ x < 1`.
- `Papers.arxiv_2409_10368.one_sub_exp_neg_ge_min`: piecewise linear lower bound
  `(2 - 2 * Real.exp (-1 / 2)) * min x (1 / 2) ≤ 1 - Real.exp (-x)` for `0 ≤ x`.
- `Papers.arxiv_2409_10368.monotoneOn_one_sub_exp_neg_half_mul`,
  `Papers.arxiv_2409_10368.concaveOn_one_sub_exp_neg_half_mul`:
  monotonicity and concavity of `t ↦ 1 - Real.exp (-(1 / 2 : ℝ) * t)` on `Set.Ici 0`.
- `Papers.arxiv_2409_10368.exp_neg_half_lt`, `Papers.arxiv_2409_10368.one_sub_exp_neg_one_gt`,
  `Papers.arxiv_2409_10368.one_sub_one_div_pow_le_exp_neg_one`: rational bounds
  `Real.exp (-1 / 2) < 10000 / 16487`, `63 / 100 < 1 - Real.exp (-1)`, and
  `(1 - (n : ℝ)⁻¹) ^ n ≤ Real.exp (-1)` for `1 ≤ n`.

## Source correspondence

- `ell2tv-arxiv.tex` (`arXiv:2409.10368`):
  - `\label{eq:uvmin}`: `min_eq_sqrt_mul_exp_abs_log_div`.
  - `\label{eq:log2x}` (repaired to `0 ≤ x < 1`): `two_mul_le_log_one_add_div_one_sub`,
    `two_mul_le_log_one_add_div_one_sub_counterexample`.
  - `\label{eq:expx}`: `one_sub_exp_neg_ge_min`.
  - Proof of `\label{thm:main}` (concavity/monotonicity and numerical prefactors):
    `monotoneOn_one_sub_exp_neg_half_mul`, `concaveOn_one_sub_exp_neg_half_mul`,
    `exp_neg_half_lt`.
  - Proof of `\label{thm:sqrt-opt}`: `one_sub_one_div_pow_le_exp_neg_one`,
    `one_sub_exp_neg_one_gt`.

## Formalization Notes

- **`\label{eq:log2x}` (`ell2tv-arxiv.tex`, lines 1140–1144)**:
  The displayed relation states `log ((1 + x) / (1 - x)) ≥ 2 * x` for `x ≥ 0`, omitting `x < 1`.
  For `x > 1` (such as `x = 2`, where `1 - x = -1 ≠ 0`), `(1 + x) / (1 - x) < 0 < exp (2 * x)` is
  outside `(0, ∞)` and even `log |(1 + x) / (1 - x)| = log 3 < 4 = 2 * x` fails on the positive
  real argument `3 > 0` (`two_mul_le_log_one_add_div_one_sub_counterexample`). The sharp repaired
  domain `0 ≤ x < 1` is proved in `two_mul_le_log_one_add_div_one_sub`.
-/

public section

namespace Papers.arxiv_2409_10368

open Real Set

/-- Exact expression for `min u v` in terms of the geometric mean `√(u * v)` and the symmetric
log-ratio `|Real.log (u / v)|` for positive reals `u` and `v`. -/
theorem min_eq_sqrt_mul_exp_abs_log_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    min u v = √(u * v) * Real.exp (-(1 / 2 : ℝ) * |Real.log (u / v)|) := by
  wlog huv : u ≤ v generalizing u v with H
  · have hvu : v ≤ u := le_of_not_ge huv
    rw [min_comm, mul_comm u v, ← inv_div v u, Real.log_inv, abs_neg]
    exact H hv hu hvu
  have hlog : Real.log (u / v) ≤ 0 :=
    Real.log_nonpos (div_pos hu hv).le ((div_le_one hv).mpr huv)
  rw [min_eq_left huv, abs_of_nonpos hlog]
  have hrhs : 0 ≤ √(u * v) * Real.exp (-(1 / 2 : ℝ) * -Real.log (u / v)) := by positivity
  refine (sq_eq_sq₀ hu.le hrhs).mp ?_
  have hexp : Real.exp (-(1 / 2 : ℝ) * -Real.log (u / v)) ^ 2 = u / v := by
    rw [sq, ← Real.exp_add]
    have harg : -(1 / 2 : ℝ) * -Real.log (u / v) + -(1 / 2 : ℝ) * -Real.log (u / v) =
        Real.log (u / v) := by ring
    rw [harg, Real.exp_log (div_pos hu hv)]
  rw [mul_pow, Real.sq_sqrt (mul_pos hu hv).le, hexp]
  field_simp

/-- Counterexample at `x = 2` (with nonzero denominator `1 - x = -1 ≠ 0`) showing that on the
unguarded domain `0 ≤ x`, `(1 + x) / (1 - x) < 0` leaves the classical domain `(0, ∞)` of the real
logarithm, violates the exponential form `Real.exp (2 * x) ≤ (1 + x) / (1 - x)`, and violates
`2 * x ≤ Real.log |(1 + x) / (1 - x)|` (evaluated at the strictly positive argument `3 > 0`) as
well as `2 * x ≤ Real.log ((1 + x) / (1 - x))`. -/
theorem two_mul_le_log_one_add_div_one_sub_counterexample :
    ∃ x : ℝ, 0 ≤ x ∧ 1 - x ≠ 0 ∧ (1 + x) / (1 - x) < 0 ∧
      ¬ Real.exp (2 * x) ≤ (1 + x) / (1 - x) ∧
      0 < |(1 + x) / (1 - x)| ∧
      ¬ 2 * x ≤ Real.log |(1 + x) / (1 - x)| ∧
      ¬ 2 * x ≤ Real.log ((1 + x) / (1 - x)) := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_, ?_⟩
  · intro h
    norm_num at h
    linarith [Real.exp_pos (4 : ℝ)]
  · have habs : |(1 + (2 : ℝ)) / (1 - 2)| = 3 := by norm_num
    rw [habs]
    have hlt : Real.log 3 < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_le_exp (4 : ℝ)]
    linarith
  · have hdiv : (1 + (2 : ℝ)) / (1 - 2) = -3 := by norm_num
    rw [hdiv, Real.log_neg_eq_log]
    have hlt : Real.log 3 < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_le_exp (4 : ℝ)]
    linarith

/-- Sharp repaired logarithmic lower bound `2 * x ≤ Real.log ((1 + x) / (1 - x))` on `0 ≤ x < 1`. -/
theorem two_mul_le_log_one_add_div_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x ≤ Real.log ((1 + x) / (1 - x)) := by
  let g : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp t - (1 + t) * Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * (Real.exp (-t) - Real.exp t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h4 := (h1.fun_mul (Real.hasDerivAt_exp t)).fun_sub (h2.fun_mul h3)
    convert h4 using 1
    ring
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ t * (Real.exp (-t) - Real.exp t)) (convex_Ici 0) ?_ ?_ ?_
    · exact fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hderiv t).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hexp)
  have hg : g x ≤ g 0 := hanti (Set.mem_Ici.mpr le_rfl) hx0 hx0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hg
  have hmul : (1 - x) * Real.exp x ≤ (1 + x) * Real.exp (-x) := sub_nonpos.mp hg
  have h2x : (1 - x) * Real.exp (2 * x) ≤ 1 + x := by
    calc
      (1 - x) * Real.exp (2 * x)
          = (1 - x) * Real.exp x * Real.exp x := by
            rw [mul_assoc, ← Real.exp_add]
            ring_nf
      _ ≤ (1 + x) * Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg x)
      _ = 1 + x := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1px : 0 < (1 + x) / (1 - x) := div_pos (by linarith) h1x
  rw [Real.le_log_iff_exp_le h1px]
  exact (le_div_iff₀ h1x).mpr (by simpa [mul_comm] using h2x)

/-- Piecewise linear lower bound `(2 - 2 * Real.exp (-1 / 2)) * min x (1 / 2) ≤ 1 - Real.exp (-x)`
for all `0 ≤ x`. -/
theorem one_sub_exp_neg_ge_min {x : ℝ} (hx : 0 ≤ x) :
    (2 - 2 * Real.exp (-1 / 2)) * min x (1 / 2) ≤ 1 - Real.exp (-x) := by
  by_cases hx1 : x ≤ 1 / 2
  · have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 / 2 : ℝ))
      (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring)
    have harg : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (-1 / 2 : ℝ) = -x := by
      simp only [smul_eq_mul]
      ring
    rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero] at hconv
    rw [min_eq_left hx1]
    linarith
  · have hx2 : 1 / 2 ≤ x := le_of_not_ge hx1
    rw [min_eq_right hx2]
    have hexp : Real.exp (-x) ≤ Real.exp (-1 / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- The function `t ↦ 1 - Real.exp (-(1 / 2 : ℝ) * t)` is monotone on `[0, ∞)`. -/
theorem monotoneOn_one_sub_exp_neg_half_mul :
    MonotoneOn (fun t : ℝ ↦ 1 - Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ici 0) := by
  intro a _ b _ hab
  dsimp only
  have hexp : Real.exp (-(1 / 2 : ℝ) * b) ≤ Real.exp (-(1 / 2 : ℝ) * a) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

/-- The function `t ↦ 1 - Real.exp (-(1 / 2 : ℝ) * t)` is concave on `[0, ∞)`. -/
theorem concaveOn_one_sub_exp_neg_half_mul :
    ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ 1 - Real.exp (-(1 / 2 : ℝ) * t)) := by
  have hcomp : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) := by
    simpa [Function.comp_def, LinearMap.mul_apply'] using
      convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (-(1 / 2 : ℝ)))
  have hconc : ConcaveOn ℝ Set.univ (fun t : ℝ ↦ 1 - Real.exp (-(1 / 2 : ℝ) * t)) := by
    convert (concaveOn_const (1 : ℝ) convex_univ).add hcomp.neg
  exact hconc.subset (Set.subset_univ _) (convex_Ici 0)

/-- Rational upper bound `Real.exp (-1 / 2) < 10000 / 16487`. -/
theorem exp_neg_half_lt : Real.exp (-1 / 2) < 10000 / 16487 := by
  have hsq : (16487 / 10000 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := by
    have h1 : (16487 / 10000 : ℝ) ^ 2 < 2.7182818283 := by norm_num
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    linarith [Real.exp_one_gt_d9]
  have hhalf : (16487 / 10000 : ℝ) < Real.exp (1 / 2) := by
    nlinarith [Real.exp_pos (1 / 2)]
  have hneg : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    norm_num
  rw [hneg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  simpa using hhalf

/-- Rational lower bound `63 / 100 < 1 - Real.exp (-1)`. -/
theorem one_sub_exp_neg_one_gt : (63 / 100 : ℝ) < 1 - Real.exp (-1) := by
  linarith [Real.exp_neg_one_lt_d9]

/-- Elementary exponential upper bound `(1 - (n : ℝ)⁻¹) ^ n ≤ Real.exp (-1)` for `1 ≤ n`. -/
theorem one_sub_one_div_pow_le_exp_neg_one {n : ℕ} (hn : 1 ≤ n) :
    (1 - (n : ℝ)⁻¹) ^ n ≤ Real.exp (-1) := by
  have hnonneg : 0 ≤ 1 - (n : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hn))
  have hle : 1 - (n : ℝ)⁻¹ ≤ Real.exp (-(n : ℝ)⁻¹) := by
    linarith [Real.add_one_le_exp (-(n : ℝ)⁻¹)]
  calc
    (1 - (n : ℝ)⁻¹) ^ n ≤ Real.exp (-(n : ℝ)⁻¹) ^ n := pow_le_pow_left₀ hnonneg hle n
    _ = Real.exp ((n : ℝ) * -(n : ℝ)⁻¹) := (Real.exp_nat_mul (-(n : ℝ)⁻¹) n).symm
    _ = Real.exp (-1) := by
      rw [mul_neg, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn))]

end Papers.arxiv_2409_10368
