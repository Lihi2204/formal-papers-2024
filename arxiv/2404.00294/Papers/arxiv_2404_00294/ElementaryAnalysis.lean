module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, "Information Divergences and
   Likelihood Ratios of Poisson Processes and Point Patterns", arXiv:2404.00294 (v2),
   https://arxiv.org/abs/2404.00294, DOI: https://doi.org/10.1109/tit.2024.3472448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Elementary Analysis Inequalities for Information Divergences

Elementary logarithm, exponential, and square-root comparison inequalities used to bound
integrands of Kullback–Leibler, Rényi, Tsallis, and Hellinger divergences of Poisson point
processes in Lasse Leskelä, *"Information divergences and likelihood ratios of Poisson processes
and point patterns"* (`arXiv:2404.00294v2`).

## Main declarations

- **Logarithm linear and quadratic bounds**:
  - `div_one_add_le_log_one_add`
  - `log_one_add_le`
  - `sub_sq_div_two_mul_sq_one_sub_negPart_le_log_one_add`
  - `log_one_add_le_sub_sq_div_two_mul_sq_one_add_posPart`
  - `abs_log_le_abs_sub_one_div_min`
  - `sub_one_sub_log_nonneg`
  - `sub_one_sub_log_le_sq_div_two_mul_sq_min`
- **Square-root ratio bounds on `|t - 1| ≥ c` (erratum disproof and sharp repair)**:
  - `squareRootForBrownConstVerbatim`
  - `squareRootForBrownConstVerbatim_def`
  - `squareRootForBrownConstVerbatim_of_le_one`
  - `squareRootForBrownConstVerbatim_of_one_lt`
  - `exists_gt_squareRootForBrownConstVerbatim`
  - `not_forall_squareRootForBrown_verbatim`
  - `add_one_le_div_sq_sqrt_add_one_sub_one_mul_sq_sqrt_sub_one`
- **Square-root Hellinger domination bounds**:
  - `abs_sub_one_le_one_add_sqrt_mul_abs_sqrt_sub_one`
  - `add_one_le_add_one_div_sq_sqrt_sub_one_mul_sq_sqrt_sub_one`
  - `add_one_le_exp_one_const_mul_sq_sqrt_sub_one`
  - `abs_one_sub_le_exp_one_const_mul_sq_sqrt_sub_one`
  - `abs_log_add_one_sub_le_two_mul_exp_three_mul_sq_sqrt_sub_one`
  - `sq_log_le_four_mul_exp_three_mul_sq_sqrt_sub_one`

## Source correspondence

Anchored to `MemoWithLeftovers-v2.01-clean.tex`
(Appendix C, lines 3052–3185):

- `\label{the:Log}`, `\label{eq:Log1a}`:
  `div_one_add_le_log_one_add`, `log_one_add_le`.
- `\label{the:Log}`, `\label{eq:Log1}`:
  `sub_sq_div_two_mul_sq_one_sub_negPart_le_log_one_add`,
  `log_one_add_le_sub_sq_div_two_mul_sq_one_add_posPart`.
- `\label{the:Log}`, `\label{eq:Log2a}`:
  `abs_log_le_abs_sub_one_div_min`.
- `\label{the:Log}`, `\label{eq:Log2}`:
  `sub_one_sub_log_nonneg`, `sub_one_sub_log_le_sq_div_two_mul_sq_min`.
- `\label{the:SquareRootForBrown}`:
  `squareRootForBrownConstVerbatim`, `exists_gt_squareRootForBrownConstVerbatim`,
  `not_forall_squareRootForBrown_verbatim`,
  `add_one_le_div_sq_sqrt_add_one_sub_one_mul_sq_sqrt_sub_one`.
- `\label{the:SquareRootKey}`, `\label{eq:A1}`:
  `abs_sub_one_le_one_add_sqrt_mul_abs_sqrt_sub_one`.
- `\label{the:SquareRootKey}`, `\label{eq:SquareRootDiff}` (and `c = e` specializations used at
  lines 2300 and 2984):
  `add_one_le_add_one_div_sq_sqrt_sub_one_mul_sq_sqrt_sub_one`,
  `add_one_le_exp_one_const_mul_sq_sqrt_sub_one`,
  `abs_one_sub_le_exp_one_const_mul_sq_sqrt_sub_one`.
- Unlabelled lemma, `\label{eq:A2}` and `\label{eq:A3}` (lines 3161–3184):
  `abs_log_add_one_sub_le_two_mul_exp_three_mul_sq_sqrt_sub_one`,
  `sq_log_le_four_mul_exp_three_mul_sq_sqrt_sub_one`.

## Formalization notes

In `MemoWithLeftovers-v2.01-clean.tex`
(`\label{the:SquareRootForBrown}`, lines 3107–3132), the piecewise constant `C` uses
`(2 - c) / (√(1 - c) - 1)²` on `0 < c ≤ 1` because line 3128 takes the minimum
`r(1 - c)⁻¹ ∧ r(1 + c)⁻¹` instead of the maximum `r(1 - c)⁻¹ ∨ r(1 + c)⁻¹` and assumes
`r(1 - c)⁻¹ ≥ r(1 + c)⁻¹`. In fact, for every `c ∈ (0, 1]`, `r(1 + c) < r(1 - c)` (since
`(2 - c)² (1 + c) - (2 + c)² (1 - c) = 2 c³ > 0`), so evaluating at `t = 1 + c` refutes the
`0 < c ≤ 1` branch (`exists_gt_squareRootForBrownConstVerbatim`,
`not_forall_squareRootForBrown_verbatim`). The `c > 1` formula `(2 + c) / (√(1 + c) - 1)²` is the
exact sharp constant `r(1 - c)⁻¹ ∨ r(1 + c)⁻¹` for **all** `c > 0`
(`add_one_le_div_sq_sqrt_add_one_sub_one_mul_sq_sqrt_sub_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00294


/-! ### 1. Logarithm linear and quadratic bounds -/

/-- For every `x > -1`, `x / (1 + x) ≤ log (1 + x)`. -/
theorem div_one_add_le_log_one_add {x : ℝ} (hx : -1 < x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have hinv := Real.one_sub_inv_le_log_of_pos hpos
  have heq : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    field_simp
    ring
  linarith

/-- For every `x > -1`, `log (1 + x) ≤ x`. -/
theorem log_one_add_le {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) ≤ x := by
  have hpos : 0 < 1 + x := by linarith
  linarith [Real.log_le_sub_one_of_pos hpos]

private lemma monotoneOn_log_one_add_sub_add_sq_div_two :
    MonotoneOn (fun x : ℝ ↦ Real.log (1 + x) - x + x ^ 2 / 2) (Set.Ioi (-1)) := by
  have hderiv : ∀ x ∈ Set.Ioi (-1 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) - t + t ^ 2 / 2)
        (x ^ 2 / (1 + x)) x := by
    intro x hx
    have hpos : 0 < 1 + x := by
      simp only [Set.mem_Ioi] at hx
      linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
      h1.log hpos.ne'
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).congr_deriv (by ring)
    exact ((hlog.fun_sub (hasDerivAt_id x)).fun_add hsq).congr_deriv (by field_simp; ring)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (-1))
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ ?_)
  have hx' : -1 < x := interior_subset hx
  have hpos : 0 < 1 + x := by linarith
  positivity

private lemma antitoneOn_log_one_add_sub_add_sq_div_two_mul_sq :
    AntitoneOn (fun x : ℝ ↦ Real.log (1 + x) - x + x ^ 2 / (2 * (1 + x) ^ 2))
      (Set.Ioi (-1)) := by
  have hderiv : ∀ x ∈ Set.Ioi (-1 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) - t + t ^ 2 / (2 * (1 + t) ^ 2))
        (-(x ^ 2 * (2 + x)) / (1 + x) ^ 3) x := by
    intro x hx
    have hpos : 0 < 1 + x := by
      simp only [Set.mem_Ioi] at hx
      linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
      h1.log hpos.ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t) ^ 2) (4 * (1 + x)) x :=
      ((h1.pow 2).const_mul (2 : ℝ)).congr_deriv (by ring)
    have hquot : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * (1 + t) ^ 2))
        ((2 * x * (2 * (1 + x) ^ 2) - x ^ 2 * (4 * (1 + x))) / (2 * (1 + x) ^ 2) ^ 2) x :=
      hnum.div hden (by positivity)
    exact ((hlog.fun_sub (hasDerivAt_id x)).fun_add hquot).congr_deriv (by field_simp; ring)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (-1))
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ ?_)
  have hx' : -1 < x := interior_subset hx
  have hpos : 0 < 1 + x := by linarith
  have hpos2 : 0 < 2 + x := by linarith
  have hnonneg : 0 ≤ x ^ 2 * (2 + x) / (1 + x) ^ 3 := by positivity
  linarith [neg_div ((1 + x) ^ 3) (x ^ 2 * (2 + x))]

/-- For every `x > -1`, `x - x² / (2 (1 - x₋)²) ≤ log (1 + x)` where `x₋ = max (-x) 0`. -/
theorem sub_sq_div_two_mul_sq_one_sub_negPart_le_log_one_add {x : ℝ} (hx : -1 < x) :
    x - x ^ 2 / (2 * (1 - max (-x) 0) ^ 2) ≤ Real.log (1 + x) := by
  have hx_mem : x ∈ Set.Ioi (-1 : ℝ) := hx
  have h0_mem : (0 : ℝ) ∈ Set.Ioi (-1 : ℝ) := by norm_num
  rcases le_total 0 x with hx0 | hx0
  · have hmono := monotoneOn_log_one_add_sub_add_sq_div_two h0_mem hx_mem hx0
    have hmax : max (-x) 0 = 0 := max_eq_right (by linarith)
    rw [hmax]
    simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, one_pow, mul_one] at hmono ⊢
    linarith
  · have hanti := antitoneOn_log_one_add_sub_add_sq_div_two_mul_sq hx_mem h0_mem hx0
    have hmax : max (-x) 0 = -x := max_eq_left (by linarith)
    have h1 : 1 - max (-x) 0 = 1 + x := by linarith
    rw [h1]
    simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, one_pow, mul_one, zero_div] at hanti
    linarith

/-- For every `x > -1`, `log (1 + x) ≤ x - x² / (2 (1 + x₊)²)` where `x₊ = max x 0`. -/
theorem log_one_add_le_sub_sq_div_two_mul_sq_one_add_posPart {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) ≤ x - x ^ 2 / (2 * (1 + max x 0) ^ 2) := by
  have hx_mem : x ∈ Set.Ioi (-1 : ℝ) := hx
  have h0_mem : (0 : ℝ) ∈ Set.Ioi (-1 : ℝ) := by norm_num
  rcases le_total 0 x with hx0 | hx0
  · have hanti := antitoneOn_log_one_add_sub_add_sq_div_two_mul_sq h0_mem hx_mem hx0
    have hmax : max x 0 = x := max_eq_left hx0
    rw [hmax]
    simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, one_pow, mul_one, zero_div] at hanti
    linarith
  · have hmono := monotoneOn_log_one_add_sub_add_sq_div_two hx_mem h0_mem hx0
    have hmax : max x 0 = 0 := max_eq_right hx0
    rw [hmax]
    simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, one_pow, mul_one] at hmono ⊢
    linarith

/-- For every `y > 0`, `|log y| ≤ |y - 1| / min y 1`. -/
theorem abs_log_le_abs_sub_one_div_min {y : ℝ} (hy : 0 < y) :
    |Real.log y| ≤ |y - 1| / min y 1 := by
  rcases le_total 1 y with hy1 | hy1
  · have hmin : min y 1 = 1 := min_eq_right hy1
    have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hsub0 : 0 ≤ y - 1 := by linarith
    rw [hmin, abs_of_nonneg hlog0, abs_of_nonneg hsub0, div_one]
    exact Real.log_le_sub_one_of_pos hy
  · have hmin : min y 1 = y := min_eq_left hy1
    have hlog0 : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1
    have hsub0 : y - 1 ≤ 0 := by linarith
    rw [hmin, abs_of_nonpos hlog0, abs_of_nonpos hsub0]
    have hlow := div_one_add_le_log_one_add (x := y - 1) (by linarith)
    have hy_eq : 1 + (y - 1) = y := by ring
    rw [hy_eq] at hlow
    have hneg : -(y - 1) / y = -((y - 1) / y) := neg_div y (y - 1)
    linarith

/-- For every `y > 0`, `0 ≤ y - 1 - log y`. -/
theorem sub_one_sub_log_nonneg {y : ℝ} (hy : 0 < y) :
    0 ≤ y - 1 - Real.log y := by
  linarith [Real.log_le_sub_one_of_pos hy]

/-- For every `y > 0`, `y - 1 - log y ≤ (y - 1)² / (2 (min y 1)²)`. -/
theorem sub_one_sub_log_le_sq_div_two_mul_sq_min {y : ℝ} (hy : 0 < y) :
    y - 1 - Real.log y ≤ (y - 1) ^ 2 / (2 * min y 1 ^ 2) := by
  have hlow := sub_sq_div_two_mul_sq_one_sub_negPart_le_log_one_add (x := y - 1) (by linarith)
  have hy_eq : 1 + (y - 1) = y := by ring
  have hmin : 1 - max (-(y - 1)) 0 = min y 1 := by
    rcases le_total y 1 with hy1 | hy1
    · rw [max_eq_left (by linarith), min_eq_left hy1]
      ring
    · rw [max_eq_right (by linarith), min_eq_right hy1]
      ring
  rw [hy_eq, hmin] at hlow
  linarith

/-! ### 2. Square-root ratio bounds on `|t - 1| ≥ c`: erratum disproof and sharp repair -/

/-- The verbatim piecewise constant `C(c)` printed for the bound `t + 1 ≤ C(c) (√t - 1)²` on
`|t - 1| ≥ c`, equal to `(2 - c) / (√(1 - c) - 1)²` for `c ≤ 1` and `(2 + c) / (√(1 + c) - 1)²`
for `c > 1`. -/
def squareRootForBrownConstVerbatim (c : ℝ) : ℝ :=
  if c ≤ 1 then (2 - c) / (Real.sqrt (1 - c) - 1) ^ 2
  else (2 + c) / (Real.sqrt (1 + c) - 1) ^ 2

/-- Unfolding identity for `squareRootForBrownConstVerbatim`. -/
theorem squareRootForBrownConstVerbatim_def (c : ℝ) :
    squareRootForBrownConstVerbatim c =
      if c ≤ 1 then (2 - c) / (Real.sqrt (1 - c) - 1) ^ 2
      else (2 + c) / (Real.sqrt (1 + c) - 1) ^ 2 := by
  rfl

@[simp, grind =]
theorem squareRootForBrownConstVerbatim_of_le_one {c : ℝ} (hc : c ≤ 1) :
    squareRootForBrownConstVerbatim c = (2 - c) / (Real.sqrt (1 - c) - 1) ^ 2 := by
  rw [squareRootForBrownConstVerbatim_def, ite_eq_left_iff]
  intro h
  exact absurd hc h

@[simp, grind =]
theorem squareRootForBrownConstVerbatim_of_one_lt {c : ℝ} (hc : 1 < c) :
    squareRootForBrownConstVerbatim c = (2 + c) / (Real.sqrt (1 + c) - 1) ^ 2 := by
  rw [squareRootForBrownConstVerbatim_def, ite_eq_right_iff]
  intro h
  linarith

/-- Universal failure of `squareRootForBrownConstVerbatim` on `(0, 1]`: for every `c ∈ (0, 1]`,
there exists `t ≥ 0` with `|t - 1| ≥ c` (namely `t = 1 + c`) such that
`squareRootForBrownConstVerbatim c * (√t - 1)² < t + 1`. -/
theorem exists_gt_squareRootForBrownConstVerbatim {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ c ≤ |t - 1| ∧
      squareRootForBrownConstVerbatim c * (Real.sqrt t - 1) ^ 2 < t + 1 := by
  refine ⟨1 + c, by linarith, ?_, ?_⟩
  · have hsub : 1 + c - 1 = c := by ring
    rw [hsub, abs_of_pos hc0]
  · rw [squareRootForBrownConstVerbatim_of_le_one hc1]
    have h1mc_nonneg : 0 ≤ 1 - c := by linarith
    have h1pc_nonneg : 0 ≤ 1 + c := by linarith
    have hsqrt_lt_one : Real.sqrt (1 - c) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      linarith
    have hden_pos : 0 < (Real.sqrt (1 - c) - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    have hsq1 : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt h1mc_nonneg
    have hsq2 : Real.sqrt (1 + c) ^ 2 = 1 + c := Real.sq_sqrt h1pc_nonneg
    have hpoly : ((2 - c) * Real.sqrt (1 + c)) ^ 2 - ((2 + c) * Real.sqrt (1 - c)) ^ 2 =
        2 * c ^ 3 := by
      calc
        ((2 - c) * Real.sqrt (1 + c)) ^ 2 - ((2 + c) * Real.sqrt (1 - c)) ^ 2
            = (2 - c) ^ 2 * Real.sqrt (1 + c) ^ 2 - (2 + c) ^ 2 * Real.sqrt (1 - c) ^ 2 := by ring
        _ = (2 - c) ^ 2 * (1 + c) - (2 + c) ^ 2 * (1 - c) := by rw [hsq1, hsq2]
        _ = 2 * c ^ 3 := by ring
    have hpos_diff : 0 < ((2 - c) * Real.sqrt (1 + c)) ^ 2 -
        ((2 + c) * Real.sqrt (1 - c)) ^ 2 := by
      rw [hpoly]
      positivity
    have hsum_pos : 0 < (2 - c) * Real.sqrt (1 + c) + (2 + c) * Real.sqrt (1 - c) := by
      have h2mc : 0 < 2 - c := by linarith
      have hsqrt_pos : 0 < Real.sqrt (1 + c) := Real.sqrt_pos.mpr (by linarith)
      have hterm2 : 0 ≤ (2 + c) * Real.sqrt (1 - c) := by positivity
      nlinarith
    have hcmp : (2 + c) * Real.sqrt (1 - c) < (2 - c) * Real.sqrt (1 + c) := by
      nlinarith
    nlinarith [hsq1, hsq2, hcmp]

/-- Disproof of the verbatim piecewise constant on `(0, ∞)`: it is not true that for all `t ≥ 0`
and `c > 0` with `|t - 1| ≥ c`, `t + 1 ≤ squareRootForBrownConstVerbatim c * (√t - 1)²`. -/
theorem not_forall_squareRootForBrown_verbatim :
    ¬ ∀ t c : ℝ, 0 ≤ t → 0 < c → c ≤ |t - 1| →
      t + 1 ≤ squareRootForBrownConstVerbatim c * (Real.sqrt t - 1) ^ 2 := by
  intro h
  obtain ⟨t, ht0, hct, hlt⟩ :=
    exists_gt_squareRootForBrownConstVerbatim (c := 1) zero_lt_one le_rfl
  linarith [h t 1 ht0 zero_lt_one hct]

private lemma sq_add_one_le_div_sq_sub_one_mul_sq_sub_one {u a : ℝ} (ha : 1 < a)
    (h : a * u ≤ 1 ∨ a ≤ u) :
    u ^ 2 + 1 ≤ (a ^ 2 + 1) / (a - 1) ^ 2 * (u - 1) ^ 2 := by
  have hden : 0 < (a - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  have hident : (a ^ 2 + 1) * (u - 1) ^ 2 - (u ^ 2 + 1) * (a - 1) ^ 2 =
      2 * (u - a) * (a * u - 1) := by ring
  have hprod : 0 ≤ 2 * (u - a) * (a * u - 1) := by
    rcases h with hau | hau
    · have hua : u - a ≤ 0 := by nlinarith
      have hau1 : a * u - 1 ≤ 0 := by linarith
      have hmul : 0 ≤ (u - a) * (a * u - 1) := mul_nonneg_of_nonpos_of_nonpos hua hau1
      linarith
    · have hua : 0 ≤ u - a := by linarith
      have hau1 : 0 ≤ a * u - 1 := by nlinarith
      positivity
  linarith

/-- Sharp repaired square-root bound valid for **all** `c > 0`: if `t ≥ 0` and `|t - 1| ≥ c`,
then `t + 1 ≤ ((2 + c) / (√(1 + c) - 1)²) (√t - 1)²`. -/
theorem add_one_le_div_sq_sqrt_add_one_sub_one_mul_sq_sqrt_sub_one {t c : ℝ} (ht : 0 ≤ t)
    (hc : 0 < c) (hct : c ≤ |t - 1|) :
    t + 1 ≤ (2 + c) / (Real.sqrt (1 + c) - 1) ^ 2 * (Real.sqrt t - 1) ^ 2 := by
  have h1pc : 0 ≤ 1 + c := by linarith
  have ha : 1 < Real.sqrt (1 + c) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hbranch : Real.sqrt (1 + c) * Real.sqrt t ≤ 1 ∨ Real.sqrt (1 + c) ≤ Real.sqrt t := by
    rcases le_abs.mp hct with hright | hleft
    · right
      exact Real.sqrt_le_sqrt (by linarith)
    · left
      have ht_le : t ≤ 1 - c := by linarith
      have hprod_sq : (Real.sqrt (1 + c) * Real.sqrt t) ^ 2 ≤ 1 := by
        calc
          (Real.sqrt (1 + c) * Real.sqrt t) ^ 2
              = Real.sqrt (1 + c) ^ 2 * Real.sqrt t ^ 2 := by ring
          _ = (1 + c) * t := by rw [Real.sq_sqrt h1pc, Real.sq_sqrt ht]
          _ ≤ (1 + c) * (1 - c) := mul_le_mul_of_nonneg_left ht_le h1pc
          _ = 1 - c ^ 2 := by ring
          _ ≤ 1 := by nlinarith
      nlinarith [Real.sqrt_nonneg (1 + c), Real.sqrt_nonneg t]
  have hmain := sq_add_one_le_div_sq_sub_one_mul_sq_sub_one ha hbranch
  rw [Real.sq_sqrt ht, Real.sq_sqrt h1pc] at hmain
  have h2pc : 1 + c + 1 = 2 + c := by ring
  rwa [h2pc] at hmain

/-! ### 3. Square-root Hellinger domination bounds -/

/-- For all `0 ≤ t ≤ c`, `|t - 1| ≤ (1 + √c) |√t - 1|`. -/
theorem abs_sub_one_le_one_add_sqrt_mul_abs_sqrt_sub_one {t c : ℝ} (ht : 0 ≤ t) (htc : t ≤ c) :
    |t - 1| ≤ (1 + Real.sqrt c) * |Real.sqrt t - 1| := by
  have hfac : t - 1 = (Real.sqrt t + 1) * (Real.sqrt t - 1) := by
    nlinarith [Real.sq_sqrt ht]
  rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt t + 1)]
  have hle : Real.sqrt t + 1 ≤ 1 + Real.sqrt c := by
    linarith [Real.sqrt_le_sqrt htc]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- For `c > 1` and `t ≥ 0` satisfying `t ≤ c⁻¹` or `c ≤ t`,
`t + 1 ≤ ((c + 1) / (√c - 1)²) (√t - 1)²`. -/
theorem add_one_le_add_one_div_sq_sqrt_sub_one_mul_sq_sqrt_sub_one {t c : ℝ} (ht : 0 ≤ t)
    (hc : 1 < c) (htc : t ≤ c⁻¹ ∨ c ≤ t) :
    t + 1 ≤ (c + 1) / (Real.sqrt c - 1) ^ 2 * (Real.sqrt t - 1) ^ 2 := by
  have hc0 : 0 ≤ c := by linarith
  have ha : 1 < Real.sqrt c := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hbranch : Real.sqrt c * Real.sqrt t ≤ 1 ∨ Real.sqrt c ≤ Real.sqrt t := by
    rcases htc with hlow | hhigh
    · left
      have hprod_sq : (Real.sqrt c * Real.sqrt t) ^ 2 ≤ 1 := by
        calc
          (Real.sqrt c * Real.sqrt t) ^ 2 = Real.sqrt c ^ 2 * Real.sqrt t ^ 2 := by ring
          _ = c * t := by rw [Real.sq_sqrt hc0, Real.sq_sqrt ht]
          _ ≤ c * c⁻¹ := mul_le_mul_of_nonneg_left hlow hc0
          _ = 1 := mul_inv_cancel₀ (by linarith)
      nlinarith [Real.sqrt_nonneg c, Real.sqrt_nonneg t]
    · right
      exact Real.sqrt_le_sqrt hhigh
  have hmain := sq_add_one_le_div_sq_sub_one_mul_sq_sub_one ha hbranch
  rwa [Real.sq_sqrt ht, Real.sq_sqrt hc0] at hmain

/-- Specialization at `c = e`: for `t ≥ 0` with `t = 0` or `1 < |log t|`,
`t + 1 ≤ ((e + 1) / (√e - 1)²) (√t - 1)²`. -/
theorem add_one_le_exp_one_const_mul_sq_sqrt_sub_one {t : ℝ} (ht : 0 ≤ t)
    (hlog : t = 0 ∨ 1 < |Real.log t|) :
    t + 1 ≤ (Real.exp 1 + 1) / (Real.sqrt (Real.exp 1) - 1) ^ 2 * (Real.sqrt t - 1) ^ 2 := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  refine add_one_le_add_one_div_sq_sqrt_sub_one_mul_sq_sqrt_sub_one ht he1 ?_
  rcases hlog with rfl | hlog_gt
  · left
    positivity
  · have ht_ne : t ≠ 0 := by
      rintro rfl
      simp only [Real.log_zero, abs_zero] at hlog_gt
      linarith
    have ht_pos : 0 < t := lt_of_le_of_ne ht ht_ne.symm
    rcases lt_abs.mp hlog_gt with hgt | hlt
    · right
      calc
        Real.exp 1 ≤ Real.exp (Real.log t) := (Real.exp_lt_exp.mpr hgt).le
        _ = t := Real.exp_log ht_pos
    · left
      calc
        t = Real.exp (Real.log t) := (Real.exp_log ht_pos).symm
        _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1

/-- Specialization at `c = e`: for `t ≥ 0` with `t = 0` or `1 < |log t|`,
`|1 - t| ≤ ((e + 1) / (√e - 1)²) (√t - 1)²`. -/
theorem abs_one_sub_le_exp_one_const_mul_sq_sqrt_sub_one {t : ℝ} (ht : 0 ≤ t)
    (hlog : t = 0 ∨ 1 < |Real.log t|) :
    |1 - t| ≤ (Real.exp 1 + 1) / (Real.sqrt (Real.exp 1) - 1) ^ 2 * (Real.sqrt t - 1) ^ 2 := by
  have habs : |1 - t| ≤ t + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact habs.trans (add_one_le_exp_one_const_mul_sq_sqrt_sub_one ht hlog)

/-! ### 4. Logarithm-Hellinger bounds on `|log t| ≤ 1` -/

private lemma sq_sub_one_le_four_mul_exp_one_mul_sq_sqrt_sub_one {t : ℝ} (ht : 0 < t)
    (ht_up : t ≤ Real.exp 1) :
    (t - 1) ^ 2 ≤ 4 * Real.exp 1 * (Real.sqrt t - 1) ^ 2 := by
  have h1 : |t - 1| ≤ (1 + Real.sqrt (Real.exp 1)) * |Real.sqrt t - 1| :=
    abs_sub_one_le_one_add_sqrt_mul_abs_sqrt_sub_one ht.le ht_up
  have he_ge_one : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hsqrt_e_ge_one : 1 ≤ Real.sqrt (Real.exp 1) := by
    rwa [Real.one_le_sqrt]
  have hcoef : 1 + Real.sqrt (Real.exp 1) ≤ 2 * Real.sqrt (Real.exp 1) := by linarith
  have h2 : |t - 1| ≤ 2 * Real.sqrt (Real.exp 1) * |Real.sqrt t - 1| :=
    h1.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
  have hsq : |t - 1| ^ 2 ≤ (2 * Real.sqrt (Real.exp 1) * |Real.sqrt t - 1|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at hsq
  calc
    (t - 1) ^ 2 ≤ (2 * Real.sqrt (Real.exp 1) * |Real.sqrt t - 1|) ^ 2 := hsq
    _ = 4 * Real.sqrt (Real.exp 1) ^ 2 * |Real.sqrt t - 1| ^ 2 := by ring
    _ = 4 * Real.exp 1 * (Real.sqrt t - 1) ^ 2 := by
      rw [Real.sq_sqrt (Real.exp_pos 1).le, sq_abs]

/-- For every `t > 0` with `|log t| ≤ 1`, `|log t + 1 - t| ≤ 2 e³ (√t - 1)²`. -/
theorem abs_log_add_one_sub_le_two_mul_exp_three_mul_sq_sqrt_sub_one {t : ℝ} (ht : 0 < t)
    (hlog : |Real.log t| ≤ 1) :
    |Real.log t + 1 - t| ≤ 2 * Real.exp 3 * (Real.sqrt t - 1) ^ 2 := by
  obtain ⟨hlog_low, hlog_up⟩ := abs_le.mp hlog
  have ht_low : Real.exp (-1) ≤ t := by
    calc
      Real.exp (-1) ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr hlog_low
      _ = t := Real.exp_log ht
  have ht_up : t ≤ Real.exp 1 := by
    calc
      t = Real.exp (Real.log t) := (Real.exp_log ht).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hlog_up
  have hmin_ge : Real.exp (-1) ≤ min t 1 :=
    le_min ht_low (Real.exp_le_one_iff.mpr (by norm_num))
  have he_neg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hmin_sq_ge : Real.exp (-1) ^ 2 ≤ min t 1 ^ 2 :=
    pow_le_pow_left₀ he_neg_pos.le hmin_ge 2
  have habs_eq : |Real.log t + 1 - t| = t - 1 - Real.log t := by
    have hnonpos : Real.log t + 1 - t ≤ 0 := by linarith [sub_one_sub_log_nonneg ht]
    rw [abs_of_nonpos hnonpos]
    ring
  have hquad := sub_one_sub_log_le_sq_div_two_mul_sq_min ht
  have hdiv_le : (t - 1) ^ 2 / (2 * min t 1 ^ 2) ≤ (t - 1) ^ 2 / (2 * Real.exp (-1) ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hexp_inv : (t - 1) ^ 2 / (2 * Real.exp (-1) ^ 2) =
      1 / 2 * Real.exp 2 * (t - 1) ^ 2 := by
    have he2 : Real.exp (-1) ^ 2 = (Real.exp 2)⁻¹ := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]
      norm_num
    rw [he2]
    field_simp
  have hsq := sq_sub_one_le_four_mul_exp_one_mul_sq_sqrt_sub_one ht ht_up
  have hexp3 : 1 / 2 * Real.exp 2 * (4 * Real.exp 1 * (Real.sqrt t - 1) ^ 2) =
      2 * Real.exp 3 * (Real.sqrt t - 1) ^ 2 := by
    have he21 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by
      rw [← Real.exp_add]
      norm_num
    calc
      1 / 2 * Real.exp 2 * (4 * Real.exp 1 * (Real.sqrt t - 1) ^ 2)
          = 2 * (Real.exp 2 * Real.exp 1) * (Real.sqrt t - 1) ^ 2 := by ring
      _ = 2 * Real.exp 3 * (Real.sqrt t - 1) ^ 2 := by rw [he21]
  calc
    |Real.log t + 1 - t| = t - 1 - Real.log t := habs_eq
    _ ≤ (t - 1) ^ 2 / (2 * min t 1 ^ 2) := hquad
    _ ≤ (t - 1) ^ 2 / (2 * Real.exp (-1) ^ 2) := hdiv_le
    _ = 1 / 2 * Real.exp 2 * (t - 1) ^ 2 := hexp_inv
    _ ≤ 1 / 2 * Real.exp 2 * (4 * Real.exp 1 * (Real.sqrt t - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 * Real.exp 3 * (Real.sqrt t - 1) ^ 2 := hexp3

/-- For every `t > 0` with `|log t| ≤ 1`, `(log t)² ≤ 4 e³ (√t - 1)²`. -/
theorem sq_log_le_four_mul_exp_three_mul_sq_sqrt_sub_one {t : ℝ} (ht : 0 < t)
    (hlog : |Real.log t| ≤ 1) :
    Real.log t ^ 2 ≤ 4 * Real.exp 3 * (Real.sqrt t - 1) ^ 2 := by
  obtain ⟨hlog_low, hlog_up⟩ := abs_le.mp hlog
  have ht_low : Real.exp (-1) ≤ t := by
    calc
      Real.exp (-1) ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr hlog_low
      _ = t := Real.exp_log ht
  have ht_up : t ≤ Real.exp 1 := by
    calc
      t = Real.exp (Real.log t) := (Real.exp_log ht).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hlog_up
  have hmin_ge : Real.exp (-1) ≤ min t 1 :=
    le_min ht_low (Real.exp_le_one_iff.mpr (by norm_num))
  have habs_log : |Real.log t| ≤ Real.exp 1 * |t - 1| := by
    calc
      |Real.log t| ≤ |t - 1| / min t 1 := abs_log_le_abs_sub_one_div_min ht
      _ ≤ |t - 1| / Real.exp (-1) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (Real.exp_pos (-1)) hmin_ge
      _ = Real.exp 1 * |t - 1| := by
        rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
  have hlog_sq : Real.log t ^ 2 ≤ Real.exp 2 * (t - 1) ^ 2 := by
    have hpow : |Real.log t| ^ 2 ≤ (Real.exp 1 * |t - 1|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs_log 2
    have he2 : Real.exp 1 ^ 2 = Real.exp 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
    calc
      Real.log t ^ 2 = |Real.log t| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.exp 1 * |t - 1|) ^ 2 := hpow
      _ = Real.exp 1 ^ 2 * |t - 1| ^ 2 := by ring
      _ = Real.exp 2 * (t - 1) ^ 2 := by rw [he2, sq_abs]
  have hsq := sq_sub_one_le_four_mul_exp_one_mul_sq_sqrt_sub_one ht ht_up
  have hexp3 : Real.exp 2 * (4 * Real.exp 1 * (Real.sqrt t - 1) ^ 2) =
      4 * Real.exp 3 * (Real.sqrt t - 1) ^ 2 := by
    have he21 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by
      rw [← Real.exp_add]
      norm_num
    calc
      Real.exp 2 * (4 * Real.exp 1 * (Real.sqrt t - 1) ^ 2)
          = 4 * (Real.exp 2 * Real.exp 1) * (Real.sqrt t - 1) ^ 2 := by ring
      _ = 4 * Real.exp 3 * (Real.sqrt t - 1) ^ 2 := by rw [he21]
  calc
    Real.log t ^ 2 ≤ Real.exp 2 * (t - 1) ^ 2 := hlog_sq
    _ ≤ Real.exp 2 * (4 * Real.exp 1 * (Real.sqrt t - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * Real.exp 3 * (Real.sqrt t - 1) ^ 2 := hexp3

end Papers.arxiv_2404_00294

end
