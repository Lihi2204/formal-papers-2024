module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ada Šadl Praprotnik, Aleš Vavpetič, Emil
   Žagar, "Optimal one-sided approximants of circular arc", arXiv:2401.09129v1,
   https://arxiv.org/abs/2401.09129, DOI: https://doi.org/10.1016/j.cagd.2024.102401. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Extremal Polynomial Profiles, Node Comparisons, and Root Helpers on `[-1, 1]`

Real-algebraic and real-analytic polynomial bounds on `[-1, 1]` underlying optimal one-sided
parametric polynomial approximations of circular arcs (Ada Šadl Praprotnik, Aleš Vavpetič,
and Emil Žagar, *Optimal one-sided approximants of circular arc*, `arXiv:2401.09129v1`).

Specifically, this module develops:

1. **Canonical equioscillation and extremal polynomial profiles on `[-1, 1]`**:
   sharp nonnegativity, global or interval upper bounds via explicit sum-of-squares certificates,
   and nodal/peak evaluations for `(1 - t ^ 2) * (t ^ 2 - 1 / 4) ^ 2`, `t ^ 2 * (1 - t ^ 2) ^ 2`,
   `t ^ 2 * (1 - t ^ 2) ^ 3`, and `(1 - t ^ 2) ^ 2 * (t ^ 2 - (3 - 2 * √2)) ^ 2`.
2. **Three-node quadratic comparison lemmas**:
   sign of the leading coefficient, sign at `w = 1`, and vanishing criteria for quadratics
   `c₂ * w ^ 2 + c₁ * w + c₀` alternating in sign across the cubic node triple `(0, 1 / 4, 3 / 4)`
   or the Chebyshev quartic node triple `(0, 3 - 2 * √2, 2 - √2)`.
3. **Boundary-sign, reduced degree-eight, and unique-root helpers**:
   endpoint sign preservation at `t = 1` for factored products `(1 - t ^ 2) ^ m * P t`, interval
   sign characterizations and peak bounds for `(1 - t ^ 2) ^ 3 * (B - A * t ^ 2)`, and unique root
   existence on `(a, b)` and `[a, ∞)` for continuous strictly monotone or antitone functions.

## Main declarations

* Extremal polynomial profiles on `[-1, 1]`:
  `Papers.arxiv_2401_09129.chebCubicInnerProfile`,
  `Papers.arxiv_2401_09129.chebCubicInnerProfile_def`,
  `Papers.arxiv_2401_09129.chebCubicInnerProfile_apply`,
  `Papers.arxiv_2401_09129.chebCubicInnerProfile_nonneg`,
  `Papers.arxiv_2401_09129.chebCubicInnerProfile_le`,
  `Papers.arxiv_2401_09129.chebCubicInnerProfile_zero`,
  `Papers.arxiv_2401_09129.chebCubicInnerProfile_half`,
  `Papers.arxiv_2401_09129.sqrt_three_div_two_mem_Icc`,
  `Papers.arxiv_2401_09129.chebCubicInnerProfile_sqrt_three_div_two`,
  `Papers.arxiv_2401_09129.chebCubicOuterProfile`,
  `Papers.arxiv_2401_09129.chebCubicOuterProfile_def`,
  `Papers.arxiv_2401_09129.chebCubicOuterProfile_apply`,
  `Papers.arxiv_2401_09129.chebCubicOuterProfile_nonneg`,
  `Papers.arxiv_2401_09129.chebCubicOuterProfile_le`,
  `Papers.arxiv_2401_09129.sqrt_three_div_three_mem_Icc`,
  `Papers.arxiv_2401_09129.chebCubicOuterProfile_sqrt_three_div_three`,
  `Papers.arxiv_2401_09129.quarticInnerProfile`,
  `Papers.arxiv_2401_09129.quarticInnerProfile_def`,
  `Papers.arxiv_2401_09129.quarticInnerProfile_apply`,
  `Papers.arxiv_2401_09129.quarticInnerProfile_nonneg`,
  `Papers.arxiv_2401_09129.quarticInnerProfile_le`,
  `Papers.arxiv_2401_09129.quarticInnerProfile_half`,
  `Papers.arxiv_2401_09129.chebQuarticNode`,
  `Papers.arxiv_2401_09129.chebQuarticNode_def`,
  `Papers.arxiv_2401_09129.chebQuarticNode_eq_sq`,
  `Papers.arxiv_2401_09129.chebQuarticNode_pos`,
  `Papers.arxiv_2401_09129.chebQuarticNode_lt_one`,
  `Papers.arxiv_2401_09129.sqrt_two_sub_one_mem_Icc`,
  `Papers.arxiv_2401_09129.sqrt_two_sub_sqrt_two_mem_Icc`,
  `Papers.arxiv_2401_09129.chebQuarticOuterProfile`,
  `Papers.arxiv_2401_09129.chebQuarticOuterProfile_def`,
  `Papers.arxiv_2401_09129.chebQuarticOuterProfile_apply`,
  `Papers.arxiv_2401_09129.chebQuarticOuterProfile_nonneg`,
  `Papers.arxiv_2401_09129.chebQuarticOuterProfile_le`,
  `Papers.arxiv_2401_09129.chebQuarticOuterProfile_zero`,
  `Papers.arxiv_2401_09129.chebQuarticOuterProfile_sqrt_two_sub_one`,
  `Papers.arxiv_2401_09129.chebQuarticOuterProfile_peak`.
* Three-node quadratic comparison lemmas:
  `Papers.arxiv_2401_09129.evalQuadAt`,
  `Papers.arxiv_2401_09129.evalQuadAt_def`,
  `Papers.arxiv_2401_09129.evalQuadAt_apply`,
  `Papers.arxiv_2401_09129.evalQuadAt_lead_nonpos_of_cubic_nodes`,
  `Papers.arxiv_2401_09129.evalQuadAt_one_nonpos_of_cubic_nodes`,
  `Papers.arxiv_2401_09129.evalQuadAt_eq_zero_of_cubic_nodes_of_lead_nonneg`,
  `Papers.arxiv_2401_09129.evalQuadAt_eq_zero_of_cubic_nodes_of_one_nonneg`,
  `Papers.arxiv_2401_09129.evalQuadAt_lead_nonpos_of_quartic_nodes`,
  `Papers.arxiv_2401_09129.evalQuadAt_one_nonpos_of_quartic_nodes`,
  `Papers.arxiv_2401_09129.evalQuadAt_eq_zero_of_quartic_nodes_of_lead_nonneg`,
  `Papers.arxiv_2401_09129.evalQuadAt_eq_zero_of_quartic_nodes_of_one_nonneg`.
* Boundary-sign, reduced degree-eight, and unique-root helpers:
  `Papers.arxiv_2401_09129.nonneg_at_one_of_one_sub_sq_pow_mul_nonneg`,
  `Papers.arxiv_2401_09129.nonpos_at_one_of_one_sub_sq_pow_mul_nonpos`,
  `Papers.arxiv_2401_09129.quarticG2Reduced`,
  `Papers.arxiv_2401_09129.quarticG2Reduced_def`,
  `Papers.arxiv_2401_09129.quarticG2Reduced_apply`,
  `Papers.arxiv_2401_09129.quarticG2Reduced_eq_pow_sub_one`,
  `Papers.arxiv_2401_09129.quarticG2Reduced_nonpos_on_Icc_iff`,
  `Papers.arxiv_2401_09129.quarticG2Reduced_nonneg_on_Icc_iff`,
  `Papers.arxiv_2401_09129.quarticG2Reduced_le_zero_val`,
  `Papers.arxiv_2401_09129.existsUnique_root_Ioo_of_strictMonoOn`,
  `Papers.arxiv_2401_09129.existsUnique_root_Ioo_of_strictAntiOn`,
  `Papers.arxiv_2401_09129.existsUnique_root_Ici_of_strictMonoOn`,
  `Papers.arxiv_2401_09129.root_mem_Ioo_of_strictMonoOn_Ici`,
  `Papers.arxiv_2401_09129.existsUnique_root_Ici_of_strictMonoOn_of_pos`.

## Source correspondence

* `one_sides_circular_approx.tex`: algebraic profile bounds,
  Chebyshev node comparison arguments, boundary multiplicity sign deductions, and monotone
  root-uniqueness steps used across Sections 4, 5, 6, and 7.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_09129

/-! ### 1. Canonical equioscillation and extremal polynomial profiles on `[-1, 1]` -/

/-- The degree-six Chebyshev inner equioscillation profile
`(1 - t ^ 2) * (t ^ 2 - 1 / 4) ^ 2` on `[-1, 1]`. -/
noncomputable def chebCubicInnerProfile (t : ℝ) : ℝ :=
  (1 - t ^ 2) * (t ^ 2 - 1 / 4) ^ 2

/-- Definitional expansion of `chebCubicInnerProfile`. -/
theorem chebCubicInnerProfile_def (t : ℝ) :
    chebCubicInnerProfile t = (1 - t ^ 2) * (t ^ 2 - 1 / 4) ^ 2 := by
  rfl

@[simp, grind =]
theorem chebCubicInnerProfile_apply (t : ℝ) :
    chebCubicInnerProfile t = (1 - t ^ 2) * (t ^ 2 - 1 / 4) ^ 2 := by
  rfl

/-- On `[-1, 1]`, `chebCubicInnerProfile` is nonnegative. -/
theorem chebCubicInnerProfile_nonneg {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ chebCubicInnerProfile t := by
  rw [chebCubicInnerProfile_def]
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  exact mul_nonneg ht2 (sq_nonneg _)

/-- For every real `t`, `chebCubicInnerProfile t ≤ 1 / 16`. -/
theorem chebCubicInnerProfile_le (t : ℝ) :
    chebCubicInnerProfile t ≤ 1 / 16 := by
  have hid : 1 / 16 - chebCubicInnerProfile t = t ^ 2 * (t ^ 2 - 3 / 4) ^ 2 := by
    rw [chebCubicInnerProfile_def]
    ring
  have hnn : 0 ≤ t ^ 2 * (t ^ 2 - 3 / 4) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

@[simp high]
theorem chebCubicInnerProfile_zero : chebCubicInnerProfile 0 = 1 / 16 := by
  rw [chebCubicInnerProfile_def]
  norm_num

/-- The cubic inner profile vanishes at `t = 1 / 2`. -/
theorem chebCubicInnerProfile_half : chebCubicInnerProfile (1 / 2) = 0 := by
  rw [chebCubicInnerProfile_def]
  norm_num

/-- The peak abscissa `√3 / 2` lies in `[-1, 1]`. -/
theorem sqrt_three_div_two_mem_Icc : √3 / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- At `t = √3 / 2`, `chebCubicInnerProfile` attains its global upper bound `1 / 16`. -/
theorem chebCubicInnerProfile_sqrt_three_div_two :
    chebCubicInnerProfile (√3 / 2) = 1 / 16 := by
  have hsq : (√3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [chebCubicInnerProfile_def, hsq]
  norm_num

/-- The degree-six cubic outer extremal profile `t ^ 2 * (1 - t ^ 2) ^ 2`. -/
def chebCubicOuterProfile (t : ℝ) : ℝ :=
  t ^ 2 * (1 - t ^ 2) ^ 2

/-- Definitional expansion of `chebCubicOuterProfile`. -/
theorem chebCubicOuterProfile_def (t : ℝ) :
    chebCubicOuterProfile t = t ^ 2 * (1 - t ^ 2) ^ 2 := by
  rfl

@[simp, grind =]
theorem chebCubicOuterProfile_apply (t : ℝ) :
    chebCubicOuterProfile t = t ^ 2 * (1 - t ^ 2) ^ 2 := by
  rfl

/-- For every real `t`, `chebCubicOuterProfile t` is nonnegative. -/
theorem chebCubicOuterProfile_nonneg (t : ℝ) :
    0 ≤ chebCubicOuterProfile t := by
  rw [chebCubicOuterProfile_def]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- On `[-1, 1]`, `chebCubicOuterProfile` is bounded above by `4 / 27`. -/
theorem chebCubicOuterProfile_le {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    chebCubicOuterProfile t ≤ 4 / 27 := by
  have hid : 4 / 27 - chebCubicOuterProfile t = (4 / 3 - t ^ 2) * (t ^ 2 - 1 / 3) ^ 2 := by
    rw [chebCubicOuterProfile_def]
    ring
  have ht2 : 0 ≤ 4 / 3 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hnn : 0 ≤ (4 / 3 - t ^ 2) * (t ^ 2 - 1 / 3) ^ 2 := mul_nonneg ht2 (sq_nonneg _)
  linarith

/-- The peak abscissa `√3 / 3` lies in `[-1, 1]`. -/
theorem sqrt_three_div_three_mem_Icc : √3 / 3 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- At `t = √3 / 3`, `chebCubicOuterProfile` attains its `[-1, 1]` maximum `4 / 27`. -/
theorem chebCubicOuterProfile_sqrt_three_div_three :
    chebCubicOuterProfile (√3 / 3) = 4 / 27 := by
  have hsq : (√3 / 3) ^ 2 = 1 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [chebCubicOuterProfile_def, hsq]
  norm_num

/-- The degree-eight quartic inner extremal profile `t ^ 2 * (1 - t ^ 2) ^ 3`. -/
def quarticInnerProfile (t : ℝ) : ℝ :=
  t ^ 2 * (1 - t ^ 2) ^ 3

/-- Definitional expansion of `quarticInnerProfile`. -/
theorem quarticInnerProfile_def (t : ℝ) :
    quarticInnerProfile t = t ^ 2 * (1 - t ^ 2) ^ 3 := by
  rfl

@[simp, grind =]
theorem quarticInnerProfile_apply (t : ℝ) :
    quarticInnerProfile t = t ^ 2 * (1 - t ^ 2) ^ 3 := by
  rfl

/-- On `[-1, 1]`, `quarticInnerProfile` is nonnegative. -/
theorem quarticInnerProfile_nonneg {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ quarticInnerProfile t := by
  rw [quarticInnerProfile_def]
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  exact mul_nonneg (sq_nonneg _) (pow_nonneg ht2 3)

/-- For every real `t`, `quarticInnerProfile t ≤ 27 / 256`. -/
theorem quarticInnerProfile_le (t : ℝ) :
    quarticInnerProfile t ≤ 27 / 256 := by
  have hid : 27 / 256 - quarticInnerProfile t =
      (t ^ 2 - 1 / 4) ^ 2 * ((t ^ 2 - 5 / 4) ^ 2 + 1 / 8) := by
    rw [quarticInnerProfile_def]
    ring
  have hpos : 0 ≤ (t ^ 2 - 5 / 4) ^ 2 + 1 / 8 := by positivity
  have hnn : 0 ≤ (t ^ 2 - 1 / 4) ^ 2 * ((t ^ 2 - 5 / 4) ^ 2 + 1 / 8) :=
    mul_nonneg (sq_nonneg _) hpos
  linarith

/-- The quartic inner profile attains its maximum `27 / 256` at `t = 1 / 2`. -/
theorem quarticInnerProfile_half : quarticInnerProfile (1 / 2) = 27 / 256 := by
  rw [quarticInnerProfile_def]
  norm_num

/-- The squared Chebyshev quartic node `3 - 2 * √2 = (√2 - 1) ^ 2`. -/
noncomputable def chebQuarticNode : ℝ :=
  3 - 2 * √2

/-- Definitional expansion of `chebQuarticNode`. -/
theorem chebQuarticNode_def : chebQuarticNode = 3 - 2 * √2 := by
  rfl

/-- `chebQuarticNode` equals `(√2 - 1) ^ 2`. -/
theorem chebQuarticNode_eq_sq : chebQuarticNode = (√2 - 1) ^ 2 := by
  rw [chebQuarticNode_def]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -hsq

private lemma one_lt_sqrt_two : (1 : ℝ) < √2 := by
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √2 := Real.sqrt_nonneg 2
  nlinarith

private lemma sqrt_two_lt_three_halves : √2 < (3 / 2 : ℝ) := by
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √2 := Real.sqrt_nonneg 2
  nlinarith

/-- `chebQuarticNode` is strictly positive. -/
theorem chebQuarticNode_pos : 0 < chebQuarticNode := by
  rw [chebQuarticNode_eq_sq]
  have hgt : 0 < √2 - 1 := sub_pos.mpr one_lt_sqrt_two
  exact sq_pos_of_pos hgt

/-- `chebQuarticNode` is strictly less than `1`. -/
theorem chebQuarticNode_lt_one : chebQuarticNode < 1 := by
  rw [chebQuarticNode_def]
  linarith [one_lt_sqrt_two]

/-- The Chebyshev quartic zero `√2 - 1` lies in `[-1, 1]`. -/
theorem sqrt_two_sub_one_mem_Icc : √2 - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor <;> linarith [one_lt_sqrt_two, sqrt_two_lt_three_halves]

/-- The Chebyshev quartic peak abscissa `√(2 - √2)` lies in `[-1, 1]`. -/
theorem sqrt_two_sub_sqrt_two_mem_Icc : √(2 - √2) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsub_pos : 0 ≤ 2 - √2 := by linarith [sqrt_two_lt_three_halves]
  have hsub_le : 2 - √2 ≤ 1 := by linarith [one_lt_sqrt_two]
  have hsq : √(2 - √2) ^ 2 = 2 - √2 := Real.sq_sqrt hsub_pos
  have hnn : 0 ≤ √(2 - √2) := Real.sqrt_nonneg _
  constructor <;> nlinarith

/-- The degree-eight Chebyshev quartic outer equioscillation profile
`(1 - t ^ 2) ^ 2 * (t ^ 2 - chebQuarticNode) ^ 2`. -/
noncomputable def chebQuarticOuterProfile (t : ℝ) : ℝ :=
  (1 - t ^ 2) ^ 2 * (t ^ 2 - chebQuarticNode) ^ 2

/-- Definitional expansion of `chebQuarticOuterProfile`. -/
theorem chebQuarticOuterProfile_def (t : ℝ) :
    chebQuarticOuterProfile t = (1 - t ^ 2) ^ 2 * (t ^ 2 - chebQuarticNode) ^ 2 := by
  rfl

@[simp, grind =]
theorem chebQuarticOuterProfile_apply (t : ℝ) :
    chebQuarticOuterProfile t = (1 - t ^ 2) ^ 2 * (t ^ 2 - chebQuarticNode) ^ 2 := by
  rfl

/-- For every real `t`, `chebQuarticOuterProfile t` is nonnegative. -/
theorem chebQuarticOuterProfile_nonneg (t : ℝ) :
    0 ≤ chebQuarticOuterProfile t := by
  rw [chebQuarticOuterProfile_def]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma chebQuarticOuterProfile_gap_eq (t : ℝ) :
    chebQuarticNode ^ 2 - chebQuarticOuterProfile t =
      t ^ 2 * (4 - 2 * √2 - t ^ 2) * (t ^ 2 - (2 - √2)) ^ 2 := by
  rw [chebQuarticOuterProfile_def, chebQuarticNode_def]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -t ^ 2 * (4 - 2 * √2 - t ^ 2) * hsq

/-- On `[-1, 1]`, `chebQuarticOuterProfile` is bounded above by `chebQuarticNode ^ 2`. -/
theorem chebQuarticOuterProfile_le {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    chebQuarticOuterProfile t ≤ chebQuarticNode ^ 2 := by
  have hid := chebQuarticOuterProfile_gap_eq t
  have hfac : 0 ≤ 4 - 2 * √2 - t ^ 2 := by
    nlinarith [ht.1, ht.2, sqrt_two_lt_three_halves]
  have hnn : 0 ≤ t ^ 2 * (4 - 2 * √2 - t ^ 2) * (t ^ 2 - (2 - √2)) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hfac) (sq_nonneg _)
  linarith

@[simp high]
theorem chebQuarticOuterProfile_zero :
    chebQuarticOuterProfile 0 = chebQuarticNode ^ 2 := by
  rw [chebQuarticOuterProfile_def]
  ring

/-- At `t = √2 - 1`, `chebQuarticOuterProfile` vanishes. -/
theorem chebQuarticOuterProfile_sqrt_two_sub_one :
    chebQuarticOuterProfile (√2 - 1) = 0 := by
  rw [chebQuarticOuterProfile_def, chebQuarticNode_eq_sq]
  ring

/-- At `t = √(2 - √2)`, `chebQuarticOuterProfile` attains `chebQuarticNode ^ 2`. -/
theorem chebQuarticOuterProfile_peak :
    chebQuarticOuterProfile (√(2 - √2)) = chebQuarticNode ^ 2 := by
  have hsub_pos : 0 ≤ 2 - √2 := by linarith [sqrt_two_lt_three_halves]
  have hsq : √(2 - √2) ^ 2 = 2 - √2 := Real.sq_sqrt hsub_pos
  have hid := chebQuarticOuterProfile_gap_eq (√(2 - √2))
  rw [hsq] at hid
  linarith

/-! ### 2. Three-node quadratic comparison lemmas -/

/-- Evaluation of the quadratic polynomial `c₂ * w ^ 2 + c₁ * w + c₀` at `w`. -/
def evalQuadAt (c₂ c₁ c₀ w : ℝ) : ℝ :=
  c₂ * w ^ 2 + c₁ * w + c₀

/-- Definitional expansion of `evalQuadAt`. -/
theorem evalQuadAt_def (c₂ c₁ c₀ w : ℝ) :
    evalQuadAt c₂ c₁ c₀ w = c₂ * w ^ 2 + c₁ * w + c₀ := by
  rfl

@[simp, grind =]
theorem evalQuadAt_apply (c₂ c₁ c₀ w : ℝ) :
    evalQuadAt c₂ c₁ c₀ w = c₂ * w ^ 2 + c₁ * w + c₀ := by
  rfl

/-- If `evalQuadAt c₂ c₁ c₀` has signs `≤ 0`, `≥ 0`, `≤ 0` at the cubic nodes `(0, 1 / 4, 3 / 4)`,
then its leading coefficient satisfies `c₂ ≤ 0`. -/
theorem evalQuadAt_lead_nonpos_of_cubic_nodes {c₂ c₁ c₀ : ℝ}
    (h0 : evalQuadAt c₂ c₁ c₀ 0 ≤ 0)
    (h1 : 0 ≤ evalQuadAt c₂ c₁ c₀ (1 / 4))
    (h2 : evalQuadAt c₂ c₁ c₀ (3 / 4) ≤ 0) :
    c₂ ≤ 0 := by
  rw [evalQuadAt_def] at h0 h1 h2
  linarith

/-- If `evalQuadAt c₂ c₁ c₀` has signs `≤ 0`, `≥ 0`, `≤ 0` at `(0, 1 / 4, 3 / 4)`,
then `evalQuadAt c₂ c₁ c₀ 1 ≤ 0`. -/
theorem evalQuadAt_one_nonpos_of_cubic_nodes {c₂ c₁ c₀ : ℝ}
    (h0 : evalQuadAt c₂ c₁ c₀ 0 ≤ 0)
    (h1 : 0 ≤ evalQuadAt c₂ c₁ c₀ (1 / 4))
    (h2 : evalQuadAt c₂ c₁ c₀ (3 / 4) ≤ 0) :
    evalQuadAt c₂ c₁ c₀ 1 ≤ 0 := by
  rw [evalQuadAt_def] at h0 h1 h2 ⊢
  linarith

/-- If `evalQuadAt c₂ c₁ c₀` has signs `≤ 0`, `≥ 0`, `≤ 0` at `(0, 1 / 4, 3 / 4)` and `0 ≤ c₂`,
then all three coefficients vanish. -/
theorem evalQuadAt_eq_zero_of_cubic_nodes_of_lead_nonneg {c₂ c₁ c₀ : ℝ}
    (h0 : evalQuadAt c₂ c₁ c₀ 0 ≤ 0)
    (h1 : 0 ≤ evalQuadAt c₂ c₁ c₀ (1 / 4))
    (h2 : evalQuadAt c₂ c₁ c₀ (3 / 4) ≤ 0)
    (hc₂ : 0 ≤ c₂) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  rw [evalQuadAt_def] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- If `evalQuadAt c₂ c₁ c₀` has signs `≤ 0`, `≥ 0`, `≤ 0` at `(0, 1 / 4, 3 / 4)` and
`0 ≤ evalQuadAt c₂ c₁ c₀ 1`, then all three coefficients vanish. -/
theorem evalQuadAt_eq_zero_of_cubic_nodes_of_one_nonneg {c₂ c₁ c₀ : ℝ}
    (h0 : evalQuadAt c₂ c₁ c₀ 0 ≤ 0)
    (h1 : 0 ≤ evalQuadAt c₂ c₁ c₀ (1 / 4))
    (h2 : evalQuadAt c₂ c₁ c₀ (3 / 4) ≤ 0)
    (h_one : 0 ≤ evalQuadAt c₂ c₁ c₀ 1) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  rw [evalQuadAt_def] at h0 h1 h2 h_one
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma evalQuadAt_divided_diff_zero (c₂ c₁ c₀ a b : ℝ) :
    a * b * (b - a) * c₂ =
      (b - a) * evalQuadAt c₂ c₁ c₀ 0 - b * evalQuadAt c₂ c₁ c₀ a +
        a * evalQuadAt c₂ c₁ c₀ b := by
  rw [evalQuadAt_def, evalQuadAt_def, evalQuadAt_def]
  ring

private lemma evalQuadAt_one_eq_quartic_nodes (c₂ c₁ c₀ : ℝ) :
    evalQuadAt c₂ c₁ c₀ 1 =
      (2 + √2) * evalQuadAt c₂ c₁ c₀ 0 -
        (3 + 2 * √2) * evalQuadAt c₂ c₁ c₀ chebQuarticNode +
        (2 + √2) * evalQuadAt c₂ c₁ c₀ (2 - √2) := by
  simp only [evalQuadAt_def, chebQuarticNode_def]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -((10 - 7 * √2) * c₂ + 3 * c₁) * hsq

private lemma two_sub_sqrt_two_sub_chebQuarticNode_pos :
    0 < 2 - √2 - chebQuarticNode := by
  rw [chebQuarticNode_def]
  linarith [one_lt_sqrt_two]

private lemma two_sub_sqrt_two_pos : 0 < 2 - √2 := by
  linarith [sqrt_two_lt_three_halves]

private lemma chebQuarticNode_node_prod_pos :
    0 < chebQuarticNode * (2 - √2) * (2 - √2 - chebQuarticNode) :=
  mul_pos (mul_pos chebQuarticNode_pos two_sub_sqrt_two_pos)
    two_sub_sqrt_two_sub_chebQuarticNode_pos

/-- If `evalQuadAt c₂ c₁ c₀` has signs `≤ 0`, `≥ 0`, `≤ 0` at `(0, chebQuarticNode, 2 - √2)`,
then its leading coefficient satisfies `c₂ ≤ 0`. -/
theorem evalQuadAt_lead_nonpos_of_quartic_nodes {c₂ c₁ c₀ : ℝ}
    (h0 : evalQuadAt c₂ c₁ c₀ 0 ≤ 0)
    (h1 : 0 ≤ evalQuadAt c₂ c₁ c₀ chebQuarticNode)
    (h2 : evalQuadAt c₂ c₁ c₀ (2 - √2) ≤ 0) :
    c₂ ≤ 0 := by
  have hid := evalQuadAt_divided_diff_zero c₂ c₁ c₀ chebQuarticNode (2 - √2)
  have t0 : (2 - √2 - chebQuarticNode) * evalQuadAt c₂ c₁ c₀ 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos two_sub_sqrt_two_sub_chebQuarticNode_pos.le h0
  have t1 : 0 ≤ (2 - √2) * evalQuadAt c₂ c₁ c₀ chebQuarticNode :=
    mul_nonneg two_sub_sqrt_two_pos.le h1
  have t2 : chebQuarticNode * evalQuadAt c₂ c₁ c₀ (2 - √2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos chebQuarticNode_pos.le h2
  have hmul_nonpos : chebQuarticNode * (2 - √2) * (2 - √2 - chebQuarticNode) * c₂ ≤ 0 := by
    linarith
  by_contra hc₂
  linarith [mul_pos chebQuarticNode_node_prod_pos (not_le.mp hc₂)]

/-- If `evalQuadAt c₂ c₁ c₀` has signs `≤ 0`, `≥ 0`, `≤ 0` at `(0, chebQuarticNode, 2 - √2)`,
then `evalQuadAt c₂ c₁ c₀ 1 ≤ 0`. -/
theorem evalQuadAt_one_nonpos_of_quartic_nodes {c₂ c₁ c₀ : ℝ}
    (h0 : evalQuadAt c₂ c₁ c₀ 0 ≤ 0)
    (h1 : 0 ≤ evalQuadAt c₂ c₁ c₀ chebQuarticNode)
    (h2 : evalQuadAt c₂ c₁ c₀ (2 - √2) ≤ 0) :
    evalQuadAt c₂ c₁ c₀ 1 ≤ 0 := by
  rw [evalQuadAt_one_eq_quartic_nodes]
  have hw0 : 0 < 2 + √2 := by positivity
  have hw1 : 0 < 3 + 2 * √2 := by positivity
  have t0 : (2 + √2) * evalQuadAt c₂ c₁ c₀ 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw0.le h0
  have t1 : 0 ≤ (3 + 2 * √2) * evalQuadAt c₂ c₁ c₀ chebQuarticNode :=
    mul_nonneg hw1.le h1
  have t2 : (2 + √2) * evalQuadAt c₂ c₁ c₀ (2 - √2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw0.le h2
  linarith

private lemma coeff_eq_zero_of_evalQuadAt_zero_node {c₂ c₁ c₀ : ℝ}
    (hz0 : evalQuadAt c₂ c₁ c₀ 0 = 0)
    (hz1 : evalQuadAt c₂ c₁ c₀ chebQuarticNode = 0)
    (hc₂ : c₂ = 0) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  rw [evalQuadAt_def] at hz0 hz1
  have hc₀ : c₀ = 0 := by linarith
  rw [hc₂, hc₀] at hz1
  have hc₁ : c₁ = 0 := by
    have hmul : c₁ * chebQuarticNode = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right chebQuarticNode_pos.ne'
  exact ⟨hc₂, hc₁, hc₀⟩

/-- If `evalQuadAt c₂ c₁ c₀` has signs `≤ 0`, `≥ 0`, `≤ 0` at `(0, chebQuarticNode, 2 - √2)`
and `0 ≤ c₂`, then all three coefficients vanish. -/
theorem evalQuadAt_eq_zero_of_quartic_nodes_of_lead_nonneg {c₂ c₁ c₀ : ℝ}
    (h0 : evalQuadAt c₂ c₁ c₀ 0 ≤ 0)
    (h1 : 0 ≤ evalQuadAt c₂ c₁ c₀ chebQuarticNode)
    (h2 : evalQuadAt c₂ c₁ c₀ (2 - √2) ≤ 0)
    (hc₂ : 0 ≤ c₂) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have hc₂_eq : c₂ = 0 :=
    le_antisymm (evalQuadAt_lead_nonpos_of_quartic_nodes h0 h1 h2) hc₂
  have hid0 :
      0 = (2 - √2 - chebQuarticNode) * evalQuadAt c₂ c₁ c₀ 0 -
        (2 - √2) * evalQuadAt c₂ c₁ c₀ chebQuarticNode +
        chebQuarticNode * evalQuadAt c₂ c₁ c₀ (2 - √2) := by
    rw [← evalQuadAt_divided_diff_zero c₂ c₁ c₀ chebQuarticNode (2 - √2), hc₂_eq, mul_zero]
  have t0 : (2 - √2 - chebQuarticNode) * evalQuadAt c₂ c₁ c₀ 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos two_sub_sqrt_two_sub_chebQuarticNode_pos.le h0
  have t1 : 0 ≤ (2 - √2) * evalQuadAt c₂ c₁ c₀ chebQuarticNode :=
    mul_nonneg two_sub_sqrt_two_pos.le h1
  have t2 : chebQuarticNode * evalQuadAt c₂ c₁ c₀ (2 - √2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos chebQuarticNode_pos.le h2
  have hz0 : evalQuadAt c₂ c₁ c₀ 0 = 0 := by
    have hm0 : (2 - √2 - chebQuarticNode) * evalQuadAt c₂ c₁ c₀ 0 = 0 := by linarith
    exact (mul_eq_zero.mp hm0).resolve_left two_sub_sqrt_two_sub_chebQuarticNode_pos.ne'
  have hz1 : evalQuadAt c₂ c₁ c₀ chebQuarticNode = 0 := by
    have hm1 : (2 - √2) * evalQuadAt c₂ c₁ c₀ chebQuarticNode = 0 := by linarith
    exact (mul_eq_zero.mp hm1).resolve_left two_sub_sqrt_two_pos.ne'
  exact coeff_eq_zero_of_evalQuadAt_zero_node hz0 hz1 hc₂_eq

/-- If `evalQuadAt c₂ c₁ c₀` has signs `≤ 0`, `≥ 0`, `≤ 0` at `(0, chebQuarticNode, 2 - √2)`
and `0 ≤ evalQuadAt c₂ c₁ c₀ 1`, then all three coefficients vanish. -/
theorem evalQuadAt_eq_zero_of_quartic_nodes_of_one_nonneg {c₂ c₁ c₀ : ℝ}
    (h0 : evalQuadAt c₂ c₁ c₀ 0 ≤ 0)
    (h1 : 0 ≤ evalQuadAt c₂ c₁ c₀ chebQuarticNode)
    (h2 : evalQuadAt c₂ c₁ c₀ (2 - √2) ≤ 0)
    (h_one : 0 ≤ evalQuadAt c₂ c₁ c₀ 1) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have hone_eq : evalQuadAt c₂ c₁ c₀ 1 = 0 :=
    le_antisymm (evalQuadAt_one_nonpos_of_quartic_nodes h0 h1 h2) h_one
  have hid := evalQuadAt_one_eq_quartic_nodes c₂ c₁ c₀
  rw [hone_eq] at hid
  have hw0 : 0 < 2 + √2 := by positivity
  have hw1 : 0 < 3 + 2 * √2 := by positivity
  have t0 : (2 + √2) * evalQuadAt c₂ c₁ c₀ 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw0.le h0
  have t1 : 0 ≤ (3 + 2 * √2) * evalQuadAt c₂ c₁ c₀ chebQuarticNode :=
    mul_nonneg hw1.le h1
  have t2 : (2 + √2) * evalQuadAt c₂ c₁ c₀ (2 - √2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw0.le h2
  have hz0 : evalQuadAt c₂ c₁ c₀ 0 = 0 := by
    have hm0 : (2 + √2) * evalQuadAt c₂ c₁ c₀ 0 = 0 := by linarith
    exact (mul_eq_zero.mp hm0).resolve_left hw0.ne'
  have hz1 : evalQuadAt c₂ c₁ c₀ chebQuarticNode = 0 := by
    have hm1 : (3 + 2 * √2) * evalQuadAt c₂ c₁ c₀ chebQuarticNode = 0 := by linarith
    exact (mul_eq_zero.mp hm1).resolve_left hw1.ne'
  have hz2 : evalQuadAt c₂ c₁ c₀ (2 - √2) = 0 := by
    have hm2 : (2 + √2) * evalQuadAt c₂ c₁ c₀ (2 - √2) = 0 := by linarith
    exact (mul_eq_zero.mp hm2).resolve_left hw0.ne'
  have hdd := evalQuadAt_divided_diff_zero c₂ c₁ c₀ chebQuarticNode (2 - √2)
  rw [hz0, hz1, hz2, mul_zero, mul_zero, mul_zero, sub_zero, add_zero] at hdd
  have hc₂_eq : c₂ = 0 := (mul_eq_zero.mp hdd).resolve_left chebQuarticNode_node_prod_pos.ne'
  exact coeff_eq_zero_of_evalQuadAt_zero_node hz0 hz1 hc₂_eq

/-! ### 3. Boundary sign, degree-eight reduced form, and unique-root helpers -/

/-- If `P` is continuous at `1` and `(1 - t ^ 2) ^ m * P t ≥ 0` on `(-1, 1)`, then `0 ≤ P 1`. -/
theorem nonneg_at_one_of_one_sub_sq_pow_mul_nonneg {m : ℕ} {P : ℝ → ℝ}
    (hcont : ContinuousAt P 1)
    (h : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ (1 - t ^ 2) ^ m * P t) :
    0 ≤ P 1 := by
  by_contra hneg
  have hneg' : P 1 < 0 := not_le.mp hneg
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont (-P 1) (neg_pos.mpr hneg')
  let t : ℝ := max 0 (1 - δ / 2)
  have ht_mem : t ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left 0 _), ?_⟩
    exact max_lt (by norm_num) (by linarith)
  have hdist : dist t 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_mem.2)]
    have hle : t ≥ 1 - δ / 2 := le_max_right 0 _
    linarith
  have hPt_close := hclose hdist
  rw [Real.dist_eq] at hPt_close
  have hPt_neg : P t < 0 := by
    linarith [(abs_lt.mp hPt_close).2]
  have hfac_pos : 0 < (1 - t ^ 2) ^ m := by
    apply pow_pos
    nlinarith [ht_mem.1, ht_mem.2]
  linarith [h t ht_mem, mul_neg_of_pos_of_neg hfac_pos hPt_neg]

/-- If `P` is continuous at `1` and `(1 - t ^ 2) ^ m * P t ≤ 0` on `(-1, 1)`, then `P 1 ≤ 0`. -/
theorem nonpos_at_one_of_one_sub_sq_pow_mul_nonpos {m : ℕ} {P : ℝ → ℝ}
    (hcont : ContinuousAt P 1)
    (h : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ m * P t ≤ 0) :
    P 1 ≤ 0 := by
  have hnn : 0 ≤ (-P) 1 := by
    refine nonneg_at_one_of_one_sub_sq_pow_mul_nonneg (m := m) hcont.neg fun t ht ↦ ?_
    simpa only [Pi.neg_apply, mul_neg, Left.nonneg_neg_iff] using h t ht
  simpa only [Pi.neg_apply, Left.nonneg_neg_iff] using hnn

/-- The reduced degree-eight quartic `G^2` radial-error form
`(1 - t ^ 2) ^ 3 * (B - A * t ^ 2)`. -/
def quarticG2Reduced (A B t : ℝ) : ℝ :=
  (1 - t ^ 2) ^ 3 * (B - A * t ^ 2)

/-- Definitional expansion of `quarticG2Reduced`. -/
theorem quarticG2Reduced_def (A B t : ℝ) :
    quarticG2Reduced A B t = (1 - t ^ 2) ^ 3 * (B - A * t ^ 2) := by
  rfl

@[simp, grind =]
theorem quarticG2Reduced_apply (A B t : ℝ) :
    quarticG2Reduced A B t = (1 - t ^ 2) ^ 3 * (B - A * t ^ 2) := by
  rfl

/-- Sign-flipped factorization `(t ^ 2 - 1) ^ 3 * (A * t ^ 2 - B)` of `quarticG2Reduced`. -/
theorem quarticG2Reduced_eq_pow_sub_one (A B t : ℝ) :
    quarticG2Reduced A B t = (t ^ 2 - 1) ^ 3 * (A * t ^ 2 - B) := by
  rw [quarticG2Reduced_def]
  ring

/-- `quarticG2Reduced A B` is nonpositive on `[-1, 1]` if and only if `B ≤ 0` and `B - A ≤ 0`. -/
theorem quarticG2Reduced_nonpos_on_Icc_iff (A B : ℝ) :
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, quarticG2Reduced A B t ≤ 0) ↔ B ≤ 0 ∧ B - A ≤ 0 := by
  constructor
  · intro h
    have hB : B ≤ 0 := by
      have h0 := h 0 ⟨by norm_num, by norm_num⟩
      rw [quarticG2Reduced_def] at h0
      linarith
    have hcont : ContinuousAt (fun t : ℝ ↦ B - A * t ^ 2) 1 :=
      continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))
    have hBA : B - A ≤ 0 := by
      have h1 := nonpos_at_one_of_one_sub_sq_pow_mul_nonpos (m := 3) hcont fun t ht ↦ by
        simpa only [quarticG2Reduced_def] using h t (Set.Ioo_subset_Icc_self ht)
      linarith
    exact ⟨hB, hBA⟩
  · rintro ⟨hB, hBA⟩ t ht
    rw [quarticG2Reduced_def]
    have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h1_nonneg : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr ht2_le
    have hlin : B - A * t ^ 2 ≤ 0 := by
      have hid : B - A * t ^ 2 = (1 - t ^ 2) * B + t ^ 2 * (B - A) := by ring
      rw [hid]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h1_nonneg hB)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hBA)
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h1_nonneg 3) hlin

/-- `quarticG2Reduced A B` is nonnegative on `[-1, 1]` if and only if `0 ≤ B` and `0 ≤ B - A`. -/
theorem quarticG2Reduced_nonneg_on_Icc_iff (A B : ℝ) :
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ quarticG2Reduced A B t) ↔ 0 ≤ B ∧ 0 ≤ B - A := by
  have hneg :
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ quarticG2Reduced A B t) ↔
        ∀ t ∈ Set.Icc (-1 : ℝ) 1, quarticG2Reduced (-A) (-B) t ≤ 0 := by
    refine forall₂_congr fun t _ ↦ ?_
    rw [quarticG2Reduced_def, quarticG2Reduced_def]
    constructor <;> intro h <;> linarith
  rw [hneg, quarticG2Reduced_nonpos_on_Icc_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- On `[-1, 1]`, when `0 ≤ A` and `0 ≤ B - A`, `quarticG2Reduced A B t` is bounded above by its
center value `B = quarticG2Reduced A B 0`. -/
theorem quarticG2Reduced_le_zero_val {A B t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hA : 0 ≤ A) (hBA : 0 ≤ B - A) :
    quarticG2Reduced A B t ≤ B := by
  have hid : B - quarticG2Reduced A B t =
      t ^ 2 * (B * ((t ^ 2 - 3 / 2) ^ 2 + 3 / 4) + A * (1 - t ^ 2) ^ 3) := by
    rw [quarticG2Reduced_def]
    ring
  have hB : 0 ≤ B := by linarith
  have h1_nonneg : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hq_pos : 0 ≤ (t ^ 2 - 3 / 2) ^ 2 + 3 / 4 := by positivity
  have hinner : 0 ≤ B * ((t ^ 2 - 3 / 2) ^ 2 + 3 / 4) + A * (1 - t ^ 2) ^ 3 :=
    add_nonneg (mul_nonneg hB hq_pos) (mul_nonneg hA (pow_nonneg h1_nonneg 3))
  have hnn : 0 ≤ t ^ 2 * (B * ((t ^ 2 - 3 / 2) ^ 2 + 3 / 4) + A * (1 - t ^ 2) ^ 3) :=
    mul_nonneg (sq_nonneg t) hinner
  linarith

/-- A continuous strictly increasing function on `[a, b]` with `f a < 0 < f b` has a unique zero
in `(a, b)`. -/
theorem existsUnique_root_Ioo_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Set.Icc a b))
    (hmono : StrictMonoOn f (Set.Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    ∃! x, x ∈ Set.Ioo a b ∧ f x = 0 := by
  have hmem0 : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨ha.le, hb.le⟩
  obtain ⟨x, hx_Icc, hfx⟩ := intermediate_value_Icc hab.le hcont hmem0
  have hx_ne_a : a ≠ x := by
    rintro rfl
    exact ha.ne hfx
  have hx_ne_b : x ≠ b := by
    rintro rfl
    exact hb.ne' hfx
  have hx_Ioo : x ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hx_Icc.1 hx_ne_a, lt_of_le_of_ne hx_Icc.2 hx_ne_b⟩
  refine ⟨x, ⟨hx_Ioo, hfx⟩, ?_⟩
  rintro y ⟨hy_Ioo, hfy⟩
  exact hmono.injOn (Set.Ioo_subset_Icc_self hy_Ioo) hx_Icc (hfy.trans hfx.symm)

/-- A continuous strictly decreasing function on `[a, b]` with `f b < 0 < f a` has a unique zero
in `(a, b)`. -/
theorem existsUnique_root_Ioo_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Set.Icc a b))
    (hmono : StrictAntiOn f (Set.Icc a b)) (ha : 0 < f a) (hb : f b < 0) :
    ∃! x, x ∈ Set.Ioo a b ∧ f x = 0 := by
  obtain ⟨x, ⟨hx_Ioo, hfx⟩, huniq⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn hab hcont.neg hmono.neg
      (neg_lt_zero.mpr ha) (neg_pos.mpr hb)
  refine ⟨x, ⟨hx_Ioo, neg_eq_zero.mp hfx⟩, ?_⟩
  rintro y ⟨hy_Ioo, hfy⟩
  exact huniq y ⟨hy_Ioo, by simp [hfy]⟩

/-- Any root on `[a, ∞)` of a strictly increasing function `f` satisfying `f a < 0` and
`0 < f b` at some `b ≥ a` lies strictly inside `(a, b)`. -/
theorem root_mem_Ioo_of_strictMonoOn_Ici {f : ℝ → ℝ} {a b x : ℝ}
    (hmono : StrictMonoOn f (Set.Ici a)) (ha : f a < 0)
    (hab : a ≤ b) (hb : 0 < f b) (hx : x ∈ Set.Ici a) (hfx : f x = 0) :
    x ∈ Set.Ioo a b := by
  have hax : a < x := by
    refine lt_of_le_of_ne hx ?_
    rintro rfl
    exact ha.ne hfx
  have hxb : x < b := by
    by_contra hle
    have hfb_le : f b ≤ f x := by
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
      · exact le_rfl
      · exact (hmono hab hx hlt).le
    linarith
  exact ⟨hax, hxb⟩

/-- A continuous strictly increasing function on `[a, ∞)` with `f a < 0` that becomes strictly
positive at some `b > a` has a unique zero on `[a, ∞)`. -/
theorem existsUnique_root_Ici_of_strictMonoOn {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Set.Ici a)) (hmono : StrictMonoOn f (Set.Ici a))
    (ha : f a < 0) (hb : ∃ b > a, 0 < f b) :
    ∃! x, x ∈ Set.Ici a ∧ f x = 0 := by
  obtain ⟨b, hab, hfb⟩ := hb
  obtain ⟨x, ⟨hx_Ioo, hfx⟩, -⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn hab
      (hcont.mono Set.Icc_subset_Ici_self) (hmono.mono Set.Icc_subset_Ici_self) ha hfb
  have hx_Ici : x ∈ Set.Ici a := hx_Ioo.1.le
  refine ⟨x, ⟨hx_Ici, hfx⟩, ?_⟩
  rintro y ⟨hy_Ici, hfy⟩
  exact hmono.injOn hy_Ici hx_Ici (hfy.trans hfx.symm)

/-- For a continuous strictly increasing function on `[a, ∞)` with `f a < 0` and `0 < f b` at
`b > a`, there is a unique zero on `[a, ∞)`, and every zero on `[a, ∞)` lies in `(a, b)`. -/
theorem existsUnique_root_Ici_of_strictMonoOn_of_pos {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Set.Ici a))
    (hmono : StrictMonoOn f (Set.Ici a)) (ha : f a < 0) (hb : 0 < f b) :
    (∃! x, x ∈ Set.Ici a ∧ f x = 0) ∧
      ∀ x ∈ Set.Ici a, f x = 0 → x ∈ Set.Ioo a b :=
  ⟨existsUnique_root_Ici_of_strictMonoOn hcont hmono ha ⟨b, hab, hb⟩,
    fun _ hx hfx ↦ root_mem_Ioo_of_strictMonoOn_Ici hmono ha hab.le hb hx hfx⟩

end Papers.arxiv_2401_09129

end
