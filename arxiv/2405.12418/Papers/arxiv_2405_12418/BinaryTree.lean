module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder and Anish Sarkar,
   "Learning models on rooted regular trees with majority update policy: convergence and phase
   transition", arXiv:2405.12418 (v1), https://arxiv.org/abs/2405.12418v1. Original paper copyright
   (c) 2024 Moumanti Podder and Anish Sarkar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2405_12418.MajorityPoly

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Binary Tree Majority Update Policy ($m = 2$)

Explicit evaluation of the $m = 2$ majority kernel $f_2(k)$ and quadratic update polynomial
$g_2(x)$, convexity/concavity/affinity trichotomy across $(p_B, p_R) \in [0, 1]^2$, boundary
fixed-point counterexamples, sharp fixed-point classification on $[0, 1]$ and $(0, 1)$, and global
orbit convergence (`arXiv:2405.12418v1`).

## Main declarations

- Explicit kernel and polynomial formulas for $m = 2$:
  `majorityKernel_two_zero`, `majorityKernel_two_one`, `majorityKernel_two_one_eq`,
  `majorityKernel_two_two`, `majorityPoly_two_bernstein`, `majorityPoly_two_eq`,
  `deriv_deriv_majorityPoly_two`, `majorityPoly_two_diag`, `majorityPoly_two_one_one`.
- Convexity, concavity, and affinity:
  `strictConvexOn_majorityPoly_two`, `strictConcaveOn_majorityPoly_two`,
  `affine_majorityPoly_two`.
- Boundary counterexamples and sharp fixed-point classification:
  `not_exists_fixedPt_Ioo_majorityPoly_two_of_pB_eq_one`,
  `not_exists_fixedPt_Ioo_majorityPoly_two_one_zero`,
  `not_exists_fixedPt_Ioo_majorityPoly_two_of_pR_eq_one`,
  `fixedPts_majorityPoly_two_one_left`, `fixedPts_majorityPoly_two_one_right`,
  `fixedPts_majorityPoly_two_diag_of_lt_one`, `fixedPts_majorityPoly_two_one_one`,
  `existsUnique_fixedPt_Ioo_majorityPoly_two`, `existsUnique_fixedPt_Icc_majorityPoly_two`.
- Orbit convergence:
  `tendsto_orbit_majorityPoly_two`, `existsUnique_fixedPt_tendsto_orbit_majorityPoly_two`,
  `orbit_majorityPoly_two_one_one`, `tendsto_orbit_majorityPoly_two_one_one`.

## Source correspondence

- `Fourth_draft.tex` (`arXiv:2405.12418v1`):
  - `\label{sec:analysis_m=2}`: `majorityKernel_two_zero`, `majorityKernel_two_one`,
    `majorityKernel_two_one_eq`, `majorityKernel_two_two`, `majorityPoly_two_bernstein`,
    `majorityPoly_two_eq`, `deriv_deriv_majorityPoly_two`, `majorityPoly_two_diag`,
    `majorityPoly_two_one_one`, `fixedPts_majorityPoly_two_one_left`,
    `fixedPts_majorityPoly_two_one_right`, `fixedPts_majorityPoly_two_diag_of_lt_one`,
    `fixedPts_majorityPoly_two_one_one`.
  - `\label{thm:main_m=2}`: `strictConvexOn_majorityPoly_two`,
    `strictConcaveOn_majorityPoly_two`, `affine_majorityPoly_two`,
    `not_exists_fixedPt_Ioo_majorityPoly_two_of_pB_eq_one`,
    `not_exists_fixedPt_Ioo_majorityPoly_two_one_zero`,
    `not_exists_fixedPt_Ioo_majorityPoly_two_of_pR_eq_one`,
    `existsUnique_fixedPt_Ioo_majorityPoly_two`, `existsUnique_fixedPt_Icc_majorityPoly_two`,
    `tendsto_orbit_majorityPoly_two`, `existsUnique_fixedPt_tendsto_orbit_majorityPoly_two`,
    `orbit_majorityPoly_two_one_one`, `tendsto_orbit_majorityPoly_two_one_one`.

## Formalization Notes

- `Fourth_draft.tex`, `\label{thm:main_m=2}` (`arXiv:2405.12418v1`, lines 158–160):
  The theorem statement asserts that for all $(p_B, p_R) \neq (1, 1)$, the update polynomial
  $g_2$ has a unique fixed point in the open interval $(0, 1)$. However, as noted in the proof
  (`\label{sec:analysis_m=2}`, line 319), when $p_B = 1$ and $p_R \in [0, 1)$ the unique fixed
  point in $[0, 1]$ is the endpoint $x = 1$, and when $p_R = 1$ and $p_B \in [0, 1)$ the unique
  fixed point in $[0, 1]$ is the endpoint $x = 0$; in both boundary regimes, $g_2$ has no fixed
  point in $(0, 1)$ (`not_exists_fixedPt_Ioo_majorityPoly_two_of_pB_eq_one`,
  `not_exists_fixedPt_Ioo_majorityPoly_two_one_zero`,
  `not_exists_fixedPt_Ioo_majorityPoly_two_of_pR_eq_one`). The repaired statements are
  `existsUnique_fixedPt_Icc_majorityPoly_two` (unique fixed point in $[0, 1]$ whenever
  $(p_B, p_R) \neq (1, 1)$) and `existsUnique_fixedPt_Ioo_majorityPoly_two` (unique fixed point
  in $(0, 1)$ under the sharp hypothesis $p_B < 1$ and $p_R < 1$).
-/

@[expose] public section

namespace Papers.arxiv_2405_12418

open Filter ProbabilityTheory Set
open scoped Topology unitInterval

/-! ### 1. Explicit Kernel and Polynomial Formulas for $m = 2$ -/

/-- Explicit value of the $m = 2$ majority kernel at $k = 0$:
$f_2(0) = \frac{1}{2}(1 - p_R)^2$. -/
theorem majorityKernel_two_zero (pB pR : unitInterval) :
    majorityKernel 2 pB pR 0 = (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 2 :=
  majorityKernel_zero 2 pB pR

/-- Explicit value of the $m = 2$ majority kernel at $k = 1$:
$f_2(1) = p_B(1 - p_R) + \frac{1}{2} p_B p_R + \frac{1}{2}(1 - p_B)(1 - p_R)$. -/
theorem majorityKernel_two_one (pB pR : unitInterval) :
    majorityKernel 2 pB pR 1 =
      (pB : ℝ) * (1 - (pR : ℝ)) + (pB : ℝ) * (pR : ℝ) / 2 +
        (1 - (pB : ℝ)) * (1 - (pR : ℝ)) / 2 := by
  rw [majorityKernel_eq_sum]
  simp only [Nat.reduceAdd, Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
    pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, one_mul, mul_one]
  rw [majorityTieWeight_self, majorityTieWeight_of_gt (by decide),
    majorityTieWeight_of_lt (by decide), majorityTieWeight_self]
  ring

/-- Simplified formula for the $m = 2$ majority kernel at $k = 1$:
$f_2(1) = \frac{1 + p_B - p_R}{2}$. -/
theorem majorityKernel_two_one_eq (pB pR : unitInterval) :
    majorityKernel 2 pB pR 1 = (1 + (pB : ℝ) - (pR : ℝ)) / 2 := by
  rw [majorityKernel_two_one]
  ring

/-- Explicit value of the $m = 2$ majority kernel at $k = 2$:
$f_2(2) = 1 - \frac{(1 - p_B)^2}{2}$. -/
theorem majorityKernel_two_two (pB pR : unitInterval) :
    majorityKernel 2 pB pR 2 = 1 - (1 - (pB : ℝ)) ^ 2 / 2 := by
  rw [majorityKernel_self]
  ring

/-- Bernstein expansion of $g_2(x)$ matching the explicit $k \in \{0, 1, 2\}$ kernel values. -/
theorem majorityPoly_two_bernstein (pB pR : unitInterval) (x : ℝ) :
    majorityPoly 2 pB pR x =
      (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 2 * (1 - x) ^ 2 +
        2 * ((pB : ℝ) * (1 - (pR : ℝ)) + (pB : ℝ) * (pR : ℝ) / 2 +
          (1 - (pB : ℝ)) * (1 - (pR : ℝ)) / 2) * x * (1 - x) +
        (1 - (1 - (pB : ℝ)) ^ 2 / 2) * x ^ 2 := by
  rw [majorityPoly_def]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one, Nat.sub_zero,
    Nat.sub_self, mul_one]
  have hchoose21 : ((2 : ℕ).choose 1 : ℝ) = 2 := by norm_num
  have hsub1 : (2 - 1 : ℕ) = 1 := rfl
  rw [hchoose21, hsub1, pow_one, majorityKernel_two_zero, majorityKernel_two_one,
    majorityKernel_two_two]
  ring

/-- Expanded quadratic formula for $g_2(x)$:
$g_2(x) = \frac{1}{2}(p_R^2 - p_B^2) x^2 + (1 + p_B - p_R - (1 - p_R)^2) x +
\frac{1}{2}(1 - p_R)^2$. -/
theorem majorityPoly_two_eq (pB pR : unitInterval) (x : ℝ) :
    majorityPoly 2 pB pR x =
      ((1 / 2 : ℝ) * ((pR : ℝ) ^ 2 - (pB : ℝ) ^ 2)) * x ^ 2 +
        (1 + (pB : ℝ) - (pR : ℝ) - (1 - (pR : ℝ)) ^ 2) * x +
        (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 2 := by
  rw [majorityPoly_two_bernstein]
  ring

/-- Constant second derivative of $g_2$: $g_2''(x) = p_R^2 - p_B^2$ for all $x \in \mathbb{R}$. -/
theorem deriv_deriv_majorityPoly_two (pB pR : unitInterval) (x : ℝ) :
    deriv (deriv (majorityPoly 2 pB pR)) x = (pR : ℝ) ^ 2 - (pB : ℝ) ^ 2 := by
  rw [deriv_deriv_majorityPoly]
  simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    pow_zero, Nat.sub_self, mul_one, zero_add]
  rw [majorityKernel_two_zero, majorityKernel_two_one_eq, majorityKernel_two_two]
  ring

/-- Diagonal evaluation of $g_2$ when $p_B = p_R = p$:
$g_2(x) = \frac{1}{2}(1 - p)^2 + (2p - p^2)x$. -/
theorem majorityPoly_two_diag (p : unitInterval) (x : ℝ) :
    majorityPoly 2 p p x = (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 2 + (2 * (p : ℝ) - (p : ℝ) ^ 2) * x := by
  rw [majorityPoly_two_eq]
  ring

/-- At $p_B = p_R = 1$, $g_2$ is the identity function $g_2(x) = x$. -/
theorem majorityPoly_two_one_one (x : ℝ) : majorityPoly 2 1 1 x = x := by
  rw [majorityPoly_two_diag]
  norm_num

/-! ### 2. Convexity, Concavity, and Affinity of $g_2$ -/

/-- When $p_B < p_R$, $g_2$ is strictly convex on $[0, 1]$. -/
theorem strictConvexOn_majorityPoly_two {pB pR : unitInterval} (h : pB < pR) :
    StrictConvexOn ℝ (Set.Icc 0 1) (majorityPoly 2 pB pR) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
    (continuous_majorityPoly 2 pB pR).continuousOn fun x _ ↦ ?_
  change 0 < deriv (deriv (majorityPoly 2 pB pR)) x
  rw [deriv_deriv_majorityPoly_two]
  have hlt : (pB : ℝ) < (pR : ℝ) := h
  nlinarith [pB.2.1, pR.2.1]

/-- When $p_R < p_B$, $g_2$ is strictly concave on $[0, 1]$. -/
theorem strictConcaveOn_majorityPoly_two {pB pR : unitInterval} (h : pR < pB) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (majorityPoly 2 pB pR) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1)
    (continuous_majorityPoly 2 pB pR).continuousOn fun x _ ↦ ?_
  change deriv (deriv (majorityPoly 2 pB pR)) x < 0
  rw [deriv_deriv_majorityPoly_two]
  have hlt : (pR : ℝ) < (pB : ℝ) := h
  nlinarith [pB.2.1, pR.2.1]

/-- When $p_B = p_R = p$, $g_2$ is affine on $\mathbb{R}$. -/
theorem affine_majorityPoly_two (p : unitInterval) :
    ∃ a b : ℝ, ∀ x : ℝ, majorityPoly 2 p p x = a * x + b := by
  refine ⟨2 * (p : ℝ) - (p : ℝ) ^ 2, (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 2, fun x ↦ ?_⟩
  rw [majorityPoly_two_diag]
  ring

/-! ### 3. Boundary Fixed-Point Counterexamples and Sharp Fixed-Point Classification -/

private lemma majorityPoly_two_one_left_sub (pR : unitInterval) (x : ℝ) :
    majorityPoly 2 1 pR x - x =
      (1 / 2 : ℝ) * (1 - x) * ((1 - (pR : ℝ)) ^ 2 + (1 - (pR : ℝ) ^ 2) * x) := by
  rw [majorityPoly_two_eq]
  norm_num [Set.Icc.coe_one]
  ring

private lemma majorityPoly_two_one_right_sub (pB : unitInterval) (x : ℝ) :
    majorityPoly 2 pB 1 x - x =
      -(1 / 2 : ℝ) * x * (1 - (pB : ℝ)) * (2 - (1 + (pB : ℝ)) * x) := by
  rw [majorityPoly_two_eq]
  norm_num [Set.Icc.coe_one]
  ring

/-- When $p_B = 1$ and $p_R < 1$, the set of fixed points of $g_2$ in $[0, 1]$ is $\{1\}$. -/
theorem fixedPts_majorityPoly_two_one_left {pR : unitInterval} (hpR : pR < 1) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 1 pR x = x} = {1} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
  have hpR_lt : (pR : ℝ) < 1 := hpR
  constructor
  · rintro ⟨⟨hx0, _⟩, hfix⟩
    have hmul : (1 / 2 : ℝ) * (1 - x) *
        ((1 - (pR : ℝ)) ^ 2 + (1 - (pR : ℝ) ^ 2) * x) = 0 := by
      rw [← majorityPoly_two_one_left_sub, hfix, sub_self]
    have hpos : 0 < (1 - (pR : ℝ)) ^ 2 + (1 - (pR : ℝ) ^ 2) * x := by
      have hsq : 0 < (1 - (pR : ℝ)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hpR_lt)
      have hnonneg : 0 ≤ (1 - (pR : ℝ) ^ 2) * x :=
        mul_nonneg (by nlinarith [pR.2.1, pR.2.2]) hx0
      linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · have h1x : 1 - x = 0 := by linarith
      linarith
    · linarith
  · rintro rfl
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [majorityPoly_eval_one]
    simp

/-- When $p_R = 1$ and $p_B < 1$, the set of fixed points of $g_2$ in $[0, 1]$ is $\{0\}$. -/
theorem fixedPts_majorityPoly_two_one_right {pB : unitInterval} (hpB : pB < 1) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 pB 1 x = x} = {0} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
  have hpB_lt : (pB : ℝ) < 1 := hpB
  constructor
  · rintro ⟨⟨_, hx1⟩, hfix⟩
    have hmul : -(1 / 2 : ℝ) * x * (1 - (pB : ℝ)) * (2 - (1 + (pB : ℝ)) * x) = 0 := by
      rw [← majorityPoly_two_one_right_sub, hfix, sub_self]
    have hpos1 : 0 < 1 - (pB : ℝ) := sub_pos.mpr hpB_lt
    have hpos2 : 0 < 2 - (1 + (pB : ℝ)) * x := by
      have hbound : (1 + (pB : ℝ)) * x ≤ 1 + (pB : ℝ) :=
        mul_le_of_le_one_right (by linarith [pB.2.1]) hx1
      linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · linarith
      · linarith
    · linarith
  · rintro rfl
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [majorityPoly_eval_zero]
    simp

/-- When $p_B = 1$ and $p_R < 1$, $g_2$ has no fixed point in the open interval $(0, 1)$. -/
theorem not_exists_fixedPt_Ioo_majorityPoly_two_of_pB_eq_one {pR : unitInterval}
    (hpR : pR < 1) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, majorityPoly 2 1 pR x ≠ x := by
  intro x hx hfix
  have hmem : x ∈ {y ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 1 pR y = y} :=
    ⟨⟨hx.1.le, hx.2.le⟩, hfix⟩
  rw [fixedPts_majorityPoly_two_one_left hpR, Set.mem_singleton_iff] at hmem
  linarith [hx.2]

/-- Concrete boundary counterexample $(p_B, p_R) = (1, 0) \neq (1, 1)$ with no fixed point of
$g_2$ in $(0, 1)$. -/
theorem not_exists_fixedPt_Ioo_majorityPoly_two_one_zero :
    ((1 : unitInterval), (0 : unitInterval)) ≠ (1, 1) ∧
      ¬ ∃ x ∈ Set.Ioo (0 : ℝ) 1, majorityPoly 2 1 0 x = x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h01 : ((0 : unitInterval) : ℝ) = ((1 : unitInterval) : ℝ) :=
      congrArg (fun q ↦ (q.2 : ℝ)) h
    norm_num at h01
  · rintro ⟨x, hx, hfix⟩
    have h0lt1 : (0 : unitInterval) < 1 := by
      change ((0 : unitInterval) : ℝ) < ((1 : unitInterval) : ℝ)
      norm_num
    exact not_exists_fixedPt_Ioo_majorityPoly_two_of_pB_eq_one h0lt1 x hx hfix

/-- When $p_R = 1$ and $p_B < 1$, $g_2$ has no fixed point in the open interval $(0, 1)$. -/
theorem not_exists_fixedPt_Ioo_majorityPoly_two_of_pR_eq_one {pB : unitInterval}
    (hpB : pB < 1) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, majorityPoly 2 pB 1 x ≠ x := by
  intro x hx hfix
  have hmem : x ∈ {y ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 pB 1 y = y} :=
    ⟨⟨hx.1.le, hx.2.le⟩, hfix⟩
  rw [fixedPts_majorityPoly_two_one_right hpB, Set.mem_singleton_iff] at hmem
  linarith [hx.1]

/-- When $p_B = p_R = p < 1$, the unique fixed point of $g_2$ in $[0, 1]$ is $1 / 2$. -/
theorem fixedPts_majorityPoly_two_diag_of_lt_one {p : unitInterval} (hp : p < 1) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 p p x = x} = {1 / 2} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hfix⟩
    have hdiag : (1 - (p : ℝ)) ^ 2 * (1 / 2 - x) = 0 := by
      have h := hfix
      rw [majorityPoly_two_diag] at h
      linarith
    have hpos : (1 - (p : ℝ)) ^ 2 ≠ 0 :=
      (sq_pos_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hp))).ne'
    rcases mul_eq_zero.mp hdiag with h0 | hx
    · exact absurd h0 hpos
    · linarith
  · rintro rfl
    exact ⟨by norm_num, majorityPoly_half 2 p⟩

/-- When $p_B = p_R = 1$, every point of $[0, 1]$ is a fixed point of $g_2$. -/
theorem fixedPts_majorityPoly_two_one_one :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 1 1 x = x} = Set.Icc 0 1 := by
  ext x
  simp [majorityPoly_two_one_one]

private lemma fixedPt_Icc_unique_of_lt_one {pB pR : unitInterval}
    (hpB : pB < 1) (hpR : pR < 1) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hfix₁ : majorityPoly 2 pB pR x₁ = x₁)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hfix₂ : majorityPoly 2 pB pR x₂ = x₂)
    (hlt : x₁ < x₂) : False := by
  have hpB_lt : (pB : ℝ) < 1 := hpB
  have hpR_lt : (pR : ℝ) < 1 := hpR
  have hg0 : 0 < majorityPoly 2 pB pR 0 := by
    rw [majorityPoly_eval_zero]
    positivity [sub_pos.mpr hpR_lt]
  have hg1 : majorityPoly 2 pB pR 1 < 1 := by
    rw [majorityPoly_eval_one]
    have hsq : 0 < (1 / 2 : ℝ) * (1 - (pB : ℝ)) ^ 2 := by positivity [sub_pos.mpr hpB_lt]
    linarith
  rcases lt_trichotomy pB pR with hlt_p | rfl | hgt_p
  · have hconv := strictConvexOn_majorityPoly_two hlt_p
    have hx₂_lt : x₂ < 1 := lt_of_le_of_ne hx₂.2 fun hEq ↦ by linarith [hEq ▸ hfix₂]
    have h1x₁ : 0 < 1 - x₁ := by linarith
    let a : ℝ := (1 - x₂) / (1 - x₁)
    let b : ℝ := (x₂ - x₁) / (1 - x₁)
    have ha : 0 < a := div_pos (by linarith) h1x₁
    have hb : 0 < b := div_pos (by linarith) h1x₁
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [h1x₁.ne']
      ring
    have hx₂_comb : a * x₁ + b * 1 = x₂ := by
      dsimp only [a, b]
      field_simp [h1x₁.ne']
      ring
    have hineq := hconv.2 hx₁ ⟨zero_le_one, le_rfl⟩ (by linarith : x₁ ≠ 1) ha hb hab
    simp only [smul_eq_mul] at hineq
    rw [hx₂_comb, hfix₂] at hineq
    have hupper : a * majorityPoly 2 pB pR x₁ + b * majorityPoly 2 pB pR 1 < x₂ := by
      rw [hfix₁]
      nlinarith [hb, hg1, hx₂_comb]
    linarith
  · have hmem₁ : x₁ ∈ {y ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 pB pB y = y} := ⟨hx₁, hfix₁⟩
    have hmem₂ : x₂ ∈ {y ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 pB pB y = y} := ⟨hx₂, hfix₂⟩
    rw [fixedPts_majorityPoly_two_diag_of_lt_one hpB, Set.mem_singleton_iff] at hmem₁ hmem₂
    linarith
  · have hconc := strictConcaveOn_majorityPoly_two hgt_p
    have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁.1 fun hEq ↦ by linarith [hEq ▸ hfix₁]
    have hx₂_pos : 0 < x₂ := lt_trans hx₁_pos hlt
    let a : ℝ := (x₂ - x₁) / x₂
    let b : ℝ := x₁ / x₂
    have ha : 0 < a := div_pos (by linarith) hx₂_pos
    have hb : 0 < b := div_pos hx₁_pos hx₂_pos
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hx₂_pos.ne']
      ring
    have hx₁_comb : a * 0 + b * x₂ = x₁ := by
      dsimp only [a, b]
      field_simp [hx₂_pos.ne']
      ring
    have hineq := hconc.2 ⟨le_rfl, zero_le_one⟩ hx₂ (by linarith : (0 : ℝ) ≠ x₂) ha hb hab
    simp only [smul_eq_mul] at hineq
    rw [hx₁_comb, hfix₁] at hineq
    have hlower : x₁ < a * majorityPoly 2 pB pR 0 + b * majorityPoly 2 pB pR x₂ := by
      rw [hfix₂]
      nlinarith [ha, hg0, hx₁_comb]
    linarith

/-- Sharp open-interval fixed-point theorem for $m = 2$: when $p_B < 1$ and $p_R < 1$,
$g_2$ has a unique fixed point in $(0, 1)$. -/
theorem existsUnique_fixedPt_Ioo_majorityPoly_two {pB pR : unitInterval}
    (hpB : pB < 1) (hpR : pR < 1) :
    ∃! π : ℝ, π ∈ Set.Ioo (0 : ℝ) 1 ∧ majorityPoly 2 pB pR π = π := by
  have hpB_lt : (pB : ℝ) < 1 := hpB
  have hpR_lt : (pR : ℝ) < 1 := hpR
  let h : ℝ → ℝ := fun x ↦ majorityPoly 2 pB pR x - x
  have hcont : ContinuousOn h (Set.Icc 0 1) :=
    (continuous_majorityPoly 2 pB pR).continuousOn.sub continuousOn_id
  have h0 : 0 < h 0 := by
    dsimp only [h]
    rw [majorityPoly_eval_zero]
    have hsq : 0 < (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 2 := by positivity [sub_pos.mpr hpR_lt]
    linarith
  have h1 : h 1 < 0 := by
    dsimp only [h]
    rw [majorityPoly_eval_one]
    have hsq : 0 < (1 / 2 : ℝ) * (1 - (pB : ℝ)) ^ 2 := by positivity [sub_pos.mpr hpB_lt]
    linarith
  obtain ⟨π, hπ_Icc, hπ_eq⟩ := intermediate_value_Icc' zero_le_one hcont ⟨h1.le, h0.le⟩
  have hπ_fix : majorityPoly 2 pB pR π = π := sub_eq_zero.mp hπ_eq
  have hπ_ne0 : π ≠ 0 := fun hEq ↦ by linarith [hEq ▸ hπ_eq]
  have hπ_ne1 : π ≠ 1 := fun hEq ↦ by linarith [hEq ▸ hπ_eq]
  refine ⟨π, ⟨⟨lt_of_le_of_ne hπ_Icc.1 hπ_ne0.symm, lt_of_le_of_ne hπ_Icc.2 hπ_ne1⟩, hπ_fix⟩,
    fun y hy ↦ ?_⟩
  rcases lt_trichotomy y π with hlt | hEq | hgt
  · exact absurd (fixedPt_Icc_unique_of_lt_one hpB hpR ⟨hy.1.1.le, hy.1.2.le⟩ hy.2
      hπ_Icc hπ_fix hlt) False.elim
  · exact hEq
  · exact absurd (fixedPt_Icc_unique_of_lt_one hpB hpR hπ_Icc hπ_fix
      ⟨hy.1.1.le, hy.1.2.le⟩ hy.2 hgt) False.elim

/-- Sharp closed-interval fixed-point theorem for $m = 2$: whenever $(p_B, p_R) \neq (1, 1)$,
$g_2$ has a unique fixed point in $[0, 1]$. -/
theorem existsUnique_fixedPt_Icc_majorityPoly_two {pB pR : unitInterval}
    (hne : ¬ (pB = 1 ∧ pR = 1)) :
    ∃! π : ℝ, π ∈ Set.Icc (0 : ℝ) 1 ∧ majorityPoly 2 pB pR π = π := by
  rcases eq_or_lt_of_le pB.2.2 with hpB_eq | hpB_lt
  · have hpB1 : pB = 1 := Subtype.ext hpB_eq
    subst hpB1
    have hpR_lt : pR < 1 := lt_of_le_of_ne pR.2.2 fun hEq ↦ hne ⟨rfl, hEq⟩
    refine ⟨1, ⟨⟨zero_le_one, le_rfl⟩, ?_⟩, fun y hy ↦ ?_⟩
    · rw [majorityPoly_eval_one]
      simp
    · have hmem : y ∈ {z ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 1 pR z = z} := hy
      rwa [fixedPts_majorityPoly_two_one_left hpR_lt, Set.mem_singleton_iff] at hmem
  · have hpB' : pB < 1 := hpB_lt
    rcases eq_or_lt_of_le pR.2.2 with hpR_eq | hpR_lt
    · have hpR1 : pR = 1 := Subtype.ext hpR_eq
      subst hpR1
      refine ⟨0, ⟨⟨le_rfl, zero_le_one⟩, ?_⟩, fun y hy ↦ ?_⟩
      · rw [majorityPoly_eval_zero]
        simp
      · have hmem : y ∈ {z ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 pB 1 z = z} := hy
        rwa [fixedPts_majorityPoly_two_one_right hpB', Set.mem_singleton_iff] at hmem
    · obtain ⟨π, hπ, huniq⟩ := existsUnique_fixedPt_Ioo_majorityPoly_two hpB' hpR_lt
      refine ⟨π, ⟨⟨hπ.1.1.le, hπ.1.2.le⟩, hπ.2⟩, fun y hy ↦ huniq y ⟨?_, hy.2⟩⟩
      have hpB_coe : (pB : ℝ) < 1 := hpB'
      have hpR_coe : (pR : ℝ) < 1 := hpR_lt
      have hy0 : y ≠ 0 := fun hEq ↦ by
        subst hEq
        rw [majorityPoly_eval_zero] at hy
        have hpos : 0 < (1 / 2 : ℝ) * (1 - (pR : ℝ)) ^ 2 := by positivity [sub_pos.mpr hpR_coe]
        linarith
      have hy1 : y ≠ 1 := fun hEq ↦ by
        subst hEq
        rw [majorityPoly_eval_one] at hy
        have hpos : 0 < (1 / 2 : ℝ) * (1 - (pB : ℝ)) ^ 2 := by positivity [sub_pos.mpr hpB_coe]
        linarith
      exact ⟨lt_of_le_of_ne hy.1.1 hy0.symm, lt_of_le_of_ne hy.1.2 hy1⟩

/-! ### 4. Orbit Convergence for $m = 2$ -/

/-- Whenever $(p_B, p_R) \neq (1, 1)$ and $\pi \in [0, 1]$ is the fixed point of $g_2$, every
orbit $\gamma_{t+1} = g_2(\gamma_t)$ starting in $[0, 1]$ converges to $\pi$. -/
theorem tendsto_orbit_majorityPoly_two {pB pR : unitInterval} (hne : ¬ (pB = 1 ∧ pR = 1))
    {π : ℝ} (hπ : π ∈ Set.Icc (0 : ℝ) 1) (hfix : majorityPoly 2 pB pR π = π)
    {γ : ℕ → ℝ} (hγ0 : γ 0 ∈ Set.Icc (0 : ℝ) 1)
    (hγ : ∀ t, γ (t + 1) = majorityPoly 2 pB pR (γ t)) :
    Filter.Tendsto γ Filter.atTop (nhds π) := by
  obtain ⟨π₀, _, huniq⟩ := existsUnique_fixedPt_Icc_majorityPoly_two hne
  have hset : {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 pB pR x = x} = {π} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hx_eq : x = π₀ := huniq x hx
      have hπ_eq : π = π₀ := huniq π ⟨hπ, hfix⟩
      exact hx_eq.trans hπ_eq.symm
    · rintro rfl
      exact ⟨hπ, hfix⟩
  exact tendsto_orbit_majorityPoly_of_unique_fixedPt 2 pB pR hset hγ0 hγ

/-- Combined existence, uniqueness, and global convergence theorem for $m = 2$ when
$(p_B, p_R) \neq (1, 1)$. -/
theorem existsUnique_fixedPt_tendsto_orbit_majorityPoly_two {pB pR : unitInterval}
    (hne : ¬ (pB = 1 ∧ pR = 1)) :
    ∃! π : ℝ, π ∈ Set.Icc (0 : ℝ) 1 ∧ majorityPoly 2 pB pR π = π ∧
      ∀ {γ : ℕ → ℝ}, γ 0 ∈ Set.Icc (0 : ℝ) 1 →
        (∀ t, γ (t + 1) = majorityPoly 2 pB pR (γ t)) →
        Filter.Tendsto γ Filter.atTop (nhds π) := by
  obtain ⟨π, hπ, huniq⟩ := existsUnique_fixedPt_Icc_majorityPoly_two hne
  refine ⟨π, ⟨hπ.1, hπ.2, fun hγ0 hγ ↦ tendsto_orbit_majorityPoly_two hne hπ.1 hπ.2 hγ0 hγ⟩,
    fun y hy ↦ huniq y ⟨hy.1, hy.2.1⟩⟩

/-- When $p_B = p_R = 1$, every orbit $\gamma_{t+1} = g_2(\gamma_t)$ is constant:
$\gamma_t = \gamma_0$ for all $t \in \mathbb{N}$. -/
theorem orbit_majorityPoly_two_one_one {γ : ℕ → ℝ}
    (hγ : ∀ t, γ (t + 1) = majorityPoly 2 1 1 (γ t)) (t : ℕ) :
    γ t = γ 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hγ t, majorityPoly_two_one_one, ih]

/-- When $p_B = p_R = 1$, every orbit $\gamma_{t+1} = g_2(\gamma_t)$ converges trivially to
$\gamma_0$. -/
theorem tendsto_orbit_majorityPoly_two_one_one {γ : ℕ → ℝ}
    (hγ : ∀ t, γ (t + 1) = majorityPoly 2 1 1 (γ t)) :
    Filter.Tendsto γ Filter.atTop (nhds (γ 0)) := by
  have hconst : γ = fun _ ↦ γ 0 := funext (orbit_majorityPoly_two_one_one hγ)
  rw [hconst]
  exact tendsto_const_nhds

end Papers.arxiv_2405_12418

end
