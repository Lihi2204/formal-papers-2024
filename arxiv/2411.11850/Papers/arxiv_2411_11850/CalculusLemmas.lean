module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Ali, Mohamad Nazri Bin Husin,
   Muhammad Faisal Nadeem, "Extremal Values of the Atom-Bond Connectivity Index for Trees with
   Given Roman Domination Numbers", arXiv:2411.11850 (v1), https://arxiv.org/abs/2411.11850.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedSpectrum.Weights
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Analytic Functions and Sharp Monotonicity Bounds for the ABC Index

This module formalizes all real-analytic increment functions, monotonicity theorems, and sharp
numerical bounds from Section 2 of Ali, Husin, and Nadeem (`arXiv:2411.11850v1`), governing
the change in the atom-bond connectivity ($ABC$) index under vertex-deletion and tree-surgery
operations.

## Main declarations

- **Increment functions and bridges**: `leafDelta`, `edgeShift`, `xiFunc`, `maxStepOne`, and
  `maxStepTwo`, together with `*_def` lemmas and exact bridges `leafDelta_eq_abcWeight` and
  `edgeShift_eq_abcWeight` to `SimpleGraph.abcWeight`.
- **Leaf-deletion increment (`m(a)`)**: `lem1_strictMonoOn`, `lem1_monotoneOn`,
  `leafDelta_ge_three`, `leafDelta_lt_one` (strict monotonicity and $[m(3), 1)$ bounds on
  $[3, \infty)$).
- **Neighbor-degree shift (`q_b(a)`)**: `edgeShift_eq_zero_of_eq_two`, `edgeShift_nonpos`,
  `lem2_strictMonoOn`, `lem2_monotoneOn`, `edgeShift_ge_three`, `edgeShift_gt_limit`,
  `edgeShift_gt_of_five_le` (nonpositivity, monotonicity, and asymptotic lower bounds).
- **Combined leaf-deletion change (`\Xi(a, b)`)**: `lem3_gt`, `lem3_lt_one`
  ($\frac{\sqrt{5}}{2\sqrt{2}} < \Xi(a, b) < 1$ for $a \ge 3, b \ge 2$).
- **Upper-bound step increments (`p_b(a)` and `m_b(a)`)**: `lem5_strictMonoOn`, `lem5_bounds`,
  `lem5_neg`, `lem5_bounds_of_nat`, `lem6_strictMonoOn`, `lem6_bounds`, `lem6_neg`,
  `lem6_bounds_of_nat`.

## Notes on source discrepancies

- In `\label{lem2}`, the source text states that $q_b(a)$ is decreasing in $a$ for $b \ge 2$,
  having dropped the negative sign of $-b + 2 \le 0$ when differentiating; in fact $q_b(a)$ is
  identically $0$ for $b = 2$ and strictly increasing in $a \ge 3$ for $b > 2$
  (`lem2_strictMonoOn`, `lem2_monotoneOn`), which preserves the lower bound
  $q_b(a) \ge q_b(3) > 1/\sqrt{3} - 1/\sqrt{2}$ used in Lemma 3.
- In `\label{lem6}`, the integer-order corollary $m_b(n) < -2$ for $b \le \lceil 2n / 3 \rceil$
  requires $n \ge 6$ rather than $n \ge 5$ (at $n = 5, b = 4 = \lceil 10/3 \rceil$, one has
  $m_4(5) = -\sqrt{2} > -2$).
-/

public section

namespace Papers.arxiv_2411_11850

/-! ### Private algebraic and square-root helpers -/

private lemma rat_lt_sqrt {q x : ℝ} (hq : 0 ≤ q) (h : q ^ 2 < x) : q < Real.sqrt x := by
  rw [← Real.sqrt_sq hq]
  exact Real.sqrt_lt_sqrt (sq_nonneg q) h

private lemma sqrt_lt_rat {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (h : x < q ^ 2) :
    Real.sqrt x < q := by
  rw [← Real.sqrt_sq hq]
  exact Real.sqrt_lt_sqrt hx h

private lemma inv_sqrt_lt_of_gt {x q : ℝ} (hq : 0 < q) (h : q < Real.sqrt x) :
    (Real.sqrt x)⁻¹ < q⁻¹ := by
  simpa only [one_div] using one_div_lt_one_div_of_lt hq h

private lemma inv_sqrt_gt_of_lt {x q : ℝ} (hx : 0 < x) (h : Real.sqrt x < q) :
    q⁻¹ < (Real.sqrt x)⁻¹ := by
  simpa only [one_div] using one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hx) h

private lemma sqrt_sub_sqrt_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsum : Real.sqrt x + Real.sqrt y ≠ 0) :
    Real.sqrt x - Real.sqrt y = (x - y) / (Real.sqrt x + Real.sqrt y) := by
  rw [eq_div_iff hsum]
  have hdiff : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) =
      Real.sqrt x ^ 2 - Real.sqrt y ^ 2 := by ring
  rw [hdiff, Real.sq_sqrt hx, Real.sq_sqrt hy]

/-! ### Section 2 increment functions and `abcWeight` bridges -/

/-- Edge-weight increment from deleting a leaf adjacent to a vertex of degree $a$:
$m(a) = (a - 1)\sqrt{\frac{a - 1}{a}} - (a - 2)\sqrt{\frac{a - 2}{a - 1}}$. -/
@[expose] noncomputable def leafDelta (a : ℝ) : ℝ :=
  (a - 1) * Real.sqrt ((a - 1) / a) - (a - 2) * Real.sqrt ((a - 2) / (a - 1))

/-- Definitional formula for `leafDelta`. -/
theorem leafDelta_def (a : ℝ) :
    leafDelta a =
      (a - 1) * Real.sqrt ((a - 1) / a) - (a - 2) * Real.sqrt ((a - 2) / (a - 1)) := rfl

/-- Exact expression of `leafDelta` in terms of `SimpleGraph.abcWeight`. -/
theorem leafDelta_eq_abcWeight (a : ℝ) :
    leafDelta a =
      (a - 1) * SimpleGraph.abcWeight a 1 - (a - 2) * SimpleGraph.abcWeight (a - 1) 1 := by
  rw [leafDelta_def, SimpleGraph.abcWeight_def, SimpleGraph.abcWeight_def]
  have h1 : (a + 1 - 2) / (a * 1) = (a - 1) / a := by ring
  have h2 : (a - 1 + 1 - 2) / ((a - 1) * 1) = (a - 2) / (a - 1) := by ring
  rw [h1, h2]

/-- Edge-weight shift on a neighbor of degree $b$ when the central vertex's degree drops from $a$
to $a - 1$: $q_b(a) = \sqrt{\frac{a + b - 2}{ab}} - \sqrt{\frac{a + b - 3}{(a - 1)b}}$. -/
@[expose] noncomputable def edgeShift (b a : ℝ) : ℝ :=
  Real.sqrt ((a + b - 2) / (a * b)) - Real.sqrt ((a + b - 3) / ((a - 1) * b))

/-- Definitional formula for `edgeShift`. -/
theorem edgeShift_def (b a : ℝ) :
    edgeShift b a =
      Real.sqrt ((a + b - 2) / (a * b)) - Real.sqrt ((a + b - 3) / ((a - 1) * b)) := rfl

/-- Exact expression of `edgeShift` in terms of `SimpleGraph.abcWeight`. -/
theorem edgeShift_eq_abcWeight (b a : ℝ) :
    edgeShift b a = SimpleGraph.abcWeight a b - SimpleGraph.abcWeight (a - 1) b := by
  rw [edgeShift_def, SimpleGraph.abcWeight_def, SimpleGraph.abcWeight_def]
  congr 2
  ring

/-- Combined $ABC$-index change $\Xi(a, b) = m(a) + q_b(a)$ when deleting a leaf attached to a
vertex of degree $a$ having a neighbor of degree $b$. -/
@[expose] noncomputable def xiFunc (a b : ℝ) : ℝ :=
  leafDelta a + edgeShift b a

/-- Definitional formula for `xiFunc`. -/
theorem xiFunc_def (a b : ℝ) : xiFunc a b = leafDelta a + edgeShift b a := rfl

/-- Single-step upper-bound increment function
$p_b(a) = \sqrt{a - b}\sqrt{a - b - 1} - \sqrt{a - b + 1}\sqrt{a - b}$. -/
@[expose] noncomputable def maxStepOne (a b : ℝ) : ℝ :=
  Real.sqrt (a - b) * Real.sqrt (a - b - 1) - Real.sqrt (a - b + 1) * Real.sqrt (a - b)

/-- Definitional formula for `maxStepOne`. -/
theorem maxStepOne_def (a b : ℝ) :
    maxStepOne a b =
      Real.sqrt (a - b) * Real.sqrt (a - b - 1) - Real.sqrt (a - b + 1) * Real.sqrt (a - b) := rfl

/-- Two-step upper-bound increment function
$m_b(a) = \sqrt{a - b - 1}\sqrt{a - b - 2} - \sqrt{a - b + 1}\sqrt{a - b}$. -/
@[expose] noncomputable def maxStepTwo (a b : ℝ) : ℝ :=
  Real.sqrt (a - b - 1) * Real.sqrt (a - b - 2) - Real.sqrt (a - b + 1) * Real.sqrt (a - b)

/-- Definitional formula for `maxStepTwo`. -/
theorem maxStepTwo_def (a b : ℝ) :
    maxStepTwo a b =
      Real.sqrt (a - b - 1) * Real.sqrt (a - b - 2) -
        Real.sqrt (a - b + 1) * Real.sqrt (a - b) := rfl

/-! ### Section 2 Lemma 1: Monotonicity and bounds of `leafDelta` -/

private noncomputable def leafTerm (x : ℝ) : ℝ :=
  (x - 1) * Real.sqrt ((x - 1) / x)

private noncomputable def leafTermDeriv (x : ℝ) : ℝ :=
  (2 * x + 1) * Real.sqrt ((x - 1) / x) / (2 * x)

private lemma hasDerivAt_sub_one_div_id {x : ℝ} (hx0 : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t - 1) / t) (1 / x ^ 2) x := by
  have h := HasDerivAt.div ((hasDerivAt_id x).sub_const 1) (hasDerivAt_id x) hx0
  convert h using 1
  · ext t; simp [Pi.div_apply]
  · simp only [id_eq]
    field_simp [hx0]
    ring

private lemma hasDerivAt_leafTerm {x : ℝ} (hx : 1 < x) :
    HasDerivAt leafTerm (leafTermDeriv x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hq : 0 < (x - 1) / x := div_pos hxm1 (by linarith)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((t - 1) / t))
      (1 / x ^ 2 / (2 * Real.sqrt ((x - 1) / x))) x :=
    (hasDerivAt_sub_one_div_id hx0).sqrt hq.ne'
  have hprod := HasDerivAt.mul ((hasDerivAt_id x).sub_const 1) hsqrt
  convert hprod using 1
  · ext t; simp [leafTerm, Pi.mul_apply]
  · unfold leafTermDeriv
    simp only [id_eq]
    have hsq : Real.sqrt ((x - 1) / x) ^ 2 = (x - 1) / x := Real.sq_sqrt hq.le
    have hs0 : Real.sqrt ((x - 1) / x) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    field_simp [hx0, hxm1.ne', hs0]
    rw [hsq]
    field_simp [hx0]

private lemma hasDerivAt_leafTermDeriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt leafTermDeriv (3 * Real.sqrt ((x - 1) / x) / (4 * x ^ 2 * (x - 1))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hq : 0 < (x - 1) / x := div_pos hxm1 (by linarith)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((t - 1) / t))
      (1 / x ^ 2 / (2 * Real.sqrt ((x - 1) / x))) x :=
    (hasDerivAt_sub_one_div_id hx0).sqrt hq.ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ (2 * t + 1) / (2 * t)) (-1 / (2 * x ^ 2)) x := by
    have h := HasDerivAt.div (((hasDerivAt_id x).const_mul 2).add_const 1)
      ((hasDerivAt_id x).const_mul 2) (by simp [hx0])
    convert h using 1
    · ext t; simp [Pi.div_apply]
    · simp only [id_eq]
      field_simp [hx0]
      ring
  have hprod := HasDerivAt.mul hlin hsqrt
  convert hprod using 1
  · ext t
    simp only [leafTermDeriv, Pi.mul_apply]
    ring
  · have hsq : Real.sqrt ((x - 1) / x) ^ 2 = (x - 1) / x := Real.sq_sqrt hq.le
    have hs0 : Real.sqrt ((x - 1) / x) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    field_simp [hx0, hxm1.ne', hs0]
    rw [hsq]
    field_simp [hx0]
    ring

private lemma strictMonoOn_leafTermDeriv : StrictMonoOn leafTermDeriv (Set.Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) ?_ ?_
  · intro x hx
    rw [Set.mem_Ioi] at hx
    exact (hasDerivAt_leafTermDeriv hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi, Set.mem_Ioi] at hx
    rw [(hasDerivAt_leafTermDeriv hx).deriv]
    have hx0 : 0 < x := by linarith
    have hxm1 : 0 < x - 1 := by linarith
    have hq : 0 < (x - 1) / x := div_pos hxm1 hx0
    positivity

private lemma hasDerivAt_leafTerm_sub_one {x : ℝ} (hx : 2 < x) :
    HasDerivAt (fun t : ℝ ↦ leafTerm (t - 1)) (leafTermDeriv (x - 1)) x := by
  have hc := (hasDerivAt_leafTerm (by linarith : 1 < x - 1)).comp x
    ((hasDerivAt_id x).sub_const 1)
  convert hc using 1
  · ext t; simp only [Function.comp_apply, id_eq]
  · simp only [mul_one]

/-- Lemma 1 (`\label{lem1}`):
$m(a) = (a - 1)\sqrt{\frac{a - 1}{a}} - (a - 2)\sqrt{\frac{a - 2}{a - 1}}$
is strictly increasing on $[3, \infty)$. -/
theorem lem1_strictMonoOn : StrictMonoOn leafDelta (Set.Ici 3) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 3) ?_ ?_
  · intro x hx
    rw [Set.mem_Ici] at hx
    have h1 : ContinuousWithinAt leafTerm (Set.Ici 3) x :=
      (hasDerivAt_leafTerm (by linarith)).continuousAt.continuousWithinAt
    have h2 : ContinuousWithinAt (fun t : ℝ ↦ leafTerm (t - 1)) (Set.Ici 3) x :=
      (hasDerivAt_leafTerm_sub_one (by linarith)).continuousAt.continuousWithinAt
    have heq : leafDelta = fun t : ℝ ↦ leafTerm t - leafTerm (t - 1) := by
      ext t; simp only [leafDelta, leafTerm]; ring
    rw [heq]
    exact h1.sub h2
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have h1 := hasDerivAt_leafTerm (by linarith : 1 < x)
    have h2 := hasDerivAt_leafTerm_sub_one (by linarith : 2 < x)
    have hsub := HasDerivAt.sub h1 h2
    have heq : leafDelta = fun t : ℝ ↦ leafTerm t - leafTerm (t - 1) := by
      ext t; simp only [leafDelta, leafTerm]; ring
    rw [heq]
    have hsub' : HasDerivAt (fun t : ℝ ↦ leafTerm t - leafTerm (t - 1))
        (leafTermDeriv x - leafTermDeriv (x - 1)) x := hsub
    rw [hsub'.deriv, sub_pos]
    exact strictMonoOn_leafTermDeriv (by rw [Set.mem_Ioi]; linarith)
      (by rw [Set.mem_Ioi]; linarith) (by linarith)

/-- Monotone form of Lemma 1: `leafDelta` is monotone on $[3, \infty)$. -/
theorem lem1_monotoneOn : MonotoneOn leafDelta (Set.Ici 3) :=
  lem1_strictMonoOn.monotoneOn

/-- Lower bound $m(3) \le m(a)$ for $a \ge 3$. -/
theorem leafDelta_ge_three {a : ℝ} (ha : 3 ≤ a) : leafDelta 3 ≤ leafDelta a :=
  lem1_monotoneOn (by simp) ha ha

/-- Sharp upper bound $m(a) < 1$ for $a \ge 3$. -/
theorem leafDelta_lt_one {a : ℝ} (ha : 3 ≤ a) : leafDelta a < 1 := by
  rw [leafDelta_def]
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have ha2 : 0 < a - 2 := by linarith
  have hA_nonneg : 0 ≤ (a - 1) * Real.sqrt ((a - 1) / a) := by positivity
  have hB_pos : 0 < (a - 2) * Real.sqrt ((a - 2) / (a - 1)) := by positivity
  suffices h : (a - 1) * Real.sqrt ((a - 1) / a) <
      (a - 2) * Real.sqrt ((a - 2) / (a - 1)) + 1 by linarith
  have hAsq : ((a - 1) * Real.sqrt ((a - 1) / a)) ^ 2 = (a - 1) ^ 3 / a := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg ha1.le ha0.le)]
    ring
  have hBsq : ((a - 2) * Real.sqrt ((a - 2) / (a - 1))) ^ 2 = (a - 2) ^ 3 / (a - 1) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg ha2.le ha1.le)]
    ring
  have hdiff : (a - 1) ^ 3 / a - (a - 2) ^ 3 / (a - 1) - 1 =
      2 * a - 5 + 1 / (a * (a - 1)) := by
    field_simp [ha0.ne', ha1.ne']
    ring
  have hmid_pos : 0 < 2 * a - 5 + 1 / (a * (a - 1)) := by
    have : 0 < 1 / (a * (a - 1)) := by positivity
    linarith
  have h1_le : 1 / (a * (a - 1)) ≤ 1 / (3 * (a - 1)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith only [ha, ha1])
  have hpoly : (2 * a - 5 + 1 / (3 * (a - 1))) ^ 2 < 4 * ((a - 2) ^ 3 / (a - 1)) := by
    have hrew : 2 * a - 5 + 1 / (3 * (a - 1)) =
        (6 * a ^ 2 - 21 * a + 16) / (3 * (a - 1)) := by
      field_simp [ha1.ne']
      ring
    rw [hrew, div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) ha1]
    have hsq3 : 0 ≤ (a - 3) ^ 2 := sq_nonneg (a - 3)
    nlinarith only [ha, hsq3]
  have hsq_lt : ((a - 1) * Real.sqrt ((a - 1) / a)) ^ 2 <
      ((a - 2) * Real.sqrt ((a - 2) / (a - 1)) + 1) ^ 2 := by
    rw [hAsq]
    have hstep : (2 * a - 5 + 1 / (a * (a - 1))) ^ 2 <
        4 * ((a - 2) * Real.sqrt ((a - 2) / (a - 1))) ^ 2 := by
      rw [hBsq]
      nlinarith only [hmid_pos, h1_le, hpoly]
    rw [← hdiff] at hstep
    nlinarith only [hBsq, hB_pos, hstep]
  nlinarith only [hA_nonneg, hB_pos, hsq_lt]

/-! ### Section 2 Lemma 2: Monotonicity and bounds of `edgeShift` -/

/-- When $b = 2$ and $a \ge 2$, the neighbor-degree shift $q_2(a)$ vanishes identically. -/
theorem edgeShift_eq_zero_of_eq_two {a : ℝ} (ha : 2 ≤ a) : edgeShift 2 a = 0 := by
  rw [edgeShift_def]
  have ha0 : a ≠ 0 := by linarith
  have ha1 : a - 1 ≠ 0 := by linarith
  have h1 : (a + 2 - 2) / (a * 2) = 1 / 2 := by field_simp [ha0]; ring
  have h2 : (a + 2 - 3) / ((a - 1) * 2) = 1 / 2 := by field_simp [ha1]; ring
  rw [h1, h2, sub_self]

/-- For $a \ge 3$ and $b \ge 2$, the neighbor-degree shift satisfies $q_b(a) \le 0$. -/
theorem edgeShift_nonpos {a b : ℝ} (ha : 3 ≤ a) (hb : 2 ≤ b) : edgeShift b a ≤ 0 := by
  rw [edgeShift_def, sub_nonpos]
  apply Real.sqrt_le_sqrt
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hb0 : 0 < b := by linarith
  rw [div_le_div_iff₀ (mul_pos ha0 hb0) (mul_pos ha1 hb0)]
  nlinarith only [ha, hb]

private lemma hasDerivAt_edgeShift {b x : ℝ} (hb : 2 < b) (hx : 2 < x) :
    HasDerivAt (edgeShift b)
      ((b - 2) / (2 * b) *
        (1 / ((x - 1) ^ 2 * Real.sqrt ((x - 1 + b - 2) / ((x - 1) * b))) -
         1 / (x ^ 2 * Real.sqrt ((x + b - 2) / (x * b))))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hb0 : b ≠ 0 := by linarith
  have hq1 : 0 < (x + b - 2) / (x * b) := div_pos (by linarith) (by positivity)
  have hq2 : 0 < (x - 1 + b - 2) / ((x - 1) * b) := div_pos (by linarith) (by positivity)
  have hu1 : HasDerivAt (fun t : ℝ ↦ (t + b - 2) / (t * b)) (-(b - 2) / (b * x ^ 2)) x := by
    have h := HasDerivAt.div (((hasDerivAt_id x).add_const b).sub_const 2)
      ((hasDerivAt_id x).mul_const b) (by simp [hx0, hb0])
    convert h using 1
    · ext t; simp [Pi.div_apply]
    · simp only [id_eq]
      field_simp [hx0, hb0]
      ring
  have hu2 : HasDerivAt (fun t : ℝ ↦ (t + b - 3) / ((t - 1) * b))
      (-(b - 2) / (b * (x - 1) ^ 2)) x := by
    have h := HasDerivAt.div (((hasDerivAt_id x).add_const b).sub_const 3)
      (((hasDerivAt_id x).sub_const 1).mul_const b) (by simp [hxm1.ne', hb0])
    convert h using 1
    · ext t; simp [Pi.div_apply]
    · simp only [id_eq]
      field_simp [hxm1.ne', hb0]
      ring
  have hq2' : (x + b - 3) / ((x - 1) * b) ≠ 0 := by
    have hrew : (x + b - 3) / ((x - 1) * b) = (x - 1 + b - 2) / ((x - 1) * b) := by ring
    rw [hrew]
    exact hq2.ne'
  have hs1 := hu1.sqrt hq1.ne'
  have hs2 := hu2.sqrt hq2'
  have hsub := HasDerivAt.sub hs1 hs2
  convert hsub using 1
  · ext t; rfl
  · have hrew : (x + b - 3) / ((x - 1) * b) = (x - 1 + b - 2) / ((x - 1) * b) := by ring
    rw [hrew]
    have hs1_ne : Real.sqrt ((x + b - 2) / (x * b)) ≠ 0 := (Real.sqrt_pos.mpr hq1).ne'
    have hs2_ne : Real.sqrt ((x - 1 + b - 2) / ((x - 1) * b)) ≠ 0 := (Real.sqrt_pos.mpr hq2).ne'
    field_simp [hx0, hxm1.ne', hb0, hs1_ne, hs2_ne]
    ring

/-- Lemma 2 (`\label{lem2}`, corrected monotonicity direction): for $b > 2$, $a \mapsto q_b(a)$ is
strictly increasing on $[3, \infty)$. -/
theorem lem2_strictMonoOn {b : ℝ} (hb : 2 < b) : StrictMonoOn (edgeShift b) (Set.Ici 3) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 3) ?_ ?_
  · intro x hx
    rw [Set.mem_Ici] at hx
    exact (hasDerivAt_edgeShift hb (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hasDerivAt_edgeShift hb (by linarith)).deriv]
    have hb0 : 0 < b := by linarith
    have hx0 : 0 < x := by linarith
    have hxm1 : 0 < x - 1 := by linarith
    have hq1 : 0 < (x + b - 2) / (x * b) := div_pos (by linarith) (by positivity)
    have hq2 : 0 < (x - 1 + b - 2) / ((x - 1) * b) := div_pos (by linarith) (by positivity)
    refine mul_pos (by positivity) (sub_pos.mpr ?_)
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have hlt_sq : ((x - 1) ^ 2 * Real.sqrt ((x - 1 + b - 2) / ((x - 1) * b))) ^ 2 <
        (x ^ 2 * Real.sqrt ((x + b - 2) / (x * b))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq2.le, mul_pow, Real.sq_sqrt hq1.le]
      have h1 : ((x - 1) ^ 2) ^ 2 * ((x - 1 + b - 2) / ((x - 1) * b)) =
          (x - 1) ^ 3 * (x + b - 3) / b := by
        field_simp [hxm1.ne', hb0.ne']
        ring
      have h2 : (x ^ 2) ^ 2 * ((x + b - 2) / (x * b)) = x ^ 3 * (x + b - 2) / b := by
        field_simp [hx0.ne', hb0.ne']
      rw [h1, h2, div_lt_div_iff₀ hb0 hb0]
      have hid : x ^ 3 * (x + b - 2) - (x - 1) ^ 3 * (x + b - 3) =
          4 * (x - 2) ^ 2 * (x + 1) + (6 * (x - 3) ^ 2 + 40 * (x - 3) + 49) +
            (b - 2) * (3 * (x - 1) ^ 2 + 3 * (x - 1) + 1) := by ring
      have hpos_diff : 0 < x ^ 3 * (x + b - 2) - (x - 1) ^ 3 * (x + b - 3) := by
        rw [hid]
        have hx2 : 0 ≤ (x - 2) ^ 2 := sq_nonneg (x - 2)
        have hx3 : 0 ≤ (x - 3) ^ 2 := sq_nonneg (x - 3)
        have hxm1_sq : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
        have hb2 : 0 < b - 2 := by linarith
        have hlin : 0 < x - 3 := by linarith
        have hx1 : 0 < x + 1 := by linarith
        positivity
      nlinarith only [hb0, hpos_diff]
    have hnn1 : 0 ≤ (x - 1) ^ 2 * Real.sqrt ((x - 1 + b - 2) / ((x - 1) * b)) := by positivity
    have hnn2 : 0 ≤ x ^ 2 * Real.sqrt ((x + b - 2) / (x * b)) := by positivity
    nlinarith only [hlt_sq, hnn1, hnn2]

/-- Monotone form of Lemma 2: for $b \ge 2$, $a \mapsto q_b(a)$ is nondecreasing on
$[3, \infty)$. -/
theorem lem2_monotoneOn {b : ℝ} (hb : 2 ≤ b) : MonotoneOn (edgeShift b) (Set.Ici 3) := by
  rcases eq_or_lt_of_le hb with rfl | hlt
  · intro x hx y hy _
    rw [Set.mem_Ici] at hx hy
    rw [edgeShift_eq_zero_of_eq_two (by linarith), edgeShift_eq_zero_of_eq_two (by linarith)]
  · exact (lem2_strictMonoOn hlt).monotoneOn

/-- Lower bound $q_b(3) \le q_b(a)$ for $a \ge 3$ and $b \ge 2$. -/
theorem edgeShift_ge_three {a b : ℝ} (ha : 3 ≤ a) (hb : 2 ≤ b) :
    edgeShift b 3 ≤ edgeShift b a :=
  lem2_monotoneOn hb (by simp) ha ha

/-- Asymptotic lower bound $1/\sqrt{3} - 1/\sqrt{2} < q_b(a)$ for $a \ge 3$ and $b \ge 2$. -/
theorem edgeShift_gt_limit {a b : ℝ} (ha : 3 ≤ a) (hb : 2 ≤ b) :
    1 / Real.sqrt 3 - 1 / Real.sqrt 2 < edgeShift b a := by
  have hge := edgeShift_ge_three ha hb
  have hb0 : 0 < b := by linarith
  have heval : edgeShift b 3 = Real.sqrt ((b + 1) / (3 * b)) - 1 / Real.sqrt 2 := by
    rw [edgeShift_def]
    have h1 : (3 + b - 2) / (3 * b) = (b + 1) / (3 * b) := by ring
    have h2 : (3 + b - 3) / ((3 - 1) * b) = 1 / 2 := by field_simp [hb0.ne']; ring
    rw [h1, h2, Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]
  have hlt : 1 / Real.sqrt 3 < Real.sqrt ((b + 1) / (3 * b)) := by
    have h3 : 1 / Real.sqrt 3 = Real.sqrt (1 / 3) := by
      rw [Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]
    rw [h3]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

/-- Lower bound $1/\sqrt{5} - 1/2 < q_b(a)$ for $a \ge 5$ and $b \ge 2$. -/
theorem edgeShift_gt_of_five_le {a b : ℝ} (ha : 5 ≤ a) (hb : 2 ≤ b) :
    1 / Real.sqrt 5 - 1 / 2 < edgeShift b a := by
  have hge : edgeShift b 5 ≤ edgeShift b a :=
    lem2_monotoneOn hb (by rw [Set.mem_Ici]; norm_num) (by rw [Set.mem_Ici]; linarith) ha
  have hb0 : 0 < b := by linarith
  have heval : edgeShift b 5 = Real.sqrt ((b + 3) / (5 * b)) - Real.sqrt ((b + 2) / (4 * b)) := by
    rw [edgeShift_def]
    have h1 : (5 + b - 2) / (5 * b) = (b + 3) / (5 * b) := by ring
    have h2 : (5 + b - 3) / ((5 - 1) * b) = (b + 2) / (4 * b) := by ring
    rw [h1, h2]
  have h1 : 1 / Real.sqrt 5 < Real.sqrt ((b + 3) / (5 * b)) := by
    have h5 : 1 / Real.sqrt 5 = Real.sqrt (1 / 5) := by
      rw [Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]
    rw [h5]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h2 : 1 / 2 < Real.sqrt ((b + 2) / (4 * b)) := by
    have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    rw [hhalf]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hsum_pos : 0 < Real.sqrt ((b + 3) / (5 * b)) + Real.sqrt ((b + 2) / (4 * b)) := by
    positivity
  have hrat : edgeShift b 5 =
      -(b - 2) / (20 * b * (Real.sqrt ((b + 3) / (5 * b)) + Real.sqrt ((b + 2) / (4 * b)))) := by
    rw [heval, sqrt_sub_sqrt_eq (by positivity) (by positivity) hsum_pos.ne']
    have hnum : (b + 3) / (5 * b) - (b + 2) / (4 * b) = -(b - 2) / (20 * b) := by
      field_simp [hb0.ne']
      ring
    rw [hnum, div_div]
  have hid : 1 / Real.sqrt 5 - 1 / 2 = -(1 / (20 * (1 / Real.sqrt 5 + 1 / 2))) := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs5_ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hden_ne : 20 * (1 / Real.sqrt 5 + 1 / 2) ≠ 0 := by positivity
    field_simp [hs5_ne, hden_ne]
    nlinarith only [hs5]
  have hbound :
      -(1 / (20 * (1 / Real.sqrt 5 + 1 / 2))) <
      -(b - 2) / (20 * b * (Real.sqrt ((b + 3) / (5 * b)) + Real.sqrt ((b + 2) / (4 * b)))) := by
    rw [neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hb2 : 0 ≤ b - 2 := by linarith
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hden_lt : 20 * b * (1 / Real.sqrt 5 + 1 / 2) <
        20 * b * (Real.sqrt ((b + 3) / (5 * b)) + Real.sqrt ((b + 2) / (4 * b))) := by
      nlinarith only [hb0, h1, h2]
    have hnum_le : (b - 2) * (20 * (1 / Real.sqrt 5 + 1 / 2)) ≤
        b * (20 * (1 / Real.sqrt 5 + 1 / 2)) := by
      have hc : 0 < 20 * (1 / Real.sqrt 5 + 1 / 2) := by positivity
      nlinarith only [hb, hc]
    nlinarith only [hb2, hden_lt, hnum_le]
  linarith

/-! ### Section 2 Lemma 3: Bounds on $\Xi(a, b)$ -/

/-- Lemma 3 (`\label{lem3}`): $\Xi(a, b) > \frac{\sqrt{5}}{2\sqrt{2}}$ for $a \ge 3$
and $b \ge 2$. -/
theorem lem3_gt {a b : ℝ} (ha : 3 ≤ a) (hb : 2 ≤ b) :
    Real.sqrt 5 / (2 * Real.sqrt 2) < xiFunc a b := by
  have hm := leafDelta_ge_three ha
  have hq := edgeShift_gt_limit ha hb
  have hm3 : leafDelta 3 = 2 * Real.sqrt (2 / 3) - 1 / Real.sqrt 2 := by
    rw [leafDelta_def]
    have h1 : (3 - 1 : ℝ) = 2 := by norm_num
    have h2 : (3 - 2 : ℝ) = 1 := by norm_num
    rw [h1, h2, one_mul, Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]
  have hs2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := rat_lt_sqrt (by norm_num) (by norm_num)
  have hs3_hi : Real.sqrt 3 < 1733 / 1000 :=
    sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have hs5_hi : Real.sqrt 5 < 2237 / 1000 :=
    sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have hs23_lo : (816 / 1000 : ℝ) < Real.sqrt (2 / 3) := rat_lt_sqrt (by norm_num) (by norm_num)
  have h1_inv2 := inv_sqrt_lt_of_gt (by norm_num) hs2_lo
  have h1_inv3 := inv_sqrt_gt_of_lt (by norm_num) hs3_hi
  norm_num at h1_inv2 h1_inv3
  have hrhs : Real.sqrt 5 / (2 * Real.sqrt 2) < 2237 / 2828 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hs2_lo, hs5_hi]
  rw [xiFunc_def]
  simp only [one_div] at hq hm3
  linarith

/-- Upper bound $\Xi(a, b) < 1$ for $a \ge 3$ and $b \ge 2$. -/
theorem lem3_lt_one {a b : ℝ} (ha : 3 ≤ a) (hb : 2 ≤ b) : xiFunc a b < 1 := by
  rw [xiFunc_def]
  linarith [leafDelta_lt_one ha, edgeShift_nonpos ha hb]

/-! ### Section 2 Lemma 5: Monotonicity and bounds of `maxStepOne` -/

private noncomputable def stepOneAux (u : ℝ) : ℝ :=
  Real.sqrt u * Real.sqrt (u - 1) - Real.sqrt (u + 1) * Real.sqrt u

private lemma stepOneAux_eq_neg_two_div {u : ℝ} (hu : 1 ≤ u) :
    stepOneAux u = -2 / (Real.sqrt (1 - 1 / u) + Real.sqrt (1 + 1 / u)) := by
  have hu0 : 0 < u := by linarith
  have hsum_pos : 0 < Real.sqrt (u - 1) + Real.sqrt (u + 1) := by positivity
  have hsub := sqrt_sub_sqrt_eq (by linarith : 0 ≤ u - 1) (by linarith : 0 ≤ u + 1) hsum_pos.ne'
  have h1 : stepOneAux u = Real.sqrt u * (Real.sqrt (u - 1) - Real.sqrt (u + 1)) := by
    unfold stepOneAux; ring
  rw [h1, hsub]
  have hs_u : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
  have h_um1 : Real.sqrt (u - 1) = Real.sqrt u * Real.sqrt (1 - 1 / u) := by
    rw [← Real.sqrt_mul hu0.le]
    congr 1
    field_simp [hu0.ne']
  have h_up1 : Real.sqrt (u + 1) = Real.sqrt u * Real.sqrt (1 + 1 / u) := by
    rw [← Real.sqrt_mul hu0.le]
    congr 1
    field_simp [hu0.ne']
  rw [h_um1, h_up1]
  have hden : Real.sqrt (1 - 1 / u) + Real.sqrt (1 + 1 / u) ≠ 0 := by positivity
  field_simp [hs_u, hden]
  ring

private lemma strictMonoOn_stepOneAux : StrictMonoOn stepOneAux (Set.Ici 1) := by
  intro u hu v hv huv
  rw [Set.mem_Ici] at hu hv
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  rw [stepOneAux_eq_neg_two_div hu, stepOneAux_eq_neg_two_div hv]
  have hDu_pos : 0 < Real.sqrt (1 - 1 / u) + Real.sqrt (1 + 1 / u) := by positivity
  have hDv_pos : 0 < Real.sqrt (1 - 1 / v) + Real.sqrt (1 + 1 / v) := by positivity
  rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ hDv_pos hDu_pos, two_mul, two_mul]
  suffices hsq : (Real.sqrt (1 - 1 / u) + Real.sqrt (1 + 1 / u)) ^ 2 <
      (Real.sqrt (1 - 1 / v) + Real.sqrt (1 + 1 / v)) ^ 2 by
    nlinarith only [hDu_pos, hDv_pos, hsq]
  have h_um : 0 ≤ 1 - 1 / u := by rw [sub_nonneg, div_le_one hu0]; exact hu
  have h_up : 0 ≤ 1 + 1 / u := by positivity
  have h_vm : 0 ≤ 1 - 1 / v := by rw [sub_nonneg, div_le_one hv0]; exact hv
  have h_vp : 0 ≤ 1 + 1 / v := by positivity
  rw [add_sq, Real.sq_sqrt h_um, Real.sq_sqrt h_up, mul_assoc, ← Real.sqrt_mul h_um,
    add_sq, Real.sq_sqrt h_vm, Real.sq_sqrt h_vp, mul_assoc, ← Real.sqrt_mul h_vm]
  have hprod_lt : (1 - 1 / u) * (1 + 1 / u) < (1 - 1 / v) * (1 + 1 / v) := by
    have h1 : (1 - 1 / u) * (1 + 1 / u) = 1 - 1 / u ^ 2 := by
      field_simp [hu0.ne']; ring
    have h2 : (1 - 1 / v) * (1 + 1 / v) = 1 - 1 / v ^ 2 := by
      field_simp [hv0.ne']; ring
    rw [h1, h2, sub_lt_sub_iff_left]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith only [hu0, huv])
  have hrt := Real.sqrt_lt_sqrt (mul_nonneg h_um h_up) hprod_lt
  linarith

/-- Lemma 5 (`\label{lem5}`): for fixed $b$, $a \mapsto p_b(a)$ is strictly increasing on
$[\max(3, b + 1), \infty)$. -/
theorem lem5_strictMonoOn (b : ℝ) :
    StrictMonoOn (fun x ↦ maxStepOne x b) (Set.Ici (max 3 (b + 1))) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have hx1 : 1 ≤ x - b := by linarith [le_of_max_le_right hx]
  have hy1 : 1 ≤ y - b := by linarith [le_of_max_le_right hy]
  exact strictMonoOn_stepOneAux hx1 hy1 (by linarith)

/-- Bounds $-\sqrt{2} \le p_b(a) < -1$ whenever $a - b \ge 1$. -/
theorem lem5_bounds {a b : ℝ} (hab : 1 ≤ a - b) :
    -Real.sqrt 2 ≤ maxStepOne a b ∧ maxStepOne a b < -1 := by
  constructor
  · have h1 : stepOneAux 1 ≤ stepOneAux (a - b) :=
      strictMonoOn_stepOneAux.monotoneOn (by simp) hab hab
    have heval : stepOneAux 1 = -Real.sqrt 2 := by
      unfold stepOneAux
      norm_num
    rw [heval] at h1
    exact h1
  · have ha0 : 0 < a - b := by linarith
    have heq : maxStepOne a b = stepOneAux (a - b) := rfl
    rw [heq, stepOneAux_eq_neg_two_div hab, neg_div, neg_lt_neg_iff,
      one_lt_div (by positivity)]
    have h_m : 0 ≤ 1 - 1 / (a - b) := by rw [sub_nonneg, div_le_one ha0]; exact hab
    have h_p : 0 ≤ 1 + 1 / (a - b) := by positivity
    have hnn : 0 ≤ Real.sqrt (1 - 1 / (a - b)) + Real.sqrt (1 + 1 / (a - b)) := by positivity
    suffices hsq : (Real.sqrt (1 - 1 / (a - b)) + Real.sqrt (1 + 1 / (a - b))) ^ 2 < 4 by
      nlinarith only [hnn, hsq]
    rw [add_sq, Real.sq_sqrt h_m, Real.sq_sqrt h_p, mul_assoc, ← Real.sqrt_mul h_m]
    have hrt : Real.sqrt ((1 - 1 / (a - b)) * (1 + 1 / (a - b))) < 1 := by
      apply sqrt_lt_rat (mul_nonneg h_m h_p) zero_le_one
      have hdiff : (1 - 1 / (a - b)) * (1 + 1 / (a - b)) = 1 - 1 / (a - b) ^ 2 := by
        field_simp [ha0.ne']; ring
      rw [hdiff]
      have hpos_inv : 0 < 1 / (a - b) ^ 2 := by positivity
      linarith
    have hsum2 : 1 - 1 / (a - b) + (1 + 1 / (a - b)) = 2 := by ring
    linarith

/-- Negativity $p_b(a) < 0$ whenever $a - b \ge 1$. -/
theorem lem5_neg {a b : ℝ} (hab : 1 ≤ a - b) : maxStepOne a b < 0 :=
  (lem5_bounds hab).2.trans (by norm_num)

/-- Integer-order corollary of Lemma 5 for $n \ge 3$ and $b \le \lceil 2n / 3 \rceil$. -/
theorem lem5_bounds_of_nat {n : ℕ} {b : ℝ} (hn : 3 ≤ n) (hb : b ≤ ⌈(2 * (n : ℝ)) / 3⌉) :
    -Real.sqrt 2 ≤ maxStepOne n b ∧ maxStepOne n b < -1 := by
  apply lem5_bounds
  have hceil : (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) ≤ (n : ℝ) - 1 := by
    exact_mod_cast (show ⌈(2 * (n : ℝ)) / 3⌉ ≤ (n : ℤ) - 1 by
      rw [Int.ceil_le]
      push_cast
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith)
  linarith

/-! ### Section 2 Lemma 6: Monotonicity and bounds of `maxStepTwo` -/

private noncomputable def stepTwoAux (u : ℝ) : ℝ :=
  Real.sqrt (u - 1) * Real.sqrt (u - 2) - Real.sqrt (u + 1) * Real.sqrt u

private lemma hasDerivAt_stepTwoAux {u : ℝ} (hu : 2 < u) :
    HasDerivAt stepTwoAux
      ((2 * u - 3) / (2 * Real.sqrt (u - 1) * Real.sqrt (u - 2)) -
       (2 * u + 1) / (2 * Real.sqrt (u + 1) * Real.sqrt u)) u := by
  have hu1 : 0 < u - 1 := by linarith
  have hu2 : 0 < u - 2 := by linarith
  have hup1 : 0 < u + 1 := by linarith
  have hu0 : 0 < u := by linarith
  have h1 := HasDerivAt.mul (((hasDerivAt_id u).sub_const 1).sqrt hu1.ne')
    (((hasDerivAt_id u).sub_const 2).sqrt hu2.ne')
  have h2 := HasDerivAt.mul (((hasDerivAt_id u).add_const 1).sqrt hup1.ne')
    ((hasDerivAt_id u).sqrt hu0.ne')
  have hsub := HasDerivAt.sub h1 h2
  convert hsub using 1
  · ext t; simp [stepTwoAux, Pi.mul_apply, Pi.sub_apply]
  · simp only [id_eq]
    have hs1 : Real.sqrt (u - 1) ^ 2 = u - 1 := Real.sq_sqrt hu1.le
    have hs2 : Real.sqrt (u - 2) ^ 2 = u - 2 := Real.sq_sqrt hu2.le
    have hsp1 : Real.sqrt (u + 1) ^ 2 = u + 1 := Real.sq_sqrt hup1.le
    have hs0 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
    have hs1_ne : Real.sqrt (u - 1) ≠ 0 := (Real.sqrt_pos.mpr hu1).ne'
    have hs2_ne : Real.sqrt (u - 2) ≠ 0 := (Real.sqrt_pos.mpr hu2).ne'
    have hsp1_ne : Real.sqrt (u + 1) ≠ 0 := (Real.sqrt_pos.mpr hup1).ne'
    have hs0_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
    field_simp [hs1_ne, hs2_ne, hsp1_ne, hs0_ne]
    rw [hs1, hs2, hsp1, hs0]
    ring

private lemma strictMonoOn_stepTwoAux : StrictMonoOn stepTwoAux (Set.Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 2) ?_ ?_
  · intro u hu
    unfold stepTwoAux
    exact ((continuousAt_id.sub continuousAt_const).sqrt.mul
      (continuousAt_id.sub continuousAt_const).sqrt).sub
      ((continuousAt_id.add continuousAt_const).sqrt.mul
        continuousAt_id.sqrt) |>.continuousWithinAt
  · intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    rw [(hasDerivAt_stepTwoAux hu).deriv, sub_pos]
    have hu1 : 0 < u - 1 := by linarith
    have hu2 : 0 < u - 2 := by linarith
    have hup1 : 0 < u + 1 := by linarith
    have hu0 : 0 < u := by linarith
    have hden1 : 0 < 2 * Real.sqrt (u - 1) * Real.sqrt (u - 2) := by positivity
    have hden2 : 0 < 2 * Real.sqrt (u + 1) * Real.sqrt u := by positivity
    rw [div_lt_div_iff₀ hden2 hden1]
    have hposL : 0 ≤ (2 * u + 1) * (2 * Real.sqrt (u - 1) * Real.sqrt (u - 2)) := by positivity
    have hposR : 0 ≤ (2 * u - 3) * (2 * Real.sqrt (u + 1) * Real.sqrt u) :=
      mul_nonneg (by linarith) (by positivity)
    suffices hsq : ((2 * u + 1) * (2 * Real.sqrt (u - 1) * Real.sqrt (u - 2))) ^ 2 <
        ((2 * u - 3) * (2 * Real.sqrt (u + 1) * Real.sqrt u)) ^ 2 by
      nlinarith only [hposL, hposR, hsq]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hu1.le, Real.sq_sqrt hu2.le,
      mul_pow, mul_pow, mul_pow, Real.sq_sqrt hup1.le, Real.sq_sqrt hu0.le]
    have hsqu : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith only [hu, hsqu]

/-- Lemma 6 (`\label{lem6}`): for fixed $b$, $a \mapsto m_b(a)$ is strictly increasing on
$[b + 2, \infty)$. -/
theorem lem6_strictMonoOn (b : ℝ) :
    StrictMonoOn (fun x ↦ maxStepTwo x b) (Set.Ici (b + 2)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have hx2 : 2 ≤ x - b := by linarith
  have hy2 : 2 ≤ y - b := by linarith
  exact strictMonoOn_stepTwoAux hx2 hy2 (by linarith)

/-- Bounds $-\sqrt{6} \le m_b(a) < -2$ whenever $a - b \ge 2$. -/
theorem lem6_bounds {a b : ℝ} (hab : 2 ≤ a - b) :
    -Real.sqrt 6 ≤ maxStepTwo a b ∧ maxStepTwo a b < -2 := by
  constructor
  · have h1 : stepTwoAux 2 ≤ stepTwoAux (a - b) :=
      strictMonoOn_stepTwoAux.monotoneOn (by simp) hab hab
    have heval : stepTwoAux 2 = -Real.sqrt 6 := by
      unfold stepTwoAux
      have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
        rw [← Real.sqrt_mul (by norm_num)]
        norm_num
      norm_num [h6]
    rw [heval] at h1
    exact h1
  · set u := a - b
    have hu1 : 0 < u - 1 := by linarith
    have hu2 : 0 ≤ u - 2 := by linarith
    have hup1 : 0 < u + 1 := by linarith
    have hu0 : 0 < u := by linarith
    have heq : maxStepTwo a b =
        Real.sqrt (u - 1) * Real.sqrt (u - 2) - Real.sqrt (u + 1) * Real.sqrt u := rfl
    rw [heq]
    suffices hlt : Real.sqrt (u - 1) * Real.sqrt (u - 2) + 2 <
        Real.sqrt (u + 1) * Real.sqrt u by linarith
    have hsum_pos : 0 < Real.sqrt (u - 1) * Real.sqrt (u - 2) + 2 +
        Real.sqrt (u + 1) * Real.sqrt u := by positivity
    suffices hsq : (Real.sqrt (u - 1) * Real.sqrt (u - 2) + 2) ^ 2 <
        (Real.sqrt (u + 1) * Real.sqrt u) ^ 2 by nlinarith only [hsum_pos, hsq]
    rw [add_sq, mul_pow, Real.sq_sqrt hu1.le, Real.sq_sqrt hu2,
      mul_pow, Real.sq_sqrt hup1.le, Real.sq_sqrt hu0.le]
    have hprod_le : 2 * (Real.sqrt (u - 1) * Real.sqrt (u - 2)) < 2 * u - 3 := by
      have hposP : 0 ≤ 2 * (Real.sqrt (u - 1) * Real.sqrt (u - 2)) := by positivity
      suffices hsq2 : (2 * (Real.sqrt (u - 1) * Real.sqrt (u - 2))) ^ 2 < (2 * u - 3) ^ 2 by
        nlinarith only [hab, hposP, hsq2]
      rw [mul_pow, mul_pow, Real.sq_sqrt hu1.le, Real.sq_sqrt hu2]
      nlinarith only [hab]
    nlinarith only [hab, hprod_le]

/-- Negativity $m_b(a) < 0$ whenever $a - b \ge 2$. -/
theorem lem6_neg {a b : ℝ} (hab : 2 ≤ a - b) : maxStepTwo a b < 0 :=
  (lem6_bounds hab).2.trans (by norm_num)

/-- Integer-order corollary of Lemma 6 for $n \ge 6$ and $b \le \lceil 2n / 3 \rceil$. -/
theorem lem6_bounds_of_nat {n : ℕ} {b : ℝ} (hn : 6 ≤ n) (hb : b ≤ ⌈(2 * (n : ℝ)) / 3⌉) :
    -Real.sqrt 6 ≤ maxStepTwo n b ∧ maxStepTwo n b < -2 := by
  apply lem6_bounds
  have hceil : (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) ≤ (n : ℝ) - 2 := by
    have h1 : ⌈(2 * (n : ℝ)) / 3⌉ ≤ (n : ℤ) - 2 := by
      rw [Int.ceil_le]
      push_cast
      have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact_mod_cast h1
  linarith

end Papers.arxiv_2411_11850
