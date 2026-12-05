module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu, "On
   the trajectories of a particle in a translation invariant involutive field",
   arXiv:2403.14894, https://arxiv.org/abs/2403.14894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_14894.Orbits

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics of $K$-Cycle Step Lengths and Average Path Length

This module formalizes the exact finite-grid sums and asymptotic estimates for $K$-generated
cycles from Sections 3.4 and 3.5 and Theorem `\label{TheoremK}` part (2) of Cristian Cobeli and
Alexandru Zaharescu, *On the trajectories of a particle in a translation invariant involutive
field* (`TrajectoriesArXiv.tex`, `arXiv:2403.14894`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_14894.lengthK`, `Papers.arxiv_2403_14894.lengthK_eq_cycle_edge_sum`,
  `Papers.arxiv_2403_14894.lengthK_eq_cycle_euclidean_sum`:
  total length of the six axis-aligned edges of a $K$-cycle and its identification with both
  taxicab and Euclidean edge-length sums along the alternating trajectory.
- `Papers.arxiv_2403_14894.sumSqSteps`, `Papers.arxiv_2403_14894.sumSqSteps_eq`,
  `Papers.arxiv_2403_14894.sum_sumSqSteps_inner`,
  `Papers.arxiv_2403_14894.sum_sumSqSteps_double`:
  sum of squares of the six step lengths and its exact single and double sums over $[-T, T]^2$.
- `Papers.arxiv_2403_14894.avgStepL2`, `Papers.arxiv_2403_14894.avgStepL2_eq`,
  `Papers.arxiv_2403_14894.avgStepL2_isBigO`, `Papers.arxiv_2403_14894.six_avgStepL2_isBigO`,
  `Papers.arxiv_2403_14894.seventeen_div_three_lt_twelve_div_sqrt_three`:
  the $\ell^2$ average step length $A_{\mathrm{step}}(T) = \frac{2}{\sqrt{3}} T + O(1)$ and the
  strict comparison $\frac{17}{3} < \frac{12}{\sqrt{3}}$.
- `Papers.arxiv_2403_14894.avgPathLen`, `Papers.arxiv_2403_14894.sum_lengthK_double`,
  `Papers.arxiv_2403_14894.sum_abs_add_double`,
  `Papers.arxiv_2403_14894.sum_abs_two_mul_sub_double_even`,
  `Papers.arxiv_2403_14894.sum_abs_two_mul_sub_double_odd`,
  `Papers.arxiv_2403_14894.avgPathLen_sub_bound`,
  `Papers.arxiv_2403_14894.theoremK_two_asymptotic`:
  exact discrete double-sum evaluation and the asymptotic
  $A_{\mathrm{path}}(T) = \frac{17}{3} T + O(1)$.
- `Papers.arxiv_2403_14894.section35_integral_eval`:
  exact evaluation of the three iterated integrals from Section 3.5 yielding $\frac{17}{3} T$.

## Source correspondence

* `TrajectoriesArXiv.tex` (`arXiv:2403.14894`):
  * `\label{eqLengthPath}` and Section 3.4: `lengthK`, `sumSqSteps`, `sumSqSteps_eq`,
    `sum_sumSqSteps_inner`, `sum_sumSqSteps_double`, `avgStepL2`, `avgStepL2_eq`,
    `avgStepL2_isBigO`.
  * Section 3.5 and `\label{TheoremK}` part (2): `avgPathLen`, `sum_lengthK_double`,
    `avgPathLen_sub_bound`, `theoremK_two_asymptotic`, `section35_integral_eval`,
    `six_avgStepL2_isBigO`, `seventeen_div_three_lt_twelve_div_sqrt_three`.

## Formalization notes

* In Section 3.5 (`TrajectoriesArXiv.tex:1288-1291`), the displayed pointwise identity
  $\mathrm{length}_K(x, y) = 4|2x - y - 1| + 2|x + y - 2|$ does not hold for all $(x, y)$,
  because $|x - 2y + 1|$ need not equal $|2x - y - 1|$. Under the double sum over $[-T, T]^2$,
  however, the coordinate swap $(x, y) \mapsto (y, x)$ equates the two double sums
  (`sum_abs_sub_two_mul_eq`), so `sum_lengthK_double` and the asymptotic
  $A_{\mathrm{path}}(T) = \frac{17}{3} T + O(1)$ hold faithfully.
-/

public section

namespace Papers.arxiv_2403_14894

open scoped BigOperators

section Definitions

/-- Total path length $\mathrm{length}_K(x, y)$ of the six steps of the $K$-cycle starting at
$(x, y)$. -/
def lengthK (x y : ℤ) : ℤ :=
  |2 * x - y - 1| + |x + y - 2| + |x - 2 * y + 1| +
    |2 * x - y - 1| + |x + y - 2| + |x - 2 * y + 1|

/-- Defining formula for `lengthK`. -/
theorem lengthK_def (x y : ℤ) :
    lengthK x y = |2 * x - y - 1| + |x + y - 2| + |x - 2 * y + 1| +
      |2 * x - y - 1| + |x + y - 2| + |x - 2 * y + 1| := by rfl

/-- Compact form `lengthK x y = 2 * |2 * x - y - 1| + 2 * |x + y - 2| + 2 * |x - 2 * y + 1|`. -/
theorem lengthK_eq_two_mul (x y : ℤ) :
    lengthK x y = 2 * |2 * x - y - 1| + 2 * |x + y - 2| + 2 * |x - 2 * y + 1| := by
  rw [lengthK_def]; ring

/-- Taxicab step length between two lattice points `p` and `q`. -/
def gridStepTaxicab (p q : ℤ × ℤ) : ℤ := |q.1 - p.1| + |q.2 - p.2|

/-- Defining formula for `gridStepTaxicab`. -/
theorem gridStepTaxicab_def (p q : ℤ × ℤ) : gridStepTaxicab p q = |q.1 - p.1| + |q.2 - p.2| := by
  rfl

/-- Euclidean step length between two lattice points `p` and `q`. -/
noncomputable def gridStepEuclidean (p q : ℤ × ℤ) : ℝ :=
  Real.sqrt (((q.1 - p.1 : ℤ) : ℝ) ^ 2 + ((q.2 - p.2 : ℤ) : ℝ) ^ 2)

/-- Defining formula for `gridStepEuclidean`. -/
theorem gridStepEuclidean_def (p q : ℤ × ℤ) :
    gridStepEuclidean p q =
      Real.sqrt (((q.1 - p.1 : ℤ) : ℝ) ^ 2 + ((q.2 - p.2 : ℤ) : ℝ) ^ 2) := by rfl

private lemma gridStepEuclidean_eq_of_snd_eq {p q : ℤ × ℤ} (h : q.2 = p.2) :
    gridStepEuclidean p q = (gridStepTaxicab p q : ℝ) := by
  rw [gridStepEuclidean_def, gridStepTaxicab_def, h]
  simp only [sub_self, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, abs_zero, Real.sqrt_sq_eq_abs, Int.cast_abs]

private lemma gridStepEuclidean_eq_of_fst_eq {p q : ℤ × ℤ} (h : q.1 = p.1) :
    gridStepEuclidean p q = (gridStepTaxicab p q : ℝ) := by
  rw [gridStepEuclidean_def, gridStepTaxicab_def, h]
  simp only [sub_self, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, abs_zero, Real.sqrt_sq_eq_abs, Int.cast_abs]

private lemma altIter_k_one (x y : ℤ) : altIter kOp1 kOp2 1 (x, y) = (-x + y + 1, y) := by
  simp [altIter_one, kOp1_apply]

private lemma altIter_k_two (x y : ℤ) : altIter kOp1 kOp2 2 (x, y) = (-x + y + 1, -x + 2) := by
  rw [altIter_succ_odd kOp1 kOp2 (by decide), altIter_k_one, kOp2_apply]
  exact Prod.ext rfl (by ring)

private lemma altIter_k_three (x y : ℤ) : altIter kOp1 kOp2 3 (x, y) = (-y + 2, -x + 2) := by
  rw [altIter_succ_even kOp1 kOp2 (by decide), altIter_k_two, kOp1_apply]
  exact Prod.ext (by ring) rfl

private lemma altIter_k_four (x y : ℤ) : altIter kOp1 kOp2 4 (x, y) = (-y + 2, x - y + 1) := by
  rw [altIter_succ_odd kOp1 kOp2 (by decide), altIter_k_three, kOp2_apply]
  exact Prod.ext rfl (by ring)

private lemma altIter_k_five (x y : ℤ) : altIter kOp1 kOp2 5 (x, y) = (x, x - y + 1) := by
  rw [altIter_succ_even kOp1 kOp2 (by decide), altIter_k_four, kOp1_apply]
  exact Prod.ext (by ring) rfl

private lemma altIter_k_six (x y : ℤ) : altIter kOp1 kOp2 6 (x, y) = (x, y) := by
  rw [altIter_succ_odd kOp1 kOp2 (by decide), altIter_k_five, kOp2_apply]
  exact Prod.ext rfl (by ring)

/-- `lengthK x y` equals the sum of the taxicab edge lengths along the six alternating $K$-steps
from `(x, y)` back to `(x, y)`. -/
theorem lengthK_eq_cycle_edge_sum (x y : ℤ) :
    lengthK x y =
      ∑ i ∈ Finset.range 6,
        gridStepTaxicab (altIter kOp1 kOp2 i (x, y)) (altIter kOp1 kOp2 (i + 1) (x, y)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, altIter_zero, altIter_k_one, altIter_k_two,
    altIter_k_three, altIter_k_four, altIter_k_five, altIter_k_six]
  simp only [gridStepTaxicab_def, sub_self, abs_zero, add_zero, zero_add]
  rw [lengthK_def]
  have h1 : |-x + y + 1 - x| = |2 * x - y - 1| := by rw [← abs_neg]; congr 1; ring
  have h2 : |-x + 2 - y| = |x + y - 2| := by rw [← abs_neg]; congr 1; ring
  have h3 : |-y + 2 - (-x + y + 1)| = |x - 2 * y + 1| := by congr 1; ring
  have h4 : |x - y + 1 - (-x + 2)| = |2 * x - y - 1| := by congr 1; ring
  have h5 : |x - (-y + 2)| = |x + y - 2| := by congr 1; ring
  have h6 : |y - (x - y + 1)| = |x - 2 * y + 1| := by rw [← abs_neg]; congr 1; ring
  rw [h1, h2, h3, h4, h5, h6]

/-- Because every step of a $K$-cycle is horizontal or vertical, `(lengthK x y : ℝ)` equals the
sum of the Euclidean edge lengths along the six alternating $K$-steps. -/
theorem lengthK_eq_cycle_euclidean_sum (x y : ℤ) :
    (lengthK x y : ℝ) =
      ∑ i ∈ Finset.range 6,
        gridStepEuclidean (altIter kOp1 kOp2 i (x, y)) (altIter kOp1 kOp2 (i + 1) (x, y)) := by
  rw [lengthK_eq_cycle_edge_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi6 : i < 6 := Finset.mem_range.mp hi
  interval_cases i
  · exact (gridStepEuclidean_eq_of_snd_eq (by rw [altIter_zero, altIter_k_one])).symm
  · exact (gridStepEuclidean_eq_of_fst_eq (by rw [altIter_k_one, altIter_k_two])).symm
  · exact (gridStepEuclidean_eq_of_snd_eq (by rw [altIter_k_two, altIter_k_three])).symm
  · exact (gridStepEuclidean_eq_of_fst_eq (by rw [altIter_k_three, altIter_k_four])).symm
  · exact (gridStepEuclidean_eq_of_snd_eq (by rw [altIter_k_four, altIter_k_five])).symm
  · exact (gridStepEuclidean_eq_of_fst_eq (by rw [altIter_k_five, altIter_k_six])).symm

/-- Sum of squares $S(x, y)$ of the six step lengths of the $K$-cycle generated by $(x, y)$. -/
def sumSqSteps (x y : ℤ) : ℤ :=
  2 * (2 * x - y - 1) ^ 2 + 2 * (x + y - 2) ^ 2 + 2 * (x - 2 * y + 1) ^ 2

/-- Defining formula for `sumSqSteps`. -/
theorem sumSqSteps_def (x y : ℤ) :
    sumSqSteps x y = 2 * (2 * x - y - 1) ^ 2 + 2 * (x + y - 2) ^ 2 + 2 * (x - 2 * y + 1) ^ 2 := by
  rfl

/-- Simplified quadratic identity $S(x, y) = 12 (x^2 + y^2 - x y - x - y + 1)$. -/
theorem sumSqSteps_eq (x y : ℤ) :
    sumSqSteps x y = 12 * (x ^ 2 + y ^ 2 - x * y - x - y + 1) := by
  rw [sumSqSteps_def]; ring

/-- The $\ell^2$ average step length $A_{\mathrm{step}}(T)$ on the grid $[-T, T]^2$. -/
noncomputable def avgStepL2 (T : ℕ) : ℝ :=
  (1 / (Real.sqrt 6 * (2 * (T : ℝ) + 1))) *
    Real.sqrt (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, (sumSqSteps x y : ℝ))

/-- Defining formula for `avgStepL2`. -/
theorem avgStepL2_def (T : ℕ) :
    avgStepL2 T = (1 / (Real.sqrt 6 * (2 * (T : ℝ) + 1))) *
      Real.sqrt (∑ x ∈ Finset.Icc (-(T : ℤ)) T,
        ∑ y ∈ Finset.Icc (-(T : ℤ)) T, (sumSqSteps x y : ℝ)) := by rfl

/-- The average path length $A_{\mathrm{path}}(T)$ of $K$-cycles generated by points in
$[-T, T]^2$. -/
noncomputable def avgPathLen (T : ℕ) : ℝ :=
  (1 / ((2 * (T : ℝ) + 1) ^ 2)) *
    ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, (lengthK x y : ℝ)

/-- Defining formula for `avgPathLen`. -/
theorem avgPathLen_def (T : ℕ) :
    avgPathLen T = (1 / ((2 * (T : ℝ) + 1) ^ 2)) *
      ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, (lengthK x y : ℝ) := by rfl

end Definitions

section SymmetricGridSums

private lemma sum_Icc_neg_succ (f : ℤ → ℤ) (T : ℕ) :
    ∑ k ∈ Finset.Icc (-((T + 1 : ℕ) : ℤ)) ((T + 1 : ℕ) : ℤ), f k =
      (∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), f k) +
        f (-((T : ℤ) + 1)) + f ((T : ℤ) + 1) := by
  have h1 : (-((T + 1 : ℕ) : ℤ)) = -((T : ℤ) + 1) := by push_cast; ring
  have h2 : ((T + 1 : ℕ) : ℤ) = (T : ℤ) + 1 := by push_cast; ring
  rw [h1, h2, Finset.Icc_succ_succ T T]
  have hdisj :
      Disjoint (Finset.Icc (-(T : ℤ)) (T : ℤ)) ({-((T : ℤ) + 1), (T : ℤ) + 1} : Finset ℤ) := by
    rw [Finset.disjoint_right]
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_Icc]
    rcases ha with rfl | rfl <;> omega
  rw [Finset.sum_union hdisj, Finset.sum_pair (by omega : -((T : ℤ) + 1) ≠ (T : ℤ) + 1)]
  ring

private lemma sum_Icc_const (T : ℕ) (c : ℤ) :
    ∑ _k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), c = (2 * (T : ℤ) + 1) * c := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_Icc_neg_succ, ih]; push_cast; ring

private lemma sum_Icc_id (T : ℕ) :
    ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), k = 0 := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_Icc_neg_succ, ih]; ring

private lemma three_mul_sum_Icc_sq (T : ℕ) :
    3 * ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), k ^ 2 =
      (T : ℤ) * ((T : ℤ) + 1) * (2 * (T : ℤ) + 1) := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_Icc_neg_succ]; push_cast; linarith

private lemma two_mul_sum_Icc_pos (a b : ℤ) (hab : a ≤ b) :
    2 * ∑ k ∈ Finset.Icc a b, k = (b - a + 1) * (a + b) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  subst hn
  induction n with
  | zero => simp; ring
  | succ n ih =>
    have hIcc : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ)) =
        insert (a + (n : ℤ) + 1) (Finset.Icc a (a + (n : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : a + (n : ℤ) + 1 ∉ Finset.Icc a (a + (n : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have ih' := ih (by omega)
    push_cast
    linarith

/-- Exact inner sum of `sumSqSteps x y` over `y ∈ [-T, T]`. -/
theorem sum_sumSqSteps_inner (T : ℕ) (x : ℤ) :
    ∑ y ∈ Finset.Icc (-(T : ℤ)) T, sumSqSteps x y =
      8 * (T : ℤ) ^ 3 + 12 * (2 * (T : ℤ) + 1) * x ^ 2 + 12 * (T : ℤ) ^ 2 -
        12 * (2 * (T : ℤ) + 1) * x + 28 * (T : ℤ) + 12 := by
  have hrewrite :
      ∑ y ∈ Finset.Icc (-(T : ℤ)) T, sumSqSteps x y =
        12 * (∑ _y ∈ Finset.Icc (-(T : ℤ)) T, (x ^ 2 - x + 1)) +
          12 * (∑ y ∈ Finset.Icc (-(T : ℤ)) T, y ^ 2) -
          12 * (x + 1) * (∑ y ∈ Finset.Icc (-(T : ℤ)) T, y) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [sumSqSteps_eq]; ring
  rw [hrewrite, sum_Icc_const, sum_Icc_id]
  linarith [three_mul_sum_Icc_sq T]

/-- Exact double sum of `sumSqSteps x y` over `(x, y) ∈ [-T, T]^2` in factored form. -/
theorem sum_sumSqSteps_double (T : ℕ) :
    ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, sumSqSteps x y =
      4 * (2 * (T : ℤ) + 1) ^ 2 * (2 * (T : ℤ) ^ 2 + 2 * (T : ℤ) + 3) := by
  have hinner :
      ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, sumSqSteps x y =
        (∑ _x ∈ Finset.Icc (-(T : ℤ)) T,
            (8 * (T : ℤ) ^ 3 + 12 * (T : ℤ) ^ 2 + 28 * (T : ℤ) + 12)) +
          12 * (2 * (T : ℤ) + 1) * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, x ^ 2) -
          12 * (2 * (T : ℤ) + 1) * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sum_sumSqSteps_inner]; ring
  rw [hinner, sum_Icc_const, sum_Icc_id]
  have hsq4 :
      12 * (2 * (T : ℤ) + 1) * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, x ^ 2) =
        4 * (2 * (T : ℤ) + 1) * ((T : ℤ) * ((T : ℤ) + 1) * (2 * (T : ℤ) + 1)) := by
    calc
      12 * (2 * (T : ℤ) + 1) * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, x ^ 2)
          = 4 * (2 * (T : ℤ) + 1) * (3 * ∑ x ∈ Finset.Icc (-(T : ℤ)) T, x ^ 2) := by ring
      _ = 4 * (2 * (T : ℤ) + 1) * ((T : ℤ) * ((T : ℤ) + 1) * (2 * (T : ℤ) + 1)) := by
            rw [three_mul_sum_Icc_sq T]
  rw [hsq4]
  ring

/-- Expanded polynomial form of the double sum of `sumSqSteps`. -/
theorem sum_sumSqSteps_double_expanded (T : ℕ) :
    ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, sumSqSteps x y =
      4 * (8 * (T : ℤ) ^ 4 + 16 * (T : ℤ) ^ 3 + 22 * (T : ℤ) ^ 2 + 14 * (T : ℤ) + 3) := by
  rw [sum_sumSqSteps_double]; ring

end SymmetricGridSums

section L2AverageStep

/-- Closed-form expression $A_{\mathrm{step}}(T) = \frac{2}{\sqrt{6}} \sqrt{2 T^2 + 2 T + 3}$. -/
theorem avgStepL2_eq (T : ℕ) :
    avgStepL2 T = (2 / Real.sqrt 6) * Real.sqrt (2 * (T : ℝ) ^ 2 + 2 * (T : ℝ) + 3) := by
  rw [avgStepL2_def]
  have hcast :
      ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, (sumSqSteps x y : ℝ) =
        (2 * (2 * (T : ℝ) + 1)) ^ 2 * (2 * (T : ℝ) ^ 2 + 2 * (T : ℝ) + 3) := by
    have hR : ((∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, sumSqSteps x y : ℤ) :
        ℝ) = ((4 * (2 * (T : ℤ) + 1) ^ 2 * (2 * (T : ℤ) ^ 2 + 2 * (T : ℤ) + 3) : ℤ) : ℝ) := by
      exact_mod_cast sum_sumSqSteps_double T
    push_cast at hR
    rw [hR]; ring
  rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hpos : (2 * (T : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Explicit uniform $O(1)$ error bound
$0 \le A_{\mathrm{step}}(T) - \frac{2}{\sqrt{3}} T \le \sqrt{2}$. -/
theorem avgStepL2_sub_bounds (T : ℕ) :
    0 ≤ avgStepL2 T - (2 / Real.sqrt 3) * (T : ℝ) ∧
      avgStepL2 T - (2 / Real.sqrt 3) * (T : ℝ) ≤ Real.sqrt 2 := by
  rw [avgStepL2_eq]
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlead :
      (2 / Real.sqrt 3) * (T : ℝ) = (2 / Real.sqrt 6) * (Real.sqrt 2 * (T : ℝ)) := by
    rw [h6]; field_simp
  rw [hlead, ← mul_sub]
  have hdiff_nonneg :
      0 ≤ Real.sqrt (2 * (T : ℝ) ^ 2 + 2 * (T : ℝ) + 3) - Real.sqrt 2 * (T : ℝ) := by
    rw [sub_nonneg]
    have hsq_le : (Real.sqrt 2 * (T : ℝ)) ^ 2 ≤ 2 * (T : ℝ) ^ 2 + 2 * (T : ℝ) + 3 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith
    calc
      Real.sqrt 2 * (T : ℝ) = Real.sqrt ((Real.sqrt 2 * (T : ℝ)) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (2 * (T : ℝ) ^ 2 + 2 * (T : ℝ) + 3) := Real.sqrt_le_sqrt hsq_le
  have hdiff_le :
      Real.sqrt (2 * (T : ℝ) ^ 2 + 2 * (T : ℝ) + 3) - Real.sqrt 2 * (T : ℝ) ≤ Real.sqrt 3 := by
    rw [sub_le_iff_le_add]
    have hsq_le :
        2 * (T : ℝ) ^ 2 + 2 * (T : ℝ) + 3 ≤ (Real.sqrt 3 + Real.sqrt 2 * (T : ℝ)) ^ 2 := by
      have h6ge : (2 : ℝ) ≤ Real.sqrt 6 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hprod : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by rw [h6]; ring
      nlinarith
    calc
      Real.sqrt (2 * (T : ℝ) ^ 2 + 2 * (T : ℝ) + 3)
          ≤ Real.sqrt ((Real.sqrt 3 + Real.sqrt 2 * (T : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt 3 + Real.sqrt 2 * (T : ℝ) := Real.sqrt_sq (by positivity)
  refine ⟨mul_nonneg (by positivity) hdiff_nonneg, ?_⟩
  calc
    (2 / Real.sqrt 6) *
        (Real.sqrt (2 * (T : ℝ) ^ 2 + 2 * (T : ℝ) + 3) - Real.sqrt 2 * (T : ℝ))
        ≤ (2 / Real.sqrt 6) * Real.sqrt 3 :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    _ = Real.sqrt 2 := by
          rw [h6]
          have h2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          field_simp; linarith

/-- Asymptotic estimate $A_{\mathrm{step}}(T) = \frac{2}{\sqrt{3}} T + O(1)$. -/
theorem avgStepL2_isBigO :
    (fun T : ℕ ↦ avgStepL2 T - (2 / Real.sqrt 3) * (T : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.sqrt 2, Filter.Eventually.of_forall fun T ↦ ?_⟩
  rcases avgStepL2_sub_bounds T with ⟨h0, hle⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs, abs_one, mul_one]
  exact hle

/-- Asymptotic estimate $6 A_{\mathrm{step}}(T) = \frac{12}{\sqrt{3}} T + O(1)$. -/
theorem six_avgStepL2_isBigO :
    (fun T : ℕ ↦ 6 * avgStepL2 T - (12 / Real.sqrt 3) * (T : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 * Real.sqrt 2, Filter.Eventually.of_forall fun T ↦ ?_⟩
  rcases avgStepL2_sub_bounds T with ⟨h0, hle⟩
  have heq : 6 * avgStepL2 T - (12 / Real.sqrt 3) * (T : ℝ) =
      6 * (avgStepL2 T - (2 / Real.sqrt 3) * (T : ℝ)) := by ring
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs, abs_one, mul_one]
  linarith

/-- Comparison of the two asymptotic leading coefficients: $\frac{17}{3} < \frac{12}{\sqrt{3}}$. -/
theorem seventeen_div_three_lt_twelve_div_sqrt_three :
    (17 / 3 : ℝ) < 12 / Real.sqrt 3 := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) hsqrt3_pos]
  have hsq : (17 * Real.sqrt 3) ^ 2 < (12 * 3 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  nlinarith [sq_nonneg (17 * Real.sqrt 3 - 36)]

end L2AverageStep

section DiscreteAbsoluteSums

/-- Symmetry under `(x, y) ↦ (y, x)` equates the double sums of `|x - 2y + 1|` and
`|2x - y - 1|` over the symmetric square $[-T, T]^2$. -/
theorem sum_abs_sub_two_mul_eq (T : ℕ) :
    ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x - 2 * y + 1| =
      ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y - 1| := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← abs_neg]; congr 1; ring

/-- Summed form of `lengthK` over $[-T, T]^2$: even though `lengthK x y` is not pointwise equal to
`4|2x - y - 1| + 2|x + y - 2|`, their double sums over $[-T, T]^2$ coincide. -/
theorem sum_lengthK_double (T : ℕ) :
    ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, lengthK x y =
      4 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y - 1|) +
        2 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x + y - 2|) := by
  have h1 :
      ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, lengthK x y =
        2 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y - 1|) +
          2 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x + y - 2|) +
          2 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x - 2 * y + 1|) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ lengthK_eq_two_mul x y
  rw [h1, sum_abs_sub_two_mul_eq]; ring

private lemma sum_Icc_abs_sub_center (T : ℕ) (c : ℤ) (hc : -(T : ℤ) ≤ c ∧ c ≤ (T : ℤ)) :
    ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |y - c| = (T : ℤ) ^ 2 + (T : ℤ) + c ^ 2 := by
  have hsplit : Finset.Icc (-(T : ℤ)) T =
      Finset.Icc (-(T : ℤ)) c ∪ Finset.Icc (c + 1) T := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-(T : ℤ)) c) (Finset.Icc (c + 1) T) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2; rw [Finset.mem_Icc] at hy1 hy2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ y ∈ Finset.Icc (-(T : ℤ)) c, |y - c| =
      ∑ y ∈ Finset.Icc (-(T : ℤ)) c, (c - y) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_Icc] at hy; rw [abs_of_nonpos (by omega)]; ring
  have hright : ∑ y ∈ Finset.Icc (c + 1) T, |y - c| =
      ∑ y ∈ Finset.Icc (c + 1) T, (y - c) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_Icc] at hy; exact abs_of_nonneg (by omega)
  rw [hleft, hright, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const]
  have hcard1 : ((Finset.Icc (-(T : ℤ)) c).card : ℤ) = c + (T : ℤ) + 1 := by
    rw [Int.card_Icc]; omega
  have hsum1 := two_mul_sum_Icc_pos (-(T : ℤ)) c hc.1
  by_cases hct : c = (T : ℤ)
  · subst hct
    rw [Finset.Icc_eq_empty (by omega : ¬(T : ℤ) + 1 ≤ T)]
    simp only [Finset.card_empty, zero_smul, Finset.sum_empty, sub_self, add_zero, nsmul_eq_mul,
      hcard1]
    linarith
  · have hcard2 : ((Finset.Icc (c + 1) T).card : ℤ) = (T : ℤ) - c := by
      rw [Int.card_Icc]; omega
    have hsum2 := two_mul_sum_Icc_pos (c + 1) T (by omega)
    simp only [nsmul_eq_mul, hcard1, hcard2]
    linarith

private lemma sum_abs_add_inner (T : ℕ) (x : ℤ) (hx : -(T : ℤ) ≤ x ∧ x ≤ (T : ℤ)) :
    ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x + y| = (T : ℤ) ^ 2 + (T : ℤ) + x ^ 2 := by
  have hrew : ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x + y| =
      ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |y - (-x)| :=
    Finset.sum_congr rfl fun y _ ↦ by congr 1; ring
  rw [hrew, sum_Icc_abs_sub_center T (-x) (by omega)]; ring

/-- Exact closed-form evaluation of `3 * ∑_{x=-T}^T ∑_{y=-T}^T |x + y|`. -/
theorem sum_abs_add_double (T : ℕ) :
    3 * ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x + y| =
      4 * (T : ℤ) * ((T : ℤ) + 1) * (2 * (T : ℤ) + 1) := by
  have hstep :
      ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x + y| =
        (∑ _x ∈ Finset.Icc (-(T : ℤ)) T, ((T : ℤ) ^ 2 + (T : ℤ))) +
          ∑ x ∈ Finset.Icc (-(T : ℤ)) T, x ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ sum_abs_add_inner T x (Finset.mem_Icc.mp hx)
  rw [hstep, sum_Icc_const]
  linarith [three_mul_sum_Icc_sq T]

private lemma sum_abs_two_mul_sub_inner_mid (T : ℕ) (x : ℤ)
    (hx : -(T : ℤ) ≤ 2 * x ∧ 2 * x ≤ (T : ℤ)) :
    ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y| = (T : ℤ) ^ 2 + (T : ℤ) + 4 * x ^ 2 := by
  have hrew : ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y| =
      ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |y - 2 * x| :=
    Finset.sum_congr rfl fun y _ ↦ by rw [← abs_neg]; congr 1; ring
  rw [hrew, sum_Icc_abs_sub_center T (2 * x) hx]; ring

private lemma sum_abs_two_mul_sub_inner_high (T : ℕ) (x : ℤ) (hx : (T : ℤ) ≤ 2 * x) :
    ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y| = (2 * (T : ℤ) + 1) * (2 * x) := by
  have hrew : ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y| =
      (∑ _y ∈ Finset.Icc (-(T : ℤ)) T, (2 * x)) - ∑ y ∈ Finset.Icc (-(T : ℤ)) T, y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y hy ↦ abs_of_nonneg (by rw [Finset.mem_Icc] at hy; omega)
  rw [hrew, sum_Icc_const, sum_Icc_id, sub_zero]

private lemma sum_abs_two_mul_sub_inner_low (T : ℕ) (x : ℤ) (hx : 2 * x ≤ -(T : ℤ)) :
    ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y| = (2 * (T : ℤ) + 1) * (-(2 * x)) := by
  have hrew : ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y| =
      (∑ y ∈ Finset.Icc (-(T : ℤ)) T, y) - ∑ _y ∈ Finset.Icc (-(T : ℤ)) T, (2 * x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_Icc] at hy; rw [abs_of_nonpos (by omega)]; ring
  rw [hrew, sum_Icc_const, sum_Icc_id]; ring

private lemma sum_abs_two_mul_sub_split (T M : ℕ) (hM1 : 2 * M ≤ T) (hM2 : T < 2 * (M + 1)) :
    3 * ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y| =
      3 * (2 * (M : ℤ) + 1) * ((T : ℤ) ^ 2 + (T : ℤ)) +
        4 * (M : ℤ) * ((M : ℤ) + 1) * (2 * (M : ℤ) + 1) +
        6 * (2 * (T : ℤ) + 1) * ((T : ℤ) * ((T : ℤ) + 1) - (M : ℤ) * ((M : ℤ) + 1)) := by
  let g : ℤ → ℤ := fun x ↦ ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y|
  have hsplit : Finset.Icc (-(T : ℤ)) T =
      Finset.Icc (-(T : ℤ)) (-(M : ℤ) - 1) ∪
        (Finset.Icc (-(M : ℤ)) (M : ℤ) ∪ Finset.Icc ((M : ℤ) + 1) T) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc (-(T : ℤ)) (-(M : ℤ) - 1))
      (Finset.Icc (-(M : ℤ)) (M : ℤ) ∪ Finset.Icc ((M : ℤ) + 1) T) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Icc, Finset.mem_union] at h1 h2; omega
  have hd2 : Disjoint (Finset.Icc (-(M : ℤ)) (M : ℤ)) (Finset.Icc ((M : ℤ) + 1) T) := by
    rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have houter : ∑ x ∈ Finset.Icc (-(T : ℤ)) T, g x =
      (∑ x ∈ Finset.Icc (-(T : ℤ)) (-(M : ℤ) - 1), g x) +
        (∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g x) +
        (∑ x ∈ Finset.Icc ((M : ℤ) + 1) T, g x) := by
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]; ring
  have hmid : ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g x =
      (2 * (M : ℤ) + 1) * ((T : ℤ) ^ 2 + (T : ℤ)) +
        4 * ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), x ^ 2 := by
    have haux : ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g x =
        (∑ _x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((T : ℤ) ^ 2 + (T : ℤ))) +
          4 * ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), x ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_Icc] at hx
      exact sum_abs_two_mul_sub_inner_mid T x (by omega)
    rw [haux, sum_Icc_const]
  have hlow_high :
      (∑ x ∈ Finset.Icc (-(T : ℤ)) (-(M : ℤ) - 1), g x) +
          (∑ x ∈ Finset.Icc ((M : ℤ) + 1) T, g x) =
        2 * (2 * (T : ℤ) + 1) * ((T : ℤ) * ((T : ℤ) + 1) - (M : ℤ) * ((M : ℤ) + 1)) := by
    by_cases hMeq : M = T
    · subst hMeq
      rw [Finset.Icc_eq_empty (by omega : ¬-(M : ℤ) ≤ -(M : ℤ) - 1),
        Finset.Icc_eq_empty (by omega : ¬(M : ℤ) + 1 ≤ M)]
      simp
    · have hlow : ∑ x ∈ Finset.Icc (-(T : ℤ)) (-(M : ℤ) - 1), g x =
          -(2 * (T : ℤ) + 1) * (2 * ∑ x ∈ Finset.Icc (-(T : ℤ)) (-(M : ℤ) - 1), x) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_Icc] at hx
        rw [show g x = _ from sum_abs_two_mul_sub_inner_low T x (by omega)]; ring
      have hhigh : ∑ x ∈ Finset.Icc ((M : ℤ) + 1) T, g x =
          (2 * (T : ℤ) + 1) * (2 * ∑ x ∈ Finset.Icc ((M : ℤ) + 1) T, x) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_Icc] at hx
        exact sum_abs_two_mul_sub_inner_high T x (by omega)
      rw [hlow, hhigh, two_mul_sum_Icc_pos (-(T : ℤ)) (-(M : ℤ) - 1) (by omega),
        two_mul_sum_Icc_pos ((M : ℤ) + 1) T (by omega)]
      ring
  change 3 * ∑ x ∈ Finset.Icc (-(T : ℤ)) T, g x = _
  linarith [houter, hmid, hlow_high, three_mul_sum_Icc_sq M]

/-- Exact closed form of `3 * ∑_{x=-T}^T ∑_{y=-T}^T |2x - y|` when `T = 2 * m` is even. -/
theorem sum_abs_two_mul_sub_double_even (m : ℕ) :
    3 * ∑ x ∈ Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ),
        ∑ y ∈ Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ), |2 * x - y| =
      104 * (m : ℤ) ^ 3 + 78 * (m : ℤ) ^ 2 + 16 * (m : ℤ) := by
  rw [sum_abs_two_mul_sub_split (2 * m) m (by omega) (by omega)]
  push_cast; ring

/-- Exact closed form of `3 * ∑_{x=-T}^T ∑_{y=-T}^T |2x - y|` when `T = 2 * m + 1` is odd. -/
theorem sum_abs_two_mul_sub_double_odd (m : ℕ) :
    3 * ∑ x ∈ Finset.Icc (-((2 * m + 1 : ℕ) : ℤ)) ((2 * m + 1 : ℕ) : ℤ),
        ∑ y ∈ Finset.Icc (-((2 * m + 1 : ℕ) : ℤ)) ((2 * m + 1 : ℕ) : ℤ), |2 * x - y| =
      104 * (m : ℤ) ^ 3 + 234 * (m : ℤ) ^ 2 + 172 * (m : ℤ) + 42 := by
  rw [sum_abs_two_mul_sub_split (2 * m + 1) m (by omega) (by omega)]
  push_cast; ring

private lemma unshifted_double_sum_bound (T : ℕ) :
    |(3 : ℤ) *
        (4 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y|) +
          2 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x + y|)) -
        17 * (2 * (T : ℤ) + 1) ^ 2 * (T : ℤ)| ≤ 9 * (2 * (T : ℤ) + 1) ^ 2 := by
  rcases Nat.even_or_odd' T with ⟨m, rfl | rfl⟩
  · have h1 := sum_abs_two_mul_sub_double_even m
    have h2 := sum_abs_add_double (2 * m)
    have hcomb :
        (3 : ℤ) *
          (4 * (∑ x ∈ Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ),
              ∑ y ∈ Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ), |2 * x - y|) +
            2 * (∑ x ∈ Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ),
              ∑ y ∈ Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ), |x + y|)) -
          17 * (2 * ((2 * m : ℕ) : ℤ) + 1) ^ 2 * ((2 * m : ℕ) : ℤ) =
            136 * (m : ℤ) ^ 2 + 46 * (m : ℤ) := by
      push_cast at h1 h2 ⊢; linarith
    rw [hcomb, abs_of_nonneg (by positivity)]
    push_cast; nlinarith
  · have h1 := sum_abs_two_mul_sub_double_odd m
    have h2 := sum_abs_add_double (2 * m + 1)
    have hcomb :
        (3 : ℤ) *
          (4 * (∑ x ∈ Finset.Icc (-((2 * m + 1 : ℕ) : ℤ)) ((2 * m + 1 : ℕ) : ℤ),
              ∑ y ∈ Finset.Icc (-((2 * m + 1 : ℕ) : ℤ)) ((2 * m + 1 : ℕ) : ℤ), |2 * x - y|) +
            2 * (∑ x ∈ Finset.Icc (-((2 * m + 1 : ℕ) : ℤ)) ((2 * m + 1 : ℕ) : ℤ),
              ∑ y ∈ Finset.Icc (-((2 * m + 1 : ℕ) : ℤ)) ((2 * m + 1 : ℕ) : ℤ), |x + y|)) -
          17 * (2 * ((2 * m + 1 : ℕ) : ℤ) + 1) ^ 2 * ((2 * m + 1 : ℕ) : ℤ) =
            136 * (m : ℤ) ^ 2 + 182 * (m : ℤ) + 63 := by
      push_cast at h1 h2 ⊢; linarith
    rw [hcomb, abs_of_nonneg (by positivity)]
    push_cast; nlinarith

private lemma shift_double_sum_bound (T : ℕ) :
    |(∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, lengthK x y) -
        (4 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y|) +
          2 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x + y|))| ≤
      8 * (2 * (T : ℤ) + 1) ^ 2 := by
  rw [sum_lengthK_double]
  have hdiff :
      4 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y - 1|) +
          2 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x + y - 2|) -
        (4 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y|) +
          2 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x + y|)) =
      ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T,
        (4 * (|2 * x - y - 1| - |2 * x - y|) + 2 * (|x + y - 2| - |x + y|)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hdiff]
  have hbound :
      |∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T,
          (4 * (|2 * x - y - 1| - |2 * x - y|) + 2 * (|x + y - 2| - |x + y|))| ≤
        ∑ _x ∈ Finset.Icc (-(T : ℤ)) T, ∑ _y ∈ Finset.Icc (-(T : ℤ)) T, (8 : ℤ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ ↦ ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ ↦ ?_)
    have ha : |(|2 * x - y - 1| - |2 * x - y|)| ≤ 1 := by
      have htri := abs_abs_sub_abs_le_abs_sub (2 * x - y - 1) (2 * x - y)
      have h1 : |(2 * x - y - 1) - (2 * x - y)| = 1 := by
        rw [show (2 * x - y - 1) - (2 * x - y) = -1 by ring]; norm_num
      linarith
    have hb : |(|x + y - 2| - |x + y|)| ≤ 2 := by
      have htri := abs_abs_sub_abs_le_abs_sub (x + y - 2) (x + y)
      have h2 : |(x + y - 2) - (x + y)| = 2 := by
        rw [show (x + y - 2) - (x + y) = -2 by ring]; norm_num
      linarith
    have hcomb := abs_add_le (4 * (|2 * x - y - 1| - |2 * x - y|))
      (2 * (|x + y - 2| - |x + y|))
    rw [abs_mul, abs_mul] at hcomb
    norm_num at hcomb
    linarith
  have hconst :
      ∑ _x ∈ Finset.Icc (-(T : ℤ)) T, ∑ _y ∈ Finset.Icc (-(T : ℤ)) T, (8 : ℤ) =
        8 * (2 * (T : ℤ) + 1) ^ 2 := by
    simp only [sum_Icc_const]; ring
  linarith

/-- Uniform explicit $O(1)$ bound on the average path length: for all `T : ℕ`,
`|avgPathLen T - (17 / 3) * T| ≤ 11`. -/
theorem avgPathLen_sub_bound (T : ℕ) :
    |avgPathLen T - (17 / 3 : ℝ) * (T : ℝ)| ≤ 11 := by
  have hZ1 := shift_double_sum_bound T
  have hZ2 := unshifted_double_sum_bound T
  set L : ℤ := ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, lengthK x y
  set U : ℤ :=
    4 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |2 * x - y|) +
      2 * (∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, |x + y|)
  have hZtot : |3 * L - 17 * (2 * (T : ℤ) + 1) ^ 2 * (T : ℤ)| ≤ 33 * (2 * (T : ℤ) + 1) ^ 2 := by
    have hsplit : 3 * L - 17 * (2 * (T : ℤ) + 1) ^ 2 * (T : ℤ) =
        3 * (L - U) + (3 * U - 17 * (2 * (T : ℤ) + 1) ^ 2 * (T : ℤ)) := by ring
    rw [hsplit]
    have htri := abs_add_le (3 * (L - U)) (3 * U - 17 * (2 * (T : ℤ) + 1) ^ 2 * (T : ℤ))
    rw [abs_mul] at htri
    norm_num at htri
    linarith
  have hRtot : |(3 : ℝ) * (L : ℝ) - 17 * (2 * (T : ℝ) + 1) ^ 2 * (T : ℝ)| ≤
      33 * (2 * (T : ℝ) + 1) ^ 2 := by
    have hcast :
        ((|3 * L - 17 * (2 * (T : ℤ) + 1) ^ 2 * (T : ℤ)| : ℤ) : ℝ) ≤
          ((33 * (2 * (T : ℤ) + 1) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hZtot
    push_cast at hcast; exact hcast
  have havg : avgPathLen T = (L : ℝ) / ((2 * (T : ℝ) + 1) ^ 2) := by
    rw [avgPathLen_def, one_div, inv_mul_eq_div]
    congr 1; simp only [L, Int.cast_sum]
  have hden_pos : 0 < 3 * (2 * (T : ℝ) + 1) ^ 2 := by positivity
  have hdiff :
      avgPathLen T - (17 / 3 : ℝ) * (T : ℝ) =
        (3 * (L : ℝ) - 17 * (2 * (T : ℝ) + 1) ^ 2 * (T : ℝ)) /
          (3 * (2 * (T : ℝ) + 1) ^ 2) := by
    rw [havg]
    have h2T : (2 * (T : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hdiff, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  linarith

/-- Asymptotic average $K$-trajectory length on `[-T, T]^2`:
$A_{\mathrm{path}}(T) = \frac{17}{3} T + O(1)$. -/
theorem theoremK_two_asymptotic :
    (fun T : ℕ ↦ avgPathLen T - (17 / 3 : ℝ) * (T : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨11, Filter.Eventually.of_forall fun T ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  exact avgPathLen_sub_bound T

end DiscreteAbsoluteSums

section ContinuousIntegralCheck

private lemma integral_linear_sub (a b c : ℝ) :
    ∫ y in a..b, (c - y) = c * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable a b), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm (b - a) c, show (∫ y in a..b, y) = ∫ y in a..b, y ^ 1 by simp, integral_pow]; norm_num

private lemma integral_linear_add (a b c : ℝ) :
    ∫ y in a..b, (c + y) = c * (b - a) + (b ^ 2 - a ^ 2) / 2 := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (continuous_id'.intervalIntegrable a b), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm (b - a) c, show (∫ y in a..b, y) = ∫ y in a..b, y ^ 1 by simp, integral_pow]; norm_num

private lemma integral_quad (a b α β γ : ℝ) :
    ∫ x in a..b, (α * x ^ 2 + β * x + γ) =
      α * ((b ^ 3 - a ^ 3) / 3) + β * ((b ^ 2 - a ^ 2) / 2) + γ * (b - a) := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ α * x ^ 2) MeasureTheory.volume a b :=
    ((continuous_pow 2).const_mul α).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x : ℝ ↦ β * x) MeasureTheory.volume a b :=
    (continuous_id.const_mul β).intervalIntegrable a b
  rw [intervalIntegral.integral_add (h1.add h2) intervalIntegrable_const,
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm (b - a) γ, integral_pow, show (∫ x in a..b, x) = ∫ x in a..b, x ^ 1 by simp,
    integral_pow]
  norm_num

/-- Exact evaluation of the three continuous iterated integrals approximating the average
$K$-trajectory length, yielding `(17 / 3) * T` for every nonzero real `T`. -/
theorem section35_integral_eval {T : ℝ} (hT : T ≠ 0) :
    (1 / (2 * T ^ 2)) * (∫ x in (-T / 2)..(T / 2), ∫ y in (-T)..(2 * x), 4 * (2 * x - y)) +
      (1 / (2 * T ^ 2)) * (∫ x in (T / 2)..T, ∫ y in (-T)..T, 4 * (2 * x - y)) +
      (1 / (2 * T ^ 2)) * (∫ x in (-T)..T, ∫ y in (-x)..T, 2 * (x + y)) = (17 / 3 : ℝ) * T := by
  have hI1 :
      ∫ x in (-T / 2)..(T / 2), ∫ y in (-T)..(2 * x), 4 * (2 * x - y) = (8 / 3 : ℝ) * T ^ 3 := by
    have hinner : (fun x : ℝ ↦ ∫ y in (-T)..(2 * x), 4 * (2 * x - y)) =
        fun x : ℝ ↦ 8 * x ^ 2 + (8 * T) * x + 2 * T ^ 2 := by
      ext x; rw [intervalIntegral.integral_const_mul, integral_linear_sub]; ring
    rw [hinner, integral_quad]; ring
  have hI2 : ∫ x in (T / 2)..T, ∫ y in (-T)..T, 4 * (2 * x - y) = 6 * T ^ 3 := by
    have hinner : (fun x : ℝ ↦ ∫ y in (-T)..T, 4 * (2 * x - y)) =
        fun x : ℝ ↦ 0 * x ^ 2 + (16 * T) * x + 0 := by
      ext x; rw [intervalIntegral.integral_const_mul, integral_linear_sub]; ring
    rw [hinner, integral_quad]; ring
  have hI3 : ∫ x in (-T)..T, ∫ y in (-x)..T, 2 * (x + y) = (8 / 3 : ℝ) * T ^ 3 := by
    have hinner : (fun x : ℝ ↦ ∫ y in (-x)..T, 2 * (x + y)) =
        fun x : ℝ ↦ 1 * x ^ 2 + (2 * T) * x + T ^ 2 := by
      ext x; rw [intervalIntegral.integral_const_mul, integral_linear_add]; ring
    rw [hinner, integral_quad]; ring
  rw [hI1, hI2, hI3]; field_simp; ring

end ContinuousIntegralCheck

end Papers.arxiv_2403_14894
