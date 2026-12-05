module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Cristina Maria Pacurar,
   Bessem Samet, "Fixed point results for contractions of polynomial type", arXiv:2406.03446,
   https://arxiv.org/abs/2406.03446, DOI: https://doi.org/10.1515/dema-2025-0098.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03446.AlmostPolynomial
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.PSeries

/-!
# Counterexamples and Concrete Witnesses for Almost Polynomial Contractions

Formalization of the Section 3 counterexamples to unrepaired Theorem 3.3 and Examples 3.6 and 3.7
from Mohamed Jleli, Cristina Maria Păcurar, and Bessem Samet, *Fixed point results for
contractions of polynomial type* (`main.tex`, lines 549–780),
built on `Papers.«arxiv-2406.03446».AlmostPolynomial` and
`Papers.«arxiv-2406.03446».PicardPreliminaries`, proved under standard Lean axioms.

## Main declarations

- `realTransAlmostParam`, `realTransAlmostBaseCoeff`, `realTransAlmostCoeff`,
  `isAlmostPolynomialContractionWith_add_one`, `isPicardContinuous_add_one`,
  `exists_counterexample_unrepaired_almostPolynomial`,
  `not_forall_unrepaired_almostPolynomial_isWeaklyPicardOperator`: counterexample on $\mathbb{R}$
  ($T(x) = x + 1$, $k = 1$, $j = 1$, $\lambda = 1/2$, $L_0 = 3$, $\lambda(1 + L_0) = 2 > 1$)
  refuting unrepaired Theorem 3.3.
- `harmonicPartialSum`, `HarmonicRange`, `harmonicShiftMap`, `harmonicAlmostParam`,
  `harmonicAlmostBaseCoeff`, `harmonicAlmostCoeff`,
  `isAlmostPolynomialContractionWith_harmonicShiftMap`,
  `not_isWeaklyPicardOperator_harmonicShiftMap`,
  `exists_critical_boundary_counterexample_deg_two`: critical-boundary counterexample on
  `HarmonicRange` ($k = 2$, $j = 2$, $\lambda = 1/2$, $L_0 = 1$, $\lambda(1 + L_0) = 1$).
- `threePointAlmostMap`, `isConstAlmostPolynomialContractionWith_threePointAlmostMap`,
  `isWeaklyPicardOperator_threePointAlmostMap`, `fixedPoints_threePointAlmostMap`,
  `ncard_fixedPoints_threePointAlmostMap`, `not_isPicardOperator_threePointAlmostMap`,
  `nonvacuity_constAlmostPolynomialContraction`: Example 3.6 and joint non-vacuity witness for
  Proposition 3.4 and Corollary 3.5.
- `iccQuarterAlmostStepMap`, `iccQuarterAlmostBaseCoeff`, `iccQuarterAlmostCoeff`,
  `isAlmostPolynomialContractionWith_iccQuarterAlmostStepMap`,
  `isWeaklyPicardOperator_iccQuarterAlmostStepMap`, `isFixedPt_iccQuarterAlmostStepMap_quarter`,
  `fixedPoints_iccQuarterAlmostStepMap`, `exists_discontinuous_repaired_almostPolynomial_icc`,
  `nonvacuity_almostPolynomialContraction_repaired_critical`,
  `nonvacuity_almostPolynomialContraction_repaired_subcritical`: Example 3.7 and joint
  intended-domain non-vacuity witnesses on $[0, 1]$ for repaired Theorem 3.3.

## Source correspondence

- `main.tex`:
  - Theorem 3.3 (`\label{T3.3}`, lines 549–603): unrepaired statement disproved by
    `exists_counterexample_unrepaired_almostPolynomial` and
    `not_forall_unrepaired_almostPolynomial_isWeaklyPicardOperator`; critical-boundary sharpness
    of $j = 1$ at $\lambda(1 + L_0) = 1$ proved by
    `exists_critical_boundary_counterexample_deg_two`.
  - Example 3.6 (`\label{example-3.6}`, lines 655–692, Table `\label{Tb2}`):
    `threePointAlmostMap`, `isConstAlmostPolynomialContractionWith_threePointAlmostMap`,
    `isWeaklyPicardOperator_threePointAlmostMap`, `fixedPoints_threePointAlmostMap`,
    `ncard_fixedPoints_threePointAlmostMap`, `not_isPicardOperator_threePointAlmostMap`,
    `nonvacuity_constAlmostPolynomialContraction`.
  - Example 3.7 (`\label{ex3.7}`, lines 696–777, `\eqref{claim-Fex}`):
    `iccQuarterAlmostStepMap`, `iccQuarterAlmostBaseCoeff`, `iccQuarterAlmostCoeff`,
    `isPicardContinuous_iccQuarterAlmostStepMap`, `not_continuous_iccQuarterAlmostStepMap`,
    `isAlmostPolynomialContractionWith_iccQuarterAlmostStepMap`,
    `isWeaklyPicardOperator_iccQuarterAlmostStepMap`, `isFixedPt_iccQuarterAlmostStepMap_quarter`,
    `fixedPoints_iccQuarterAlmostStepMap`, `exists_discontinuous_repaired_almostPolynomial_icc`,
    `nonvacuity_almostPolynomialContraction_repaired_critical`,
    `nonvacuity_almostPolynomialContraction_repaired_subcritical`.

## Mathematical notes

In the proof of Theorem 3.3 (`main.tex`, line 572, `\eqref{SSS1}`), $d^0(z_1, T z_0) = 1$ yields
$\lambda (1 + L_0) a_0(z_0, z_1)$ rather than $\lambda a_0(z_0, z_1)$.
1. When $\lambda (1 + L_0) > 1$, Theorem 3.3 fails even for $k = 1$, $j = 1$, and smooth maps on
   $\mathbb{R}$ (`isAlmostPolynomialContractionWith_add_one`,
   `not_forall_unrepaired_almostPolynomial_isWeaklyPicardOperator`).
2. At $\lambda (1 + L_0) = 1$, Theorem 3.3 fails for $j = 2$ on `HarmonicRange`
   (`exists_critical_boundary_counterexample_deg_two`), showing sharpness of $j = 1$ in
   `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_repaired`.
3. Example 3.6 ($a_0 \equiv 0$) and Example 3.7 ($j = 1$, $\lambda(1 + L_0) = 1$) remain true and
   follow from `IsConstAlmostPolynomialContractionWith.isWeaklyPicardOperator` and
   `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_repaired`.
4. A harmless typo in Example 3.7, Case 4 (`main.tex`, line 768) writes $d(1, 1)$ in place of
   $d(0, 0)$ when evaluating $a_0(T(1), T(1)) + d(T(1), T(1))$ with $T(1) = 0$; both vanish.
-/

public section

namespace Papers.arxiv_2406_03446

open Filter Function Metric Set
open scoped Topology

section CounterexampleSupercritical

/-- Parameter vector $(L_0, L_1) = (3, 1)$ for the unit-translation witness on $\mathbb{R}$. -/
def realTransAlmostParam : Fin 2 → ℝ := ![3, 1]
/-- Explicit definition of `realTransAlmostParam`. -/
lemma realTransAlmostParam_def : realTransAlmostParam = ![3, 1] := by rfl
/-- Evaluation of `realTransAlmostParam` at index $0$. -/
@[simp, grind =] lemma realTransAlmostParam_zero : realTransAlmostParam 0 = 3 := by rfl
/-- Evaluation of `realTransAlmostParam` at index $1$. -/
@[simp, grind =] lemma realTransAlmostParam_one : realTransAlmostParam 1 = 1 := by rfl

/-- Base coefficient $a_0(x, y) = 1 + |x - y|$ on $\mathbb{R}$. -/
def realTransAlmostBaseCoeff (x y : ℝ) : ℝ := 1 + |x - y|
/-- Explicit definition of `realTransAlmostBaseCoeff`. -/
lemma realTransAlmostBaseCoeff_def :
    realTransAlmostBaseCoeff = fun x y : ℝ ↦ 1 + |x - y| := by rfl
/-- Evaluation of `realTransAlmostBaseCoeff`. -/
@[simp, grind =] lemma realTransAlmostBaseCoeff_apply (x y : ℝ) :
    realTransAlmostBaseCoeff x y = 1 + |x - y| := by rfl

/-- Coefficient family $(a_0, a_1) = (1 + |x - y|, 1)$ on $\mathbb{R}$. -/
def realTransAlmostCoeff : Fin 2 → ℝ → ℝ → ℝ := ![realTransAlmostBaseCoeff, fun _ _ ↦ 1]
/-- Explicit definition of `realTransAlmostCoeff`. -/
lemma realTransAlmostCoeff_def :
    realTransAlmostCoeff = ![realTransAlmostBaseCoeff, fun _ _ ↦ 1] := by rfl
/-- Evaluation of `realTransAlmostCoeff` at index $0$. -/
@[simp, grind =] lemma realTransAlmostCoeff_zero (x y : ℝ) :
    realTransAlmostCoeff 0 x y = realTransAlmostBaseCoeff x y := by rfl
/-- Evaluation of `realTransAlmostCoeff` at index $1$. -/
@[simp, grind =] lemma realTransAlmostCoeff_one (x y : ℝ) :
    realTransAlmostCoeff 1 x y = 1 := by rfl

/-- The fixed-point-free translation $x \mapsto x + 1$ on $\mathbb{R}$ satisfies
`IsAlmostPolynomialContractionWith` for $k = 1$, $\lambda = 1/2$, $L = (3, 1)$
(so $\lambda(1 + L_0) = 2 > 1$), and $a = (1 + |x - y|, 1)$. -/
theorem isAlmostPolynomialContractionWith_add_one :
    IsAlmostPolynomialContractionWith 1 (1 / 2) realTransAlmostParam realTransAlmostCoeff
      (fun x : ℝ ↦ x + 1) := by
  rw [isAlmostPolynomialContractionWith_iff]
  refine ⟨le_rfl, by norm_num, by norm_num, Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
    Fin.forall_fin_two.mpr ⟨fun x y ↦ by
      simp only [Fin.isValue, realTransAlmostCoeff_zero, realTransAlmostBaseCoeff_apply]
      positivity, fun _ _ ↦ by norm_num⟩, fun x y ↦ ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, realTransAlmostCoeff_zero,
    realTransAlmostCoeff_one, realTransAlmostBaseCoeff_apply, realTransAlmostParam_zero,
    realTransAlmostParam_one, Real.dist_eq, add_sub_add_right_eq_sub]
  linarith [abs_nonneg (x - y), abs_nonneg (y - (x + 1))]

/-- The translation $x \mapsto x + 1$ on $\mathbb{R}$ is Picard-continuous. -/
theorem isPicardContinuous_add_one : IsPicardContinuous (fun x : ℝ ↦ x + 1) :=
  IsPicardContinuous.of_continuous (continuous_id.add continuous_const)

/-- Concrete counterexample on $\mathbb{R}$: $T(x) = x + 1$ is continuous, Picard-continuous, and
an almost polynomial contraction of degree $1$ with $a_1 \equiv 1 > 0$, yet is not a weakly Picard
operator because $\lambda(1 + L_0) = 2 > 1$. -/
theorem exists_counterexample_unrepaired_almostPolynomial :
    IsAlmostPolynomialContractionWith 1 (1 / 2) realTransAlmostParam realTransAlmostCoeff
        (fun x : ℝ ↦ x + 1) ∧
      Continuous (fun x : ℝ ↦ x + 1) ∧ IsPicardContinuous (fun x : ℝ ↦ x + 1) ∧
      (∀ x y : ℝ, 1 ≤ realTransAlmostCoeff 1 x y) ∧
      ¬ IsWeaklyPicardOperator (fun x : ℝ ↦ x + 1) :=
  ⟨isAlmostPolynomialContractionWith_add_one, continuous_id.add continuous_const,
    isPicardContinuous_add_one, fun _ _ ↦ by simp, not_isWeaklyPicardOperator_add_one⟩

/-- Without an additional condition controlling $\lambda(1 + L_0)$ or $a_0$, a Picard-continuous
almost polynomial contraction on a nonempty complete metric space with a uniformly positive
higher-degree coefficient $a_j \ge A > 0$ ($j \ge 1$) need not be a weakly Picard operator. -/
theorem not_forall_unrepaired_almostPolynomial_isWeaklyPicardOperator :
    ¬ ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X] (k : ℕ) (lam : ℝ)
      (L : Fin (k + 1) → ℝ) (a : Fin (k + 1) → X → X → ℝ) (T : X → X),
      IsAlmostPolynomialContractionWith k lam L a T → IsPicardContinuous T →
      (∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) →
      IsWeaklyPicardOperator T := fun h ↦
  not_isWeaklyPicardOperator_add_one
    (h ℝ 1 (1 / 2) realTransAlmostParam realTransAlmostCoeff (fun x : ℝ ↦ x + 1)
      isAlmostPolynomialContractionWith_add_one isPicardContinuous_add_one
      ⟨1, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩)

end CounterexampleSupercritical

section CounterexampleCriticalBoundary

/-- The $n$-th harmonic partial sum $H_n = \sum_{r=0}^{n-1} \frac{1}{r + 1}$ in $\mathbb{R}$. -/
noncomputable def harmonicPartialSum (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range n, (1 : ℝ) / ((r : ℝ) + 1)
/-- Explicit definition of `harmonicPartialSum`. -/
lemma harmonicPartialSum_def (n : ℕ) :
    harmonicPartialSum n = ∑ r ∈ Finset.range n, (1 : ℝ) / ((r : ℝ) + 1) := by rfl
/-- The zeroth harmonic partial sum vanishes. -/
lemma harmonicPartialSum_zero : harmonicPartialSum 0 = 0 := by simp [harmonicPartialSum]
/-- One-step recurrence $H_{n+1} = H_n + \frac{1}{n + 1}$ for `harmonicPartialSum`. -/
lemma harmonicPartialSum_succ (n : ℕ) :
    harmonicPartialSum (n + 1) = harmonicPartialSum n + 1 / ((n : ℝ) + 1) := by
  rw [harmonicPartialSum_def, Finset.sum_range_succ, ← harmonicPartialSum_def]
/-- The harmonic partial sum sequence $n \mapsto H_n$ is strictly increasing. -/
theorem strictMono_harmonicPartialSum : StrictMono harmonicPartialSum :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [harmonicPartialSum_succ]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
/-- The harmonic partial sums diverge to $+\infty$. -/
theorem tendsto_harmonicPartialSum : Tendsto harmonicPartialSum atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

private lemma gap_le_abs_sub_harmonicPartialSum {m n : ℕ} (hmn : m ≠ n) :
    1 / ((n : ℝ) + 1) ≤ |harmonicPartialSum m - harmonicPartialSum n| := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hmono : harmonicPartialSum (m + 1) ≤ harmonicPartialSum n :=
      strictMono_harmonicPartialSum.monotone hlt
    have hmn_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hlt)
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [harmonicPartialSum_succ] at hmono; rw [abs_sub_comm]
    exact (hdiv.trans (by linarith)).trans (le_abs_self _)
  · exact absurd rfl hmn
  · have hmono : harmonicPartialSum (n + 1) ≤ harmonicPartialSum m :=
      strictMono_harmonicPartialSum.monotone hgt
    rw [harmonicPartialSum_succ] at hmono
    exact (by linarith : 1 / ((n : ℝ) + 1) ≤ harmonicPartialSum m - harmonicPartialSum n).trans
      (le_abs_self _)

/-- The range $\{H_n : n \in \mathbb{N}\}$ of harmonic partial sums is closed in $\mathbb{R}$. -/
theorem isClosed_range_harmonicPartialSum : IsClosed (Set.range harmonicPartialSum) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_harmonicPartialSum (x + 1))
  let S : Set ℝ := harmonicPartialSum '' (Finset.range N : Set ℕ)
  have hS_closed : IsClosed S := ((Finset.range N).finite_toSet.image harmonicPartialSum).isClosed
  have hxS : x ∈ Sᶜ := fun hmem ↦ hx (Set.image_subset_range _ _ hmem)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl x hxS
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun y hy ⟨n, hyn⟩ ↦ ?_⟩
  subst hyn
  have hy_delta : dist (harmonicPartialSum n) x < δ :=
    lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)
  have hy_one : dist (harmonicPartialSum n) x < 1 :=
    lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
  rw [Real.dist_eq] at hy_one
  have hn_lt : n < N := by
    by_contra hge; linarith [hN n (not_lt.mp hge), le_abs_self (harmonicPartialSum n - x)]
  exact hball (Metric.mem_ball.mpr hy_delta)
    ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn_lt), rfl⟩

/-- Subspace $\{H_n : n \in \mathbb{N}\} \subseteq \mathbb{R}$ of harmonic partial sums, carrying
the induced complete discrete metric topology. -/
abbrev HarmonicRange : Type := Set.range harmonicPartialSum
/-- `HarmonicRange` is nonempty, witnessed by $H_0 = 0$. -/
scoped instance instNonemptyHarmonicRange : Nonempty HarmonicRange :=
  ⟨⟨0, Set.mem_range.mpr ⟨0, harmonicPartialSum_zero⟩⟩⟩
/-- `HarmonicRange` is a complete metric space as a closed subset of $\mathbb{R}$. -/
scoped instance instCompleteSpaceHarmonicRange : CompleteSpace HarmonicRange :=
  isClosed_range_harmonicPartialSum.completeSpace_coe

/-- Every point of `HarmonicRange` is isolated at radius $\frac{1}{n + 1}$, inducing the discrete
topology. -/
scoped instance instDiscreteTopologyHarmonicRange : DiscreteTopology HarmonicRange := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x; obtain ⟨n, hn⟩ := Set.mem_range.mp x.2
  rw [Metric.isOpen_iff]; intro z hz; rw [Set.mem_singleton_iff.mp hz]
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Set.mem_singleton_iff]; obtain ⟨m, hm⟩ := Set.mem_range.mp y.2
  by_contra hne
  have hmn : m ≠ n := fun heq ↦ hne (Subtype.ext (hm.symm.trans (heq ▸ hn)))
  have hgap := gap_le_abs_sub_harmonicPartialSum hmn
  have hy_dist : dist y x < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp hy
  rw [Subtype.dist_eq, Real.dist_eq, ← hm, ← hn] at hy_dist; linarith

/-- Forward shift $H_n \mapsto H_{n+1}$ on `HarmonicRange`. -/
noncomputable def harmonicShiftMap (x : HarmonicRange) : HarmonicRange :=
  ⟨harmonicPartialSum (Classical.choose (Set.mem_range.mp x.2) + 1),
    Set.mem_range_self (Classical.choose (Set.mem_range.mp x.2) + 1)⟩
/-- Explicit definition of `harmonicShiftMap`. -/
lemma harmonicShiftMap_def (x : HarmonicRange) :
    harmonicShiftMap x = ⟨harmonicPartialSum (Classical.choose (Set.mem_range.mp x.2) + 1),
      Set.mem_range_self (Classical.choose (Set.mem_range.mp x.2) + 1)⟩ := by rfl
/-- Evaluation of `harmonicShiftMap` on a canonical point $H_n$. -/
@[simp, grind =] lemma harmonicShiftMap_mk (n : ℕ)
    (hn : harmonicPartialSum n ∈ Set.range harmonicPartialSum) :
    harmonicShiftMap ⟨harmonicPartialSum n, hn⟩ =
      ⟨harmonicPartialSum (n + 1), Set.mem_range_self (n + 1)⟩ := by
  apply Subtype.ext
  have hchoose : Classical.choose (Set.mem_range.mp hn) = n :=
    strictMono_harmonicPartialSum.injective (Classical.choose_spec (Set.mem_range.mp hn))
  rw [harmonicShiftMap_def, hchoose]

/-- Parameter vector $(L_0, L_1, L_2) = (1, 1, 4)$ for the critical-boundary counterexample. -/
def harmonicAlmostParam : Fin 3 → ℝ := ![1, 1, 4]
/-- Explicit definition of `harmonicAlmostParam`. -/
lemma harmonicAlmostParam_def : harmonicAlmostParam = ![1, 1, 4] := by rfl
/-- Evaluation of `harmonicAlmostParam` at index $0$. -/
@[simp, grind =] lemma harmonicAlmostParam_zero : harmonicAlmostParam 0 = 1 := by rfl
/-- Evaluation of `harmonicAlmostParam` at index $1$. -/
@[simp, grind =] lemma harmonicAlmostParam_one : harmonicAlmostParam 1 = 1 := by rfl
/-- Evaluation of `harmonicAlmostParam` at index $2$. -/
@[simp, grind =] lemma harmonicAlmostParam_two : harmonicAlmostParam 2 = 4 := by rfl

/-- Base coefficient $a_0(H_m, H_n) = \frac{4}{n + 1}$ on `HarmonicRange`. -/
noncomputable def harmonicAlmostBaseCoeff (_ y : HarmonicRange) : ℝ :=
  4 / ((Classical.choose (Set.mem_range.mp y.2) : ℕ) + 1)
/-- Explicit definition of `harmonicAlmostBaseCoeff`. -/
lemma harmonicAlmostBaseCoeff_def (x y : HarmonicRange) :
    harmonicAlmostBaseCoeff x y =
      4 / ((Classical.choose (Set.mem_range.mp y.2) : ℕ) + 1) := by rfl
/-- Evaluation of `harmonicAlmostBaseCoeff` at a second argument $H_n$. -/
@[simp, grind =] lemma harmonicAlmostBaseCoeff_mk (x : HarmonicRange) (n : ℕ)
    (hn : harmonicPartialSum n ∈ Set.range harmonicPartialSum) :
    harmonicAlmostBaseCoeff x ⟨harmonicPartialSum n, hn⟩ = 4 / ((n : ℝ) + 1) := by
  have hchoose : Classical.choose (Set.mem_range.mp hn) = n :=
    strictMono_harmonicPartialSum.injective (Classical.choose_spec (Set.mem_range.mp hn))
  rw [harmonicAlmostBaseCoeff_def, hchoose]

/-- Coefficient family $(a_0, a_1, a_2) = (a_0, 0, 1)$ on `HarmonicRange`. -/
noncomputable def harmonicAlmostCoeff : Fin 3 → HarmonicRange → HarmonicRange → ℝ :=
  ![harmonicAlmostBaseCoeff, fun _ _ ↦ 0, fun _ _ ↦ 1]
/-- Explicit definition of `harmonicAlmostCoeff`. -/
lemma harmonicAlmostCoeff_def :
    harmonicAlmostCoeff = ![harmonicAlmostBaseCoeff, fun _ _ ↦ 0, fun _ _ ↦ 1] := by rfl
/-- Evaluation of `harmonicAlmostCoeff` at index $0$. -/
@[simp, grind =] lemma harmonicAlmostCoeff_zero (x y : HarmonicRange) :
    harmonicAlmostCoeff 0 x y = harmonicAlmostBaseCoeff x y := by rfl
/-- Evaluation of `harmonicAlmostCoeff` at index $1$. -/
@[simp, grind =] lemma harmonicAlmostCoeff_one (x y : HarmonicRange) :
    harmonicAlmostCoeff 1 x y = 0 := by rfl
/-- Evaluation of `harmonicAlmostCoeff` at index $2$. -/
@[simp, grind =] lemma harmonicAlmostCoeff_two (x y : HarmonicRange) :
    harmonicAlmostCoeff 2 x y = 1 := by rfl

/-- The shift $H_n \mapsto H_{n+1}$ on `HarmonicRange` satisfies
`IsAlmostPolynomialContractionWith` for $k = 2$, $\lambda = 1/2$, and $L = (1, 1, 4)$, sitting on
the critical boundary $\lambda(1 + L_0) = 1$ with quadratic lower bound $a_2 \equiv 1$. -/
theorem isAlmostPolynomialContractionWith_harmonicShiftMap :
    IsAlmostPolynomialContractionWith 2 (1 / 2) harmonicAlmostParam harmonicAlmostCoeff
      harmonicShiftMap := by
  rw [isAlmostPolynomialContractionWith_iff]
  refine ⟨by norm_num, by norm_num, by norm_num,
    Fin.forall_fin_succ.mpr ⟨by norm_num, Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩⟩,
    Fin.forall_fin_succ.mpr ⟨fun x y ↦ ?_, Fin.forall_fin_two.mpr ⟨fun _ _ ↦ by simp,
      fun _ _ ↦ by simp⟩⟩, fun x y ↦ ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_range.mp y.2
    rw [show y = ⟨harmonicPartialSum n, Set.mem_range_self n⟩ from Subtype.ext hn.symm,
      harmonicAlmostCoeff_zero, harmonicAlmostBaseCoeff_mk]
    positivity
  · obtain ⟨m, hm⟩ := Set.mem_range.mp x.2
    obtain ⟨n, hn⟩ := Set.mem_range.mp y.2
    rw [show x = ⟨harmonicPartialSum m, Set.mem_range_self m⟩ from Subtype.ext hm.symm,
      show y = ⟨harmonicPartialSum n, Set.mem_range_self n⟩ from Subtype.ext hn.symm,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      harmonicAlmostCoeff_zero, harmonicAlmostCoeff_one, harmonicAlmostCoeff_two,
      harmonicAlmostParam_zero, harmonicAlmostParam_one, harmonicAlmostParam_two,
      harmonicShiftMap_mk, harmonicAlmostBaseCoeff_mk, Subtype.dist_eq, Real.dist_eq, sq_abs,
      Nat.cast_add, Nat.cast_one]
    have hstep : harmonicPartialSum (n + 1) - harmonicPartialSum n = 1 / ((n : ℝ) + 1) := by
      rw [harmonicPartialSum_succ]; ring
    have hquad : (harmonicPartialSum (m + 1) - harmonicPartialSum (n + 1)) ^ 2 ≤
        2 * (harmonicPartialSum n - harmonicPartialSum (m + 1)) ^ 2 +
          2 * (1 / ((n : ℝ) + 1)) ^ 2 := by
      have hsq : 0 ≤ ((harmonicPartialSum (m + 1) - harmonicPartialSum n) -
          (harmonicPartialSum n - harmonicPartialSum (n + 1))) ^ 2 := sq_nonneg _
      have hvn : (harmonicPartialSum n - harmonicPartialSum (n + 1)) ^ 2 =
          (1 / ((n : ℝ) + 1)) ^ 2 := by rw [← neg_sub, hstep, neg_sq]
      nlinarith
    have hfrac : 4 / ((n : ℝ) + 1 + 1) + 2 * (1 / ((n : ℝ) + 1)) ^ 2 ≤ 4 / ((n : ℝ) + 1) := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
      have hrew : 2 * (1 / ((n : ℝ) + 1)) ^ 2 = 2 / ((n : ℝ) + 1) ^ 2 := by
        rw [one_div_pow, mul_one_div]
      rw [hrew, div_add_div _ _ hn2.ne' (pow_ne_zero 2 hn1.ne'),
        div_le_div_iff₀ (by positivity) hn1]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [sq_nonneg (harmonicPartialSum m - harmonicPartialSum n)]

/-- `harmonicShiftMap` is continuous on `HarmonicRange`. -/
theorem continuous_harmonicShiftMap : Continuous harmonicShiftMap :=
  continuous_of_discreteTopology

/-- `harmonicShiftMap` is Picard-continuous on `HarmonicRange`. -/
theorem isPicardContinuous_harmonicShiftMap : IsPicardContinuous harmonicShiftMap :=
  IsPicardContinuous.of_continuous continuous_harmonicShiftMap

/-- `harmonicShiftMap` admits no fixed point and is therefore not a weakly Picard operator. -/
theorem not_isWeaklyPicardOperator_harmonicShiftMap :
    ¬ IsWeaklyPicardOperator harmonicShiftMap := by
  rw [isWeaklyPicardOperator_iff]
  rintro ⟨⟨z, hz⟩, _⟩
  obtain ⟨n, hn⟩ := Set.mem_range.mp z.2
  have hz_mk : z = ⟨harmonicPartialSum n, Set.mem_range_self n⟩ := Subtype.ext hn.symm
  have hfp : harmonicShiftMap ⟨harmonicPartialSum n, Set.mem_range_self n⟩ =
      ⟨harmonicPartialSum n, Set.mem_range_self n⟩ := by rw [← hz_mk]; exact hz.eq
  rw [harmonicShiftMap_mk] at hfp
  exact (strictMono_harmonicPartialSum (Nat.lt_succ_self n)).ne' (congrArg Subtype.val hfp)

/-- Sharpness of $j = 1$ at the critical boundary $\lambda(1 + L_0) = 1$: on the nonempty complete
metric space `HarmonicRange`, `harmonicShiftMap` is continuous, Picard-continuous, and an almost
polynomial contraction with $k = 2$, $\lambda(1 + L_0) = 1$, and $a_2 \equiv 1$, yet is not a
weakly Picard operator. -/
theorem exists_critical_boundary_counterexample_deg_two :
    IsAlmostPolynomialContractionWith 2 (1 / 2) harmonicAlmostParam harmonicAlmostCoeff
        harmonicShiftMap ∧
      Continuous harmonicShiftMap ∧ IsPicardContinuous harmonicShiftMap ∧
      (1 / 2 : ℝ) * (1 + harmonicAlmostParam 0) = 1 ∧
      (∀ x y : HarmonicRange, 1 ≤ harmonicAlmostCoeff 2 x y) ∧
      ¬ IsWeaklyPicardOperator harmonicShiftMap :=
  ⟨isAlmostPolynomialContractionWith_harmonicShiftMap, continuous_harmonicShiftMap,
    isPicardContinuous_harmonicShiftMap, by norm_num [harmonicAlmostParam_zero],
    fun _ _ ↦ by simp, not_isWeaklyPicardOperator_harmonicShiftMap⟩

end CounterexampleCriticalBoundary

section DiscreteThreePointExample

/-- Self-mapping on `DiscreteMetric (Fin 3)` sending $0 \mapsto 0$, $1 \mapsto 1$,
$2 \mapsto 0$. -/
def threePointAlmostMap (x : DiscreteMetric (Fin 3)) : DiscreteMetric (Fin 3) :=
  DiscreteMetric.ofVal (![0, 1, 0] x.val)
/-- Explicit definition of `threePointAlmostMap`. -/
lemma threePointAlmostMap_def (x : DiscreteMetric (Fin 3)) :
    threePointAlmostMap x = DiscreteMetric.ofVal (![0, 1, 0] x.val) := by rfl
/-- Evaluation of `threePointAlmostMap` at `0`. -/
@[simp, grind =] lemma threePointAlmostMap_zero :
    threePointAlmostMap (DiscreteMetric.ofVal 0) = DiscreteMetric.ofVal 0 := by rfl
/-- Evaluation of `threePointAlmostMap` at `1`. -/
@[simp, grind =] lemma threePointAlmostMap_one :
    threePointAlmostMap (DiscreteMetric.ofVal 1) = DiscreteMetric.ofVal 1 := by rfl
/-- Evaluation of `threePointAlmostMap` at `2`. -/
@[simp, grind =] lemma threePointAlmostMap_two :
    threePointAlmostMap (DiscreteMetric.ofVal 2) = DiscreteMetric.ofVal 0 := by rfl

/-- `threePointAlmostMap` satisfies `IsConstAlmostPolynomialContractionWith` with $k = 2$,
$\lambda = 2/3$, $a_1 = a_2 = 1$, and $L_1 = L_2 = 1/2$. -/
theorem isConstAlmostPolynomialContractionWith_threePointAlmostMap :
    IsConstAlmostPolynomialContractionWith 2 (2 / 3) (fun _ ↦ 1) (fun _ ↦ 1 / 2)
      threePointAlmostMap := by
  rw [isConstAlmostPolynomialContractionWith_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, fun _ ↦ zero_lt_one, fun _ ↦ by norm_num,
    fun ⟨i⟩ ⟨j⟩ ↦ ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [threePointAlmostMap_def, DiscreteMetric.dist_ofVal]

/-- `threePointAlmostMap` is a weakly Picard operator on `DiscreteMetric (Fin 3)`. -/
theorem isWeaklyPicardOperator_threePointAlmostMap :
    IsWeaklyPicardOperator threePointAlmostMap :=
  isConstAlmostPolynomialContractionWith_threePointAlmostMap.isWeaklyPicardOperator

/-- The fixed-point set of `threePointAlmostMap` consists of `DiscreteMetric.ofVal 0` and
`DiscreteMetric.ofVal 1`. -/
theorem fixedPoints_threePointAlmostMap :
    fixedPoints threePointAlmostMap = {DiscreteMetric.ofVal 0, DiscreteMetric.ofVal 1} := by
  ext ⟨i⟩
  fin_cases i <;> simp [IsFixedPt, threePointAlmostMap_def, ← DiscreteMetric.val_inj]

/-- `threePointAlmostMap` has exactly two fixed points. -/
theorem ncard_fixedPoints_threePointAlmostMap : (fixedPoints threePointAlmostMap).ncard = 2 := by
  rw [fixedPoints_threePointAlmostMap]
  exact Set.ncard_pair (by simp [← DiscreteMetric.val_inj])

/-- `threePointAlmostMap` is not a Picard operator because its fixed-point set is not a
singleton. -/
theorem not_isPicardOperator_threePointAlmostMap : ¬ IsPicardOperator threePointAlmostMap := by
  intro h
  have h0 : IsFixedPt threePointAlmostMap (DiscreteMetric.ofVal 0) := threePointAlmostMap_zero
  have h1 : IsFixedPt threePointAlmostMap (DiscreteMetric.ofVal 1) := threePointAlmostMap_one
  have heq : DiscreteMetric.ofVal (0 : Fin 3) = DiscreteMetric.ofVal 1 :=
    (h.eq_fixedPoint_of_isFixedPt h0).trans (h.eq_fixedPoint_of_isFixedPt h1).symm
  simp [← DiscreteMetric.val_inj] at heq

/-- Joint intended-domain non-vacuity witness on `DiscreteMetric (Fin 3)` for Proposition 3.4
(`\label{PP}`) and Corollary 3.5 (`\label{CR3.4}`): `threePointAlmostMap` satisfies
`IsConstAlmostPolynomialContractionWith` at degree $k = 2$, is Picard-continuous and a weakly
Picard operator, and admits multiple fixed points (`¬ IsPicardOperator`). -/
theorem nonvacuity_constAlmostPolynomialContraction :
    ∃ (k : ℕ) (lam : ℝ) (a L : Fin k → ℝ)
      (T : DiscreteMetric (Fin 3) → DiscreteMetric (Fin 3)),
      2 ≤ k ∧ IsConstAlmostPolynomialContractionWith k lam a L T ∧
      IsPicardContinuous T ∧ IsWeaklyPicardOperator T ∧ ¬ IsPicardOperator T :=
  ⟨2, 2 / 3, fun _ ↦ 1, fun _ ↦ 1 / 2, threePointAlmostMap, le_rfl,
    isConstAlmostPolynomialContractionWith_threePointAlmostMap,
    isConstAlmostPolynomialContractionWith_threePointAlmostMap.isPicardContinuous,
    isWeaklyPicardOperator_threePointAlmostMap, not_isPicardOperator_threePointAlmostMap⟩

end DiscreteThreePointExample

section DiscontinuousIntervalExample

/-- Right-endpoint step self-mapping on $[0, 1]$ sending $[0, 1)$ to $1/4$ and $1$ to $0$. -/
noncomputable def iccQuarterAlmostStepMap : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  iccRightEndpointStepMap ⟨1 / 4, by norm_num⟩ ⟨0, by norm_num⟩
/-- Explicit definition of `iccQuarterAlmostStepMap`. -/
lemma iccQuarterAlmostStepMap_def :
    iccQuarterAlmostStepMap =
      iccRightEndpointStepMap ⟨1 / 4, by norm_num⟩ ⟨0, by norm_num⟩ := by rfl
/-- Real coercion formula for `iccQuarterAlmostStepMap`. -/
@[simp, grind =] lemma coe_iccQuarterAlmostStepMap_apply (x : Set.Icc (0 : ℝ) 1) :
    (iccQuarterAlmostStepMap x : ℝ) = if (x : ℝ) < 1 then 1 / 4 else 0 := by
  rw [iccQuarterAlmostStepMap_def, iccRightEndpointStepMap_apply]; split_ifs <;> rfl

/-- Base coefficient $a_0(x, y) = |4x^2 - 3x + 1/2| + |4y^2 - 3y + 1/2|$ on $[0, 1]$. -/
noncomputable def iccQuarterAlmostBaseCoeff (x y : Set.Icc (0 : ℝ) 1) : ℝ :=
  |4 * (x : ℝ) ^ 2 - 3 * (x : ℝ) + 1 / 2| + |4 * (y : ℝ) ^ 2 - 3 * (y : ℝ) + 1 / 2|
/-- Explicit definition of `iccQuarterAlmostBaseCoeff`. -/
lemma iccQuarterAlmostBaseCoeff_def (x y : Set.Icc (0 : ℝ) 1) :
    iccQuarterAlmostBaseCoeff x y =
      |4 * (x : ℝ) ^ 2 - 3 * (x : ℝ) + 1 / 2| + |4 * (y : ℝ) ^ 2 - 3 * (y : ℝ) + 1 / 2| := by
  rfl
/-- Evaluation of `iccQuarterAlmostBaseCoeff`. -/
@[simp, grind =] lemma iccQuarterAlmostBaseCoeff_apply (x y : Set.Icc (0 : ℝ) 1) :
    iccQuarterAlmostBaseCoeff x y =
      |4 * (x : ℝ) ^ 2 - 3 * (x : ℝ) + 1 / 2| + |4 * (y : ℝ) ^ 2 - 3 * (y : ℝ) + 1 / 2| := by
  rfl

/-- Coefficient family $(a_0, a_1) = (a_0, 1)$ on $[0, 1]$ for `iccQuarterAlmostStepMap`. -/
noncomputable def iccQuarterAlmostCoeff : Fin 2 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ :=
  ![iccQuarterAlmostBaseCoeff, fun _ _ ↦ 1]
/-- Explicit definition of `iccQuarterAlmostCoeff`. -/
lemma iccQuarterAlmostCoeff_def :
    iccQuarterAlmostCoeff = ![iccQuarterAlmostBaseCoeff, fun _ _ ↦ 1] := by rfl
/-- Evaluation of `iccQuarterAlmostCoeff` at index $0$. -/
@[simp, grind =] lemma iccQuarterAlmostCoeff_zero (x y : Set.Icc (0 : ℝ) 1) :
    iccQuarterAlmostCoeff 0 x y = iccQuarterAlmostBaseCoeff x y := by rfl
/-- Evaluation of `iccQuarterAlmostCoeff` at index $1$. -/
@[simp, grind =] lemma iccQuarterAlmostCoeff_one (x y : Set.Icc (0 : ℝ) 1) :
    iccQuarterAlmostCoeff 1 x y = 1 := by rfl

/-- `iccQuarterAlmostStepMap` is Picard-continuous on $[0, 1]$. -/
theorem isPicardContinuous_iccQuarterAlmostStepMap :
    IsPicardContinuous iccQuarterAlmostStepMap :=
  isPicardContinuous_iccRightEndpointStepMap
    (by norm_num : ((⟨1 / 4, by norm_num⟩ : Set.Icc (0 : ℝ) 1) : ℝ) < 1)

/-- `iccQuarterAlmostStepMap` is discontinuous on $[0, 1]$ due to its jump at $x = 1$. -/
theorem not_continuous_iccQuarterAlmostStepMap : ¬ Continuous iccQuarterAlmostStepMap :=
  not_continuous_iccRightEndpointStepMap zero_lt_one fun h ↦ by
    have hv := congrArg Subtype.val h; norm_num at hv

/-- `iccQuarterAlmostStepMap` satisfies `IsAlmostPolynomialContractionWith` on $[0, 1]$ with
$k = 1$, $\lambda = 1/2$, $L_0 = L_1 = 1$, and `iccQuarterAlmostCoeff`. -/
theorem isAlmostPolynomialContractionWith_iccQuarterAlmostStepMap :
    IsAlmostPolynomialContractionWith 1 (1 / 2) (fun _ ↦ 1) iccQuarterAlmostCoeff
      iccQuarterAlmostStepMap := by
  rw [isAlmostPolynomialContractionWith_iff]
  refine ⟨le_rfl, by norm_num, by norm_num, fun _ ↦ zero_lt_one,
    Fin.forall_fin_two.mpr ⟨fun x y ↦ by
      simp only [Fin.isValue, iccQuarterAlmostCoeff_zero, iccQuarterAlmostBaseCoeff_apply,
        one_div]
      positivity, fun _ _ ↦ by norm_num⟩, fun x y ↦ ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    iccQuarterAlmostCoeff_zero, iccQuarterAlmostCoeff_one, iccQuarterAlmostBaseCoeff_apply,
    Subtype.dist_eq, Real.dist_eq, coe_iccQuarterAlmostStepMap_apply]
  rcases lt_or_eq_of_le x.2.2 with hx | hx <;> rcases lt_or_eq_of_le y.2.2 with hy | hy
  · rw [ite_eq_left hx, ite_eq_left hy]
    have h0 : |4 * (1 / 4 : ℝ) ^ 2 - 3 * (1 / 4) + 1 / 2| = 0 := by norm_num
    rw [h0, sub_self, abs_zero]
    linarith [abs_nonneg (4 * (x : ℝ) ^ 2 - 3 * (x : ℝ) + 1 / 2),
      abs_nonneg (4 * (y : ℝ) ^ 2 - 3 * (y : ℝ) + 1 / 2),
      abs_nonneg ((x : ℝ) - (y : ℝ)), abs_nonneg ((y : ℝ) - 1 / 4)]
  · rw [ite_eq_left hx, hy, ite_eq_right (lt_irrefl (1 : ℝ))]; norm_num
    linarith [abs_nonneg (4 * (x : ℝ) ^ 2 - 3 * (x : ℝ) + 1 / 2), abs_nonneg ((x : ℝ) - 1)]
  · rw [hx, ite_eq_right (lt_irrefl (1 : ℝ)), ite_eq_left hy]; norm_num
    linarith [abs_nonneg (4 * (y : ℝ) ^ 2 - 3 * (y : ℝ) + 1 / 2),
      abs_nonneg (1 - (y : ℝ)), abs_nonneg (y : ℝ)]
  · rw [hx, hy, ite_eq_right (lt_irrefl (1 : ℝ))]; norm_num

/-- `iccQuarterAlmostStepMap` is a weakly Picard operator on $[0, 1]$, obtained from the critical
$j = 1$, $\lambda(1 + L_0) = 1$ branch of `isWeaklyPicardOperator_repaired`. -/
theorem isWeaklyPicardOperator_iccQuarterAlmostStepMap :
    IsWeaklyPicardOperator iccQuarterAlmostStepMap :=
  isAlmostPolynomialContractionWith_iccQuarterAlmostStepMap.isWeaklyPicardOperator_repaired
    isPicardContinuous_iccQuarterAlmostStepMap (j := 1) le_rfl zero_lt_one (fun _ _ ↦ by simp)
    (Or.inr (Or.inl ⟨rfl, by norm_num⟩))

/-- The interior point $1/4 \in [0, 1]$ is a fixed point of `iccQuarterAlmostStepMap`. -/
theorem isFixedPt_iccQuarterAlmostStepMap_quarter :
    IsFixedPt iccQuarterAlmostStepMap ⟨1 / 4, by norm_num⟩ :=
  Subtype.ext (by rw [coe_iccQuarterAlmostStepMap_apply]; norm_num)

/-- The fixed-point set of `iccQuarterAlmostStepMap` on $[0, 1]$ is $\{1 / 4\}$. -/
theorem fixedPoints_iccQuarterAlmostStepMap :
    fixedPoints iccQuarterAlmostStepMap = {⟨1 / 4, by norm_num⟩} := by
  ext x
  simp only [mem_fixedPoints, IsFixedPt, mem_singleton_iff, Subtype.ext_iff,
    coe_iccQuarterAlmostStepMap_apply]
  constructor
  · intro hx
    split_ifs at hx with hlt
    · exact hx.symm
    · exfalso; linarith [x.2.2]
  · intro hx; rw [hx]; norm_num

/-- Joint intended-domain non-vacuity witness on $[0, 1]$: there exists a discontinuous
self-mapping satisfying all hypotheses of `isWeaklyPicardOperator_repaired` at the critical
boundary $j = 1$, $\lambda(1 + L_0) = 1$, and hence forming a weakly Picard operator. -/
theorem exists_discontinuous_repaired_almostPolynomial_icc :
    ∃ (k : ℕ) (lam : ℝ) (L : Fin (k + 1) → ℝ)
      (a : Fin (k + 1) → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ)
      (T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (j : Fin (k + 1)) (A : ℝ),
      IsAlmostPolynomialContractionWith k lam L a T ∧ IsPicardContinuous T ∧ ¬ Continuous T ∧
      1 ≤ (j : ℕ) ∧ 0 < A ∧ (∀ x y, A ≤ a j x y) ∧
      (lam * (1 + L 0) < 1 ∨ ((j : ℕ) = 1 ∧ lam * (1 + L 0) ≤ 1) ∨ ∀ x y, a 0 x y = 0) ∧
      IsWeaklyPicardOperator T :=
  ⟨1, 1 / 2, fun _ ↦ 1, iccQuarterAlmostCoeff, iccQuarterAlmostStepMap, 1, 1,
    isAlmostPolynomialContractionWith_iccQuarterAlmostStepMap,
    isPicardContinuous_iccQuarterAlmostStepMap, not_continuous_iccQuarterAlmostStepMap,
    le_rfl, zero_lt_one, fun _ _ ↦ by simp, Or.inr (Or.inl ⟨rfl, by norm_num⟩),
    isWeaklyPicardOperator_iccQuarterAlmostStepMap⟩

/-- Joint intended-domain non-vacuity witness on $[0, 1]$ for the critical-boundary regime
($j = 1$, $\lambda(1 + L_0) = 1$) of repaired Theorem 3.3 (`\label{T3.3}`). -/
theorem nonvacuity_almostPolynomialContraction_repaired_critical :
    ∃ (k : ℕ) (lam : ℝ) (L : Fin (k + 1) → ℝ)
      (a : Fin (k + 1) → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ)
      (T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (j : Fin (k + 1)) (A : ℝ),
      IsAlmostPolynomialContractionWith k lam L a T ∧ IsPicardContinuous T ∧ ¬ Continuous T ∧
      (j : ℕ) = 1 ∧ lam * (1 + L 0) = 1 ∧ 0 < A ∧ (∀ x y, A ≤ a j x y) ∧
      IsWeaklyPicardOperator T :=
  ⟨1, 1 / 2, fun _ ↦ 1, iccQuarterAlmostCoeff, iccQuarterAlmostStepMap, 1, 1,
    isAlmostPolynomialContractionWith_iccQuarterAlmostStepMap,
    isPicardContinuous_iccQuarterAlmostStepMap, not_continuous_iccQuarterAlmostStepMap,
    rfl, by norm_num, zero_lt_one, fun _ _ ↦ by simp,
    isWeaklyPicardOperator_iccQuarterAlmostStepMap⟩

/-- Joint intended-domain non-vacuity witness on $[0, 1]$ for the strict subcritical regime
($\lambda(1 + L_0) < 1$) of repaired Theorem 3.3 (`isWeaklyPicardOperator_of_mul_add_lt_one`) with
a discontinuous Picard-continuous self-mapping. -/
theorem nonvacuity_almostPolynomialContraction_repaired_subcritical :
    ∃ (k : ℕ) (lam : ℝ) (L : Fin (k + 1) → ℝ)
      (a : Fin (k + 1) → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ)
      (T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (j : Fin (k + 1)) (A : ℝ),
      IsAlmostPolynomialContractionWith k lam L a T ∧ IsPicardContinuous T ∧ ¬ Continuous T ∧
      1 ≤ (j : ℕ) ∧ lam * (1 + L 0) < 1 ∧ 0 < A ∧ (∀ x y, A ≤ a j x y) ∧
      IsWeaklyPicardOperator T := by
  let aSub : Fin 2 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ :=
    ![fun x y ↦ (5 / 6 : ℝ) * ((x : ℝ) * |(x : ℝ) - 1 / 4| + (y : ℝ) * |(y : ℝ) - 1 / 4|),
      fun _ _ ↦ 1]
  have haSub : IsAlmostPolynomialContractionWith 1 (2 / 3) ![1 / 5, 1] aSub
      iccQuarterAlmostStepMap := by
    rw [isAlmostPolynomialContractionWith_iff]
    refine ⟨le_rfl, by norm_num, by norm_num,
      Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
      Fin.forall_fin_two.mpr ⟨fun x y ↦ ?_, fun _ _ ↦ zero_le_one⟩, fun x y ↦ ?_⟩
    · have hx := x.2.1; have hy := y.2.1
      change 0 ≤ (5 / 6 : ℝ) * ((x : ℝ) * |(x : ℝ) - 1 / 4| + (y : ℝ) * |(y : ℝ) - 1 / 4|)
      positivity
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [aSub, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        pow_zero, pow_one, Subtype.dist_eq, Real.dist_eq, coe_iccQuarterAlmostStepMap_apply]
      rcases lt_or_eq_of_le x.2.2 with hx | hx <;> rcases lt_or_eq_of_le y.2.2 with hy | hy
      · rw [ite_eq_left hx, ite_eq_left hy]; norm_num
        have hx0 : 0 ≤ (x : ℝ) * |(x : ℝ) - 1 / 4| := mul_nonneg x.2.1 (abs_nonneg _)
        have hy0 : 0 ≤ (y : ℝ) * |(y : ℝ) - 1 / 4| := mul_nonneg y.2.1 (abs_nonneg _)
        linarith [abs_nonneg ((x : ℝ) - (y : ℝ)), abs_nonneg ((y : ℝ) - 1 / 4)]
      · rw [ite_eq_left hx, hy, ite_eq_right (lt_irrefl (1 : ℝ))]; norm_num
        have hx0 : 0 ≤ (x : ℝ) * |(x : ℝ) - 1 / 4| := mul_nonneg x.2.1 (abs_nonneg _)
        linarith [abs_nonneg ((x : ℝ) - 1)]
      · rw [hx, ite_eq_right (lt_irrefl (1 : ℝ)), ite_eq_left hy]; norm_num
        have hy0 : 0 ≤ (y : ℝ) * |(y : ℝ) - 1 / 4| := mul_nonneg y.2.1 (abs_nonneg _)
        linarith [abs_nonneg (1 - (y : ℝ)), abs_nonneg (y : ℝ)]
      · rw [hx, hy, ite_eq_right (lt_irrefl (1 : ℝ))]; norm_num
  have hμ : (2 / 3 : ℝ) * (1 + (![1 / 5, (1 : ℝ)] : Fin 2 → ℝ) 0) < 1 := by norm_num
  have hwp : IsWeaklyPicardOperator iccQuarterAlmostStepMap :=
    haSub.isWeaklyPicardOperator_of_mul_add_lt_one isPicardContinuous_iccQuarterAlmostStepMap
      (j := 1) le_rfl zero_lt_one (fun _ _ ↦ by simp [aSub]) hμ
  exact ⟨1, 2 / 3, ![1 / 5, 1], aSub, iccQuarterAlmostStepMap, 1, 1, haSub,
    isPicardContinuous_iccQuarterAlmostStepMap, not_continuous_iccQuarterAlmostStepMap,
    le_rfl, hμ, zero_lt_one, fun _ _ ↦ by simp [aSub], hwp⟩

end DiscontinuousIntervalExample

end Papers.arxiv_2406_03446
