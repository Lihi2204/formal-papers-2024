module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc
   Thang, "A Hyper-Transformer model for Controllable Pareto Front Learning with Split
   Feasibility Constraints", arXiv:2402.05955 (v1), https://arxiv.org/abs/2402.05955. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2402_05955.Basic
public import Papers.arxiv_2402_05955.HyperNetworks
public import Papers.arxiv_2402_05955.SplitFeasibility
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Controllable Pareto Front Learning, Problem `(LP)`, and Algorithm 1

Formalization of Section 4 (`\label{LP}`, and the Section 4.4 Remark) of Tran Anh Tuan, Nguyen
Viet Dung, and Tran Ngoc
Thang, *"A Hyper-Transformer model for Controllable Pareto Front Learning with Split Feasibility
Constraints"* (`arXiv:2402.05955v1`), proved entirely under standard Lean axioms.

## Main declarations

- **Shifted weighted Chebyshev scalarization and box normality**: `chebyshevShiftedObj` with
  supremum, continuity, measurability, and `Multiobjective.chebyshevObj` bridges; box-normality
  erratum `not_isNormalInNonneg_box_of_pos` and coordinate-shift repair
  `isNormalInNonneg_shiftedBox`.
- **Problem `(LP)` and Theorem 4.1**: `IsLpFeasible`, `lpObjective`, `IsLpOptimal`,
  `IsLpParamOptimal`, boundary/lower-bound errata counterexamples
  (`counterexample_thm4_1_boundary_lower_bound`, `counterexample_lp_lower_bound_violated`), sharp
  repaired Theorem 4.1 (`exists_pos_simplex_chebyshevMin_of_isWeaklyEfficient`), converse
  (`isWeaklyEfficient_of_isMinOn_chebyshevShiftedObj_upper`), and Dirichlet expectation lifting
  (`isLpOptimal_of_ae_isMinOn`).
- **Algorithm 1, Theorem 4.4, and Section 4.4 Remark**: `alg1Step`, `alg1Iter`,
  `IsAlg1StationaryPoint`, `IsScalarizedStationaryPoint`, three counterexamples documenting the
  hypotheses required by Theorem 4.4 (`counterexample_thm4_4_nonzero_not_surjective`,
  `counterexample_thm4_4_chebyshev_nondiff`, `counterexample_thm4_4_pointwise_not_neighborhood`),
  sharp repaired theorems (`thm4_4_repaired_smooth_pseudoconvex`,
  `thm4_4_repaired_constrained_pseudoconvex`, `thm4_4_repaired_constrained_convex`,
  `thm4_4_repaired_neighborhood`, `thm4_4_repaired_neighborhood_on`), and Section 4.4 Remark
  (`thm4_4_remark_weakPareto_of_neighborhood`, `thm4_4_remark_ae_smop_of_dirichlet`).
- **Joint Section 4 non-vacuity witness**: `exists_cvx1_lp_joint_witness` on `CVX1` exhibiting a
  globally `(LP)`-optimal measurable selector for `Dir(![1, 1])` generating `(SMOP)` solutions.

## Source correspondence & errata

1. `cas-sc-template.tex:471`: claims a box `Q = ∏ [a_i, b_i]` with `a_i ≥ 0` is normal. This
   fails whenever some `a_{i₀} > 0` (`not_isNormalInNonneg_box_of_pos`) and holds after the
   coordinate transfer `y ↦ y - a` (`isNormalInNonneg_shiftedBox`).
2. Theorem 4.1 (`\label{t4.1}`, `cas-sc-template.tex:478-480`): fails when `F x*` lies on the
   lower boundary `a_i = f_i(x*)` (`counterexample_thm4_1_boundary_lower_bound` on `CVX1`), and
   `(LP)` omits `a ≤ F(h(r, φ))` (`counterexample_lp_lower_bound_violated`). Strict lower bounds
   `∀ i, a i < F xStar i` yield a positive simplex vector `r` for `chebyshevShiftedObj`.
3. Theorem 4.4 (`\label{t4.4}`, `cas-sc-template.tex:605-633`): requires surjective (not merely
   nonzero) Jacobian `fderiv`, differentiability of the scalarization (which `max` fails at active
   ties), interiority or constrained pseudoconvexity, and stationarity on a neighborhood `U`
   rather than at a single `rHat`.
-/

public section

namespace Papers.arxiv_2402_05955

open Filter Topology MeasureTheory
open scoped Pointwise

/-! ### 1. Shifted Weighted Chebyshev Scalarization and Box Normality -/

section ShiftedChebyshev

/-- Shifted weighted Chebyshev scalarization
`max_i r_i (F x i - a i)` (`cas-sc-template.tex:471`). -/
def chebyshevShiftedObj {n m : ℕ} [NeZero m] (r a : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ r i * (F x i - a i)

/-- Function-level definitional equality for `chebyshevShiftedObj`. -/
theorem chebyshevShiftedObj_def {n m : ℕ} [NeZero m] (r a : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    chebyshevShiftedObj r a F =
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ r i * (F x i - a i) := by rfl

/-- Pointwise evaluation formula for `chebyshevShiftedObj`. -/
@[simp, grind =]
theorem chebyshevShiftedObj_apply {n m : ℕ} [NeZero m] (r a : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    chebyshevShiftedObj r a F x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ r i * (F x i - a i) := by rfl

/-- Each weighted shifted coordinate is bounded above by `chebyshevShiftedObj`. -/
theorem le_chebyshevShiftedObj {n m : ℕ} [NeZero m] (r a : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    r i * (F x i - a i) ≤ chebyshevShiftedObj r a F x :=
  Finset.le_sup' (fun j ↦ r j * (F x j - a j)) (Finset.mem_univ i)

/-- Upper-bound characterization of `chebyshevShiftedObj`. -/
theorem chebyshevShiftedObj_le_iff {n m : ℕ} [NeZero m] {r a : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    chebyshevShiftedObj r a F x ≤ c ↔ ∀ i : Fin m, r i * (F x i - a i) ≤ c := by
  simp only [chebyshevShiftedObj_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

/-- Strict upper-bound characterization of `chebyshevShiftedObj`. -/
theorem chebyshevShiftedObj_lt_iff {n m : ℕ} [NeZero m] {r a : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    chebyshevShiftedObj r a F x < c ↔ ∀ i : Fin m, r i * (F x i - a i) < c := by
  simp only [chebyshevShiftedObj_apply, Finset.sup'_lt_iff, Finset.mem_univ, forall_true_left]

/-- Whenever `∀ i, a i ≤ F x i`, `chebyshevShiftedObj` agrees with
`Multiobjective.chebyshevObj`. -/
theorem chebyshevShiftedObj_eq_chebyshevObj {n m : ℕ} [NeZero m] {r a : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, a i ≤ F x i) :
    chebyshevShiftedObj r a F x = Multiobjective.chebyshevObj r a F x :=
  (Multiobjective.chebyshevObj_eq_sup'_sub ha).symm

private lemma chebyshevShiftedObj_fin2 {n : ℕ} (r a : Fin 2 → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    chebyshevShiftedObj r a F x = max (r 0 * (F x 0 - a 0)) (r 1 * (F x 1 - a 1)) := by
  refine le_antisymm (chebyshevShiftedObj_le_iff.mpr fun i ↦ ?_)
    (max_le (le_chebyshevShiftedObj r a F x 0) (le_chebyshevShiftedObj r a F x 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.sup' hs fun i ↦ f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hfn : (fun x ↦ (insert a t).sup' hs fun i ↦ f i x) =
          fun x ↦ max (f a x) (t.sup' ht fun i ↦ f i x) := by
        ext x; exact Finset.sup'_insert ht (fun i ↦ f i x)
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ s.sup' hs fun i ↦ f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hfn : (fun x ↦ (insert a t).sup' hs fun i ↦ f i x) =
          fun x ↦ max (f a x) (t.sup' ht fun i ↦ f i x) := by
        ext x; exact Finset.sup'_insert ht (fun i ↦ f i x)
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `chebyshevShiftedObj r a F` when every coordinate of `F` is continuous. -/
theorem continuous_chebyshevShiftedObj {n m : ℕ} [NeZero m] {r a : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hF : ∀ i, Continuous fun x ↦ F x i) :
    Continuous (chebyshevShiftedObj r a F) := by
  rw [chebyshevShiftedObj_def]
  exact continuous_finset_sup' Finset.univ_nonempty fun i _ ↦
    continuous_const.mul ((hF i).sub continuous_const)

/-- Measurability of `chebyshevShiftedObj r a F` when every coordinate of `F` is measurable. -/
theorem measurable_chebyshevShiftedObj {n m : ℕ} [NeZero m] {r a : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hF : ∀ i, Measurable fun x ↦ F x i) :
    Measurable (chebyshevShiftedObj r a F) := by
  rw [chebyshevShiftedObj_def]
  exact measurable_finset_sup' Finset.univ_nonempty fun i _ ↦
    measurable_const.mul ((hF i).sub measurable_const)

/-- Joint measurability of `r ↦ chebyshevShiftedObj r.ofLp a F (h r)` when `h` and all
coordinates of `F` are measurable. -/
theorem measurable_chebyshevShiftedObj_comp {n m : ℕ} [NeZero m] {a : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ i, Measurable fun x ↦ F x i) (hh : Measurable h) :
    Measurable fun r : EuclideanSpace ℝ (Fin m) ↦ chebyshevShiftedObj r.ofLp a F (h r) := by
  refine measurable_finset_sup' Finset.univ_nonempty fun i _ ↦ ?_
  have hr : Measurable fun r : EuclideanSpace ℝ (Fin m) ↦ r i :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable
  exact hr.mul (((hF i).comp hh).sub measurable_const)

/-- **Box-normality erratum (`cas-sc-template.tex:471`)**: a nonempty box `Set.Icc a b` is
never normal in the nonnegative orthant whenever at least one lower bound `a i₀` is strictly
positive. -/
theorem not_isNormalInNonneg_box_of_pos {m : ℕ} {a b : Fin m → ℝ} (hab : a ≤ b)
    {i₀ : Fin m} (ha : 0 < a i₀) : ¬ Multiobjective.IsNormalInNonneg (Set.Icc a b) :=
  Multiobjective.not_isNormalInNonneg_Icc_of_pos hab ha

/-- Coordinate transfer `y ↦ y - a` sends the box `Set.Icc a b` onto `Set.Icc 0 (b - a)`. -/
theorem shiftedBox_eq_Icc_zero {m : ℕ} (a b : Fin m → ℝ) :
    (fun y : Fin m → ℝ ↦ y - a) '' Set.Icc a b = Set.Icc 0 (b - a) := by
  ext z; simp only [Set.mem_image, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.sub_apply]
  refine ⟨fun ⟨y, ⟨hay, hyb⟩, hyz⟩ ↦ hyz ▸ ⟨fun i ↦ sub_nonneg.mpr (hay i),
      fun i ↦ sub_le_sub_right (hyb i) (a i)⟩,
    fun ⟨hz0, hzb⟩ ↦ ⟨z + a, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, add_sub_cancel_right z a⟩⟩
  · simp only [Pi.add_apply]; linarith [hz0 i]
  · simp only [Pi.add_apply]; linarith [hzb i]

/-- Any zero-anchored box `Set.Icc (0 : Fin m → ℝ) (b - a)` is normal in `Set.Ici 0`. -/
theorem isNormalInNonneg_Icc_zero_sub {m : ℕ} (a b : Fin m → ℝ) :
    Multiobjective.IsNormalInNonneg (Set.Icc (0 : Fin m → ℝ) (b - a)) :=
  Multiobjective.isNormalInNonneg_Icc_zero (b - a)

/-- **Coordinate-transfer repair**: after subtracting `a`, `(fun y ↦ y - a) '' Set.Icc a b`
is always normal in `Set.Ici 0`. -/
theorem isNormalInNonneg_shiftedBox {m : ℕ} (a b : Fin m → ℝ) :
    Multiobjective.IsNormalInNonneg ((fun y : Fin m → ℝ ↦ y - a) '' Set.Icc a b) := by
  rw [shiftedBox_eq_Icc_zero]; exact isNormalInNonneg_Icc_zero_sub a b

end ShiftedChebyshev

/-! ### 2. Problem `(LP)` and Theorem 4.1 -/

section ProblemLP

/-- Almost-sure feasibility for Problem `(LP)` under `dirichletMeasure α`
(`cas-sc-template.tex:472-477`). -/
def IsLpFeasible {n m : ℕ} (α : Fin m → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (b : Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α, h r ∈ X ∧ F (h r) ≤ b

/-- Definitional equality for `IsLpFeasible`. -/
theorem isLpFeasible_def {n m : ℕ} (α : Fin m → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (b : Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    IsLpFeasible α X F b h =
      (∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α, h r ∈ X ∧ F (h r) ≤ b) := by rfl

/-- Logical characterization of `IsLpFeasible`. -/
@[simp, grind =]
theorem isLpFeasible_iff {n m : ℕ} {α : Fin m → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {b : Fin m → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} :
    IsLpFeasible α X F b h ↔
      ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α, h r ∈ X ∧ F (h r) ≤ b := by rfl

/-- Pointwise feasibility over all positive simplex weights yields `IsLpFeasible`. -/
theorem IsLpFeasible.of_pos_simplex {n m : ℕ} {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {b : Fin m → ℝ} {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ r : EuclideanSpace ℝ (Fin m), (∀ i, 0 < r i) → ∑ i, r i = 1 →
      h r ∈ X ∧ F (h r) ≤ b) :
    IsLpFeasible α X F b h := by
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := α),
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := α)] with r hrpos hrsum
  exact hf r hrpos hrsum

/-- Expectation objective of Problem `(LP)`:
`𝔼_{r ~ Dir(α)} [chebyshevShiftedObj r.ofLp a F (h r)]`. -/
noncomputable def lpObjective {n m : ℕ} [NeZero m] (α a : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ r, chebyshevShiftedObj r.ofLp a F (h r) ∂TauCeti.Probability.dirichletMeasure α

/-- Function-level definitional equality for `lpObjective`. -/
theorem lpObjective_def {n m : ℕ} [NeZero m] (α a : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    lpObjective α a F = fun h ↦
      ∫ r, chebyshevShiftedObj r.ofLp a F (h r) ∂TauCeti.Probability.dirichletMeasure α := by rfl

/-- Pointwise evaluation formula for `lpObjective`. -/
@[simp, grind =]
theorem lpObjective_apply {n m : ℕ} [NeZero m] (α a : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    lpObjective α a F h =
      ∫ r, chebyshevShiftedObj r.ofLp a F (h r) ∂TauCeti.Probability.dirichletMeasure α := by rfl

/-- Global optimality predicate for measurable policies solving Problem `(LP)`. -/
def IsLpOptimal {n m : ℕ} [NeZero m] (α : Fin m → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (a b : Fin m → ℝ)
    (hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) : Prop :=
  Measurable hStar ∧ IsLpFeasible α X F b hStar ∧
    Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (hStar r))
      (TauCeti.Probability.dirichletMeasure α) ∧
    ∀ h, Measurable h → IsLpFeasible α X F b h →
      Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (h r))
        (TauCeti.Probability.dirichletMeasure α) →
      lpObjective α a F hStar ≤ lpObjective α a F h

/-- Definitional equality for `IsLpOptimal`. -/
theorem isLpOptimal_def {n m : ℕ} [NeZero m] (α : Fin m → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (a b : Fin m → ℝ) (hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    IsLpOptimal α X F a b hStar =
      (Measurable hStar ∧ IsLpFeasible α X F b hStar ∧
        Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (hStar r))
          (TauCeti.Probability.dirichletMeasure α) ∧
        ∀ h, Measurable h → IsLpFeasible α X F b h →
          Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (h r))
            (TauCeti.Probability.dirichletMeasure α) →
          lpObjective α a F hStar ≤ lpObjective α a F h) := by rfl

/-- Logical characterization of `IsLpOptimal`. -/
@[simp, grind =]
theorem isLpOptimal_iff {n m : ℕ} [NeZero m] {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {a b : Fin m → ℝ} {hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} :
    IsLpOptimal α X F a b hStar ↔
      Measurable hStar ∧ IsLpFeasible α X F b hStar ∧
        Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (hStar r))
          (TauCeti.Probability.dirichletMeasure α) ∧
        ∀ h, Measurable h → IsLpFeasible α X F b h →
          Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (h r))
            (TauCeti.Probability.dirichletMeasure α) →
          lpObjective α a F hStar ≤ lpObjective α a F h := by rfl

/-- Measurability projection for `IsLpOptimal`. -/
theorem IsLpOptimal.measurable {n m : ℕ} [NeZero m] {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {a b : Fin m → ℝ} {hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (h : IsLpOptimal α X F a b hStar) : Measurable hStar := h.1

/-- Feasibility projection for `IsLpOptimal`. -/
theorem IsLpOptimal.feasible {n m : ℕ} [NeZero m] {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {a b : Fin m → ℝ} {hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (h : IsLpOptimal α X F a b hStar) : IsLpFeasible α X F b hStar := h.2.1

/-- Integrability projection for `IsLpOptimal`. -/
theorem IsLpOptimal.integrable {n m : ℕ} [NeZero m] {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {a b : Fin m → ℝ} {hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (h : IsLpOptimal α X F a b hStar) :
    Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (hStar r))
      (TauCeti.Probability.dirichletMeasure α) := h.2.2.1

/-- Parametric global optimality predicate for Problem `(LP)` over parameter space `Φ`
(`cas-sc-template.tex:472-477`). -/
def IsLpParamOptimal {n m : ℕ} [NeZero m] {Φ : Type*} (α : Fin m → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (a b : Fin m → ℝ) (h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n))
    (φStar : Φ) : Prop :=
  Measurable (fun r ↦ h r φStar) ∧ IsLpFeasible α X F b (fun r ↦ h r φStar) ∧
    Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (h r φStar))
      (TauCeti.Probability.dirichletMeasure α) ∧
    ∀ φ : Φ, Measurable (fun r ↦ h r φ) → IsLpFeasible α X F b (fun r ↦ h r φ) →
      Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (h r φ))
        (TauCeti.Probability.dirichletMeasure α) →
      lpObjective α a F (fun r ↦ h r φStar) ≤ lpObjective α a F (fun r ↦ h r φ)

/-- Definitional equality for `IsLpParamOptimal`. -/
theorem isLpParamOptimal_def {n m : ℕ} [NeZero m] {Φ : Type*} (α : Fin m → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (a b : Fin m → ℝ) (h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n))
    (φStar : Φ) :
    IsLpParamOptimal α X F a b h φStar =
      (Measurable (fun r ↦ h r φStar) ∧ IsLpFeasible α X F b (fun r ↦ h r φStar) ∧
        Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (h r φStar))
          (TauCeti.Probability.dirichletMeasure α) ∧
        ∀ φ : Φ, Measurable (fun r ↦ h r φ) → IsLpFeasible α X F b (fun r ↦ h r φ) →
          Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (h r φ))
            (TauCeti.Probability.dirichletMeasure α) →
          lpObjective α a F (fun r ↦ h r φStar) ≤ lpObjective α a F (fun r ↦ h r φ)) := by rfl

/-- Logical characterization of `IsLpParamOptimal`. -/
@[simp, grind =]
theorem isLpParamOptimal_iff {n m : ℕ} [NeZero m] {Φ : Type*} {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {a b : Fin m → ℝ} {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)}
    {φStar : Φ} :
    IsLpParamOptimal α X F a b h φStar ↔
      Measurable (fun r ↦ h r φStar) ∧ IsLpFeasible α X F b (fun r ↦ h r φStar) ∧
        Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (h r φStar))
          (TauCeti.Probability.dirichletMeasure α) ∧
        ∀ φ : Φ, Measurable (fun r ↦ h r φ) → IsLpFeasible α X F b (fun r ↦ h r φ) →
          Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (h r φ))
            (TauCeti.Probability.dirichletMeasure α) →
          lpObjective α a F (fun r ↦ h r φStar) ≤ lpObjective α a F (fun r ↦ h r φ) := by rfl

/-- Non-parametric `IsLpOptimal` at `fun r ↦ h r φStar` implies `IsLpParamOptimal`. -/
theorem IsLpOptimal.to_isLpParamOptimal {n m : ℕ} [NeZero m] {Φ : Type*} {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {a b : Fin m → ℝ} {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)}
    {φStar : Φ} (hopt : IsLpOptimal α X F a b (fun r ↦ h r φStar)) :
    IsLpParamOptimal α X F a b h φStar :=
  ⟨hopt.measurable, hopt.feasible, hopt.integrable, fun _ hm hf hi ↦ hopt.2.2.2 _ hm hf hi⟩

/-- **Theorem 4.1 erratum counterexample (`cas-sc-template.tex:478-480`)**: on `CVX1` with
`a = 0`, `b = ![1, 1]`, and `xStar = 0`, `xStar` is an `(SMOP)` solution, yet no positive
`r` makes `xStar` a shifted or canonical Chebyshev minimizer over `{x ∈ cvx1Set | cvx1Obj x ≤ b}`
or `cvx1Set`. -/
theorem counterexample_thm4_1_boundary_lower_bound :
    let a : Fin 2 → ℝ := 0
    let b : Fin 2 → ℝ := ![1, 1]
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    IsSmopSolution cvx1Set cvx1Obj (Set.Icc a b) xStar ∧
      ∀ r : Fin 2 → ℝ, (∀ i, 0 < r i) →
        ¬ IsMinOn (chebyshevShiftedObj r a cvx1Obj) {x ∈ cvx1Set | cvx1Obj x ≤ b} xStar ∧
        ¬ IsMinOn (chebyshevShiftedObj r a cvx1Obj) cvx1Set xStar ∧
        ¬ IsMinOn (Multiobjective.chebyshevObj r a cvx1Obj)
          {x ∈ cvx1Set | cvx1Obj x ≤ b} xStar := by
  intro a b xStar
  have hx0 : xStar ∈ cvx1Set := by rw [mem_cvx1Set_iff]; norm_num [xStar]
  have hFx0 : cvx1Obj xStar ∈ Set.Icc a b :=
    ⟨Fin.forall_fin_two.mpr ⟨by norm_num [a, xStar], by norm_num [a, xStar]⟩,
      Fin.forall_fin_two.mpr ⟨by norm_num [b, xStar], by norm_num [b, xStar]⟩⟩
  refine ⟨isSmopSolution_iff.mpr ⟨weakParetoSet_cvx1.symm ▸ hx0, hFx0⟩, fun r hr ↦ ?_⟩
  have hr0 := hr 0; have hr1 := hr 1
  let t : ℝ := min (1 / 2 : ℝ) (r 1 / (2 * r 0))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr1 (by positivity))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_ratio : t ≤ r 1 / (2 * r 0) := min_le_right _ _
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
  have hx_coord : x 0 = t := by simp [x]
  have hx_mem : x ∈ cvx1Set := by
    rw [mem_cvx1Set_iff, hx_coord]; exact ⟨ht_pos.le, ht_le_half.trans (by norm_num)⟩
  have hx_ub : cvx1Obj x ≤ b := Fin.forall_fin_two.mpr ⟨by simp [hx_coord, b]; linarith, by
    simp only [cvx1Obj_apply, hx_coord, b, Matrix.cons_val_one, Matrix.cons_val_zero]
    have ht1 : t ≤ 1 := ht_le_half.trans (by norm_num); nlinarith⟩
  have hval_xStar : chebyshevShiftedObj r a cvx1Obj xStar = r 1 := by
    rw [chebyshevShiftedObj_fin2]; simp [a, xStar, hr1.le]
  have hval_x_lt : chebyshevShiftedObj r a cvx1Obj x < r 1 := by
    rw [chebyshevShiftedObj_fin2, max_lt_iff]
    simp only [cvx1Obj_apply, hx_coord, Matrix.cons_val_zero, Matrix.cons_val_one, a,
      Pi.zero_apply, sub_zero]
    refine ⟨?_, ?_⟩
    · calc r 0 * t ≤ r 0 * (r 1 / (2 * r 0)) := mul_le_mul_of_nonneg_left ht_le_ratio hr0.le
        _ = r 1 / 2 := by field_simp [hr0.ne']
        _ < r 1 := by linarith
    · have ht1 : t ≤ 1 := ht_le_half.trans (by norm_num)
      nlinarith [show (t - 1) ^ 2 < 1 by nlinarith]
  have hnot_sub : ¬ IsMinOn (chebyshevShiftedObj r a cvx1Obj)
      {x ∈ cvx1Set | cvx1Obj x ≤ b} xStar := fun hmin ↦ by
    have hle : chebyshevShiftedObj r a cvx1Obj xStar ≤ chebyshevShiftedObj r a cvx1Obj x :=
      hmin ⟨hx_mem, hx_ub⟩
    linarith [hval_xStar, hval_x_lt]
  have hnot_X : ¬ IsMinOn (chebyshevShiftedObj r a cvx1Obj) cvx1Set xStar := fun hmin ↦
    hnot_sub (hmin.of_subset fun _ h ↦ h.1)
  have hnot_can : ¬ IsMinOn (Multiobjective.chebyshevObj r a cvx1Obj)
      {x ∈ cvx1Set | cvx1Obj x ≤ b} xStar := fun hmin ↦ by
    have hx_lb : ∀ i, a i ≤ cvx1Obj x i := Fin.forall_fin_two.mpr
      ⟨by simp [a, hx_coord, ht_pos.le], by simp [a, sq_nonneg]⟩
    have hle : Multiobjective.chebyshevObj r a cvx1Obj xStar ≤
        Multiobjective.chebyshevObj r a cvx1Obj x := hmin ⟨hx_mem, hx_ub⟩
    rw [← chebyshevShiftedObj_eq_chebyshevObj hFx0.1,
      ← chebyshevShiftedObj_eq_chebyshevObj hx_lb] at hle
    linarith [hval_xStar, hval_x_lt]
  exact ⟨hnot_sub, hnot_X, hnot_can⟩

/-- **Problem `(LP)` lower-bound omission erratum (`cas-sc-template.tex:472-476, 481`)**:
`(LP)` drops `a ≤ F (h r)`. Even when `IsConvexMOP X F` holds and `(SMOP)` on `Set.Icc a b` is
nonempty, an `(LP)`-optimal policy `hStar` can violate `a ≤ F (hStar r)` everywhere. -/
theorem counterexample_lp_lower_bound_violated :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := cvx1Set
    let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![x 0, 0]
    let a : Fin 2 → ℝ := ![1 / 2, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let α : Fin 2 → ℝ := ![1, 1]
    let hStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    IsConvexMOP X F ∧
      IsSmopSolution X F (Set.Icc a b) (EuclideanSpace.single 0 (1 / 2)) ∧
      IsLpOptimal α X F a b hStar ∧
      ∀ r, ¬ (a ≤ F (hStar r)) ∧ ¬ IsSmopSolution X F (Set.Icc a b) (hStar r) := by
  intro X F a b α hStar
  have hX_conv : Convex ℝ X := isConvexMOP_cvx1.convex
  have hF_conv : ∀ i, ConvexOn ℝ X (fun x ↦ F x i) := fun i ↦ by
    fin_cases i
    · simpa [F] using isConvexMOP_cvx1.convexOn 0
    · simpa [F] using convexOn_const (0 : ℝ) hX_conv
  have hcmop : IsConvexMOP X F :=
    isConvexMOP_iff.mpr ⟨isConvexMOP_cvx1.nonempty, hX_conv, hF_conv, fun i ↦ ⟨0, by
      rintro _ ⟨x, hx, rfl⟩
      fin_cases i <;> [exact (mem_cvx1Set_iff.mp hx).1; simp [F]]⟩⟩
  have hsmop : IsSmopSolution X F (Set.Icc a b) (EuclideanSpace.single 0 (1 / 2)) :=
    isSmopSolution_iff.mpr ⟨(Multiobjective.mem_weakParetoSet_iff.trans
        Multiobjective.isWeaklyEfficient_iff).mpr ⟨by rw [mem_cvx1Set_iff]; norm_num,
        fun _ _ hdom ↦ by have := hdom 1; simp [F] at this⟩,
      ⟨Fin.forall_fin_two.mpr ⟨by norm_num [F, a], by norm_num [F, a]⟩,
        Fin.forall_fin_two.mpr ⟨by norm_num [F, b], by norm_num [F, b]⟩⟩⟩
  have hfeas : IsLpFeasible α X F b hStar := IsLpFeasible.of_pos_simplex fun _ _ _ ↦
    ⟨by rw [mem_cvx1Set_iff]; norm_num [hStar],
      Fin.forall_fin_two.mpr ⟨by norm_num [F, b, hStar], by norm_num [F, b, hStar]⟩⟩
  have hval_zero : ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
      chebyshevShiftedObj r.ofLp a F (hStar r) = 0 := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := α)] with r hr
    rw [chebyshevShiftedObj_fin2]
    simp only [F, hStar, PiLp.zero_apply, a, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
      mul_zero, zero_sub]
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (hr 0).le (by norm_num))
  have hint : Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (hStar r))
      (TauCeti.Probability.dirichletMeasure α) :=
    (integrable_zero _ _ _).congr (hval_zero.mono fun _ h ↦ h.symm)
  have hopt : IsLpOptimal α X F a b hStar := ⟨measurable_const, hfeas, hint, fun h _ _ _ ↦ by
    have hlhs : lpObjective α a F hStar = 0 := by
      rw [lpObjective_apply, integral_congr_ae hval_zero, integral_zero]
    rw [hlhs, lpObjective_apply]
    exact integral_nonneg fun r ↦ by
      have h1 := le_chebyshevShiftedObj r.ofLp a F (h r) 1
      simp only [F, a, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, mul_zero] at h1
      exact h1⟩
  refine ⟨hcmop, hsmop, hopt, fun r ↦ ?_⟩
  have hnot_le : ¬ (a ≤ F (hStar r)) := fun hle ↦ by
    have h0 := hle 0
    simp only [a, F, hStar, PiLp.zero_apply, Matrix.cons_val_zero] at h0
    linarith
  exact ⟨hnot_le, fun hs ↦ hnot_le (isSmopSolution_iff.mp hs).2.1⟩

/-- **Repaired Theorem 4.1 (`\label{t4.1}`, `cas-sc-template.tex:478-480`)**:
If `xStar ∈ Multiobjective.weakParetoSet X F` satisfies `F xStar ≤ b` and `∀ i, a i < F xStar i`,
then `r i := (F xStar i - a i)⁻¹ / ∑ j, (F xStar j - a j)⁻¹` is a positive simplex vector for
which `xStar` minimizes `chebyshevShiftedObj r a F` over `{x ∈ X | F x ≤ b}` and `X`, and
minimizes `Multiobjective.chebyshevObj r a F` over `{x ∈ X | a ≤ F x ∧ F x ≤ b}`. -/
theorem exists_pos_simplex_chebyshevMin_of_isWeaklyEfficient {n m : ℕ} [NeZero m]
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {a b : Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxW : xStar ∈ Multiobjective.weakParetoSet X F) (_hxb : F xStar ≤ b)
    (hxa : ∀ i, a i < F xStar i) :
    let r : Fin m → ℝ := fun i ↦ (F xStar i - a i)⁻¹ / ∑ j : Fin m, (F xStar j - a j)⁻¹
    (∀ i, 0 < r i) ∧ (∑ i : Fin m, r i = 1) ∧
      IsMinOn (chebyshevShiftedObj r a F) {x ∈ X | F x ≤ b} xStar ∧
      IsMinOn (chebyshevShiftedObj r a F) X xStar ∧
      IsMinOn (Multiobjective.chebyshevObj r a F) {x ∈ X | a ≤ F x ∧ F x ≤ b} xStar := by
  intro r
  let S : ℝ := ∑ j : Fin m, (F xStar j - a j)⁻¹
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (sub_pos.mpr (hxa j))) Finset.univ_nonempty
  have hr_pos : ∀ i, 0 < r i := fun i ↦ div_pos (inv_pos.mpr (sub_pos.mpr (hxa i))) hS_pos
  have hr_sum : ∑ i : Fin m, r i = 1 := by
    simp only [r, ← Finset.sum_div]; exact div_self hS_pos.ne'
  have hr_eq : ∀ i, r i * (F xStar i - a i) = S⁻¹ := fun i ↦ by
    have hne : F xStar i - a i ≠ 0 := (sub_pos.mpr (hxa i)).ne'
    calc r i * (F xStar i - a i)
        = ((F xStar i - a i)⁻¹ * (F xStar i - a i)) / S := by dsimp [r]; ring
      _ = S⁻¹ := by rw [inv_mul_cancel₀ hne, one_div]
  have hval_xStar : chebyshevShiftedObj r a F xStar = S⁻¹ := by
    refine le_antisymm (chebyshevShiftedObj_le_iff.mpr fun i ↦ (hr_eq i).le) ?_
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin m))
    calc S⁻¹ = r i₀ * (F xStar i₀ - a i₀) := (hr_eq i₀).symm
      _ ≤ chebyshevShiftedObj r a F xStar := le_chebyshevShiftedObj r a F xStar i₀
  have hmin_X : IsMinOn (chebyshevShiftedObj r a F) X xStar := fun x hx ↦ by
    change chebyshevShiftedObj r a F xStar ≤ chebyshevShiftedObj r a F x
    rw [hval_xStar]
    have hnw := ((Multiobjective.mem_weakParetoSet_iff.trans
      Multiobjective.isWeaklyEfficient_iff).mp hxW).2 x hx
    rw [Multiobjective.stronglyDominates_iff] at hnw; push Not at hnw
    obtain ⟨i₀, hi₀⟩ := hnw
    calc S⁻¹ = r i₀ * (F xStar i₀ - a i₀) := (hr_eq i₀).symm
      _ ≤ r i₀ * (F x i₀ - a i₀) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hi₀ (a i₀)) (hr_pos i₀).le
      _ ≤ chebyshevShiftedObj r a F x := le_chebyshevShiftedObj r a F x i₀
  have hmin_sub : IsMinOn (chebyshevShiftedObj r a F) {x ∈ X | F x ≤ b} xStar :=
    hmin_X.of_subset fun _ hx ↦ hx.1
  have hmin_can : IsMinOn (Multiobjective.chebyshevObj r a F)
      {x ∈ X | a ≤ F x ∧ F x ≤ b} xStar := fun x hx ↦ by
    change Multiobjective.chebyshevObj r a F xStar ≤ Multiobjective.chebyshevObj r a F x
    rw [← chebyshevShiftedObj_eq_chebyshevObj (fun i ↦ (hxa i).le),
      ← chebyshevShiftedObj_eq_chebyshevObj hx.2.1]
    exact hmin_X hx.1
  exact ⟨hr_pos, hr_sum, hmin_sub, hmin_X, hmin_can⟩

/-- Repaired Theorem 4.1 directly from `IsSmopSolution X F (Set.Icc a b) xStar` under strict
lower bounds `∀ i, a i < F xStar i`. -/
theorem exists_pos_simplex_chebyshevMin_of_isSmopSolution {n m : ℕ} [NeZero m]
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {a b : Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxS : IsSmopSolution X F (Set.Icc a b) xStar) (hxa : ∀ i, a i < F xStar i) :
    let r : Fin m → ℝ := fun i ↦ (F xStar i - a i)⁻¹ / ∑ j : Fin m, (F xStar j - a j)⁻¹
    (∀ i, 0 < r i) ∧ (∑ i : Fin m, r i = 1) ∧
      IsMinOn (chebyshevShiftedObj r a F) {x ∈ X | F x ≤ b} xStar :=
  let hs := isSmopSolution_iff.mp hxS
  let h := exists_pos_simplex_chebyshevMin_of_isWeaklyEfficient hs.1 hs.2.2 hxa
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Converse of repaired Theorem 4.1**: any minimizer `xStar ∈ {x ∈ X | F x ≤ b}` of
`chebyshevShiftedObj r a F` with strictly positive weights `∀ i, 0 < r i` belongs to
`Multiobjective.weakParetoSet X F`. -/
theorem isWeaklyEfficient_of_isMinOn_chebyshevShiftedObj_upper {n m : ℕ} [NeZero m]
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {r a b : Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxX : xStar ∈ X) (hxb : F xStar ≤ b) (hr : ∀ i, 0 < r i)
    (hmin : IsMinOn (chebyshevShiftedObj r a F) {x ∈ X | F x ≤ b} xStar) :
    xStar ∈ Multiobjective.weakParetoSet X F := by
  rw [Multiobjective.mem_weakParetoSet_iff, Multiobjective.isWeaklyEfficient_iff]
  refine ⟨hxX, fun x hx hdom ↦ ?_⟩
  have hlt : chebyshevShiftedObj r a F x < chebyshevShiftedObj r a F xStar :=
    chebyshevShiftedObj_lt_iff.mpr fun i ↦
      (mul_lt_mul_of_pos_left (sub_lt_sub_right (hdom i) (a i)) (hr i)).trans_le
        (le_chebyshevShiftedObj r a F xStar i)
  exact hlt.not_ge (hmin ⟨hx, fun i ↦ (hdom i).le.trans (hxb i)⟩)

/-- Any minimizer `xStar ∈ {x ∈ X | F x ≤ b}` of a scalar function `S` strictly monotone under
`Multiobjective.StronglyDominates (F ·) (F ·)` belongs to `Multiobjective.weakParetoSet X F`. -/
theorem isWeaklyEfficient_of_isMinOn_strictlyMonotone_upper {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ} {b : Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxX : xStar ∈ X) (hxb : F xStar ≤ b)
    (hmono : ∀ x y, Multiobjective.StronglyDominates (F x) (F y) → S x < S y)
    (hmin : IsMinOn S {x ∈ X | F x ≤ b} xStar) :
    xStar ∈ Multiobjective.weakParetoSet X F := by
  rw [Multiobjective.mem_weakParetoSet_iff, Multiobjective.isWeaklyEfficient_iff]
  exact ⟨hxX, fun x hx hdom ↦
    (hmono x xStar hdom).not_ge (hmin ⟨hx, fun i ↦ (hdom i).le.trans (hxb i)⟩)⟩

/-- Lifting a.e. pointwise Chebyshev minimizers under `dirichletMeasure α` to `IsLpOptimal`. -/
theorem isLpOptimal_of_ae_isMinOn {n m : ℕ} [NeZero m] {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {a b : Fin m → ℝ} {hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hm : Measurable hStar) (hf : IsLpFeasible α X F b hStar)
    (hi : Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (hStar r))
      (TauCeti.Probability.dirichletMeasure α))
    (hmin : ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
      IsMinOn (chebyshevShiftedObj r.ofLp a F) {x ∈ X | F x ≤ b} (hStar r)) :
    IsLpOptimal α X F a b hStar := by
  refine ⟨hm, hf, hi, fun h _ hf_h hi_h ↦ ?_⟩
  rw [lpObjective_apply, lpObjective_apply]
  refine integral_mono_ae hi hi_h ?_
  filter_upwards [hmin, hf_h] with r hr_min hr_feas
  exact hr_min hr_feas

/-- Parametric lifting of a.e. pointwise Chebyshev minimizers to `IsLpParamOptimal`. -/
theorem isLpParamOptimal_of_ae_isMinOn {n m : ℕ} [NeZero m] {Φ : Type*} {α : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {a b : Fin m → ℝ} {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)}
    {φStar : Φ}
    (hm : Measurable (fun r ↦ h r φStar)) (hf : IsLpFeasible α X F b (fun r ↦ h r φStar))
    (hi : Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a F (h r φStar))
      (TauCeti.Probability.dirichletMeasure α))
    (hmin : ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
      IsMinOn (chebyshevShiftedObj r.ofLp a F) {x ∈ X | F x ≤ b} (h r φStar)) :
    IsLpParamOptimal α X F a b h φStar :=
  (isLpOptimal_of_ae_isMinOn hm hf hi hmin).to_isLpParamOptimal

end ProblemLP

/-! ### 3. Algorithm 1, Theorem 4.4, Counterexamples, Repairs, and Remark -/

section Algorithm1AndTheorem44

/-- Single gradient-descent update step of Algorithm 1 (`\label{alg:hypertrans1}`,
`cas-sc-template.tex:589`). -/
def alg1Step {m : ℕ} {Φ : Type*} [Sub Φ] [SMul ℝ Φ]
    (lossGrad : Φ → EuclideanSpace ℝ (Fin m) → Φ) (ξ : ℝ) (φ : Φ)
    (r : EuclideanSpace ℝ (Fin m)) : Φ :=
  φ - ξ • lossGrad φ r

/-- Function-level definitional equality for `alg1Step`. -/
theorem alg1Step_def {m : ℕ} {Φ : Type*} [Sub Φ] [SMul ℝ Φ]
    (lossGrad : Φ → EuclideanSpace ℝ (Fin m) → Φ) (ξ : ℝ) :
    alg1Step lossGrad ξ = fun φ r ↦ φ - ξ • lossGrad φ r := by rfl

/-- Pointwise evaluation formula for `alg1Step`. -/
@[simp, grind =]
theorem alg1Step_apply {m : ℕ} {Φ : Type*} [Sub Φ] [SMul ℝ Φ]
    (lossGrad : Φ → EuclideanSpace ℝ (Fin m) → Φ) (ξ : ℝ) (φ : Φ)
    (r : EuclideanSpace ℝ (Fin m)) :
    alg1Step lossGrad ξ φ r = φ - ξ • lossGrad φ r := by rfl

/-- Iterate sequence `φ_t` generated by Algorithm 1 along sample sequence `rSeq`. -/
def alg1Iter {m : ℕ} {Φ : Type*} [Sub Φ] [SMul ℝ Φ]
    (lossGrad : Φ → EuclideanSpace ℝ (Fin m) → Φ) (ξ : ℝ)
    (rSeq : ℕ → EuclideanSpace ℝ (Fin m)) (φ₀ : Φ) : ℕ → Φ :=
  Nat.rec φ₀ fun t φ ↦ alg1Step lossGrad ξ φ (rSeq t)

/-- Function-level definitional equality for `alg1Iter`. -/
theorem alg1Iter_def {m : ℕ} {Φ : Type*} [Sub Φ] [SMul ℝ Φ]
    (lossGrad : Φ → EuclideanSpace ℝ (Fin m) → Φ) (ξ : ℝ)
    (rSeq : ℕ → EuclideanSpace ℝ (Fin m)) (φ₀ : Φ) :
    alg1Iter lossGrad ξ rSeq φ₀ =
      Nat.rec φ₀ fun t φ ↦ alg1Step lossGrad ξ φ (rSeq t) := by rfl

/-- Initial iterate of Algorithm 1. -/
@[simp, grind =]
theorem alg1Iter_zero {m : ℕ} {Φ : Type*} [Sub Φ] [SMul ℝ Φ]
    (lossGrad : Φ → EuclideanSpace ℝ (Fin m) → Φ) (ξ : ℝ)
    (rSeq : ℕ → EuclideanSpace ℝ (Fin m)) (φ₀ : Φ) :
    alg1Iter lossGrad ξ rSeq φ₀ 0 = φ₀ := by rfl

/-- Successor iterate of Algorithm 1. -/
@[simp, grind =]
theorem alg1Iter_succ {m : ℕ} {Φ : Type*} [Sub Φ] [SMul ℝ Φ]
    (lossGrad : Φ → EuclideanSpace ℝ (Fin m) → Φ) (ξ : ℝ)
    (rSeq : ℕ → EuclideanSpace ℝ (Fin m)) (φ₀ : Φ) (t : ℕ) :
    alg1Iter lossGrad ξ rSeq φ₀ (t + 1) =
      alg1Step lossGrad ξ (alg1Iter lossGrad ξ rSeq φ₀ t) (rSeq t) := by rfl

/-- Stationarity predicate for Algorithm 1 on `chebyshevShiftedObj`. -/
def IsAlg1StationaryPoint {n m : ℕ} [NeZero m] {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] (a : Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin m)) (φStar : Φ) : Prop :=
  fderiv ℝ (fun φ ↦ chebyshevShiftedObj r.ofLp a F (h r φ)) φStar = 0

/-- Definitional equality for `IsAlg1StationaryPoint`. -/
theorem isAlg1StationaryPoint_def {n m : ℕ} [NeZero m] {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] (a : Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin m)) (φStar : Φ) :
    IsAlg1StationaryPoint a F h r φStar =
      (fderiv ℝ (fun φ ↦ chebyshevShiftedObj r.ofLp a F (h r φ)) φStar = 0) := by rfl

/-- Logical characterization of `IsAlg1StationaryPoint`. -/
@[simp, grind =]
theorem isAlg1StationaryPoint_iff {n m : ℕ} [NeZero m] {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {a : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)}
    {r : EuclideanSpace ℝ (Fin m)} {φStar : Φ} :
    IsAlg1StationaryPoint a F h r φStar ↔
      fderiv ℝ (fun φ ↦ chebyshevShiftedObj r.ofLp a F (h r φ)) φStar = 0 := by rfl

/-- Smooth scalarization stationarity predicate: `fderiv ℝ (fun φ ↦ S (h φ)) φStar = 0`. -/
def IsScalarizedStationaryPoint {n : ℕ} {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (S : EuclideanSpace ℝ (Fin n) → ℝ) (h : Φ → EuclideanSpace ℝ (Fin n)) (φStar : Φ) : Prop :=
  fderiv ℝ (fun φ ↦ S (h φ)) φStar = 0

/-- Definitional equality for `IsScalarizedStationaryPoint`. -/
theorem isScalarizedStationaryPoint_def {n : ℕ} {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] (S : EuclideanSpace ℝ (Fin n) → ℝ) (h : Φ → EuclideanSpace ℝ (Fin n))
    (φStar : Φ) :
    IsScalarizedStationaryPoint S h φStar = (fderiv ℝ (fun φ ↦ S (h φ)) φStar = 0) := by rfl

/-- Logical characterization of `IsScalarizedStationaryPoint`. -/
@[simp, grind =]
theorem isScalarizedStationaryPoint_iff {n : ℕ} {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Φ → EuclideanSpace ℝ (Fin n)} {φStar : Φ} :
    IsScalarizedStationaryPoint S h φStar ↔ fderiv ℝ (fun φ ↦ S (h φ)) φStar = 0 := by rfl

/-- Bridge between `IsAlg1StationaryPoint` and `IsScalarizedStationaryPoint`. -/
theorem isAlg1StationaryPoint_iff_isScalarizedStationaryPoint {n m : ℕ} [NeZero m] {Φ : Type*}
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] (a : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin m)) (φStar : Φ) :
    IsAlg1StationaryPoint a F h r φStar ↔
      IsScalarizedStationaryPoint (chebyshevShiftedObj r.ofLp a F) (h r) φStar := by rfl

private lemma fderiv_eq_zero_iff_gradient_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E} :
    fderiv ℝ f x = 0 ↔ gradient f x = 0 := by
  rw [gradient, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).symm.injective]

/-- Over a Hilbert space `Φ`, `IsScalarizedStationaryPoint S h φStar` holds iff `gradient = 0`. -/
theorem isScalarizedStationaryPoint_iff_gradient_eq_zero {n : ℕ} {Φ : Type*}
    [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    {S : EuclideanSpace ℝ (Fin n) → ℝ} {h : Φ → EuclideanSpace ℝ (Fin n)} {φStar : Φ} :
    IsScalarizedStationaryPoint S h φStar ↔ gradient (fun φ ↦ S (h φ)) φStar = 0 :=
  isScalarizedStationaryPoint_iff.trans fderiv_eq_zero_iff_gradient_eq_zero

/-- Any `IsAlg1StationaryPoint` is a fixed point of gradient-descent `alg1Step`. -/
theorem alg1Step_eq_self_of_isAlg1StationaryPoint {n m : ℕ} [NeZero m] {Φ : Type*}
    [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    {a : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)}
    {r : EuclideanSpace ℝ (Fin m)} {φStar : Φ}
    (hstat : IsAlg1StationaryPoint a F h r φStar) (ξ : ℝ) :
    alg1Step (fun φ s ↦ gradient (fun ψ ↦ chebyshevShiftedObj s.ofLp a F (h s ψ)) φ)
      ξ φStar r = φStar := by
  rw [alg1Step_apply, fderiv_eq_zero_iff_gradient_eq_zero.mp hstat, smul_zero, sub_zero]

/-- If `φStar` is stationary along every `rSeq t`, `alg1Iter` stays constant at `φStar`. -/
theorem alg1Iter_eq_const_of_isAlg1StationaryPoint {n m : ℕ} [NeZero m] {Φ : Type*}
    [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    {a : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)}
    {rSeq : ℕ → EuclideanSpace ℝ (Fin m)} {φStar : Φ}
    (hstat : ∀ t, IsAlg1StationaryPoint a F h (rSeq t) φStar) (ξ : ℝ) (t : ℕ) :
    alg1Iter (fun φ s ↦ gradient (fun ψ ↦ chebyshevShiftedObj s.ofLp a F (h s ψ)) φ)
      ξ rSeq φStar t = φStar := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [alg1Iter_succ, ih]; exact alg1Step_eq_self_of_isAlg1StationaryPoint (hstat k) ξ

/-- **Theorem 4.4 erratum counterexample 1 (`cas-sc-template.tex:606, 620-624`)**:
nonzero `fderiv ℝ (fun φ ↦ h rHat φ) φStar ≠ 0` without surjectivity does NOT force
`gradient S (h rHat φStar) = 0` or optimality, even for smooth convex `S` and an actual
`chebyshevShiftedObj` instance. -/
theorem counterexample_thm4_4_nonzero_not_surjective :
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + (x 1 - 1) ^ 2
    let F : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x ↦ ![S x, S x]
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun _ φ ↦ WithLp.toLp 2 ![φ 0, 0]
    let rHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let φStar : EuclideanSpace ℝ (Fin 1) := 0
    Differentiable ℝ S ∧ ConvexOn ℝ Set.univ S ∧ Optimization.IsPseudoConvex S (gradient S) ∧
      Differentiable ℝ (fun φ ↦ h rHat φ) ∧
      fderiv ℝ (fun φ ↦ h rHat φ) φStar ≠ 0 ∧
      ¬ Function.Surjective (fderiv ℝ (fun φ ↦ h rHat φ) φStar) ∧
      IsScalarizedStationaryPoint S (h rHat) φStar ∧
      IsAlg1StationaryPoint 0 F h rHat φStar ∧
      gradient S (h rHat φStar) ≠ 0 ∧
      ¬ IsMinOn S Set.univ (h rHat φStar) ∧
      ¬ IsMinOn (chebyshevShiftedObj rHat.ofLp 0 F) Set.univ (h rHat φStar) := by
  intro S F h rHat φStar
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let q₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hS_eq : S = fun x ↦ p₀ x ^ 2 + (p₁ x - 1) ^ 2 := rfl
  have hS_diff : Differentiable ℝ S :=
    (p₀.differentiable.pow 2).add ((p₁.differentiable.sub (differentiable_const 1)).pow 2)
  have hS_conv : ConvexOn ℝ Set.univ S := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hb1 : b = 1 - a := by linarith
    subst hb1
    change (a * x 0 + (1 - a) * y 0) ^ 2 + (a * x 1 + (1 - a) * y 1 - 1) ^ 2 ≤
      a * (x 0 ^ 2 + (x 1 - 1) ^ 2) + (1 - a) * (y 0 ^ 2 + (y 1 - 1) ^ 2)
    nlinarith [mul_nonneg ha (by linarith : 0 ≤ 1 - a), sq_nonneg (x 0 - y 0),
      sq_nonneg (x 1 - y 1)]⟩
  have hS_pc : Optimization.IsPseudoConvex S (gradient S) :=
    Optimization.isPseudoConvex_iff_isPseudoConvexOn_univ.mpr
      (convexOn_imp_isPseudoConvexOn hS_conv fun x _ ↦ hS_diff x)
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    q₀.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hh_eq : (fun φ ↦ h rHat φ) = L := by
    ext φ i; fin_cases i <;> simp [h, L, q₀]
  have hfd_h : fderiv ℝ (fun φ ↦ h rHat φ) φStar = L := by rw [hh_eq]; exact L.fderiv
  have hfd_ne : fderiv ℝ (fun φ ↦ h rHat φ) φStar ≠ 0 := fun hz ↦ by
    have h0 := congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (T (EuclideanSpace.single 0 1)) 0) hz
    rw [hfd_h] at h0; simp [L, q₀] at h0
  have hfd_nsurj : ¬ Function.Surjective (fderiv ℝ (fun φ ↦ h rHat φ) φStar) := fun hs ↦ by
    obtain ⟨v, hv⟩ := hs (EuclideanSpace.single 1 1)
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hv
    rw [hfd_h] at h1; simp [L] at h1
  have hcomp_S : (fun φ ↦ S (h rHat φ)) = fun φ ↦ q₀ φ ^ 2 + 1 := by
    ext φ; simp [S, h, q₀]
  have hfd_q0 :
      HasFDerivAt (fun φ ↦ q₀ φ ^ 2 + 1) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) φStar := by
    have h1 := (q₀.hasFDerivAt (x := φStar)).pow 2 |>.add_const (1 : ℝ)
    have hz : (((2 : ℕ) • q₀ φStar ^ (2 - 1)) • q₀) = 0 := by simp [q₀, φStar]
    rwa [hz] at h1
  have hstat_S : IsScalarizedStationaryPoint S (h rHat) φStar := by
    rw [isScalarizedStationaryPoint_iff, hcomp_S]; exact hfd_q0.fderiv
  have hcheb_eq : chebyshevShiftedObj rHat.ofLp 0 F = fun x ↦ (1 / 2 : ℝ) * S x := by
    ext x; rw [chebyshevShiftedObj_fin2]; simp [rHat, F]
  have hstat_alg1 : IsAlg1StationaryPoint 0 F h rHat φStar := by
    rw [isAlg1StationaryPoint_iff, hcheb_eq]
    have hcomp2 : (fun φ ↦ (1 / 2 : ℝ) * S (h rHat φ)) =
        fun φ ↦ (1 / 2 : ℝ) * (q₀ φ ^ 2 + 1) :=
      funext fun φ ↦ congrArg ((1 / 2 : ℝ) * ·) (congrFun hcomp_S φ)
    change fderiv ℝ (fun φ ↦ (1 / 2 : ℝ) * S (h rHat φ)) φStar = 0
    rw [hcomp2]
    have hm := hfd_q0.const_mul (1 / 2 : ℝ)
    rw [smul_zero] at hm
    exact hm.fderiv
  have hgrad_S_ne : gradient S (h rHat φStar) ≠ 0 := fun hg ↦ by
    have h0 := fderiv_eq_zero_iff_gradient_eq_zero.mpr hg
    have hfd0 := (p₀.hasFDerivAt (x := h rHat φStar)).pow 2
    have hfd1 := ((p₁.hasFDerivAt (x := h rHat φStar)).sub_const (1 : ℝ)).pow 2
    have hfd := hfd0.add hfd1
    have hclm : (((2 : ℕ) • p₀ (h rHat φStar) ^ (2 - 1)) • p₀ +
        ((2 : ℕ) • (p₁ (h rHat φStar) - 1) ^ (2 - 1)) • p₁) = (-2 : ℝ) • p₁ := by
      ext v; simp [p₀, p₁, h, φStar]
    have hev := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
      T (EuclideanSpace.single 1 1)) (h0 ▸ hfd.fderiv.symm)
    rw [hclm] at hev; simp [p₁] at hev
  have hnot_min_S : ¬ IsMinOn S Set.univ (h rHat φStar) := fun hmin ↦ by
    have hle : S (h rHat φStar) ≤ S (EuclideanSpace.single 1 1) :=
      hmin (Set.mem_univ (EuclideanSpace.single 1 1))
    simp [S, h, φStar] at hle; linarith
  have hnot_min_cheb : ¬ IsMinOn (chebyshevShiftedObj rHat.ofLp 0 F) Set.univ (h rHat φStar) :=
    fun hmin ↦ by
      have hle : chebyshevShiftedObj rHat.ofLp 0 F (h rHat φStar) ≤
          chebyshevShiftedObj rHat.ofLp 0 F (EuclideanSpace.single 1 1) :=
        hmin (Set.mem_univ (EuclideanSpace.single 1 1))
      rw [hcheb_eq] at hle; simp [S, h, φStar] at hle; linarith
  exact ⟨hS_diff, hS_conv, hS_pc, hh_eq ▸ L.differentiable, hfd_ne, hfd_nsurj, hstat_S,
    hstat_alg1, hgrad_S_ne, hnot_min_S, hnot_min_cheb⟩

/-- **Theorem 4.4 erratum counterexample 2 (`cas-sc-template.tex:609-625`)**:
`chebyshevShiftedObj` can attain its global minimum at a non-differentiable tie `xTie = 1/2`,
and a smooth convex function on constrained `cvx1Set` can minimize at `0` with `gradient ≠ 0`. -/
theorem counterexample_thm4_4_chebyshev_nondiff :
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let a : Fin 2 → ℝ := 0
    let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![x 0, 1 - x 0]
    let xTie : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
    let S_lin : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    IsMinOn (chebyshevShiftedObj r a F) Set.univ xTie ∧
      ¬ DifferentiableAt ℝ (chebyshevShiftedObj r a F) xTie ∧
      IsMinOn S_lin cvx1Set 0 ∧ Differentiable ℝ S_lin ∧
      ConvexOn ℝ Set.univ S_lin ∧ gradient S_lin 0 ≠ 0 := by
  intro r a F xTie S_lin
  have hmin_tie : IsMinOn (chebyshevShiftedObj r a F) Set.univ xTie := fun x _ ↦ by
    change chebyshevShiftedObj r a F xTie ≤ chebyshevShiftedObj r a F x
    have hv : chebyshevShiftedObj r a F xTie = 1 / 4 := by
      rw [chebyshevShiftedObj_fin2]; norm_num [r, F, a, xTie]
    rw [hv, chebyshevShiftedObj_fin2]
    simp only [r, F, a, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero]
    linarith [le_max_left ((1 / 2 : ℝ) * x 0) ((1 / 2 : ℝ) * (1 - x 0)),
      le_max_right ((1 / 2 : ℝ) * x 0) ((1 / 2 : ℝ) * (1 - x 0))]
  have hndiff : ¬ DifferentiableAt ℝ (chebyshevShiftedObj r a F) xTie := fun hdiff ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 t
    let Lγ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hγ_eq : γ = Lγ := by ext t i; fin_cases i; simp [γ, Lγ]
    have hd : DifferentiableAt ℝ (chebyshevShiftedObj r a F) (γ (1 / 2)) := by
      simpa [γ, xTie] using hdiff
    have hg : DifferentiableAt ℝ (fun t ↦ chebyshevShiftedObj r a F (γ t)) (1 / 2) :=
      hd.comp (1 / 2) ((hγ_eq ▸ Lγ.differentiable) (1 / 2))
    have hge : ∀ t,
        chebyshevShiftedObj r a F (γ t) = max ((1 / 2 : ℝ) * t) ((1 / 2 : ℝ) * (1 - t)) :=
      fun t ↦ by rw [chebyshevShiftedObj_fin2]; simp [r, F, a, γ]
    have hpos : HasDerivWithinAt (fun t ↦ chebyshevShiftedObj r a F (γ t))
        (1 / 2 : ℝ) (Set.Ici (1 / 2)) (1 / 2) :=
      (((hasDerivWithinAt_id (1 / 2) _).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).congr
        (fun t ht ↦ by rw [hge, max_eq_left (by linarith [Set.mem_Ici.mp ht])]; rfl)
        (by rw [hge, max_eq_left (by norm_num)]; rfl)
    have hneg : HasDerivWithinAt (fun t ↦ chebyshevShiftedObj r a F (γ t))
        (-1 / 2 : ℝ) (Set.Iic (1 / 2)) (1 / 2) :=
      ((((hasDerivWithinAt_const (1 / 2) _ (1 : ℝ)).sub (hasDerivWithinAt_id (1 / 2) _)).const_mul
        (1 / 2 : ℝ)).congr_deriv (by ring)).congr
        (fun t ht ↦ by rw [hge, max_eq_right (by linarith [Set.mem_Iic.mp ht])]; rfl)
        (by rw [hge, max_eq_right (by norm_num)]; rfl)
    have he1 := congrArg (· (1 : ℝ)) ((uniqueDiffWithinAt_Ici (1 / 2)).eq
      hg.hasDerivAt.hasDerivWithinAt hpos)
    have he2 := congrArg (· (1 : ℝ)) ((uniqueDiffWithinAt_Iic (1 / 2)).eq
      hg.hasDerivAt.hasDerivWithinAt hneg)
    simp at he1 he2; linarith
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hS_lin_grad : gradient S_lin 0 ≠ 0 := fun hg ↦ by
    have hev := congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦
      T (EuclideanSpace.single 0 1)) (p₀.fderiv ▸ fderiv_eq_zero_iff_gradient_eq_zero.mpr hg)
    simp [p₀] at hev
  exact ⟨hmin_tie, hndiff, fun _ hx ↦ (mem_cvx1Set_iff.mp hx).1, p₀.differentiable,
    (p₀.toLinearMap.convexOn convex_univ).congr fun _ _ ↦ rfl, hS_lin_grad⟩

/-- **Theorem 4.4 erratum counterexample 3 (`cas-sc-template.tex:606, 630`)**:
pointwise stationarity and global optimality at `rHat` — even with surjective Jacobian — do NOT
guarantee optimality on any neighborhood `U ∈ 𝓝 rHat`. -/
theorem counterexample_thm4_4_pointwise_not_neighborhood :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := cvx1Set
    let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![x 0, 1 - x 0]
    let S : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun r x ↦ r 0 * x 0 ^ 2 + r 1 * (1 - x 0) ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun r φ ↦ EuclideanSpace.single 0 (Real.sigmoid (φ 0 + φ 1 * r 0))
    let rHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let φStar : EuclideanSpace ℝ (Fin 2) := 0
    (∀ r φ, h r φ ∈ X) ∧
      Function.Surjective (fderiv ℝ (fun φ ↦ h rHat φ) φStar) ∧
      Differentiable ℝ (fun φ ↦ S rHat.ofLp (h rHat φ)) ∧
      IsScalarizedStationaryPoint (S rHat.ofLp) (h rHat) φStar ∧
      IsMinOn (S rHat.ofLp) Set.univ (h rHat φStar) ∧
      IsMinOn (chebyshevShiftedObj rHat.ofLp 0 F) X (h rHat φStar) ∧
      IsMinOn (fun φ ↦ chebyshevShiftedObj rHat.ofLp 0 F (h rHat φ)) Set.univ φStar ∧
      ∀ U ∈ 𝓝 rHat, ∃ rStar ∈ U, (∀ i, 0 < rStar i) ∧ (∑ i, rStar i = 1) ∧
        ¬ IsMinOn (chebyshevShiftedObj rStar.ofLp 0 F) X (h rStar φStar) ∧
        ¬ IsMinOn (S rStar.ofLp) X (h rStar φStar) := by
  intro X F S h rHat φStar
  have hh_mem : ∀ r φ, h r φ ∈ X := fun r φ ↦ by
    rw [mem_cvx1Set_iff]; simp only [h, PiLp.single_apply, Fin.isValue, ↓reduceIte]
    exact ⟨(Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩
  have hh_star : ∀ r, h r φStar = EuclideanSpace.single 0 (1 / 2 : ℝ) := fun r ↦ by
    ext i; fin_cases i; simp [h, φStar, Real.sigmoid_zero]
  let gL : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)) + (1 / 2 : ℝ) • (EuclideanSpace.proj (1 : Fin 2))
  have hrHat0 : rHat 0 = 1 / 2 := rfl
  have hh_eq_gL : (fun φ ↦ h rHat φ) =
      fun φ ↦ Real.sigmoid (gL φ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext φ i; fin_cases i; simp [h, hrHat0, gL, mul_comm]
  have hfd_h : HasFDerivAt (fun φ ↦ h rHat φ)
      (((1 / 4 : ℝ) • gL).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) φStar := by
    have hsig : HasDerivAt Real.sigmoid (1 / 4 : ℝ) (gL φStar) := by
      have hg0 : gL φStar = 0 := by simp [gL, φStar]
      rw [hg0]
      have hs := Real.hasDerivAt_sigmoid 0
      simpa [Real.sigmoid_zero] using by convert hs using 1; norm_num [Real.sigmoid_zero]
    have hcomp := (hsig.comp_hasFDerivAt φStar gL.hasFDerivAt).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    convert hcomp.congr_of_eventuallyEq (Eventually.of_forall fun φ ↦ congrFun hh_eq_gL φ)
      using 1
  have hh_surj : Function.Surjective (fderiv ℝ (fun φ ↦ h rHat φ) φStar) := fun y ↦
    ⟨EuclideanSpace.single 0 (4 * y 0), by
      rw [hfd_h.fderiv]; ext i; fin_cases i
      simp [gL, ContinuousLinearMap.smulRight_apply]⟩
  have hS_diff : Differentiable ℝ (fun φ ↦ S rHat.ofLp (h rHat φ)) := by
    have hsig_diff : Differentiable ℝ Real.sigmoid :=
      fun t ↦ (Real.hasDerivAt_sigmoid t).differentiableAt
    have hp : Differentiable ℝ (fun φ ↦ Real.sigmoid (gL φ)) := hsig_diff.comp gL.differentiable
    have hsimp : (fun φ ↦ S rHat.ofLp (h rHat φ)) = fun φ ↦
        (1 / 2 : ℝ) * (Real.sigmoid (gL φ)) ^ 2 +
        (1 / 2 : ℝ) * (1 - Real.sigmoid (gL φ)) ^ 2 := by
      ext φ; rw [congrFun hh_eq_gL φ]; simp [S, rHat]
    rw [hsimp]
    exact ((differentiable_const (1 / 2 : ℝ)).mul (hp.pow 2)).add
      ((differentiable_const (1 / 2 : ℝ)).mul (((differentiable_const (1 : ℝ)).sub hp).pow 2))
  have hS_min : IsMinOn (S rHat.ofLp) Set.univ (h rHat φStar) := fun x _ ↦ by
    change S rHat.ofLp (h rHat φStar) ≤ S rHat.ofLp x
    rw [hh_star]; simp [S, rHat]; nlinarith [sq_nonneg (x 0 - 1 / 2)]
  have hS_stat : IsScalarizedStationaryPoint (S rHat.ofLp) (h rHat) φStar := by
    rw [isScalarizedStationaryPoint_iff]
    have hmin_φ : IsMinOn (fun φ ↦ S rHat.ofLp (h rHat φ)) Set.univ φStar :=
      fun φ _ ↦ hS_min (Set.mem_univ (h rHat φ))
    exact (hmin_φ.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hcheb_min_x : IsMinOn (chebyshevShiftedObj rHat.ofLp 0 F) X (h rHat φStar) := fun x _ ↦ by
    change chebyshevShiftedObj rHat.ofLp 0 F (h rHat φStar) ≤ chebyshevShiftedObj rHat.ofLp 0 F x
    rw [hh_star, chebyshevShiftedObj_fin2, chebyshevShiftedObj_fin2]
    have h00 : (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) 0 = 1 / 2 := by simp
    have hr0 : rHat.ofLp 0 = 1 / 2 := rfl
    have hr1 : rHat.ofLp 1 = 1 / 2 := rfl
    simp only [F, hr0, hr1, h00, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [show max ((1 / 2 : ℝ) * (1 / 2)) ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 4 by norm_num]
    linarith [le_max_left ((1 / 2 : ℝ) * x 0) ((1 / 2 : ℝ) * (1 - x 0)),
      le_max_right ((1 / 2 : ℝ) * x 0) ((1 / 2 : ℝ) * (1 - x 0))]
  refine ⟨hh_mem, hh_surj, hS_diff, hS_stat, hS_min, hcheb_min_x,
    fun φ _ ↦ hcheb_min_x (hh_mem rHat φ), fun U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := min (1 / 4 : ℝ) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 4 := min_le_right _ _
  let rStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2 + δ, 1 / 2 - δ]
  have hrStar_ball : rStar ∈ Metric.ball rHat ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖rStar - rHat‖ ^ 2 = 2 * δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, rStar, rHat, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (rStar - rHat), hsq, sq_pos_of_pos hε]
  let xTest : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 - δ)
  have hxTest_mem : xTest ∈ X := by
    rw [mem_cvx1Set_iff]; simp only [xTest, PiLp.single_apply, Fin.isValue, ↓reduceIte]
    constructor <;> linarith
  refine ⟨rStar, hball hrStar_ball, Fin.forall_fin_two.mpr ⟨by simp [rStar]; linarith,
      by simp [rStar]; linarith⟩, by simp [Fin.sum_univ_two, rStar]; ring, ?_, ?_⟩
  · intro hmin
    have hle : chebyshevShiftedObj rStar.ofLp 0 F (h rStar φStar) ≤
        chebyshevShiftedObj rStar.ofLp 0 F xTest := hmin hxTest_mem
    have hge : 1 / 4 + δ / 2 ≤ chebyshevShiftedObj rStar.ofLp 0 F (h rStar φStar) := by
      have h0 := le_chebyshevShiftedObj rStar.ofLp 0 F (h rStar φStar) 0
      have hr0 : rStar.ofLp 0 = 1 / 2 + δ := rfl
      have hF0 : F (h rStar φStar) 0 = 1 / 2 := by rw [hh_star]; simp [F]
      have ha0 : (0 : Fin 2 → ℝ) 0 = 0 := rfl
      rw [hr0, hF0, ha0] at h0
      linarith
    have hlt : chebyshevShiftedObj rStar.ofLp 0 F xTest < 1 / 4 + δ / 2 := by
      rw [chebyshevShiftedObj_lt_iff]
      exact Fin.forall_fin_two.mpr ⟨by simp [rStar, F, xTest]; nlinarith [sq_pos_of_pos hδ_pos],
        by simp [rStar, F, xTest]; nlinarith [sq_pos_of_pos hδ_pos]⟩
    linarith
  · intro hmin
    have hle : S rStar.ofLp (h rStar φStar) ≤ S rStar.ofLp xTest := hmin hxTest_mem
    rw [hh_star] at hle; simp [S, rStar, xTest] at hle
    nlinarith [sq_pos_of_pos hδ_pos]

private lemma fderiv_eq_zero_of_surjective_comp {n m : ℕ} {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)}
    {rHat : EuclideanSpace ℝ (Fin m)} {φStar : Φ}
    (hS_diff : DifferentiableAt ℝ S (h rHat φStar))
    (hh_diff : DifferentiableAt ℝ (fun φ ↦ h rHat φ) φStar)
    (hh_surj : Function.Surjective (fderiv ℝ (fun φ ↦ h rHat φ) φStar))
    (hstat : IsScalarizedStationaryPoint S (h rHat) φStar) :
    fderiv ℝ S (h rHat φStar) = 0 := by
  have hcomp : fderiv ℝ (fun φ ↦ S (h rHat φ)) φStar =
      (fderiv ℝ S (h rHat φStar)).comp (fderiv ℝ (fun φ ↦ h rHat φ) φStar) :=
    (hS_diff.hasFDerivAt.comp φStar hh_diff.hasFDerivAt).fderiv
  rw [isScalarizedStationaryPoint_iff] at hstat
  ext v; obtain ⟨u, rfl⟩ := hh_surj v
  exact congrArg (fun T : Φ →L[ℝ] ℝ ↦ T u) (hcomp.symm.trans hstat)

/-- **Repaired Theorem 4.4 (smooth pseudoconvex case, `cas-sc-template.tex:605-633`)**:
surjective `fderiv ℝ (fun φ ↦ h rHat φ) φStar` + pseudoconvex `S` + stationarity implies
`gradient S (h rHat φStar) = 0` and global minimality on `Set.univ`. -/
theorem thm4_4_repaired_smooth_pseudoconvex {n m : ℕ} {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)}
    {rHat : EuclideanSpace ℝ (Fin m)} {φStar : Φ}
    (hS_diff : DifferentiableAt ℝ S (h rHat φStar))
    (hS_pc : Optimization.IsPseudoConvex S (gradient S))
    (hh_diff : DifferentiableAt ℝ (fun φ ↦ h rHat φ) φStar)
    (hh_surj : Function.Surjective (fderiv ℝ (fun φ ↦ h rHat φ) φStar))
    (hstat : IsScalarizedStationaryPoint S (h rHat) φStar) :
    gradient S (h rHat φStar) = 0 ∧ IsMinOn S Set.univ (h rHat φStar) := by
  have hgrad : gradient S (h rHat φStar) = 0 := fderiv_eq_zero_iff_gradient_eq_zero.mp
    (fderiv_eq_zero_of_surjective_comp hS_diff hh_diff hh_surj hstat)
  exact ⟨hgrad, (hS_pc.isPseudoConvexOn Set.univ).isMinOn_of_eq_zero (Set.mem_univ _) hgrad⟩

/-- **Repaired Theorem 4.4 (constrained pseudoconvex case)**:
if `h rHat φStar ∈ X`, `S` is pseudoconvex on `X`, `fderiv ℝ (fun φ ↦ h rHat φ) φStar` is
surjective, and `φStar` is stationary, then `gradient S (h rHat φStar) = 0` and `h rHat φStar`
minimizes `S` over `X`. -/
theorem thm4_4_repaired_constrained_pseudoconvex {n m : ℕ} {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {X : Set (EuclideanSpace ℝ (Fin n))}
    {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)}
    {rHat : EuclideanSpace ℝ (Fin m)} {φStar : Φ}
    (hx_mem : h rHat φStar ∈ X) (hS_diff : DifferentiableAt ℝ S (h rHat φStar))
    (hS_pc : Optimization.IsPseudoConvexOn X S (gradient S))
    (hh_diff : DifferentiableAt ℝ (fun φ ↦ h rHat φ) φStar)
    (hh_surj : Function.Surjective (fderiv ℝ (fun φ ↦ h rHat φ) φStar))
    (hstat : IsScalarizedStationaryPoint S (h rHat) φStar) :
    gradient S (h rHat φStar) = 0 ∧ IsMinOn S X (h rHat φStar) := by
  have hgrad : gradient S (h rHat φStar) = 0 := fderiv_eq_zero_iff_gradient_eq_zero.mp
    (fderiv_eq_zero_of_surjective_comp hS_diff hh_diff hh_surj hstat)
  exact ⟨hgrad, hS_pc.isMinOn_of_eq_zero hx_mem hgrad⟩

/-- **Repaired Theorem 4.4 (constrained convex + interior case)**:
convexity and differentiability of `S` on `X` together with `h rHat φStar ∈ interior X`,
surjective `fderiv`, and stationarity yield `gradient S (h rHat φStar) = 0` and `IsMinOn S X`. -/
theorem thm4_4_repaired_constrained_convex {n m : ℕ} {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {X : Set (EuclideanSpace ℝ (Fin n))}
    {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)}
    {rHat : EuclideanSpace ℝ (Fin m)} {φStar : Φ}
    (hx_int : h rHat φStar ∈ interior X) (hS_conv : ConvexOn ℝ X S)
    (hS_diff : ∀ x ∈ X, DifferentiableAt ℝ S x)
    (hh_diff : DifferentiableAt ℝ (fun φ ↦ h rHat φ) φStar)
    (hh_surj : Function.Surjective (fderiv ℝ (fun φ ↦ h rHat φ) φStar))
    (hstat : IsScalarizedStationaryPoint S (h rHat) φStar) :
    gradient S (h rHat φStar) = 0 ∧ IsMinOn S X (h rHat φStar) :=
  thm4_4_repaired_constrained_pseudoconvex (interior_subset hx_int)
    (hS_diff _ (interior_subset hx_int)) (convexOn_imp_isPseudoConvexOn hS_conv hS_diff)
    hh_diff hh_surj hstat

/-- **Repaired Theorem 4.4 (neighborhood case on `Set.univ`)**:
when surjective `fderiv`, stationarity, smoothness, and pseudoconvexity hold for all `r ∈ U`,
`gradient (S r) (h r φStar) = 0` and `IsMinOn (S r) Set.univ (h r φStar)` hold for all `r ∈ U`. -/
theorem thm4_4_repaired_neighborhood {n m : ℕ} {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {U : Set (EuclideanSpace ℝ (Fin m))}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)} {φStar : Φ}
    (hS_diff : ∀ r ∈ U, DifferentiableAt ℝ (S r) (h r φStar))
    (hS_pc : ∀ r ∈ U, Optimization.IsPseudoConvex (S r) (gradient (S r)))
    (hh_diff : ∀ r ∈ U, DifferentiableAt ℝ (fun φ ↦ h r φ) φStar)
    (hh_surj : ∀ r ∈ U, Function.Surjective (fderiv ℝ (fun φ ↦ h r φ) φStar))
    (hstat : ∀ r ∈ U, IsScalarizedStationaryPoint (S r) (h r) φStar) :
    ∀ r ∈ U, gradient (S r) (h r φStar) = 0 ∧ IsMinOn (S r) Set.univ (h r φStar) :=
  fun r hr ↦ thm4_4_repaired_smooth_pseudoconvex (hS_diff r hr) (hS_pc r hr)
    (hh_diff r hr) (hh_surj r hr) (hstat r hr)

/-- **Repaired Theorem 4.4 (constrained neighborhood case on `X`)**. -/
theorem thm4_4_repaired_neighborhood_on {n m : ℕ} {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {U : Set (EuclideanSpace ℝ (Fin m))}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)} {φStar : Φ}
    (hx_mem : ∀ r ∈ U, h r φStar ∈ X)
    (hS_diff : ∀ r ∈ U, DifferentiableAt ℝ (S r) (h r φStar))
    (hS_pc : ∀ r ∈ U, Optimization.IsPseudoConvexOn X (S r) (gradient (S r)))
    (hh_diff : ∀ r ∈ U, DifferentiableAt ℝ (fun φ ↦ h r φ) φStar)
    (hh_surj : ∀ r ∈ U, Function.Surjective (fderiv ℝ (fun φ ↦ h r φ) φStar))
    (hstat : ∀ r ∈ U, IsScalarizedStationaryPoint (S r) (h r) φStar) :
    ∀ r ∈ U, gradient (S r) (h r φStar) = 0 ∧ IsMinOn (S r) X (h r φStar) :=
  fun r hr ↦ thm4_4_repaired_constrained_pseudoconvex (hx_mem r hr) (hS_diff r hr)
    (hS_pc r hr) (hh_diff r hr) (hh_surj r hr) (hstat r hr)

/-- **Section 4.4 Remark (neighborhood Pareto-front recovery, `cas-sc-template.tex:634-636`)**. -/
theorem thm4_4_remark_weakPareto_of_neighborhood {n m : ℕ} [NeZero m] {Φ : Type*}
    {U : Set (EuclideanSpace ℝ (Fin m))} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {a b : Fin m → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → Φ → EuclideanSpace ℝ (Fin n)} {φStar : Φ}
    (hmin : ∀ r ∈ U, (∀ i, 0 < r i) → h r φStar ∈ X ∧ F (h r φStar) ≤ b ∧
      IsMinOn (chebyshevShiftedObj r.ofLp a F) {x ∈ X | F x ≤ b} (h r φStar)) :
    ∀ r ∈ U, (∀ i, 0 < r i) →
      h r φStar ∈ Multiobjective.weakParetoSet X F ∧
      F (h r φStar) ∈ Multiobjective.weakParetoFront X F ∧
      (a ≤ F (h r φStar) → IsSmopSolution X F (Set.Icc a b) (h r φStar)) := by
  intro r hr hrpos
  obtain ⟨hxX, hxb, hmin_r⟩ := hmin r hr hrpos
  have hwp := isWeaklyEfficient_of_isMinOn_chebyshevShiftedObj_upper hxX hxb hrpos hmin_r
  exact ⟨hwp, Multiobjective.mem_weakParetoFront_iff.mpr
      ⟨h r φStar, Multiobjective.mem_weakParetoSet_iff.mp hwp, rfl⟩,
    fun hxa ↦ isSmopSolution_iff.mpr ⟨hwp, hxa, hxb⟩⟩

/-- **Section 4.4 Remark (Dirichlet-sampling `(SMOP)` recovery)**. -/
theorem thm4_4_remark_ae_smop_of_dirichlet {n m : ℕ} [NeZero m] {α a b : Fin m → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {hStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : IsLpFeasible α X F b hStar)
    (hmin : ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
      IsMinOn (chebyshevShiftedObj r.ofLp a F) {x ∈ X | F x ≤ b} (hStar r)) :
    (∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
        hStar r ∈ Multiobjective.weakParetoSet X F ∧
        F (hStar r) ∈ Multiobjective.weakParetoFront X F) ∧
      ((∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α, a ≤ F (hStar r)) →
        ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
          IsSmopSolution X F (Set.Icc a b) (hStar r)) := by
  have hwp : ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
      hStar r ∈ Multiobjective.weakParetoSet X F ∧
      F (hStar r) ∈ Multiobjective.weakParetoFront X F := by
    filter_upwards [hf, hmin, TauCeti.Probability.ae_pos_dirichletMeasure (a := α)] with
      r ⟨hxX, hxb⟩ hr_min hr_pos
    have hw := isWeaklyEfficient_of_isMinOn_chebyshevShiftedObj_upper hxX hxb hr_pos hr_min
    exact ⟨hw, Multiobjective.mem_weakParetoFront_iff.mpr
      ⟨hStar r, Multiobjective.mem_weakParetoSet_iff.mp hw, rfl⟩⟩
  refine ⟨hwp, fun hlb ↦ ?_⟩
  filter_upwards [hf, hwp, hlb] with r ⟨_, hxb⟩ ⟨hw, _⟩ hxa
  exact isSmopSolution_iff.mpr ⟨hw, hxa, hxb⟩

end Algorithm1AndTheorem44

/-! ### 4. Joint Section 4 Non-Vacuity Witness on `CVX1` -/

section NonVacuityWitness

private noncomputable def cvx1ChebyshevCoord (r₀ r₁ : ℝ) : ℝ :=
  let disc : ℝ := (2 * r₁ + r₀) ^ 2 - 4 * r₁ * (r₁ * (11 / 10) + r₀ * (-1 / 10))
  let xRaw : ℝ := ((2 * r₁ + r₀) - Real.sqrt (max 0 disc)) / (2 * r₁)
  min 1 (max 0 xRaw)

private lemma cvx1ChebyshevCoord_mem_Icc (r₀ r₁ : ℝ) :
    cvx1ChebyshevCoord r₀ r₁ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma measurable_cvx1ChebyshevSelector :
    Measurable fun r : EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.single (0 : Fin 1) (cvx1ChebyshevCoord (r 0) (r 1)) := by
  have hr0 : Measurable fun r : EuclideanSpace ℝ (Fin 2) ↦ r 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hr1 : Measurable fun r : EuclideanSpace ℝ (Fin 2) ↦ r 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  have hdisc : Measurable fun r : EuclideanSpace ℝ (Fin 2) ↦
      (2 * r 1 + r 0) ^ 2 - 4 * r 1 * (r 1 * (11 / 10) + r 0 * (-1 / 10)) :=
    (((measurable_const.mul hr1).add hr0).pow_const 2).sub
      ((measurable_const.mul hr1).mul ((hr1.mul measurable_const).add (hr0.mul measurable_const)))
  have hxRaw : Measurable fun r : EuclideanSpace ℝ (Fin 2) ↦
      ((2 * r 1 + r 0) - Real.sqrt (max 0 ((2 * r 1 + r 0) ^ 2 -
        4 * r 1 * (r 1 * (11 / 10) + r 0 * (-1 / 10))))) / (2 * r 1) :=
    (((measurable_const.mul hr1).add hr0).sub
      (Real.continuous_sqrt.measurable.comp (measurable_const.max hdisc))).div
      (measurable_const.mul hr1)
  have hsingle : Continuous (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).continuous.congr
      fun t ↦ by ext i; fin_cases i; simp
  exact hsingle.measurable.comp (measurable_const.min (measurable_const.max hxRaw))

private lemma continuousOn_cvx1ChebyshevSelector :
    ContinuousOn (fun r : EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.single (0 : Fin 1) (cvx1ChebyshevCoord (r 0) (r 1))) {r | 0 < r 1} := by
  have hr0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hr1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hdisc : Continuous fun r : EuclideanSpace ℝ (Fin 2) ↦
      (2 * r 1 + r 0) ^ 2 - 4 * r 1 * (r 1 * (11 / 10) + r 0 * (-1 / 10)) :=
    (((continuous_const.mul hr1).add hr0).pow 2).sub
      ((continuous_const.mul hr1).mul ((hr1.mul continuous_const).add (hr0.mul continuous_const)))
  have hxRaw : ContinuousOn (fun r : EuclideanSpace ℝ (Fin 2) ↦
      ((2 * r 1 + r 0) - Real.sqrt (max 0 ((2 * r 1 + r 0) ^ 2 -
        4 * r 1 * (r 1 * (11 / 10) + r 0 * (-1 / 10))))) / (2 * r 1)) {r | 0 < r 1} :=
    (((continuous_const.mul hr1).add hr0).sub
      ((continuous_const.max hdisc).sqrt)).continuousOn.div
      (continuous_const.mul hr1).continuousOn fun r hr ↦ by linarith [Set.mem_ofPred_eq ▸ hr]
  have hcoord : ContinuousOn (fun r : EuclideanSpace ℝ (Fin 2) ↦
      cvx1ChebyshevCoord (r 0) (r 1)) {r | 0 < r 1} :=
    continuousOn_const.inf (continuousOn_const.sup hxRaw)
  have hsingle : Continuous (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).continuous.congr
      fun t ↦ by ext i; fin_cases i; simp
  exact hsingle.comp_continuousOn hcoord

private lemma isMinOn_cvx1ChebyshevSelector {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    IsMinOn (chebyshevShiftedObj ![r₀, r₁] ![(-1 / 10 : ℝ), -1 / 10] cvx1Obj) cvx1Set
      (EuclideanSpace.single 0 (cvx1ChebyshevCoord r₀ r₁)) := by
  let a : Fin 2 → ℝ := ![(-1 / 10 : ℝ), -1 / 10]
  let r : Fin 2 → ℝ := ![r₀, r₁]
  let p0 : ℝ := r₁ * (11 / 10) - r₀ / 10
  let p1 : ℝ := r₁ / 10 - r₀ * (11 / 10)
  let disc : ℝ := (2 * r₁ + r₀) ^ 2 - 4 * r₁ * (r₁ * (11 / 10) + r₀ * (-1 / 10))
  let xRaw : ℝ := ((2 * r₁ + r₀) - Real.sqrt (max 0 disc)) / (2 * r₁)
  let xs : ℝ := cvx1ChebyshevCoord r₀ r₁
  have hid0 : (2 * r₁ + r₀) ^ 2 - disc = 4 * r₁ * p0 := by dsimp [disc, p0]; ring
  have hid1 : r₀ ^ 2 - disc = 4 * r₁ * p1 := by dsimp [disc, p1]; ring
  have hval_eval : ∀ t : ℝ, chebyshevShiftedObj r a cvx1Obj (EuclideanSpace.single 0 t) =
      max (r₀ * (t + 1 / 10)) (r₁ * ((t - 1) ^ 2 + 1 / 10)) := fun t ↦ by
    rw [chebyshevShiftedObj_fin2]; simp [r, a]; ring_nf
  intro x hx
  have hx_icc := mem_cvx1Set_iff.mp hx
  have hx_eq : x = EuclideanSpace.single 0 (x 0) := by
    ext i; fin_cases i; simp
  change chebyshevShiftedObj r a cvx1Obj (EuclideanSpace.single 0 xs) ≤
    chebyshevShiftedObj r a cvx1Obj x
  rw [hx_eq, hval_eval xs, hval_eval (x 0)]
  by_cases hp0 : p0 ≤ 0
  · have hdisc_ge : (2 * r₁ + r₀) ^ 2 ≤ disc := by nlinarith [hid0]
    have hdisc_pos : 0 ≤ disc := le_trans (sq_nonneg _) hdisc_ge
    have hsqrt_ge : 2 * r₁ + r₀ ≤ Real.sqrt (max 0 disc) := by
      rw [max_eq_right hdisc_pos]; exact (Real.le_sqrt (by positivity) hdisc_pos).mpr hdisc_ge
    have hxRaw_le : xRaw ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hxs0 : xs = 0 := by dsimp [xs, cvx1ChebyshevCoord]; rw [max_eq_left hxRaw_le]; norm_num
    rw [hxs0]
    exact max_le (le_max_of_le_left (by nlinarith [hx_icc.1]))
      (le_max_of_le_left (by dsimp [p0] at hp0; nlinarith [hx_icc.1]))
  · push Not at hp0
    by_cases hp1 : 0 ≤ p1
    · have hxRaw_ge : 1 ≤ xRaw := by
        by_cases hdn : disc ≤ 0
        · dsimp [xRaw]
          rw [max_eq_left hdn, Real.sqrt_zero, sub_zero, le_div_iff₀ (by positivity)]
          linarith
        · push Not at hdn
          have hsqrt_le : Real.sqrt (max 0 disc) ≤ r₀ := by
            rw [max_eq_right hdn.le]
            exact Real.sqrt_le_iff.mpr ⟨hr₀.le, by nlinarith [hid1]⟩
          dsimp [xRaw]; rw [le_div_iff₀ (by positivity)]; linarith
      have hxs1 : xs = 1 := by
        dsimp [xs, cvx1ChebyshevCoord]
        rw [max_eq_right (le_trans zero_le_one hxRaw_ge), min_eq_left hxRaw_ge]
      rw [hxs1]
      exact max_le (le_max_of_le_right (by dsimp [p1] at hp1; nlinarith [sq_nonneg (x 0 - 1)]))
        (le_max_of_le_right (by nlinarith [sq_nonneg (x 0 - 1)]))
    · push Not at hp1
      have hdisc_gt : r₀ ^ 2 < disc := by nlinarith [hid1]
      have hdisc_pos : 0 < disc := lt_of_le_of_lt (sq_nonneg _) hdisc_gt
      have hdisc_lt : disc < (2 * r₁ + r₀) ^ 2 := by nlinarith [hid0]
      have hsqrt_gt : r₀ < Real.sqrt disc := (Real.lt_sqrt hr₀.le).mpr hdisc_gt
      have hsqrt_lt : Real.sqrt disc < 2 * r₁ + r₀ :=
        (Real.sqrt_lt' (by positivity)).mpr hdisc_lt
      have hxRaw_mem : xRaw ∈ Set.Ioo (0 : ℝ) 1 := by
        have hxR : xRaw = ((2 * r₁ + r₀) - Real.sqrt disc) / (2 * r₁) := by
          dsimp [xRaw]; rw [max_eq_right hdisc_pos.le]
        rw [hxR, Set.mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
        exact ⟨by linarith, by linarith⟩
      have hxs_eq_raw : xs = xRaw := by
        dsimp [xs, cvx1ChebyshevCoord]
        rw [max_eq_right hxRaw_mem.1.le, min_eq_right hxRaw_mem.2.le]
      have hroot_sq : (2 * r₁ * xRaw - (2 * r₁ + r₀)) ^ 2 = disc := by
        have hx2 : 2 * r₁ * xRaw = (2 * r₁ + r₀) - Real.sqrt disc := by
          dsimp [xRaw]; rw [max_eq_right hdisc_pos.le]; field_simp [hr₁.ne']
        rw [hx2, sub_sub_cancel_left, neg_sq, Real.sq_sqrt hdisc_pos.le]
      have hpoly_id : (2 * r₁ * xRaw - (2 * r₁ + r₀)) ^ 2 - disc =
          4 * r₁ * (r₁ * ((xRaw - 1) ^ 2 + 1 / 10) - r₀ * (xRaw + 1 / 10)) := by
        dsimp [disc]; ring
      have htie : r₁ * ((xRaw - 1) ^ 2 + 1 / 10) = r₀ * (xRaw + 1 / 10) := by
        have hzero : 4 * r₁ * (r₁ * ((xRaw - 1) ^ 2 + 1 / 10) - r₀ * (xRaw + 1 / 10)) = 0 := by
          linarith [hroot_sq, hpoly_id]
        linarith [(mul_eq_zero.mp hzero).resolve_left (by positivity)]
      rw [hxs_eq_raw, htie, max_self]
      rcases le_total xRaw (x 0) with hxt | htx
      · exact le_max_of_le_left (by nlinarith)
      · rw [← htie]
        exact le_max_of_le_right (by
          have h1x : x 0 ≤ 1 := hx_icc.2; have hx1 : xRaw ≤ 1 := hxRaw_mem.2.le
          nlinarith [show (xRaw - 1) ^ 2 ≤ (x 0 - 1) ^ 2 by nlinarith])

/-- **Joint Section 4 non-vacuity witness on `CVX1`**:
for `cvx1Set`, `cvx1Obj`, `a = ![(-1 / 10 : ℝ), -1 / 10]`, `b = ![1, 1]`, and `α = ![1, 1]`,
verifies `IsConvexMOP`, `IsCompact`, shifted box normality, repaired Theorem 4.1 at
`xStar = EuclideanSpace.single 0 (1 / 2)`, and global `(LP)`-optimality of the measurable
selector `hStar` generating `(SMOP)` solutions for every positive preference vector `r`. -/
theorem exists_cvx1_lp_joint_witness :
    let a : Fin 2 → ℝ := ![(-1 / 10 : ℝ), -1 / 10]
    let b : Fin 2 → ℝ := ![1, 1]
    let α : Fin 2 → ℝ := ![1, 1]
    let xStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    IsConvexMOP cvx1Set cvx1Obj ∧ IsCompact cvx1Set ∧
      Multiobjective.IsNormalInNonneg ((fun y : Fin 2 → ℝ ↦ y - a) '' Set.Icc a b) ∧
      IsSmopSolution cvx1Set cvx1Obj (Set.Icc a b) xStar ∧
      (∃ r0 : Fin 2 → ℝ, (∀ i, 0 < r0 i) ∧ (∑ i, r0 i = 1) ∧
        IsMinOn (chebyshevShiftedObj r0 a cvx1Obj) {x ∈ cvx1Set | cvx1Obj x ≤ b} xStar) ∧
      ∃ hStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1),
        Measurable hStar ∧ ContinuousOn hStar {r | 0 < r 1} ∧
        IsLpFeasible α cvx1Set cvx1Obj b hStar ∧
        IsLpOptimal α cvx1Set cvx1Obj a b hStar ∧
        ∀ r : EuclideanSpace ℝ (Fin 2), (∀ i, 0 < r i) →
          IsSmopSolution cvx1Set cvx1Obj (Set.Icc a b) (hStar r) := by
  intro a b α xStar
  have hxStar_mem : xStar ∈ cvx1Set := by rw [mem_cvx1Set_iff]; norm_num [xStar]
  have hxStar_box : cvx1Obj xStar ∈ Set.Icc a b :=
    ⟨Fin.forall_fin_two.mpr ⟨by norm_num [a, xStar], by norm_num [a, xStar]⟩,
      Fin.forall_fin_two.mpr ⟨by norm_num [b, xStar], by norm_num [b, xStar]⟩⟩
  have hxStar_smop : IsSmopSolution cvx1Set cvx1Obj (Set.Icc a b) xStar :=
    isSmopSolution_iff.mpr ⟨weakParetoSet_cvx1.symm ▸ hxStar_mem, hxStar_box⟩
  have hxa_lt : ∀ i : Fin 2, a i < cvx1Obj xStar i := fun i ↦ by
    fin_cases i <;> norm_num [a, xStar]
  obtain ⟨hr0_pos, hr0_sum, hr0_min, _, _⟩ :=
    exists_pos_simplex_chebyshevMin_of_isWeaklyEfficient (weakParetoSet_cvx1.symm ▸ hxStar_mem)
      hxStar_box.2 hxa_lt
  let hStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun r ↦ EuclideanSpace.single (0 : Fin 1) (cvx1ChebyshevCoord (r 0) (r 1))
  have hh_mem : ∀ r, hStar r ∈ cvx1Set := fun r ↦ by
    rw [mem_cvx1Set_iff]; simpa [hStar] using cvx1ChebyshevCoord_mem_Icc (r 0) (r 1)
  have hh_box : ∀ r, cvx1Obj (hStar r) ∈ Set.Icc a b := fun r ↦ by
    have h01 := cvx1ChebyshevCoord_mem_Icc (r 0) (r 1)
    have hc : (hStar r) 0 = cvx1ChebyshevCoord (r 0) (r 1) := by simp [hStar]
    exact ⟨Fin.forall_fin_two.mpr ⟨by simp [hc, a]; linarith [h01.1],
        by simp [hc, a]; nlinarith [sq_nonneg (cvx1ChebyshevCoord (r 0) (r 1) - 1)]⟩,
      Fin.forall_fin_two.mpr ⟨by simp [hc, b]; linarith [h01.2],
        by
          simp only [cvx1Obj_apply, hc, b, Matrix.cons_val_one, Matrix.cons_val_zero]
          nlinarith [h01.1, h01.2]⟩⟩
  have hh_feas : IsLpFeasible α cvx1Set cvx1Obj b hStar :=
    IsLpFeasible.of_pos_simplex fun r _ _ ↦ ⟨hh_mem r, (hh_box r).2⟩
  have hprob : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure α) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
      (Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩)
  have hint : Integrable (fun r ↦ chebyshevShiftedObj r.ofLp a cvx1Obj (hStar r))
      (TauCeti.Probability.dirichletMeasure α) := by
    refine Integrable.of_bound
      (measurable_chebyshevShiftedObj_comp
        (fun i ↦ (differentiable_cvx1Obj i).continuous.measurable)
        measurable_cvx1ChebyshevSelector).aestronglyMeasurable (11 / 10 : ℝ) ?_
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := α),
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := α)] with r hrpos hrsum
    have hsum2 : r 0 + r 1 = 1 := by simpa [Fin.sum_univ_two] using hrsum
    have hr0_le : r 0 ≤ 1 := by linarith [hrpos 1]
    have hr1_le : r 1 ≤ 1 := by linarith [hrpos 0]
    have h01 := cvx1ChebyshevCoord_mem_Icc (r 0) (r 1)
    have hc : (hStar r) 0 = cvx1ChebyshevCoord (r 0) (r 1) := by simp [hStar]
    have hnonneg : 0 ≤ chebyshevShiftedObj r.ofLp a cvx1Obj (hStar r) := by
      have h0 := le_chebyshevShiftedObj r.ofLp a cvx1Obj (hStar r) 0
      have ha0 : a 0 = -1 / 10 := rfl
      have hF0 : cvx1Obj (hStar r) 0 = cvx1ChebyshevCoord (r 0) (r 1) := by
        simp only [cvx1Obj_apply, hc, Matrix.cons_val_zero]
      rw [ha0, hF0] at h0
      exact le_trans (mul_nonneg (hrpos 0).le (by linarith [h01.1])) h0
    have hupper : chebyshevShiftedObj r.ofLp a cvx1Obj (hStar r) ≤ 11 / 10 :=
      chebyshevShiftedObj_le_iff.mpr (Fin.forall_fin_two.mpr
        ⟨by simp [hc, a]; nlinarith [hrpos 0, hr0_le, h01.1, h01.2],
          by simp [hc, a]; nlinarith [hrpos 1, hr1_le, h01.1, h01.2,
            sq_nonneg (cvx1ChebyshevCoord (r 0) (r 1) - 1)]⟩)
    rwa [Real.norm_of_nonneg hnonneg]
  have hh_min_ae : ∀ᵐ r ∂TauCeti.Probability.dirichletMeasure α,
      IsMinOn (chebyshevShiftedObj r.ofLp a cvx1Obj) {x ∈ cvx1Set | cvx1Obj x ≤ b} (hStar r) := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := α)] with r hrpos
    have hr_eq : r.ofLp = ![r 0, r 1] := by ext i; fin_cases i <;> rfl
    have hmin_X := isMinOn_cvx1ChebyshevSelector (hrpos 0) (hrpos 1)
    rw [← hr_eq] at hmin_X
    exact hmin_X.of_subset fun _ h ↦ h.1
  exact ⟨isConvexMOP_cvx1, isCompact_cvx1Set, isNormalInNonneg_shiftedBox a b, hxStar_smop,
    ⟨_, hr0_pos, hr0_sum, hr0_min⟩, hStar, measurable_cvx1ChebyshevSelector,
    continuousOn_cvx1ChebyshevSelector, hh_feas,
    isLpOptimal_of_ae_isMinOn measurable_cvx1ChebyshevSelector hh_feas hint hh_min_ae,
    fun r _ ↦ isSmopSolution_iff.mpr ⟨weakParetoSet_cvx1.symm ▸ hh_mem r, hh_box r⟩⟩

end NonVacuityWitness

end Papers.arxiv_2402_05955
