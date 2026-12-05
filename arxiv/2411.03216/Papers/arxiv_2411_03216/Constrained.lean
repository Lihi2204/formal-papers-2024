module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyuan Ouyang, Kyle Yates, "On the Hardness
   of the $L_1-L_2$ Regularization Problem", arXiv:2411.03216, https://arxiv.org/abs/2411.03216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2411_03216.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# NP-Hardness Reductions for Constrained $L_1 - \tau L_2$ Minimization

Formalizes Section 2 of Ouyang and Yates, establishing the
quadratic optimization characterization of the multiset partition problem, the polynomial-time
reduction equivalence for nonnegative constrained $L_1 - \tau L_2$ minimization (`NCP`,
`\eqref{eq:L1tauL2_nonneg}`) for all $\tau > 0$, the optimal solution set $X^*$ of the relaxed
constrained $L_1 - \tau L_2$ problem for $\tau \in (0, \sqrt{2})$, and the reduction equivalence
for constrained $L_1 - \tau L_2$ minimization (`CP`, `\eqref{eq:L1tauL2}`) for
$\tau \in (0, \sqrt{2})$.

## Main declarations

- `partition_relaxed_lower_bound`, `partition_relaxed_eq_iff_mem_binarySupportSet`,
  `partition_opt_characterization`: Proposition 1, characterizing
  partition solvability via the nonconvex quadratic program `\eqref{eq:opt_for_partition}` and its
  relaxation `\eqref{eq:opt_for_partition_relaxed}`.
- `nonnegConstrained_lower_bound`, `nonnegConstrained_reduction_iff`: Theorem 1,
  equivalence between partition solvability and nonnegative constrained $L_1 - \tau L_2$
  minimization for all $\tau > 0$.
- `cpReducedObj`, `cpReducedObj_coercive_bound`, `cpReducedObj_tendsto_atTop`,
  `cpReducedObj_hasDerivAt_coord`, `cpReducedObj_stationary_eq_zero`, `cpReducedObj_gt_zero`,
  `cp_sign_split_lower_bound`, `cp_relaxed_lower_bound`,
  `cp_relaxed_eq_iff_mem_binarySupportSet`, `cp_relaxed_optimal_set_eq`:
  Lemma 1, coordinate-sign reduction
  `\eqref{eq:L1tauL2_for_partition_relaxed_analysis}`, coercivity and stationary-point analysis of
  $g(w)$, and exact characterization of the optimal set $X^*$ for $\tau \in (0, \sqrt{2})$.
- `constrained_lower_bound`, `constrained_reduction_iff`: Theorem 2,
  equivalence between partition solvability and constrained $L_1 - \tau L_2$ minimization for
  $\tau \in (0, \sqrt{2})$.

## Source correspondence

- `main.tex` (`arXiv:2411.03216`): Proposition 1, Theorem 1, Lemma 1,
  Theorem 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_03216

open Finset Matrix Filter

/-! ### Proposition 1: Quadratic Optimization Formulation of Partition -/

private lemma neg_sq_sub_sq_ge_neg_one {x y : ℝ} (hxy : x + y = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -1 ≤ -x ^ 2 - y ^ 2 := by
  have hprod : 0 ≤ x * y := mul_nonneg hx hy
  nlinarith [sq (x + y)]

private lemma neg_sq_sub_sq_eq_neg_one_iff {x y : ℝ} (hxy : x + y = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -x ^ 2 - y ^ 2 = -1 ↔ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
  constructor
  · intro heq
    have hprod : x * y = 0 := by
      have h1 : (x + y) ^ 2 = 1 := by rw [hxy]; norm_num
      linarith [show (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) by ring]
    rcases mul_eq_zero.mp hprod with hx0 | hy0
    · right; exact ⟨hx0, by linarith⟩
    · left; exact ⟨by linarith, hy0⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Lower bound `-m` for the relaxed quadratic program `\eqref{eq:opt_for_partition_relaxed}`
in Proposition 1. -/
theorem partition_relaxed_lower_bound {m : ℕ} (u v : EuclideanSpace ℝ (Fin m))
    (huv : ∀ i : Fin m, u i + v i = 1) (hu : ∀ i : Fin m, 0 ≤ u i)
    (hv : ∀ i : Fin m, 0 ≤ v i) :
    -(m : ℝ) ≤ ∑ i : Fin m, (-u i ^ 2 - v i ^ 2) := by
  calc
    -(m : ℝ) = ∑ _i : Fin m, (-1 : ℝ) := by simp
    _ ≤ ∑ i : Fin m, (-u i ^ 2 - v i ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ neg_sq_sub_sq_ge_neg_one (huv i) (hu i) (hv i)

/-- Equality characterization for the relaxed quadratic program
`\eqref{eq:opt_for_partition_relaxed}`: the objective achieves `-m` if and only if
`(u, v) ∈ binarySupportSet m` (`\eqref{eq:Xstar_NCP}`). -/
theorem partition_relaxed_eq_iff_mem_binarySupportSet {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)}
    (huv : ∀ i : Fin m, u i + v i = 1) (hu : ∀ i : Fin m, 0 ≤ u i)
    (hv : ∀ i : Fin m, 0 ≤ v i) :
    ∑ i : Fin m, (-u i ^ 2 - v i ^ 2) = -(m : ℝ) ↔ (u, v) ∈ binarySupportSet m := by
  have hsum : ∑ i : Fin m, (-u i ^ 2 - v i ^ 2) = -(m : ℝ) ↔
      ∀ i ∈ (Finset.univ : Finset (Fin m)), -u i ^ 2 - v i ^ 2 = -1 := by
    rw [eq_comm, show -(m : ℝ) = ∑ _i : Fin m, (-1 : ℝ) by simp]
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin m)), -1 ≤ -u i ^ 2 - v i ^ 2 := fun i _ ↦
      neg_sq_sub_sq_ge_neg_one (huv i) (hu i) (hv i)
    exact (Finset.sum_eq_sum_iff_of_le hle).trans (forall₂_congr fun _ _ ↦ eq_comm)
  rw [hsum, mem_binarySupportSet_iff]
  refine ⟨fun h i ↦ (neg_sq_sub_sq_eq_neg_one_iff (huv i) (hu i) (hv i)).mp (h i (mem_univ i)), ?_⟩
  intro h i _
  exact (neg_sq_sub_sq_eq_neg_one_iff (huv i) (hu i) (hv i)).mpr (h i)

/-- Proposition 1: solvability of the partition problem for `a` is
equivalent to the quadratic optimization problem `\eqref{eq:opt_for_partition}` attaining `-m`. -/
theorem partition_opt_characterization {m : ℕ} (a : Fin m → ℝ) :
    IsPartitionSolvable a ↔
      ∃ u v : EuclideanSpace ℝ (Fin m),
        (∀ i : Fin m, u i + v i = 1) ∧
        ∑ i : Fin m, a i * (u i - v i) = 0 ∧
        (∀ i : Fin m, 0 ≤ u i) ∧
        (∀ i : Fin m, 0 ≤ v i) ∧
        ∑ i : Fin m, (-u i ^ 2 - v i ^ 2) = -(m : ℝ) := by
  rw [isPartitionSolvable_def]
  constructor
  · rintro ⟨s, hs⟩
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if s i then (1 : ℝ) else 0)
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if s i then (0 : ℝ) else 1)
    refine ⟨u, v, fun i ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · change (if s i then (1 : ℝ) else 0) + (if s i then (0 : ℝ) else 1) = 1
      split_ifs <;> norm_num
    · have hdiff : ∀ i : Fin m, a i * (u i - v i) = a i * (if s i then (1 : ℝ) else -1) := by
        intro i
        change a i * ((if s i then (1 : ℝ) else 0) - (if s i then (0 : ℝ) else 1)) = _
        split_ifs <;> ring
      simp only [hdiff, hs]
    · change 0 ≤ if s i then (1 : ℝ) else 0
      split_ifs <;> norm_num
    · change 0 ≤ if s i then (0 : ℝ) else 1
      split_ifs <;> norm_num
    · have hterm : ∀ i : Fin m, -u i ^ 2 - v i ^ 2 = -1 := by
        intro i
        change -(if s i then (1 : ℝ) else 0) ^ 2 - (if s i then (0 : ℝ) else 1) ^ 2 = -1
        split_ifs <;> norm_num
      simp [hterm]
  · rintro ⟨u, v, huv, ha, hu, hv, hobj⟩
    have hbin : (u, v) ∈ binarySupportSet m :=
      (partition_relaxed_eq_iff_mem_binarySupportSet huv hu hv).mp hobj
    rw [mem_binarySupportSet_iff] at hbin
    refine ⟨fun i ↦ decide (u i = 1), ?_⟩
    have hterm : ∀ i : Fin m, a i * (if decide (u i = 1) then (1 : ℝ) else -1) =
        a i * (u i - v i) := by
      intro i
      rcases hbin i with ⟨hu1, hv0⟩ | ⟨hu0, hv1⟩
      · have hu1' : u i = 1 := hu1
        have hv0' : v i = 0 := hv0
        simp [hu1', hv0']
      · have hu0' : u i = 0 := hu0
        have hv1' : v i = 1 := hv1
        simp [hu0', hv1']
    simp only [hterm, ha]

/-! ### Theorem 1: Reduction Equivalence for Nonnegative Constrained $L_1 - \tau L_2$ (`NCP`) -/

private lemma l1Norm_joinPair_eq_of_sum_one_nonneg {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)}
    (huv : ∀ i : Fin m, u i + v i = 1) (hu : ∀ i : Fin m, 0 ≤ u i)
    (hv : ∀ i : Fin m, 0 ≤ v i) :
    l1Norm (joinPair u v) = (m : ℝ) := by
  rw [l1Norm_joinPair, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin m, |u i| + |v i| = 1 := fun i ↦ by
    rw [abs_of_nonneg (hu i), abs_of_nonneg (hv i), huv i]
  simp [hterm]

/-- Lower bound `m - τ * √m` for any feasible point of the nonnegative constrained $L_1 - \tau L_2$
instance `\eqref{eq:L1tauL2_nonneg}` (`NCP`) in Theorem 1. -/
theorem nonnegConstrained_lower_bound {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (a : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + m)))
    (hAx : (partitionMatrix a).mulVec x.ofLp = partitionRhs m)
    (hx : ∀ j : Fin (m + m), 0 ≤ x j) :
    (m : ℝ) - τ * Real.sqrt m ≤ cpObjective τ x := by
  have hx_eq : joinPair (splitLeft x) (splitRight x) = x := joinPair_splitLeft_splitRight x
  rw [← hx_eq] at hAx hx ⊢
  obtain ⟨huv, _⟩ := (partitionMatrix_mulVec_joinPair_eq_iff a _ _).mp hAx
  obtain ⟨hu, hv⟩ := (joinPair_nonneg_iff _ _).mp hx
  have hl1 : l1Norm (joinPair (splitLeft x) (splitRight x)) = (m : ℝ) :=
    l1Norm_joinPair_eq_of_sum_one_nonneg huv hu hv
  have hl2_sq : l2Norm (joinPair (splitLeft x) (splitRight x)) ^ 2 ≤ (m : ℝ) := by
    rw [l2Norm_sq_joinPair, l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq, ← Finset.sum_add_distrib]
    have hrel := partition_relaxed_lower_bound (splitLeft x) (splitRight x) huv hu hv
    have hneg : ∑ i : Fin m, (-(splitLeft x i) ^ 2 - (splitRight x i) ^ 2) =
        -(∑ i : Fin m, ((splitLeft x i) ^ 2 + (splitRight x i) ^ 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hl2 : l2Norm (joinPair (splitLeft x) (splitRight x)) ≤ Real.sqrt m :=
    Real.le_sqrt_of_sq_le hl2_sq
  rw [cpObjective_def, hl1]
  nlinarith

/-- Theorem 1: for any `τ > 0`, solvability of the partition problem for `a` is
equivalent to the nonnegative constrained $L_1 - \tau L_2$ instance achieving `m - τ * √m`. -/
theorem nonnegConstrained_reduction_iff {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (a : Fin m → ℝ) :
    IsPartitionSolvable a ↔
      ∃ x : EuclideanSpace ℝ (Fin (m + m)),
        (partitionMatrix a).mulVec x.ofLp = partitionRhs m ∧
        (∀ j : Fin (m + m), 0 ≤ x j) ∧
        cpObjective τ x ≤ (m : ℝ) - τ * Real.sqrt m := by
  constructor
  · intro hpart
    obtain ⟨u, v, huv, ha, hu, hv, hobj⟩ := (partition_opt_characterization a).mp hpart
    refine ⟨joinPair u v, ?_, ?_, ?_⟩
    · exact (partitionMatrix_mulVec_joinPair_eq_iff a u v).mpr ⟨huv, ha⟩
    · exact (joinPair_nonneg_iff u v).mpr ⟨hu, hv⟩
    · have hl1 : l1Norm (joinPair u v) = (m : ℝ) :=
        l1Norm_joinPair_eq_of_sum_one_nonneg huv hu hv
      have hl2_sq : l2Norm (joinPair u v) ^ 2 = (m : ℝ) := by
        rw [l2Norm_sq_joinPair, l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq, ← Finset.sum_add_distrib]
        have hneg : ∑ i : Fin m, (-u i ^ 2 - v i ^ 2) =
            -(∑ i : Fin m, (u i ^ 2 + v i ^ 2)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      have hl2 : l2Norm (joinPair u v) = Real.sqrt m := by
        rw [← Real.sqrt_sq (l2Norm_nonneg _), hl2_sq]
      rw [cpObjective_def, hl1, hl2]
  · rintro ⟨x, hAx, hx, hle⟩
    have hge := nonnegConstrained_lower_bound hτ a x hAx hx
    have heq : cpObjective τ x = (m : ℝ) - τ * Real.sqrt m := le_antisymm hle hge
    have hx_eq : joinPair (splitLeft x) (splitRight x) = x := joinPair_splitLeft_splitRight x
    rw [← hx_eq] at hAx hx heq
    obtain ⟨huv, ha⟩ := (partitionMatrix_mulVec_joinPair_eq_iff a _ _).mp hAx
    obtain ⟨hu, hv⟩ := (joinPair_nonneg_iff _ _).mp hx
    have hl1 : l1Norm (joinPair (splitLeft x) (splitRight x)) = (m : ℝ) :=
      l1Norm_joinPair_eq_of_sum_one_nonneg huv hu hv
    rw [cpObjective_def, hl1] at heq
    have hl2 : l2Norm (joinPair (splitLeft x) (splitRight x)) = Real.sqrt m := by
      have hmul : τ * l2Norm (joinPair (splitLeft x) (splitRight x)) = τ * Real.sqrt m := by
        linarith
      exact mul_left_cancel₀ (ne_of_gt hτ) hmul
    have hl2_sq : l2Norm (joinPair (splitLeft x) (splitRight x)) ^ 2 = (m : ℝ) := by
      rw [hl2, Real.sq_sqrt (Nat.cast_nonneg m)]
    refine (partition_opt_characterization a).mpr ⟨splitLeft x, splitRight x, huv, ha, hu, hv, ?_⟩
    rw [l2Norm_sq_joinPair, l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq, ← Finset.sum_add_distrib]
      at hl2_sq
    have hneg : ∑ i : Fin m, (-(splitLeft x i) ^ 2 - (splitRight x i) ^ 2) =
        -(∑ i : Fin m, ((splitLeft x i) ^ 2 + (splitRight x i) ^ 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith

/-! ### Lemma 1: Optimal Set of the Relaxed Constrained $L_1 - \tau L_2$ Problem -/

/-- Reduced objective $g(w) = 2\|w\|_2^2 - \tau\sqrt{m + 2\|w\|_2^2 + 2\|w\|_4^4}$ on
$\mathbb{R}^k$ from the proof of Lemma 1. -/
noncomputable def cpReducedObj (m k : ℕ) (τ : ℝ) (w : EuclideanSpace ℝ (Fin k)) : ℝ :=
  2 * l2Norm w ^ 2 -
    τ * Real.sqrt ((m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ i : Fin k, w i ^ 4)

lemma cpReducedObj_def (m k : ℕ) (τ : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    cpReducedObj m k τ w =
      2 * l2Norm w ^ 2 -
        τ * Real.sqrt ((m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ i : Fin k, w i ^ 4) := by rfl

@[simp] lemma cpReducedObj_zero (m k : ℕ) (τ : ℝ) :
    cpReducedObj m k τ 0 = -τ * Real.sqrt m := by
  simp [cpReducedObj_def]

/-- Coercivity lower bound
$g(w) \ge (2 - \sqrt{2}\tau)\|w\|_2^2 - \sqrt{m}\tau - \sqrt{2}\tau\|w\|_2$
from the proof of Lemma 1. -/
theorem cpReducedObj_coercive_bound {m k : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (w : EuclideanSpace ℝ (Fin k)) :
    (2 - Real.sqrt 2 * τ) * l2Norm w ^ 2 - Real.sqrt m * τ - Real.sqrt 2 * τ * l2Norm w ≤
      cpReducedObj m k τ w := by
  have h4_le_2 : ∑ i : Fin k, w i ^ 4 ≤ l2Norm w ^ 4 := by
    have hpow : l2Norm w ^ 4 = (l2Norm w ^ 2) ^ 2 := by ring
    rw [hpow, l2Norm_sq_eq_sum_sq]
    have hsq : ∑ i : Fin k, w i ^ 4 = ∑ i : Fin k, (w i ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ sq_nonneg (w i)
  have hm_nn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hw_nn : 0 ≤ l2Norm w := l2Norm_nonneg w
  have h2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hrad_le : (m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ i : Fin k, w i ^ 4 ≤
      (Real.sqrt m + Real.sqrt 2 * l2Norm w + Real.sqrt 2 * l2Norm w ^ 2) ^ 2 := by
    have hm_sq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcross : 0 ≤ 2 * Real.sqrt m * (Real.sqrt 2 * l2Norm w) +
        2 * Real.sqrt m * (Real.sqrt 2 * l2Norm w ^ 2) +
        2 * (Real.sqrt 2 * l2Norm w) * (Real.sqrt 2 * l2Norm w ^ 2) := by
      positivity
    have hexp : (Real.sqrt m + Real.sqrt 2 * l2Norm w + Real.sqrt 2 * l2Norm w ^ 2) ^ 2 =
        Real.sqrt m ^ 2 + Real.sqrt 2 ^ 2 * l2Norm w ^ 2 + Real.sqrt 2 ^ 2 * l2Norm w ^ 4 +
        (2 * Real.sqrt m * (Real.sqrt 2 * l2Norm w) +
         2 * Real.sqrt m * (Real.sqrt 2 * l2Norm w ^ 2) +
         2 * (Real.sqrt 2 * l2Norm w) * (Real.sqrt 2 * l2Norm w ^ 2)) := by ring
    nlinarith
  have hsqrt_le : Real.sqrt ((m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ i : Fin k, w i ^ 4) ≤
      Real.sqrt m + Real.sqrt 2 * l2Norm w + Real.sqrt 2 * l2Norm w ^ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hrad_le⟩
  rw [cpReducedObj_def]
  nlinarith

/-- Coercivity of $g(w)$ along `cocompact` for $0 \le \tau < \sqrt{2}$ in Lemma 1. -/
theorem cpReducedObj_tendsto_atTop {m k : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ2 : τ < Real.sqrt 2) :
    Tendsto (cpReducedObj m k τ) (cocompact (EuclideanSpace ℝ (Fin k))) atTop := by
  have hc : 0 < 2 - Real.sqrt 2 * τ := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
  have hnorm : Tendsto (fun w : EuclideanSpace ℝ (Fin k) ↦ l2Norm w)
      (cocompact (EuclideanSpace ℝ (Fin k))) atTop := by
    simpa [l2Norm_def] using tendsto_norm_cocompact_atTop
  have hquad : Tendsto (fun r : ℝ ↦ (2 - Real.sqrt 2 * τ) * r ^ 2 - Real.sqrt m * τ -
      Real.sqrt 2 * τ * r) atTop atTop := by
    have hlin : Tendsto (fun r : ℝ ↦ ((2 - Real.sqrt 2 * τ) * r - Real.sqrt 2 * τ) * r -
        Real.sqrt m * τ) atTop atTop :=
      Tendsto.atTop_add
        (Tendsto.atTop_mul_atTop₀
          (Tendsto.atTop_add (tendsto_id.const_mul_atTop hc) tendsto_const_nhds)
          tendsto_id)
        tendsto_const_nhds
    refine hlin.congr fun r ↦ by ring
  exact tendsto_atTop_mono (cpReducedObj_coercive_bound hτ0) (hquad.comp hnorm)

/-- Coordinate partial derivative of $g(w)$ for $1 \le m$, matching the stationarity equation
$\nabla g(w) = 0$ in the proof of Lemma 1. -/
theorem cpReducedObj_hasDerivAt_coord {m k : ℕ} (hm : 1 ≤ m) (τ : ℝ)
    (w : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    HasDerivAt (fun t : ℝ ↦ cpReducedObj m k τ (WithLp.toLp 2 (Function.update w.ofLp i t)))
      (4 * w i - τ * ((4 * w i + 8 * w i ^ 3) /
        (2 * Real.sqrt ((m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ j : Fin k, w j ^ 4)))) (w i) := by
  let S2 : ℝ := ∑ j ∈ Finset.univ.erase i, w j ^ 2
  let S4 : ℝ := ∑ j ∈ Finset.univ.erase i, w j ^ 4
  have hsum2 : ∀ t : ℝ, l2Norm (WithLp.toLp 2 (Function.update w.ofLp i t)) ^ 2 = S2 + t ^ 2 := by
    intro t
    rw [l2Norm_sq_eq_sum_sq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hne]
  have hsum4 : ∀ t : ℝ,
      ∑ j : Fin k, (WithLp.toLp 2 (Function.update w.ofLp i t) j) ^ 4 = S4 + t ^ 4 := by
    intro t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hne]
  have hfun : (fun t : ℝ ↦ cpReducedObj m k τ (WithLp.toLp 2 (Function.update w.ofLp i t))) =
      (fun t : ℝ ↦ 2 * (S2 + t ^ 2) -
        τ * Real.sqrt ((m : ℝ) + 2 * (S2 + t ^ 2) + 2 * (S4 + t ^ 4))) := by
    ext t
    rw [cpReducedObj_def, hsum2, hsum4]
  have hS2_eval : S2 + w i ^ 2 = l2Norm w ^ 2 := by
    have h := hsum2 (w i)
    simp only [Function.update_eq_self] at h
    exact h.symm
  have hS4_eval : S4 + w i ^ 4 = ∑ j : Fin k, w j ^ 4 := by
    have h := hsum4 (w i)
    simp only [Function.update_eq_self] at h
    exact h.symm
  rw [hfun, ← hS2_eval, ← hS4_eval]
  have hd2 : HasDerivAt (fun t : ℝ ↦ S2 + t ^ 2) (2 * w i) (w i) := by
    simpa using (hasDerivAt_pow 2 (w i)).const_add S2
  have hd4 : HasDerivAt (fun t : ℝ ↦ S4 + t ^ 4) (4 * w i ^ 3) (w i) := by
    simpa using (hasDerivAt_pow 4 (w i)).const_add S4
  have hrad_deriv : HasDerivAt
      (fun t : ℝ ↦ (m : ℝ) + 2 * (S2 + t ^ 2) + 2 * (S4 + t ^ 4))
      (4 * w i + 8 * w i ^ 3) (w i) := by
    convert ((hd2.const_mul 2).const_add (m : ℝ)).add (hd4.const_mul 2) using 1
    ring
  have hrad_pos : (m : ℝ) + 2 * (S2 + w i ^ 2) + 2 * (S4 + w i ^ 4) ≠ 0 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  have hsqrt_deriv : HasDerivAt
      (fun t : ℝ ↦ Real.sqrt ((m : ℝ) + 2 * (S2 + t ^ 2) + 2 * (S4 + t ^ 4)))
      ((4 * w i + 8 * w i ^ 3) /
        (2 * Real.sqrt ((m : ℝ) + 2 * (S2 + w i ^ 2) + 2 * (S4 + w i ^ 4)))) (w i) :=
    hrad_deriv.sqrt hrad_pos
  convert (hd2.const_mul 2).sub (hsqrt_deriv.const_mul τ) using 1
  ring

/-- Unique stationary point of $g(w)$ for $1 \le m$ and $0 < \tau < \sqrt{2}$ in Lemma 1: any
vector where all partial derivatives of $g$ vanish must be $w = 0$. -/
theorem cpReducedObj_stationary_eq_zero {m k : ℕ} (hm : 1 ≤ m) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ2 : τ < Real.sqrt 2) (w : EuclideanSpace ℝ (Fin k))
    (hstat : ∀ i : Fin k, 4 * w i - τ * ((4 * w i + 8 * w i ^ 3) /
      (2 * Real.sqrt ((m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ j : Fin k, w j ^ 4))) = 0) :
    w = 0 := by
  ext i
  simp only [PiLp.zero_apply]
  by_contra hwi
  let R : ℝ := Real.sqrt ((m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ j : Fin k, w j ^ 4)
  have hR_pos : 0 < R := by
    refine Real.sqrt_pos.mpr ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hl2_nn : 0 ≤ l2Norm w ^ 2 := sq_nonneg _
    have h4_nn : 0 ≤ ∑ j : Fin k, w j ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hfactor : w i * (4 - τ * ((4 + 8 * w i ^ 2) / (2 * R))) = 0 := by
    have hi := hstat i
    change 4 * w i - τ * ((4 * w i + 8 * w i ^ 3) / (2 * R)) = 0 at hi
    linarith [show 4 * w i - τ * ((4 * w i + 8 * w i ^ 3) / (2 * R)) =
      w i * (4 - τ * ((4 + 8 * w i ^ 2) / (2 * R))) by ring]
  have hbranch : 4 - τ * ((4 + 8 * w i ^ 2) / (2 * R)) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hwi
  have hR_eq : 2 * R = τ * (1 + 2 * w i ^ 2) := by
    have h2R : 2 * R ≠ 0 := ne_of_gt (by positivity)
    field_simp at hbranch
    linarith
  have hrad_ge : 1 + 2 * w i ^ 2 + 2 * w i ^ 4 ≤
      (m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ j : Fin k, w j ^ 4 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hw2 : w i ^ 2 ≤ l2Norm w ^ 2 := by
      rw [l2Norm_sq_eq_sum_sq]
      exact Finset.single_le_sum (f := fun j : Fin k ↦ w j ^ 2)
        (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
    have hw4 : w i ^ 4 ≤ ∑ j : Fin k, w j ^ 4 :=
      Finset.single_le_sum (f := fun j : Fin k ↦ w j ^ 4)
        (fun j _ ↦ by positivity) (Finset.mem_univ i)
    linarith
  have hR_sq : R ^ 2 = (m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ j : Fin k, w j ^ 4 :=
    Real.sq_sqrt (by linarith [show 0 ≤ 1 + 2 * w i ^ 2 + 2 * w i ^ 4 by positivity])
  have htau_sq : τ ^ 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hR_eq_sq : 4 * R ^ 2 = τ ^ 2 * (1 + 2 * w i ^ 2) ^ 2 := by
    linear_combination (2 * R + τ * (1 + 2 * w i ^ 2)) * hR_eq
  have hpos_rhs : 0 < (1 + 2 * w i ^ 2) ^ 2 := by positivity
  have hlt1 : τ ^ 2 * (1 + 2 * w i ^ 2) ^ 2 < 2 * (1 + 2 * w i ^ 2) ^ 2 :=
    mul_lt_mul_of_pos_right htau_sq hpos_rhs
  have hwi_pos : 0 < w i ^ 2 := sq_pos_of_ne_zero hwi
  nlinarith

/-- Strict global minimality of $w = 0$ for $g(w)$ when $0 < \tau < \sqrt{2}$ and $k \le m$:
for every $w \ne 0$, $g(w) > -\tau \sqrt{m}$. -/
theorem cpReducedObj_gt_zero {m k : ℕ} (hk : k ≤ m) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ2 : τ < Real.sqrt 2) {w : EuclideanSpace ℝ (Fin k)} (hw : w ≠ 0) :
    -τ * Real.sqrt m < cpReducedObj m k τ w := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hk0 : k = 0 := by omega
    subst hk0
    apply hw
    ext j
    exact Fin.elim0 j
  have hS_pos : 0 < l2Norm w ^ 2 := by
    rw [l2Norm_def]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)
  have h4_le_2 : ∑ i : Fin k, w i ^ 4 ≤ l2Norm w ^ 4 := by
    have hpow : l2Norm w ^ 4 = (l2Norm w ^ 2) ^ 2 := by ring
    rw [hpow, l2Norm_sq_eq_sum_sq]
    have hsq : ∑ i : Fin k, w i ^ 4 = ∑ i : Fin k, (w i ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ sq_nonneg (w i)
  have htau_sq : τ ^ 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hm1 : (1 : ℝ) ≤ Real.sqrt m := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have htau_lt_2m : τ < 2 * Real.sqrt m := by
    have hsqrt2 : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hrad_sq : (τ * Real.sqrt ((m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ i : Fin k, w i ^ 4)) ^ 2 <
      (2 * l2Norm w ^ 2 + τ * Real.sqrt m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hterm1 : τ ^ 2 * (2 * l2Norm w ^ 2) < 4 * τ * Real.sqrt m * l2Norm w ^ 2 := by
      have h2t : 2 * τ < 4 * Real.sqrt m := by linarith
      have htS : 0 < τ * l2Norm w ^ 2 := mul_pos hτ0 hS_pos
      nlinarith
    have hterm2 : τ ^ 2 * (2 * ∑ i : Fin k, w i ^ 4) < 4 * l2Norm w ^ 4 := by
      have hmul : τ ^ 2 * (2 * l2Norm w ^ 4) < 4 * l2Norm w ^ 4 := by
        nlinarith [sq_pos_of_pos hS_pos]
      nlinarith [sq_nonneg τ]
    have hrhs : (2 * l2Norm w ^ 2 + τ * Real.sqrt m) ^ 2 =
        4 * l2Norm w ^ 4 + 4 * τ * Real.sqrt m * l2Norm w ^ 2 + τ ^ 2 * m := by
      calc
        (2 * l2Norm w ^ 2 + τ * Real.sqrt m) ^ 2 =
            4 * l2Norm w ^ 4 + 4 * τ * Real.sqrt m * l2Norm w ^ 2 + τ ^ 2 * Real.sqrt m ^ 2 := by
          ring
        _ = 4 * l2Norm w ^ 4 + 4 * τ * Real.sqrt m * l2Norm w ^ 2 + τ ^ 2 * m := by
          rw [Real.sq_sqrt (Nat.cast_nonneg m)]
    linarith
  have hm_nn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hsqrt_lt : τ * Real.sqrt ((m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ i : Fin k, w i ^ 4) <
      2 * l2Norm w ^ 2 + τ * Real.sqrt m := by
    nlinarith [mul_nonneg (le_of_lt hτ0)
      (Real.sqrt_nonneg ((m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ i : Fin k, w i ^ 4)),
      show 0 ≤ 2 * l2Norm w ^ 2 + τ * Real.sqrt m by positivity]
  rw [cpReducedObj_def]
  linarith

/-- Nonnegativity shift $g(w) \ge -\tau\sqrt{m}$ for $0 < \tau < \sqrt{2}$ and $k \le m$. -/
theorem cpReducedObj_ge_zero {m k : ℕ} (hk : k ≤ m) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ2 : τ < Real.sqrt 2) (w : EuclideanSpace ℝ (Fin k)) :
    -τ * Real.sqrt m ≤ cpReducedObj m k τ w := by
  by_cases hw : w = 0
  · simp [hw]
  · exact le_of_lt (cpReducedObj_gt_zero hk hτ0 hτ2 hw)

/-- Equality $g(w) = -\tau\sqrt{m}$ holds if and only if $w = 0$ when $0 < \tau < \sqrt{2}$
and $k \le m$. -/
theorem cpReducedObj_eq_zero_iff {m k : ℕ} (hk : k ≤ m) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ2 : τ < Real.sqrt 2) (w : EuclideanSpace ℝ (Fin k)) :
    cpReducedObj m k τ w = -τ * Real.sqrt m ↔ w = 0 := by
  constructor
  · intro heq
    by_contra hw
    linarith [cpReducedObj_gt_zero hk hτ0 hτ2 hw]
  · rintro rfl
    simp

private lemma card_filter_val_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ i.val < k)).card = k := by
  refine Finset.card_eq_of_bijective
    (f := fun i (hi : i < k) ↦ (⟨i, Nat.lt_of_lt_of_le hi hk⟩ : Fin m)) ?_ ?_ ?_
  · intro a ha
    have hlt : a.val < k := (Finset.mem_filter.mp ha).2
    exact ⟨a.val, hlt, Fin.ext rfl⟩
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  · intro i j _ _ h
    exact congrArg Fin.val h

/-- Coordinate-sign reduction `\eqref{eq:L1tauL2_for_partition_relaxed_analysis}` in the proof of
Lemma 1: when $u \ge 0$, $v_i \le 0$ for $i < k$, and $v_i \ge 0$ for
$i \ge k$, the objective is bounded below by the reduced objective over $\{i < k\}$, with equality
if and only if $(u_i, v_i) \in \{(1, 0), (0, 1)\}$ for all $i \ge k$. -/
theorem cp_sign_split_lower_bound {m k : ℕ} (hk : k ≤ m) {τ : ℝ} (hτ0 : 0 < τ)
    {u v : EuclideanSpace ℝ (Fin m)} (huv : ∀ i : Fin m, u i + v i = 1)
    (hu : ∀ i : Fin m, 0 ≤ u i)
    (hv_neg : ∀ i : Fin m, i.val < k → v i ≤ 0)
    (hv_nonneg : ∀ i : Fin m, k ≤ i.val → 0 ≤ v i) :
    let I_neg := Finset.univ.filter (fun i : Fin m ↦ i.val < k)
    (m : ℝ) - 2 * ∑ i ∈ I_neg, v i -
      τ * Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2)) ≤
      cpObjective τ (joinPair u v) ∧
    (cpObjective τ (joinPair u v) =
      (m : ℝ) - 2 * ∑ i ∈ I_neg, v i -
        τ * Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2)) ↔
      ∀ i : Fin m, k ≤ i.val → (u i = 1 ∧ v i = 0) ∨ (u i = 0 ∧ v i = 1)) := by
  intro I_neg
  let I_pos := Finset.univ.filter (fun i : Fin m ↦ k ≤ i.val)
  have hcard_neg : I_neg.card = k := card_filter_val_lt hk
  have hcard_pos : I_pos.card = m - k := by
    have hcompl : I_pos = I_negᶜ := by
      ext i
      simp [I_pos, I_neg]
    rw [hcompl, Finset.card_compl, Fintype.card_fin, hcard_neg]
  have hl1 : l1Norm (joinPair u v) = (m : ℝ) - 2 * ∑ i ∈ I_neg, v i := by
    rw [l1Norm_joinPair, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.val < k)]
    have hneg_sum : ∑ i ∈ I_neg, (|u i| + |v i|) =
        ∑ i ∈ I_neg, (1 - 2 * v i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i.val < k := (Finset.mem_filter.mp hi).2
      have hvi : v i ≤ 0 := hv_neg i hlt
      have hui : u i = 1 - v i := by linarith [huv i]
      rw [abs_of_nonneg (hu i), abs_of_nonpos hvi, hui]
      ring
    have hpos_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬i.val < k), (|u i| + |v i|) =
        ((m - k : ℕ) : ℝ) := by
      have hfilt : Finset.univ.filter (fun i : Fin m ↦ ¬i.val < k) = I_pos := by
        ext i; simp [I_pos]
      rw [hfilt]
      have hterm : ∀ i ∈ I_pos, |u i| + |v i| = 1 := fun i hi ↦ by
        have hge : k ≤ i.val := (Finset.mem_filter.mp hi).2
        rw [abs_of_nonneg (hu i), abs_of_nonneg (hv_nonneg i hge), huv i]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_pos, nsmul_eq_mul, mul_one]
    rw [hneg_sum, hpos_sum, Finset.sum_sub_distrib, Finset.sum_const, hcard_neg,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Nat.cast_sub hk]
    ring
  have hsq_split : l2Norm (joinPair u v) ^ 2 =
      ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2) + ∑ i ∈ I_pos, (u i ^ 2 + v i ^ 2) := by
    rw [l2Norm_sq_joinPair, l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq, ← Finset.sum_add_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.val < k)]
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ ¬i.val < k) = I_pos := by
      ext i; simp [I_pos]
    rw [hfilt]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i.val < k := (Finset.mem_filter.mp hi).2
    have hui : u i = 1 - v i := by linarith [huv i]
    rw [hui]
  have hpos_sq_le : ∑ i ∈ I_pos, (u i ^ 2 + v i ^ 2) ≤ ((m - k : ℕ) : ℝ) := by
    have hterm : ∀ i ∈ I_pos, u i ^ 2 + v i ^ 2 ≤ 1 := fun i hi ↦ by
      have hge : k ≤ i.val := (Finset.mem_filter.mp hi).2
      have h1 := neg_sq_sub_sq_ge_neg_one (huv i) (hu i) (hv_nonneg i hge)
      linarith
    calc
      ∑ i ∈ I_pos, (u i ^ 2 + v i ^ 2) ≤ ∑ _i ∈ I_pos, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = ((m - k : ℕ) : ℝ) := by simp [hcard_pos]
  have hl2_le : l2Norm (joinPair u v) ≤
      Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2)) := by
    rw [← Real.sqrt_sq (l2Norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    linarith
  refine ⟨?_, ?_⟩
  · rw [cpObjective_def, hl1]
    nlinarith
  · rw [cpObjective_def, hl1]
    constructor
    · intro heq
      have hl2_eq : l2Norm (joinPair u v) =
          Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2)) := by
        have hmul : τ * l2Norm (joinPair u v) =
            τ * Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2)) := by
          linarith
        exact mul_left_cancel₀ (ne_of_gt hτ0) hmul
      have hl2_sq_eq : l2Norm (joinPair u v) ^ 2 =
          (m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2) := by
        rw [hl2_eq, Real.sq_sqrt (by positivity)]
      have hpos_eq : ∑ i ∈ I_pos, (u i ^ 2 + v i ^ 2) = ∑ _i ∈ I_pos, (1 : ℝ) := by
        simp only [Finset.sum_const, hcard_pos, nsmul_eq_mul, mul_one]
        linarith
      have hall := (Finset.sum_eq_sum_iff_of_le fun i hi ↦ by
        have hge : k ≤ i.val := (Finset.mem_filter.mp hi).2
        have h1 := neg_sq_sub_sq_ge_neg_one (huv i) (hu i) (hv_nonneg i hge)
        linarith).mp hpos_eq
      intro i hge
      have hi : i ∈ I_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩
      have h1 : -u i ^ 2 - v i ^ 2 = -1 := by linarith [hall i hi]
      exact (neg_sq_sub_sq_eq_neg_one_iff (huv i) (hu i) (hv_nonneg i hge)).mp h1
    · intro hbin
      have hpos_eq : ∑ i ∈ I_pos, (u i ^ 2 + v i ^ 2) = ((m - k : ℕ) : ℝ) := by
        have hterm : ∀ i ∈ I_pos, u i ^ 2 + v i ^ 2 = 1 := fun i hi ↦ by
          have hge : k ≤ i.val := (Finset.mem_filter.mp hi).2
          rcases hbin i hge with h1 | h2
          · rcases h1 with ⟨hu1, hv0⟩; simp [hu1, hv0]
          · rcases h2 with ⟨hu0, hv1⟩; simp [hu0, hv1]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_pos, nsmul_eq_mul, mul_one]
      have hl2_eq : l2Norm (joinPair u v) =
          Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2)) := by
        rw [← Real.sqrt_sq (l2Norm_nonneg _), hsq_split, hpos_eq]
        ring_nf
      rw [hl2_eq]

private lemma exists_sign_ordered_perm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ∃ (k : ℕ) (_hk : k ≤ m) (σ : Equiv.Perm (Fin m)),
      (∀ i : Fin m, i.val < k → v (σ i) ≤ 0) ∧
      (∀ i : Fin m, k ≤ i.val → 0 ≤ v (σ i)) := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ v i < 0)
  let k : ℕ := S.card
  have hk : k ≤ m := by
    simpa [k] using S.card_le_univ
  let L : Finset (Fin m) := Finset.univ.filter (fun i ↦ i.val < k)
  have hL : L.card = k := card_filter_val_lt hk
  let Lc : Finset (Fin m) := Finset.univ.filter (fun i ↦ ¬i.val < k)
  let Sc : Finset (Fin m) := Finset.univ.filter (fun i ↦ ¬v i < 0)
  have hLc_card : Lc.card = Sc.card := by
    have h1 : Lc = Lᶜ := by ext i; simp [Lc, L]
    have h2 : Sc = Sᶜ := by ext i; simp [Sc, S]
    rw [h1, h2, Finset.card_compl, Finset.card_compl, hL]
  let subL : {i : Fin m // i.val < k} ≃ ↥L :=
    Equiv.subtypeEquivRight fun i ↦ by simp [L]
  let subS : {i : Fin m // v i < 0} ≃ ↥S :=
    Equiv.subtypeEquivRight fun i ↦ by simp [S]
  let subLc : {i : Fin m // ¬i.val < k} ≃ ↥Lc :=
    Equiv.subtypeEquivRight fun i ↦ by simp [Lc]
  let subSc : {i : Fin m // ¬v i < 0} ≃ ↥Sc :=
    Equiv.subtypeEquivRight fun i ↦ by simp [Sc]
  let eL : {i : Fin m // i.val < k} ≃ {i : Fin m // v i < 0} :=
    subL.trans (((L.orderIsoOfFin hL).symm.toEquiv.trans (S.orderIsoOfFin rfl).toEquiv).trans
      subS.symm)
  let eR : {i : Fin m // ¬i.val < k} ≃ {i : Fin m // ¬v i < 0} :=
    subLc.trans
      (((Lc.orderIsoOfFin rfl).symm.toEquiv.trans (Sc.orderIsoOfFin hLc_card.symm).toEquiv).trans
        subSc.symm)
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (fun i : Fin m ↦ i.val < k)).symm.trans
      ((Equiv.sumCongr eL eR).trans (Equiv.sumCompl (fun i : Fin m ↦ v i < 0)))
  refine ⟨k, hk, σ, fun i hlt ↦ ?_, fun i hge ↦ ?_⟩
  · have h1 : (Equiv.sumCompl (fun i : Fin m ↦ i.val < k)).symm i = Sum.inl ⟨i, hlt⟩ :=
      @Equiv.sumCompl_symm_apply_of_pos (Fin m) (fun i : Fin m ↦ i.val < k) _ i hlt
    have hlt' : v (σ i) < 0 := by
      simp only [σ, Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.sumCompl_apply_inl]
      exact (eL ⟨i, hlt⟩).2
    exact le_of_lt hlt'
  · have hnlt : ¬i.val < k := Nat.not_lt_of_ge hge
    have h1 : (Equiv.sumCompl (fun i : Fin m ↦ i.val < k)).symm i = Sum.inr ⟨i, hnlt⟩ :=
      @Equiv.sumCompl_symm_apply_of_neg (Fin m) (fun i : Fin m ↦ i.val < k) _ i hnlt
    have hnot : ¬v (σ i) < 0 := by
      simp only [σ, Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.sumCompl_apply_inr]
      exact (eR ⟨i, hnlt⟩).2
    exact le_of_not_gt hnot

private lemma cp_relaxed_nonneg_u_bound {m : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < Real.sqrt 2)
    (u v : EuclideanSpace ℝ (Fin m)) (huv : ∀ i : Fin m, u i + v i = 1)
    (hu : ∀ i : Fin m, 0 ≤ u i) :
    (m : ℝ) - τ * Real.sqrt m ≤ cpObjective τ (joinPair u v) ∧
    (cpObjective τ (joinPair u v) = (m : ℝ) - τ * Real.sqrt m ↔
      (u, v) ∈ binarySupportSet m) := by
  obtain ⟨k, hk, σ, hv_neg, hv_nonneg⟩ := exists_sign_ordered_perm v
  let u' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ u (σ i))
  let v' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ v (σ i))
  have huv' : ∀ i : Fin m, u' i + v' i = 1 := fun i ↦ huv (σ i)
  have hu' : ∀ i : Fin m, 0 ≤ u' i := fun i ↦ hu (σ i)
  have hobj_eq : cpObjective τ (joinPair u' v') = cpObjective τ (joinPair u v) := by
    have hl1 : l1Norm (joinPair u' v') = l1Norm (joinPair u v) := by
      rw [l1Norm_joinPair, l1Norm_joinPair, l1Norm_def, l1Norm_def, l1Norm_def, l1Norm_def]
      congr 1
      · exact Equiv.sum_comp σ (fun i ↦ |u i|)
      · exact Equiv.sum_comp σ (fun i ↦ |v i|)
    have hl2 : l2Norm (joinPair u' v') = l2Norm (joinPair u v) := by
      rw [l2Norm_joinPair, l2Norm_joinPair]
      congr 1
      rw [l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq]
      congr 1
      · exact Equiv.sum_comp σ (fun i ↦ u i ^ 2)
      · exact Equiv.sum_comp σ (fun i ↦ v i ^ 2)
    rw [cpObjective_def, cpObjective_def, hl1, hl2]
  have hbin_iff : (u', v') ∈ binarySupportSet m ↔ (u, v) ∈ binarySupportSet m := by
    simp only [mem_binarySupportSet_iff]
    exact ⟨fun h i ↦ by simpa [u', v'] using h (σ.symm i), fun h i ↦ h (σ i)⟩
  let w : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun j : Fin k ↦ Real.sqrt (-v' ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩))
  let I_neg := Finset.univ.filter (fun i : Fin m ↦ i.val < k)
  have hw_sq : ∀ j : Fin k, w j ^ 2 = -v' ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := fun j ↦ by
    have hnn : 0 ≤ -v' ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ :=
      neg_nonneg.mpr (hv_neg _ j.isLt)
    exact Real.sq_sqrt hnn
  have hsum_v : ∑ i ∈ I_neg, v' i = -(l2Norm w ^ 2) := by
    rw [l2Norm_sq_eq_sum_sq]
    have hbij : ∑ i ∈ I_neg, v' i = ∑ j : Fin k, -(w j ^ 2) := by
      refine Finset.sum_bij (fun (i : Fin m) hi ↦
          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _
        refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      · intro i hi
        have h := hw_sq ⟨i.val, (Finset.mem_filter.mp hi).2⟩
        linarith
    rw [hbij, Finset.sum_neg_distrib]
  have hsum_rad : ((m - k : ℕ) : ℝ) + ∑ i ∈ I_neg, ((1 - v' i) ^ 2 + v' i ^ 2) =
      (m : ℝ) + 2 * l2Norm w ^ 2 + 2 * ∑ j : Fin k, w j ^ 4 := by
    rw [l2Norm_sq_eq_sum_sq]
    have hbij : ∑ i ∈ I_neg, ((1 - v' i) ^ 2 + v' i ^ 2) =
        ∑ j : Fin k, (1 + 2 * w j ^ 2 + 2 * w j ^ 4) := by
      refine Finset.sum_bij (fun (i : Fin m) hi ↦
          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _
        refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      · intro i hi
        have hv_eq : v' i = -(w ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ^ 2 := by
          linarith [hw_sq ⟨i.val, (Finset.mem_filter.mp hi).2⟩]
        rw [hv_eq]
        ring
    rw [hbij, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      ← Finset.mul_sum, Nat.cast_sub hk]
    ring
  have hred_eq : (m : ℝ) - 2 * ∑ i ∈ I_neg, v' i -
      τ * Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v' i) ^ 2 + v' i ^ 2)) =
      (m : ℝ) + cpReducedObj m k τ w := by
    dsimp only [I_neg] at hsum_v hsum_rad ⊢
    rw [cpReducedObj_def, hsum_v, hsum_rad]
    ring
  obtain ⟨hsplit_ge, hsplit_eq⟩ := cp_sign_split_lower_bound hk hτ0 huv' hu' hv_neg hv_nonneg
  dsimp only at hsplit_ge hsplit_eq
  rw [hred_eq] at hsplit_ge hsplit_eq
  rw [← hobj_eq, ← hbin_iff]
  have hw_ge := cpReducedObj_ge_zero hk hτ0 hτ2 w
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hw_eq : cpReducedObj m k τ w = -τ * Real.sqrt m := by linarith
    have hw0 : w = 0 := (cpReducedObj_eq_zero_iff hk hτ0 hτ2 w).mp hw_eq
    have hpos_bin := hsplit_eq.mp (by linarith)
    rw [mem_binarySupportSet_iff]
    intro i
    by_cases hlt : i.val < k
    · left
      have hwi0 : w ⟨i.val, hlt⟩ = 0 := by simp [hw0]
      have hvi0 : v' i = 0 := by
        have h := hw_sq ⟨i.val, hlt⟩
        rw [hwi0] at h
        linarith
      exact ⟨by linarith [huv' i], hvi0⟩
    · exact hpos_bin i (Nat.le_of_not_lt hlt)
  · intro hbin
    rw [mem_binarySupportSet_iff] at hbin
    have hw0 : w = 0 := by
      ext j
      simp only [PiLp.zero_apply]
      let i : Fin m := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
      have hvi0 : v' i = 0 := by
        rcases hbin i with ⟨_, hv0⟩ | ⟨hu0, _⟩
        · exact hv0
        · exfalso
          have hvi1 : v' i = 1 := by linarith [huv' i]
          linarith [hv_neg i j.isLt]
      change Real.sqrt (-v' i) = 0
      simp [hvi0]
    have hred_val : cpReducedObj m k τ w = -τ * Real.sqrt m := by simp [hw0]
    have hsplit_val := hsplit_eq.mpr fun i _ ↦ hbin i
    linarith

/-- Lower bound `m - τ * √m` for the relaxed constrained $L_1 - \tau L_2$ problem
`\eqref{eq:L1tauL2_for_partition_relaxed}` for any $\tau \in (0, \sqrt{2})$ in Lemma 1. -/
theorem cp_relaxed_lower_bound {m : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < Real.sqrt 2)
    (u v : EuclideanSpace ℝ (Fin m)) (huv : ∀ i : Fin m, u i + v i = 1) :
    (m : ℝ) - τ * Real.sqrt m ≤ cpObjective τ (joinPair u v) := by
  let u' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if 0 ≤ u i then u i else v i)
  let v' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if 0 ≤ u i then v i else u i)
  have huv' : ∀ i : Fin m, u' i + v' i = 1 := fun i ↦ by
    change (if 0 ≤ u i then u i else v i) + (if 0 ≤ u i then v i else u i) = 1
    split_ifs <;> linarith [huv i]
  have hu' : ∀ i : Fin m, 0 ≤ u' i := fun i ↦ by
    change 0 ≤ if 0 ≤ u i then u i else v i
    split_ifs with h
    · exact h
    · linarith [huv i]
  have hobj_eq : cpObjective τ (joinPair u' v') = cpObjective τ (joinPair u v) := by
    have hl1 : l1Norm (joinPair u' v') = l1Norm (joinPair u v) := by
      rw [l1Norm_joinPair, l1Norm_joinPair, l1Norm_def, l1Norm_def, l1Norm_def, l1Norm_def,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |(if 0 ≤ u i then u i else v i)| + |(if 0 ≤ u i then v i else u i)| = |u i| + |v i|
      split_ifs <;> ring
    have hl2 : l2Norm (joinPair u' v') = l2Norm (joinPair u v) := by
      rw [l2Norm_joinPair, l2Norm_joinPair, l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq,
        l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if 0 ≤ u i then u i else v i) ^ 2 + (if 0 ≤ u i then v i else u i) ^ 2 =
        u i ^ 2 + v i ^ 2
      split_ifs <;> ring
    rw [cpObjective_def, cpObjective_def, hl1, hl2]
  rw [← hobj_eq]
  exact (cp_relaxed_nonneg_u_bound hτ0 hτ2 u' v' huv' hu').1

/-- Equality characterization for the relaxed constrained $L_1 - \tau L_2$ problem
`\eqref{eq:L1tauL2_for_partition_relaxed}` for $\tau \in (0, \sqrt{2})$ in Lemma 1. -/
theorem cp_relaxed_eq_iff_mem_binarySupportSet {m : ℕ} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ2 : τ < Real.sqrt 2) {u v : EuclideanSpace ℝ (Fin m)}
    (huv : ∀ i : Fin m, u i + v i = 1) :
    cpObjective τ (joinPair u v) = (m : ℝ) - τ * Real.sqrt m ↔
      (u, v) ∈ binarySupportSet m := by
  let u' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if 0 ≤ u i then u i else v i)
  let v' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if 0 ≤ u i then v i else u i)
  have huv' : ∀ i : Fin m, u' i + v' i = 1 := fun i ↦ by
    change (if 0 ≤ u i then u i else v i) + (if 0 ≤ u i then v i else u i) = 1
    split_ifs <;> linarith [huv i]
  have hu' : ∀ i : Fin m, 0 ≤ u' i := fun i ↦ by
    change 0 ≤ if 0 ≤ u i then u i else v i
    split_ifs with h
    · exact h
    · linarith [huv i]
  have hobj_eq : cpObjective τ (joinPair u' v') = cpObjective τ (joinPair u v) := by
    have hl1 : l1Norm (joinPair u' v') = l1Norm (joinPair u v) := by
      rw [l1Norm_joinPair, l1Norm_joinPair, l1Norm_def, l1Norm_def, l1Norm_def, l1Norm_def,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |(if 0 ≤ u i then u i else v i)| + |(if 0 ≤ u i then v i else u i)| = |u i| + |v i|
      split_ifs <;> ring
    have hl2 : l2Norm (joinPair u' v') = l2Norm (joinPair u v) := by
      rw [l2Norm_joinPair, l2Norm_joinPair, l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq,
        l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if 0 ≤ u i then u i else v i) ^ 2 + (if 0 ≤ u i then v i else u i) ^ 2 =
        u i ^ 2 + v i ^ 2
      split_ifs <;> ring
    rw [cpObjective_def, cpObjective_def, hl1, hl2]
  have hbin_iff : (u', v') ∈ binarySupportSet m ↔ (u, v) ∈ binarySupportSet m := by
    simp only [mem_binarySupportSet_iff]
    refine forall_congr' fun i ↦ ?_
    change ((if 0 ≤ u i then u i else v i) = 1 ∧ (if 0 ≤ u i then v i else u i) = 0) ∨
        ((if 0 ≤ u i then u i else v i) = 0 ∧ (if 0 ≤ u i then v i else u i) = 1) ↔
      (u i = 1 ∧ v i = 0) ∨ (u i = 0 ∧ v i = 1)
    split_ifs <;> tauto
  rw [← hobj_eq, ← hbin_iff]
  exact (cp_relaxed_nonneg_u_bound hτ0 hτ2 u' v' huv' hu').2

/-- Lemma 1: for any $\tau \in (0, \sqrt{2})$, the relaxed constrained
$L_1 - \tau L_2$ problem `\eqref{eq:L1tauL2_for_partition_relaxed}` has minimum value
$m - \tau\sqrt{m}$ and optimal solution set $X^* = \mathrm{binarySupportSet}\ m$. -/
theorem cp_relaxed_optimal_set_eq {m : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < Real.sqrt 2)
    (u v : EuclideanSpace ℝ (Fin m)) (huv : ∀ i : Fin m, u i + v i = 1) :
    (m : ℝ) - τ * Real.sqrt m ≤ cpObjective τ (joinPair u v) ∧
    (cpObjective τ (joinPair u v) = (m : ℝ) - τ * Real.sqrt m ↔
      (u, v) ∈ binarySupportSet m) :=
  ⟨cp_relaxed_lower_bound hτ0 hτ2 u v huv,
   cp_relaxed_eq_iff_mem_binarySupportSet hτ0 hτ2 huv⟩

/-! ### Theorem 2: Reduction Equivalence for Constrained $L_1 - \tau L_2$ (`CP`) -/

/-- Lower bound `m - τ * √m` for any feasible point of the constrained $L_1 - \tau L_2$
instance `\eqref{eq:L1tauL2}` (`CP`) when $\tau \in (0, \sqrt{2})$ in Theorem 2. -/
theorem constrained_lower_bound {m : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < Real.sqrt 2)
    (a : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin (m + m)))
    (hAx : (partitionMatrix a).mulVec x.ofLp = partitionRhs m) :
    (m : ℝ) - τ * Real.sqrt m ≤ cpObjective τ x := by
  have hx_eq : joinPair (splitLeft x) (splitRight x) = x := joinPair_splitLeft_splitRight x
  rw [← hx_eq] at hAx ⊢
  obtain ⟨huv, _⟩ := (partitionMatrix_mulVec_joinPair_eq_iff a _ _).mp hAx
  exact cp_relaxed_lower_bound hτ0 hτ2 _ _ huv

/-- Theorem 2: for any $\tau \in (0, \sqrt{2})$, solvability of the partition
problem for `a` is equivalent to the constrained $L_1 - \tau L_2$ instance achieving
$m - \tau\sqrt{m}$. -/
theorem constrained_reduction_iff {m : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < Real.sqrt 2)
    (a : Fin m → ℝ) :
    IsPartitionSolvable a ↔
      ∃ x : EuclideanSpace ℝ (Fin (m + m)),
        (partitionMatrix a).mulVec x.ofLp = partitionRhs m ∧
        cpObjective τ x ≤ (m : ℝ) - τ * Real.sqrt m := by
  constructor
  · intro hpart
    obtain ⟨x, hAx, _, hle⟩ := (nonnegConstrained_reduction_iff hτ0 a).mp hpart
    exact ⟨x, hAx, hle⟩
  · rintro ⟨x, hAx, hle⟩
    have hge := constrained_lower_bound hτ0 hτ2 a x hAx
    have heq : cpObjective τ x = (m : ℝ) - τ * Real.sqrt m := le_antisymm hle hge
    have hx_eq : joinPair (splitLeft x) (splitRight x) = x := joinPair_splitLeft_splitRight x
    rw [← hx_eq] at hAx heq
    obtain ⟨huv, ha⟩ := (partitionMatrix_mulVec_joinPair_eq_iff a _ _).mp hAx
    have hbin_mem : (splitLeft x, splitRight x) ∈ binarySupportSet m :=
      (cp_relaxed_eq_iff_mem_binarySupportSet hτ0 hτ2 huv).mp heq
    have hbin := (mem_binarySupportSet_iff).mp hbin_mem
    have hu : ∀ i : Fin m, 0 ≤ splitLeft x i := fun i ↦ by
      rcases hbin i with ⟨hu1, _⟩ | ⟨hu0, _⟩ <;> linarith
    have hv : ∀ i : Fin m, 0 ≤ splitRight x i := fun i ↦ by
      rcases hbin i with ⟨_, hv0⟩ | ⟨_, hv1⟩ <;> linarith
    have hquad : ∑ i : Fin m, (-(splitLeft x i) ^ 2 - (splitRight x i) ^ 2) = -(m : ℝ) :=
      (partition_relaxed_eq_iff_mem_binarySupportSet huv hu hv).mpr hbin_mem
    exact (partition_opt_characterization a).mpr ⟨splitLeft x, splitRight x, huv, ha, hu, hv, hquad⟩

end Papers.arxiv_2411_03216
