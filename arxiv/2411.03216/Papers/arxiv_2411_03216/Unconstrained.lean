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

public import Papers.arxiv_2411_03216.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB

/-!
# Section 3: Unconstrained and Nonnegative Unconstrained $L_1 - L_2$ Reductions

Formalizes Section 3 of Ouyang and Yates (`arXiv:2411.03216`), establishing existence of global
minimizers on compact infinity-norm boxes, exact characterization of the relaxed optimal set
$Y^*$ for $\lambda \in (0, 2)$ under both nonnegative and unconstrained settings, the
polynomial-time reduction equivalences from the multiset partition problem to `(NUP)` and `(UP)`,
and the scaling extension to $\lambda \ge 2$.

## Main declarations

- `exists_minimizer_unconstrained_partition`: Proposition 2, existence of a
  global minimizer for the unconstrained partition instance.
- `exists_minimizer_nonneg_unconstrained_partition`: Corollary 1,
  existence of a global minimizer on the nonnegative orthant.
- `coordRelaxedObj`, `nonneg_unconstrained_relaxed_optimal_set_eq`: Lemma 2, characterization of
  optimal value $g^*(\lambda)$ and optimal set $Y^*$
  for nonnegative $g(u, v)$.
- `nonneg_unconstrained_partition_iff`, `nonnegUnconstrained_reduction_iff`: Proposition 3 and
  Theorem 3 reduction equivalence.
- `unconstrained_relaxed_optimal_set_eq`: Lemma 3, characterization of
  optimal value $g^*(\lambda)$ and optimal set $Y^*$ for unconstrained $g(u, v)$.
- `unconstrained_partition_iff`, `unconstrained_reduction_iff`: Proposition 4 and Theorem 4
  reduction equivalence.
- `upObjective_smul_matrix_rhs`, `unconstrained_scaling_reduction_iff`,
  `nonnegUnconstrained_scaling_reduction_iff`: Subsection 3.3 scaling reduction for $\lambda \ge 2$.

## Source correspondence

- `main.tex` (`arXiv:2411.03216`, Section 3, lines 447–892): Proposition 2, Corollary 1, Lemma 2,
  Proposition 3, Theorem 3.1, Lemma 3, Proposition 4, Theorem 3.2, and Subsection 3.3.

## Formalization Notes

- **Nonempty multiset guard ($m \ge 1$)**: Because
  $c(\lambda) = \frac{1}{2}(\lambda/\sqrt{m} - \lambda + 2)$ (`optConstC m lam`) divides by
  $\sqrt{m}$, Lemmas 2–3, Propositions 3–4, Theorems 3.1–3.2 (Theorems 3–4), and the
  Subsection 3.3 scaling equivalences carry an explicit `1 ≤ m` hypothesis matching nonempty
  multisets $S = \{a_1, \dots, a_m\}$ in `main.tex`.
-/

public section

namespace Papers.arxiv_2411_03216

open Finset Matrix

/-! ### Helper Expansion of the Partition Objective -/

/-- Explicit block expansion Eq. (10) of the unconstrained objective at
`(partitionMatrix a, partitionRhs m)` evaluated on `joinPair u v`. -/
lemma upObjective_partitionMatrix_joinPair {m : ℕ} (a : Fin m → ℝ) (lam : ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair u v) =
      (∑ i : Fin m, a i * (u i - v i)) ^ 2 + (∑ i : Fin m, (u i + v i - 1) ^ 2) +
        lam * ((∑ i : Fin m, (|u i| + |v i|)) -
          Real.sqrt (∑ i : Fin m, (u i ^ 2 + v i ^ 2))) := by
  rw [upObjective_def, sum_sq_residual_partitionMatrix_joinPair, l1Norm_joinPair, l2Norm_joinPair]
  simp only [l1Norm_def, l2Norm_sq_eq_sum_sq, ← Finset.sum_add_distrib]

/-- Explicit expansion Eq. (16) of the relaxed objective `g(u, v)` with `a = 0`. -/
lemma upObjective_partitionMatrix_zero_joinPair {m : ℕ} (lam : ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) =
      (∑ i : Fin m, (u i + v i - 1) ^ 2) +
        lam * ((∑ i : Fin m, (|u i| + |v i|)) -
          Real.sqrt (∑ i : Fin m, (u i ^ 2 + v i ^ 2))) := by
  rw [upObjective_partitionMatrix_joinPair]
  simp

/-- At `(0, 0)`, the partition objective equals `m`. -/
lemma upObjective_partitionMatrix_joinPair_zero {m : ℕ} (a : Fin m → ℝ) (lam : ℝ) :
    upObjective (partitionMatrix a) (partitionRhs m) lam
      (joinPair (0 : EuclideanSpace ℝ (Fin m)) 0) = (m : ℝ) := by
  rw [upObjective_partitionMatrix_joinPair]
  simp

/-! ### Proposition 2 and Corollary 1: Existence of Global Minimizers -/

private lemma reg_diff_ge_coord {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    |u j| + |v j| - Real.sqrt (u j ^ 2 + v j ^ 2) ≤
      (∑ i : Fin m, (|u i| + |v i|)) - Real.sqrt (∑ i : Fin m, (u i ^ 2 + v i ^ 2)) := by
  set A : ℝ := Real.sqrt (u j ^ 2 + v j ^ 2)
  set B : ℝ := ∑ i ∈ Finset.univ.erase j, (|u i| + |v i|)
  have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nonneg : 0 ≤ B :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg (u i)) (abs_nonneg (v i))
  have hsum_abs : (∑ i : Fin m, (|u i| + |v i|)) = (|u j| + |v j|) + B := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hsum_sq : (∑ i : Fin m, (u i ^ 2 + v i ^ 2)) = (u j ^ 2 + v j ^ 2) +
      ∑ i ∈ Finset.univ.erase j, (u i ^ 2 + v i ^ 2) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hB_sq_ge : (∑ i ∈ Finset.univ.erase j, (u i ^ 2 + v i ^ 2)) ≤ B ^ 2 := by
    calc (∑ i ∈ Finset.univ.erase j, (u i ^ 2 + v i ^ 2))
        ≤ ∑ i ∈ Finset.univ.erase j, (|u i| + |v i|) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : 0 ≤ |u i| * |v i| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
          nlinarith [sq_abs (u i), sq_abs (v i)]
      _ ≤ (∑ i ∈ Finset.univ.erase j, (|u i| + |v i|)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsq_le : ∑ i : Fin m, (u i ^ 2 + v i ^ 2) ≤ (A + B) ^ 2 := by
    rw [hsum_sq]
    have hAsq : A ^ 2 = u j ^ 2 + v j ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [mul_nonneg hA_nonneg hB_nonneg]
  have hsqrt_le : Real.sqrt (∑ i : Fin m, (u i ^ 2 + v i ^ 2)) ≤ A + B := by
    rw [← Real.sqrt_sq (add_nonneg hA_nonneg hB_nonneg)]
    exact Real.sqrt_le_sqrt hsq_le
  linarith

private lemma reg_two_var_gt_of_large {m : ℕ} {lam x y : ℝ} (hlam : 0 < lam)
    (hx : 2 * (m : ℝ) / lam < |x|) (hy : 2 * (m : ℝ) / lam < |y|) :
    (m : ℝ) < lam * (|x| + |y| - Real.sqrt (x ^ 2 + y ^ 2)) := by
  have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hx_pos : 0 < |x| := lt_of_le_of_lt (by positivity) hx
  have hy_pos : 0 < |y| := lt_of_le_of_lt (by positivity) hy
  set s : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hs_le : s ≤ |x| + |y| := by
    rw [← Real.sqrt_sq (add_nonneg hx_pos.le hy_pos.le)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs x, sq_abs y, mul_nonneg hx_pos.le hy_pos.le])
  have hden1 : 0 < |x| + |y| + s := by linarith
  have hden2 : 0 < 2 * (|x| + |y|) := by linarith
  have hdiff_eq : |x| + |y| - s = 2 * |x| * |y| / (|x| + |y| + s) := by
    rw [eq_div_iff hden1.ne']
    nlinarith [sq_abs x, sq_abs y]
  have hstep1 : |x| * |y| / (|x| + |y|) ≤ |x| + |y| - s := by
    rw [hdiff_eq]
    have h1 : 2 * |x| * |y| / (2 * (|x| + |y|)) ≤ 2 * |x| * |y| / (|x| + |y| + s) :=
      div_le_div_of_nonneg_left (by positivity) hden1 (by linarith)
    have h2 : 2 * |x| * |y| / (2 * (|x| + |y|)) = |x| * |y| / (|x| + |y|) := by
      rw [mul_assoc 2 |x| |y|]
      exact mul_div_mul_left (|x| * |y|) (|x| + |y|) two_ne_zero
    linarith
  have hmin_gt : 2 * (m : ℝ) / lam < min |x| |y| := lt_min hx hy
  have hstep2 : min |x| |y| / 2 ≤ |x| * |y| / (|x| + |y|) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have hprod : min |x| |y| * max |x| |y| = |x| * |y| := min_mul_max |x| |y|
    have hsum_max : |x| + |y| ≤ 2 * max |x| |y| := by
      linarith [le_max_left |x| |y|, le_max_right |x| |y|]
    have hmin_nonneg : 0 ≤ min |x| |y| := le_min hx_pos.le hy_pos.le
    nlinarith
  have hhalf : (2 * (m : ℝ) / lam) / 2 = (m : ℝ) / lam := by ring
  have hcomb : (m : ℝ) / lam < |x| + |y| - s := by linarith
  calc (m : ℝ) = lam * ((m : ℝ) / lam) := by field_simp
    _ < lam * (|x| + |y| - s) := mul_lt_mul_of_pos_left hcomb hlam

private lemma upObjective_partitionMatrix_gt_zero_of_large {m : ℕ} (a : Fin m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (u v : EuclideanSpace ℝ (Fin m)) (j : Fin m)
    (hlarge : 1 + Real.sqrt m + 2 * (m : ℝ) / lam < max |u j| |v j|) :
    upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair 0 0) <
      upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair u v) := by
  rw [upObjective_partitionMatrix_joinPair_zero, upObjective_partitionMatrix_joinPair]
  have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsqrt_nonneg : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hdiv_nonneg : 0 ≤ 2 * (m : ℝ) / lam := by positivity
  have hterm1 : 0 ≤ (∑ i : Fin m, a i * (u i - v i)) ^ 2 := sq_nonneg _
  have hterm2 : 0 ≤ ∑ i : Fin m, (u i + v i - 1) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hreg_nonneg : 0 ≤ lam * ((∑ i : Fin m, (|u i| + |v i|)) -
      Real.sqrt (∑ i : Fin m, (u i ^ 2 + v i ^ 2))) := by
    have h := l2Norm_le_l1Norm (joinPair u v)
    rw [l1Norm_joinPair, l2Norm_joinPair] at h
    simp only [l1Norm_def, l2Norm_sq_eq_sum_sq, ← Finset.sum_add_distrib] at h
    exact mul_nonneg hlam.le (by linarith)
  have hcase : 1 + Real.sqrt m + 2 * (m : ℝ) / lam < |u j| ∨
      1 + Real.sqrt m + 2 * (m : ℝ) / lam < |v j| := lt_max_iff.mp hlarge
  rcases hcase with hu_large | hv_large
  · by_cases hv_le : |v j| ≤ 2 * (m : ℝ) / lam
    · -- Case (1): |u_j| > 1 + sqrt(m) + 2m/lam and |v_j| ≤ 2m/lam
      have habs : Real.sqrt m < |u j + v j - 1| := by
        have h1 : |u j| - 1 - |v j| ≤ |u j + v j - 1| := by
          have htri1 : |u j| ≤ |u j + v j - 1| + |v j - 1| := by
            have heq : u j = (u j + v j - 1) - (v j - 1) := by ring
            calc |u j| = |(u j + v j - 1) - (v j - 1)| := by rw [← heq]
              _ ≤ |u j + v j - 1| + |v j - 1| := abs_sub _ _
          have htri2 : |v j - 1| ≤ |v j| + 1 := by
            simpa using abs_sub_le (v j) 0 1
          linarith
        linarith
      have hsq : (m : ℝ) < (u j + v j - 1) ^ 2 := by
        have h1 : Real.sqrt m ^ 2 < |u j + v j - 1| ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg hsqrt_nonneg, abs_abs]; exact habs)
        rw [Real.sq_sqrt hm_nonneg, sq_abs] at h1
        exact h1
      have hsum_gt : (m : ℝ) < ∑ i : Fin m, (u i + v i - 1) ^ 2 :=
        lt_of_lt_of_le hsq
          (Finset.single_le_sum (f := fun i : Fin m ↦ (u i + v i - 1) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
      linarith
    · -- Case (3): |u_j| > 1 + sqrt(m) + 2m/lam and |v_j| > 2m/lam
      push Not at hv_le
      have hu_gt : 2 * (m : ℝ) / lam < |u j| := by linarith
      have h2var := reg_two_var_gt_of_large hlam hu_gt hv_le
      have hcoord := mul_le_mul_of_nonneg_left (reg_diff_ge_coord u v j) hlam.le
      linarith
  · by_cases hu_le : |u j| ≤ 2 * (m : ℝ) / lam
    · -- Case (2): |v_j| > 1 + sqrt(m) + 2m/lam and |u_j| ≤ 2m/lam
      have habs : Real.sqrt m < |u j + v j - 1| := by
        have h1 : |v j| - 1 - |u j| ≤ |u j + v j - 1| := by
          have htri1 : |v j| ≤ |u j + v j - 1| + |u j - 1| := by
            have heq : v j = (u j + v j - 1) - (u j - 1) := by ring
            calc |v j| = |(u j + v j - 1) - (u j - 1)| := by rw [← heq]
              _ ≤ |u j + v j - 1| + |u j - 1| := abs_sub _ _
          have htri2 : |u j - 1| ≤ |u j| + 1 := by
            simpa using abs_sub_le (u j) 0 1
          linarith
        linarith
      have hsq : (m : ℝ) < (u j + v j - 1) ^ 2 := by
        have h1 : Real.sqrt m ^ 2 < |u j + v j - 1| ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg hsqrt_nonneg, abs_abs]; exact habs)
        rw [Real.sq_sqrt hm_nonneg, sq_abs] at h1
        exact h1
      have hsum_gt : (m : ℝ) < ∑ i : Fin m, (u i + v i - 1) ^ 2 :=
        lt_of_lt_of_le hsq
          (Finset.single_le_sum (f := fun i : Fin m ↦ (u i + v i - 1) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
      linarith
    · -- Case (4): |u_j| > 2m/lam and |v_j| > 1 + sqrt(m) + 2m/lam
      push Not at hu_le
      have hv_gt : 2 * (m : ℝ) / lam < |v j| := by linarith
      have h2var := reg_two_var_gt_of_large hlam hu_le hv_gt
      have hcoord := mul_le_mul_of_nonneg_left (reg_diff_ge_coord u v j) hlam.le
      linarith

private lemma continuous_pair_fst_apply {m : ℕ} (i : Fin m) :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ p.1 i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp continuous_fst

private lemma continuous_pair_snd_apply {m : ℕ} (i : Fin m) :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ p.2 i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp continuous_snd

private lemma continuous_upObjective_joinPair {m : ℕ} (a : Fin m → ℝ) (lam : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair p.1 p.2)) := by
  have h_eval1 := continuous_pair_fst_apply (m := m)
  have h_eval2 := continuous_pair_snd_apply (m := m)
  simp_rw [upObjective_partitionMatrix_joinPair]
  fun_prop

private lemma isCompact_infBox {m : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    IsCompact {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
      ∀ i : Fin m, |p.1 i| ≤ R ∧ |p.2 i| ≤ R} := by
  set K : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    {p | ∀ i : Fin m, |p.1 i| ≤ R ∧ |p.2 i| ≤ R}
  have hK_closed : IsClosed K := by
    have hK_eq : K = ⋂ i : Fin m, ({p | |p.1 i| ≤ R} ∩ {p | |p.2 i| ≤ R}) := by
      ext p; simp [K]
    rw [hK_eq]
    refine isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_
    · exact isClosed_le (continuous_abs.comp (continuous_pair_fst_apply i)) continuous_const
    · exact isClosed_le (continuous_abs.comp (continuous_pair_snd_apply i)) continuous_const
  have hK_sub : K ⊆ Metric.closedBall 0 (2 * Real.sqrt m * R) := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm1 : ‖p.1‖ ≤ Real.sqrt m * R := by
      rw [← Real.sqrt_sq (norm_nonneg p.1), EuclideanSpace.norm_sq_eq]
      have hsq_le : (∑ i : Fin m, ‖p.1 i‖ ^ 2) ≤ (Real.sqrt m * R) ^ 2 := by
        calc (∑ i : Fin m, ‖p.1 i‖ ^ 2)
            ≤ ∑ _i : Fin m, R ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Real.norm_eq_abs]
              exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hR]; exact (hp i).1)
          _ = (m : ℝ) * R ^ 2 := by simp
          _ = (Real.sqrt m * R) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg m) hR)]
      exact Real.sqrt_le_sqrt hsq_le
    have hnorm2 : ‖p.2‖ ≤ Real.sqrt m * R := by
      rw [← Real.sqrt_sq (norm_nonneg p.2), EuclideanSpace.norm_sq_eq]
      have hsq_le : (∑ i : Fin m, ‖p.2 i‖ ^ 2) ≤ (Real.sqrt m * R) ^ 2 := by
        calc (∑ i : Fin m, ‖p.2 i‖ ^ 2)
            ≤ ∑ _i : Fin m, R ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Real.norm_eq_abs]
              exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hR]; exact (hp i).2)
          _ = (m : ℝ) * R ^ 2 := by simp
          _ = (Real.sqrt m * R) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg m) hR)]
      exact Real.sqrt_le_sqrt hsq_le
    have hp_norm : ‖p‖ = max ‖p.1‖ ‖p.2‖ := Prod.norm_def p
    rw [hp_norm]
    have hm_nonneg : 0 ≤ Real.sqrt m * R := mul_nonneg (Real.sqrt_nonneg m) hR
    exact max_le (by linarith) (by linarith)
  exact (isCompact_closedBall 0 (2 * Real.sqrt m * R)).of_isClosed_subset hK_closed hK_sub

/-- **Proposition 2**: For any regularization parameter $\lambda > 0$, there
exists a global minimizer $(u^*, v^*) \in \mathbb{R}^m \times \mathbb{R}^m$ of the unconstrained
partition optimization problem Eq. (10). -/
theorem exists_minimizer_unconstrained_partition {m : ℕ} (a : Fin m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ uStar vStar : EuclideanSpace ℝ (Fin m),
      ∀ u v : EuclideanSpace ℝ (Fin m),
        upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair uStar vStar) ≤
          upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair u v) := by
  set R : ℝ := 1 + Real.sqrt m + 2 * (m : ℝ) / lam
  have hR : 0 ≤ R := by positivity
  set K : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    {p | ∀ i : Fin m, |p.1 i| ≤ R ∧ |p.2 i| ≤ R}
  have hK_compact : IsCompact K := isCompact_infBox hR
  have h0_mem : ((0 : EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin m))) ∈ K := by
    intro i; simp [hR]
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨_, h0_mem⟩ (continuous_upObjective_joinPair a lam).continuousOn
  refine ⟨pStar.1, pStar.2, fun u v ↦ ?_⟩
  by_cases hp_mem : (u, v) ∈ K
  · exact hpStar_min hp_mem
  · simp only [K, Set.mem_ofPred_eq, not_forall, not_and_or, not_le] at hp_mem
    obtain ⟨j, hj⟩ := hp_mem
    have hlarge : R < max |u j| |v j| := by
      rcases hj with h1 | h2
      · exact lt_max_of_lt_left h1
      · exact lt_max_of_lt_right h2
    have hgt := upObjective_partitionMatrix_gt_zero_of_large a hlam u v j hlarge
    have hle0 : upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair pStar.1 pStar.2) ≤
        upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair 0 0) :=
      hpStar_min h0_mem
    linarith

/-- **Corollary 1**: For any regularization parameter $\lambda > 0$,
there exists a global minimizer $(u^*, v^*) \in \mathbb{R}_{\ge 0}^m \times \mathbb{R}_{\ge 0}^m$
of the nonnegative unconstrained partition optimization problem Eq. (11). -/
theorem exists_minimizer_nonneg_unconstrained_partition {m : ℕ} (a : Fin m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ uStar vStar : EuclideanSpace ℝ (Fin m),
      ((∀ i : Fin m, 0 ≤ uStar i) ∧ (∀ i : Fin m, 0 ≤ vStar i)) ∧
      ∀ u v : EuclideanSpace ℝ (Fin m),
        (∀ i : Fin m, 0 ≤ u i) → (∀ i : Fin m, 0 ≤ v i) →
        upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair uStar vStar) ≤
          upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair u v) := by
  set R : ℝ := 1 + Real.sqrt m + 2 * (m : ℝ) / lam
  have hR : 0 ≤ R := by positivity
  set K : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    {p | ∀ i : Fin m, |p.1 i| ≤ R ∧ |p.2 i| ≤ R}
  set S : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    {p | (∀ i : Fin m, 0 ≤ p.1 i) ∧ (∀ i : Fin m, 0 ≤ p.2 i)}
  have hS_closed : IsClosed S := by
    have hS_eq : S = (⋂ i : Fin m, {p | 0 ≤ p.1 i}) ∩ (⋂ i : Fin m, {p | 0 ≤ p.2 i}) := by
      ext p; simp [S]
    rw [hS_eq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_pair_fst_apply i)
    · exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_pair_snd_apply i)
  have hKS_compact : IsCompact (K ∩ S) := (isCompact_infBox hR).inter_right hS_closed
  have h0_mem : ((0 : EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin m))) ∈ K ∩ S := by
    refine ⟨fun i ↦ ?_, ⟨fun i ↦ by simp, fun i ↦ by simp⟩⟩
    simp [hR]
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ :=
    hKS_compact.exists_isMinOn ⟨_, h0_mem⟩ (continuous_upObjective_joinPair a lam).continuousOn
  refine ⟨pStar.1, pStar.2, hpStar_mem.2, fun u v hu hv ↦ ?_⟩
  by_cases hp_mem : (u, v) ∈ K
  · exact hpStar_min ⟨hp_mem, hu, hv⟩
  · simp only [K, Set.mem_ofPred_eq, not_forall, not_and_or, not_le] at hp_mem
    obtain ⟨j, hj⟩ := hp_mem
    have hlarge : R < max |u j| |v j| := by
      rcases hj with h1 | h2
      · exact lt_max_of_lt_left h1
      · exact lt_max_of_lt_right h2
    have hgt := upObjective_partitionMatrix_gt_zero_of_large a hlam u v j hlarge
    have hle0 : upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair pStar.1 pStar.2) ≤
        upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair 0 0) :=
      hpStar_min h0_mem
    linarith

/-! ### Lemma 2: Optimal Solution Set of the Nonnegative Relaxed Problem -/

/-- Auxiliary one-variable coordinate objective $h(t) = \sum_{i=1}^m (t_i - 1)^2 +
\lambda \left(\sum_{i=1}^m t_i - \sqrt{\sum_{i=1}^m t_i^2}\right)$ from Eq. (13). -/
noncomputable def coordRelaxedObj {m : ℕ} (lam : ℝ) (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ i : Fin m, (t i - 1) ^ 2) +
    lam * ((∑ i : Fin m, t i) - Real.sqrt (∑ i : Fin m, t i ^ 2))

lemma coordRelaxedObj_def {m : ℕ} (lam : ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    coordRelaxedObj lam t =
      (∑ i : Fin m, (t i - 1) ^ 2) +
        lam * ((∑ i : Fin m, t i) - Real.sqrt (∑ i : Fin m, t i ^ 2)) := by rfl

@[simp] lemma coordRelaxedObj_zero {m : ℕ} (lam : ℝ) :
    coordRelaxedObj lam (0 : EuclideanSpace ℝ (Fin m)) = (m : ℝ) := by
  simp [coordRelaxedObj_def]

private lemma coordRelaxedObj_eq_upObjective_zero {m : ℕ} (lam : ℝ)
    {t : EuclideanSpace ℝ (Fin m)} (ht : ∀ i : Fin m, 0 ≤ t i) :
    coordRelaxedObj lam t =
      upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair t 0) := by
  rw [coordRelaxedObj_def, upObjective_partitionMatrix_zero_joinPair]
  simp only [PiLp.zero_apply, add_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  have habs : (∑ i : Fin m, |t i|) = ∑ i : Fin m, t i :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (ht i)
  rw [habs]

private lemma coordRelaxedObj_add_le_upObjective_zero {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {u v : EuclideanSpace ℝ (Fin m)} (hu : ∀ i : Fin m, 0 ≤ u i) (hv : ∀ i : Fin m, 0 ≤ v i) :
    coordRelaxedObj lam (u + v) ≤
      upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) ∧
      (coordRelaxedObj lam (u + v) =
        upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) ↔
        ∀ i : Fin m, u i * v i = 0) := by
  rw [coordRelaxedObj_def, upObjective_partitionMatrix_zero_joinPair]
  simp only [PiLp.add_apply]
  have habs : (∑ i : Fin m, (|u i| + |v i|)) = ∑ i : Fin m, (u i + v i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hu i), abs_of_nonneg (hv i)]
  have hsq_le : ∑ i : Fin m, (u i ^ 2 + v i ^ 2) ≤ ∑ i : Fin m, (u i + v i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hprod : 0 ≤ u i * v i := mul_nonneg (hu i) (hv i)
    nlinarith
  have hsqrt_le : Real.sqrt (∑ i : Fin m, (u i ^ 2 + v i ^ 2)) ≤
      Real.sqrt (∑ i : Fin m, (u i + v i) ^ 2) := Real.sqrt_le_sqrt hsq_le
  rw [habs]
  refine ⟨by nlinarith, ?_⟩
  constructor
  · intro heq i
    have hsqrt_eq : Real.sqrt (∑ j : Fin m, (u j ^ 2 + v j ^ 2)) =
        Real.sqrt (∑ j : Fin m, (u j + v j) ^ 2) := by
      have hdiff : lam * (Real.sqrt (∑ j : Fin m, (u j + v j) ^ 2) -
          Real.sqrt (∑ j : Fin m, (u j ^ 2 + v j ^ 2))) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · linarith
      · linarith
    have hsum_eq : ∑ j : Fin m, (u j ^ 2 + v j ^ 2) = ∑ j : Fin m, (u j + v j) ^ 2 :=
      (Real.sqrt_inj (Finset.sum_nonneg fun j _ ↦ by positivity)
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).mp hsqrt_eq
    have hterm_eq : u i ^ 2 + v i ^ 2 = (u i + v i) ^ 2 :=
      (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ by
        have hp : 0 ≤ u j * v j := mul_nonneg (hu j) (hv j); nlinarith)).mp hsum_eq i
        (Finset.mem_univ i)
    linarith
  · intro horth
    have hsum_eq : ∑ j : Fin m, (u j ^ 2 + v j ^ 2) = ∑ j : Fin m, (u j + v j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := horth j
      nlinarith
    rw [hsum_eq]

private lemma coordRelaxedObj_const_optConstC {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam2 : lam < 2) :
    coordRelaxedObj lam (WithLp.toLp 2 (fun _ : Fin m ↦ optConstC m lam)) = optValG m lam ∧
      optValG m lam < (m : ℝ) := by
  set s : ℝ := Real.sqrt m
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
  have hs_sq : s ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  set c : ℝ := optConstC m lam
  have hc_pos : 0 < c := optConstC_pos hm hlam0 hlam2
  have hc_rel : 2 * s * c = lam - lam * s + 2 * s := by
    rw [show c = (lam / s - lam + 2) / 2 from optConstC_def m lam]
    field_simp
  have hobj : coordRelaxedObj lam (WithLp.toLp 2 (fun _ : Fin m ↦ c)) = optValG m lam := by
    rw [coordRelaxedObj_def, optValG_def]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsqrt_mc : Real.sqrt ((m : ℝ) * c ^ 2) = s * c := by
      rw [← hs_sq, show s ^ 2 * c ^ 2 = (s * c) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg hs_pos.le hc_pos.le)]
    rw [hsqrt_mc]
    change (m : ℝ) * (c - 1) ^ 2 + lam * ((m : ℝ) * c - s * c) =
      lam * ((1 - lam / 4) * (m : ℝ) + (lam / 2 - 1) * s - lam / 4)
    rw [← hs_sq]
    have h1 : s ^ 2 * (c - 1) ^ 2 + lam * (s ^ 2 * c - s * c) -
        lam * ((1 - lam / 4) * s ^ 2 + (lam / 2 - 1) * s - lam / 4) =
        ((2 * s * c - (lam - lam * s + 2 * s)) / 2) ^ 2 := by ring
    have hzero : 2 * s * c - (lam - lam * s + 2 * s) = 0 := sub_eq_zero.mpr hc_rel
    rw [hzero, zero_div, zero_pow two_ne_zero] at h1
    linarith
  have hlt : optValG m lam < (m : ℝ) := by
    rw [optValG_def]
    change lam * ((1 - lam / 4) * (m : ℝ) + (lam / 2 - 1) * s - lam / 4) < (m : ℝ)
    rw [← hs_sq]
    have hdiff : s ^ 2 - lam * ((1 - lam / 4) * s ^ 2 + (lam / 2 - 1) * s - lam / 4) =
        ((2 - lam) * s + lam) ^ 2 / 4 := by ring
    have hpos : 0 < ((2 - lam) * s + lam) ^ 2 / 4 := by positivity
    linarith
  exact ⟨hobj, hlt⟩

private lemma hasDerivAt_coord_obj {m : ℕ} (lam : ℝ) (u v : EuclideanSpace ℝ (Fin m)) (i : Fin m)
    {x0 sign : ℝ} (hsign : HasDerivAt (fun x : ℝ ↦ |x|) sign x0)
    (hpos_norm : 0 < x0 ^ 2 + (v i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (u j ^ 2 + v j ^ 2)) :
    HasDerivAt
      (fun x : ℝ ↦ upObjective (partitionMatrix 0) (partitionRhs m) lam
        (joinPair (WithLp.toLp 2 (Function.update u.ofLp i x)) v))
      (2 * (x0 + v i - 1) +
        lam * (sign - x0 / Real.sqrt (x0 ^ 2 + (v i) ^ 2 +
          ∑ j ∈ Finset.univ.erase i, (u j ^ 2 + v j ^ 2))))
      x0 := by
  set C_abs : ℝ := ∑ j ∈ Finset.univ.erase i, (|u j| + |v j|)
  set C_norm : ℝ := ∑ j ∈ Finset.univ.erase i, (u j ^ 2 + v j ^ 2)
  have h_eq : (fun x : ℝ ↦ upObjective (partitionMatrix 0) (partitionRhs m) lam
      (joinPair (WithLp.toLp 2 (Function.update u.ofLp i x)) v)) =
      (fun x : ℝ ↦ ((x + v i - 1) ^ 2 + ∑ j ∈ Finset.univ.erase i, (u j + v j - 1) ^ 2) +
        lam * ((|x| + |v i| + C_abs) - Real.sqrt (x ^ 2 + (v i) ^ 2 + C_norm))) := by
    ext x
    rw [upObjective_partitionMatrix_zero_joinPair]
    have h1 : (∑ j : Fin m, ((WithLp.toLp 2 (Function.update u.ofLp i x)) j + v j - 1) ^ 2) =
        (x + v i - 1) ^ 2 + ∑ j ∈ Finset.univ.erase i, (u j + v j - 1) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h2 : (∑ j : Fin m, (|(WithLp.toLp 2 (Function.update u.ofLp i x)) j| + |v j|)) =
        |x| + |v i| + C_abs := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, C_abs]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h3 : (∑ j : Fin m, ((WithLp.toLp 2 (Function.update u.ofLp i x)) j ^ 2 + v j ^ 2)) =
        x ^ 2 + (v i) ^ 2 + C_norm := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, C_norm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h1, h2, h3]
  rw [h_eq]
  have hd1 : HasDerivAt (fun x : ℝ ↦ (x + v i - 1) ^ 2 +
      ∑ j ∈ Finset.univ.erase i, (u j + v j - 1) ^ 2) (2 * (x0 + v i - 1)) x0 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x + v i - 1) 1 x0 :=
      ((hasDerivAt_id x0).add_const (v i)).sub_const 1
    have hsq := hlin.pow 2
    convert hsq.add_const (∑ j ∈ Finset.univ.erase i, (u j + v j - 1) ^ 2) using 1
    ring
  have hd_inner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + (v i) ^ 2 + C_norm) (2 * x0) x0 := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x0) x0 := by
      convert hasDerivAt_pow 2 x0 using 1; ring
    exact (hsq.add_const (v i ^ 2)).add_const C_norm
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + (v i) ^ 2 + C_norm))
      (x0 / Real.sqrt (x0 ^ 2 + (v i) ^ 2 + C_norm)) x0 := by
    have h := hd_inner.sqrt hpos_norm.ne'
    convert h using 1
    ring
  have hd_abs : HasDerivAt (fun x : ℝ ↦ |x| + |v i| + C_abs) sign x0 :=
    (hsign.add_const (|v i|)).add_const C_abs
  have hd_reg := (hd_abs.sub hd_sqrt).const_mul lam
  exact hd1.add hd_reg

private lemma hasDerivAt_coordRelaxedObj {m : ℕ} (lam : ℝ) (t : EuclideanSpace ℝ (Fin m))
    (i : Fin m) {x0 : ℝ}
    (hpos_norm : 0 < x0 ^ 2 + ∑ j ∈ Finset.univ.erase i, t j ^ 2) :
    HasDerivAt
      (fun x : ℝ ↦ coordRelaxedObj lam (WithLp.toLp 2 (Function.update t.ofLp i x)))
      (2 * (x0 - 1) + lam -
        lam * x0 / Real.sqrt (x0 ^ 2 + ∑ j ∈ Finset.univ.erase i, t j ^ 2))
      x0 := by
  set C_sq : ℝ := ∑ j ∈ Finset.univ.erase i, (t j - 1) ^ 2
  set C_sum : ℝ := ∑ j ∈ Finset.univ.erase i, t j
  set C_norm : ℝ := ∑ j ∈ Finset.univ.erase i, t j ^ 2
  have h_eq : (fun x : ℝ ↦ coordRelaxedObj lam (WithLp.toLp 2 (Function.update t.ofLp i x))) =
      (fun x : ℝ ↦ ((x - 1) ^ 2 + C_sq) +
        lam * ((x + C_sum) - Real.sqrt (x ^ 2 + C_norm))) := by
    ext x
    rw [coordRelaxedObj_def]
    have h1 : (∑ j : Fin m, ((WithLp.toLp 2 (Function.update t.ofLp i x)) j - 1) ^ 2) =
        (x - 1) ^ 2 + C_sq := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, C_sq]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h2 : (∑ j : Fin m, (WithLp.toLp 2 (Function.update t.ofLp i x)) j) = x + C_sum := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, C_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h3 : (∑ j : Fin m, (WithLp.toLp 2 (Function.update t.ofLp i x)) j ^ 2) =
        x ^ 2 + C_norm := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, C_norm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h1, h2, h3]
  rw [h_eq]
  have hd1 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2 + C_sq) (2 * (x0 - 1)) x0 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x - 1) 1 x0 := (hasDerivAt_id x0).sub_const 1
    convert (hlin.pow 2).add_const C_sq using 1
    ring
  have hd_inner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + C_norm) (2 * x0) x0 := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x0) x0 := by
      convert hasDerivAt_pow 2 x0 using 1; ring
    exact hsq.add_const C_norm
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + C_norm))
      (x0 / Real.sqrt (x0 ^ 2 + C_norm)) x0 := by
    have h := hd_inner.sqrt hpos_norm.ne'
    convert h using 1
    ring
  have hd_reg := (((hasDerivAt_id x0).add_const C_sum).sub hd_sqrt).const_mul lam
  have hfun : (fun x : ℝ ↦ (x - 1) ^ 2 + C_sq + lam * (x + C_sum - Real.sqrt (x ^ 2 + C_norm))) =
      (fun x : ℝ ↦ (x - 1) ^ 2 + C_sq) +
        (fun x : ℝ ↦ lam * ((x + C_sum) - Real.sqrt (x ^ 2 + C_norm))) := by
    ext x; simp
  have hder : 2 * (x0 - 1) + lam - lam * x0 / Real.sqrt (x0 ^ 2 + C_norm) =
      2 * (x0 - 1) + lam * (1 - x0 / Real.sqrt (x0 ^ 2 + C_norm)) := by ring
  rw [hfun, hder]
  exact hd1.add hd_reg

private lemma nonneg_coord_minimizer_eq_optConstC {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam2 : lam < 2) {tStar : EuclideanSpace ℝ (Fin m)}
    (ht_nonneg : ∀ i : Fin m, 0 ≤ tStar i)
    (ht_min : ∀ t : EuclideanSpace ℝ (Fin m), (∀ i : Fin m, 0 ≤ t i) →
      coordRelaxedObj lam tStar ≤ coordRelaxedObj lam t) :
    ∀ i : Fin m, tStar i = optConstC m lam := by
  have hconst_props := coordRelaxedObj_const_optConstC hm hlam0 hlam2
  have hc_pos : 0 < optConstC m lam := optConstC_pos hm hlam0 hlam2
  have hlt0 : coordRelaxedObj lam tStar < (m : ℝ) := by
    have hle := ht_min (WithLp.toLp 2 (fun _ : Fin m ↦ optConstC m lam)) (fun _ ↦ hc_pos.le)
    linarith [hconst_props.1, hconst_props.2]
  have hex_pos : ∃ k : Fin m, 0 < tStar k := by
    by_contra! hall_le
    have ht0 : tStar = 0 := by
      ext i; exact le_antisymm (hall_le i) (ht_nonneg i)
    rw [ht0, coordRelaxedObj_zero] at hlt0
    exact lt_irrefl _ hlt0
  obtain ⟨k, hk_pos⟩ := hex_pos
  have hsum_pos : 0 < ∑ j : Fin m, tStar j ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hk_pos)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (tStar j)) (Finset.mem_univ k))
  set R : ℝ := Real.sqrt (∑ j : Fin m, tStar j ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hsum_pos
  have hall_pos : ∀ i : Fin m, 0 < tStar i := by
    intro i
    rcases lt_or_eq_of_le (ht_nonneg i) with hi_pos | hi_zero
    · exact hi_pos
    · exfalso
      have h_er_pos : 0 < 0 ^ 2 + ∑ j ∈ Finset.univ.erase i, tStar j ^ 2 := by
        have hsum_split : ∑ j : Fin m, tStar j ^ 2 =
            tStar i ^ 2 + ∑ j ∈ Finset.univ.erase i, tStar j ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        rw [← hi_zero, zero_pow two_ne_zero, zero_add] at hsum_split
        linarith
      set φ : ℝ → ℝ :=
        fun x ↦ coordRelaxedObj lam (WithLp.toLp 2 (Function.update tStar.ofLp i x))
      have hd0 : HasDerivAt φ
          (2 * ((0 : ℝ) - 1) + lam -
            lam * 0 / Real.sqrt (0 ^ 2 + ∑ j ∈ Finset.univ.erase i, tStar j ^ 2)) 0 :=
        hasDerivAt_coordRelaxedObj lam tStar i h_er_pos
      have hd0' : HasDerivAt φ (lam - 2) 0 := by
        convert hd0 using 1; ring
      have hderiv_neg : lam - 2 < 0 := by linarith
      have htend :=
        (hasDerivAt_iff_tendsto_slope.mp hd0').eventually (Iio_mem_nhds hderiv_neg)
      have h_nhds := eventually_nhdsWithin_iff.mp htend
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp h_nhds
      set x1 : ℝ := δ / 2
      have hx1_pos : 0 < x1 := half_pos hδ_pos
      have hx1_dist : dist x1 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx1_pos]
        dsimp only [x1]
        linarith
      have hslope_neg : slope φ 0 x1 < 0 := hδ hx1_dist hx1_pos.ne'
      rw [slope_def_field, sub_zero, div_lt_iff₀ hx1_pos, zero_mul] at hslope_neg
      have hlt_φ : φ x1 < φ 0 := sub_lt_zero.mp hslope_neg
      have hφ0_eq : φ 0 = coordRelaxedObj lam tStar := by
        dsimp only [φ]
        congr 1
        ext j
        by_cases hji : j = i
        · subst hji; simp [← hi_zero]
        · simp [Function.update_of_ne hji]
      have hge_φ : coordRelaxedObj lam tStar ≤ φ x1 := by
        refine ht_min _ fun j ↦ ?_
        by_cases hji : j = i
        · subst hji; simp [hx1_pos.le]
        · simp [Function.update_of_ne hji, ht_nonneg j]
      linarith
  have hKKT : ∀ i : Fin m, 2 * (tStar i - 1) + lam - lam * tStar i / R = 0 := by
    intro i
    have hnorm_eq : tStar i ^ 2 + ∑ j ∈ Finset.univ.erase i, tStar j ^ 2 =
        ∑ j : Fin m, tStar j ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    set φ : ℝ → ℝ :=
      fun x ↦ coordRelaxedObj lam (WithLp.toLp 2 (Function.update tStar.ofLp i x))
    have hd := hasDerivAt_coordRelaxedObj lam tStar i (x0 := tStar i) (by linarith)
    have hloc : IsLocalMin φ (tStar i) := by
      filter_upwards [Ici_mem_nhds (hall_pos i)] with x hx
      have hx_nonneg : 0 ≤ x := by linarith [Set.mem_Ici.mp hx, hall_pos i]
      have hφ_eq : φ (tStar i) = coordRelaxedObj lam tStar := by
        dsimp only [φ]; congr 1; ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji]
      rw [hφ_eq]
      refine ht_min _ fun j ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [hx_nonneg]
      · simp [Function.update_of_ne hji, ht_nonneg j]
    have h0 := hloc.hasDerivAt_eq_zero hd
    rw [hnorm_eq] at h0
    exact h0
  have h_lin_rel : ∀ i : Fin m, (2 * R - lam) * tStar i = (2 - lam) * R := by
    intro i
    have hi := hKKT i
    have hmul : (2 * (tStar i - 1) + lam - lam * tStar i / R) * R = 0 := by rw [hi, zero_mul]
    have hdiv : (lam * tStar i / R) * R = lam * tStar i := div_mul_cancel₀ _ hR_pos.ne'
    linarith
  have h_equal_coords : ∀ i j : Fin m, tStar i = tStar j := by
    intro i j
    have hi := h_lin_rel i
    have hj := h_lin_rel j
    have hne : 2 * R - lam ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hi
      have hpos : 0 < (2 - lam) * R := mul_pos (by linarith) hR_pos
      linarith
    exact mul_left_cancel₀ hne (hi.trans hj.symm)
  intro i
  set c₀ : ℝ := tStar i
  have hc₀_pos : 0 < c₀ := hall_pos i
  have hR_eq : R = Real.sqrt m * c₀ := by
    dsimp only [R]
    have hsum_c : ∑ j : Fin m, tStar j ^ 2 = (m : ℝ) * c₀ ^ 2 := by
      have hcongr : ∑ j : Fin m, tStar j ^ 2 = ∑ _j : Fin m, c₀ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [h_equal_coords j i]
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_c]
    have hmsq : (m : ℝ) * c₀ ^ 2 = (Real.sqrt m * c₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    rw [hmsq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg m) hc₀_pos.le)]
  have hi := h_lin_rel i
  rw [hR_eq] at hi
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
  have hcancel : (2 * (Real.sqrt m * c₀) - lam) = (2 - lam) * Real.sqrt m := by
    apply mul_right_cancel₀ hc₀_pos.ne'
    linarith
  rw [optConstC_def]
  have hsolve : 2 * Real.sqrt m * c₀ = lam - lam * Real.sqrt m + 2 * Real.sqrt m := by linarith
  calc c₀ = (2 * Real.sqrt m * c₀) / (2 * Real.sqrt m) := by field_simp
    _ = (lam - lam * Real.sqrt m + 2 * Real.sqrt m) / (2 * Real.sqrt m) := by rw [hsolve]
    _ = (lam / Real.sqrt m - lam + 2) / 2 := by field_simp

/-- **Lemma 2**: For $m \ge 1$ and $\lambda \in (0, 2)$, the global
minimum value of the nonnegative relaxed objective $g(u, v)$ in Eq. (12) is
$g^*(\lambda)$ (`optValG m lam`), and equality holds if and only if $(u, v) \in Y^*$
(`scaledSupportSet m lam`). -/
theorem nonneg_unconstrained_relaxed_optimal_set_eq {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2)
    {u v : EuclideanSpace ℝ (Fin m)} (hu : ∀ i : Fin m, 0 ≤ u i) (hv : ∀ i : Fin m, 0 ≤ v i) :
    optValG m lam ≤ upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) ∧
      (upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) = optValG m lam ↔
        (u, v) ∈ scaledSupportSet m lam) := by
  obtain ⟨u0, v0, ⟨hu0, hv0⟩, hmin0⟩ :=
    exists_minimizer_nonneg_unconstrained_partition (0 : Fin m → ℝ) hlam0
  set tStar : EuclideanSpace ℝ (Fin m) := u0 + v0
  have htStar_nonneg : ∀ i : Fin m, 0 ≤ tStar i := fun i ↦ add_nonneg (hu0 i) (hv0 i)
  have htStar_min : ∀ t : EuclideanSpace ℝ (Fin m), (∀ i : Fin m, 0 ≤ t i) →
      coordRelaxedObj lam tStar ≤ coordRelaxedObj lam t := by
    intro t ht
    have h1 := (coordRelaxedObj_add_le_upObjective_zero hlam0 hu0 hv0).1
    have h2 := hmin0 t 0 ht (fun _ ↦ le_refl 0)
    have h3 := coordRelaxedObj_eq_upObjective_zero lam ht
    linarith
  have htStar_eq := nonneg_coord_minimizer_eq_optConstC hm hlam0 hlam2 htStar_nonneg htStar_min
  have htStar_vec : tStar = WithLp.toLp 2 (fun _ : Fin m ↦ optConstC m lam) := by
    ext i; exact htStar_eq i
  have hval_tStar : coordRelaxedObj lam tStar = optValG m lam := by
    rw [htStar_vec]
    exact (coordRelaxedObj_const_optConstC hm hlam0 hlam2).1
  have h1 := (coordRelaxedObj_add_le_upObjective_zero hlam0 hu hv).1
  have h2 := htStar_min (u + v) (fun i ↦ add_nonneg (hu i) (hv i))
  have hlower :
      optValG m lam ≤ upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) := by
    linarith
  refine ⟨hlower, ?_⟩
  constructor
  · intro heq
    rw [mem_scaledSupportSet_iff]
    have hcoord_eq : coordRelaxedObj lam (u + v) = optValG m lam := by linarith
    have hrel_eq : coordRelaxedObj lam (u + v) =
        upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) := by linarith
    have horth := (coordRelaxedObj_add_le_upObjective_zero hlam0 hu hv).2.mp hrel_eq
    have huv_sum : ∀ i : Fin m, u i + v i = optConstC m lam := by
      have hmin_uv : ∀ t : EuclideanSpace ℝ (Fin m), (∀ i : Fin m, 0 ≤ t i) →
          coordRelaxedObj lam (u + v) ≤ coordRelaxedObj lam t := by
        intro t ht; rw [hcoord_eq, ← hval_tStar]; exact htStar_min t ht
      exact nonneg_coord_minimizer_eq_optConstC hm hlam0 hlam2
        (fun i ↦ add_nonneg (hu i) (hv i)) hmin_uv
    intro i
    rcases mul_eq_zero.mp (horth i) with hui | hvi
    · right; refine ⟨hui, ?_⟩; linarith [huv_sum i]
    · left; refine ⟨?_, hvi⟩; linarith [huv_sum i]
  · intro hmem
    rw [mem_scaledSupportSet_iff] at hmem
    have horth : ∀ i : Fin m, u i * v i = 0 := by
      intro i
      rcases hmem i with ⟨_, hvi⟩ | ⟨hui, _⟩
      · dsimp only at hvi; simp [hvi]
      · dsimp only at hui; simp [hui]
    have huv_vec : u + v = WithLp.toLp 2 (fun _ : Fin m ↦ optConstC m lam) := by
      ext i
      simp only [PiLp.add_apply]
      rcases hmem i with ⟨hui, hvi⟩ | ⟨hui, hvi⟩ <;> linarith
    have hrel_eq := (coordRelaxedObj_add_le_upObjective_zero hlam0 hu hv).2.mpr horth
    rw [← hrel_eq, huv_vec]
    exact (coordRelaxedObj_const_optConstC hm hlam0 hlam2).1

/-! ### Proposition 3 and Theorem 3: Reduction for `(NUP)` when $\lambda \in (0, 2)$ -/

/-- Lower bound $g^*(\lambda)$ on the nonnegative partition objective
Eq. (11) for $\lambda \in (0, 2)$. -/
lemma nonneg_unconstrained_partition_lower_bound {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) (a : Fin m → ℝ)
    {u v : EuclideanSpace ℝ (Fin m)} (hu : ∀ i : Fin m, 0 ≤ u i) (hv : ∀ i : Fin m, 0 ≤ v i) :
    optValG m lam ≤ upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair u v) := by
  have h1 := (nonneg_unconstrained_relaxed_optimal_set_eq hm hlam0 hlam2 hu hv).1
  rw [upObjective_partitionMatrix_zero_joinPair] at h1
  rw [upObjective_partitionMatrix_joinPair]
  have hsq : 0 ≤ (∑ i : Fin m, a i * (u i - v i)) ^ 2 := sq_nonneg _
  linarith

/-- **Proposition 3**: For $m \ge 1$ and $\lambda \in (0, 2)$,
solvability of the multiset partition instance $a \in \mathbb{R}^m$ is equivalent to the
nonnegative optimization problem Eq. (11) achieving objective value
$\le g^*(\lambda)$ (equivalently $= g^*(\lambda)$). -/
theorem nonneg_unconstrained_partition_iff {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) (a : Fin m → ℝ) :
    IsPartitionSolvable a ↔
      ∃ u v : EuclideanSpace ℝ (Fin m),
        ((∀ i : Fin m, 0 ≤ u i) ∧ (∀ i : Fin m, 0 ≤ v i)) ∧
        upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair u v) ≤ optValG m lam := by
  have hc_pos : 0 < optConstC m lam := optConstC_pos hm hlam0 hlam2
  rw [isPartitionSolvable_def]
  constructor
  · rintro ⟨s, hs⟩
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if s i then optConstC m lam else 0)
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if s i then 0 else optConstC m lam)
    have hu : ∀ i : Fin m, 0 ≤ u i := fun i ↦ by
      dsimp only [u]; split_ifs <;> linarith
    have hv : ∀ i : Fin m, 0 ≤ v i := fun i ↦ by
      dsimp only [v]; split_ifs <;> linarith
    refine ⟨u, v, ⟨hu, hv⟩, ?_⟩
    have hmem : (u, v) ∈ scaledSupportSet m lam := by
      rw [mem_scaledSupportSet_iff]
      intro i
      dsimp only [u, v]
      cases s i <;> simp
    have hrel := (nonneg_unconstrained_relaxed_optimal_set_eq hm hlam0 hlam2 hu hv).2.mpr hmem
    have ha_zero : ∑ i : Fin m, a i * (u i - v i) = 0 := by
      have hterm : ∀ i : Fin m,
          a i * (u i - v i) = optConstC m lam * (a i * (if s i then (1 : ℝ) else -1)) := by
        intro i
        dsimp only [u, v]
        cases s i <;> simp <;> ring
      simp_rw [hterm, ← Finset.mul_sum, hs, mul_zero]
    rw [upObjective_partitionMatrix_joinPair, ha_zero, zero_pow two_ne_zero, zero_add]
    rw [upObjective_partitionMatrix_zero_joinPair] at hrel
    linarith
  · rintro ⟨u, v, ⟨hu, hv⟩, hle⟩
    have hlower := nonneg_unconstrained_partition_lower_bound hm hlam0 hlam2 a hu hv
    have heq : upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair u v) =
        optValG m lam := le_antisymm hle hlower
    have hrel_lower := (nonneg_unconstrained_relaxed_optimal_set_eq hm hlam0 hlam2 hu hv).1
    rw [upObjective_partitionMatrix_joinPair] at heq
    rw [upObjective_partitionMatrix_zero_joinPair] at hrel_lower
    have hsq_nonneg : 0 ≤ (∑ i : Fin m, a i * (u i - v i)) ^ 2 := sq_nonneg _
    have hsq_zero : (∑ i : Fin m, a i * (u i - v i)) ^ 2 = 0 := by linarith
    have ha_sum : ∑ i : Fin m, a i * (u i - v i) = 0 := sq_eq_zero_iff.mp hsq_zero
    have hrel_eq : upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) =
        optValG m lam := by
      rw [upObjective_partitionMatrix_zero_joinPair]; linarith
    have hmem := (nonneg_unconstrained_relaxed_optimal_set_eq hm hlam0 hlam2 hu hv).2.mp hrel_eq
    rw [mem_scaledSupportSet_iff] at hmem
    refine ⟨fun i ↦ decide (u i = optConstC m lam), ?_⟩
    have hscaled : optConstC m lam *
        (∑ i : Fin m, a i * (if decide (u i = optConstC m lam) then (1 : ℝ) else -1)) = 0 := by
      rw [Finset.mul_sum, ← ha_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hmem i with ⟨hui, hvi⟩ | ⟨hui, hvi⟩
      · dsimp only at hui hvi
        simp [hui, hvi]; ring
      · dsimp only at hui hvi
        simp [hui, hvi, hc_pos.ne]; ring
    exact (mul_eq_zero.mp hscaled).resolve_left hc_pos.ne'

/-- **Theorem 3**: Reduction equivalence on
`EuclideanSpace ℝ (Fin (m + m))` for `(NUP)` with $\lambda \in (0, 2)$ and threshold
$g^*(\lambda)$. -/
theorem nonnegUnconstrained_reduction_iff {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) (a : Fin m → ℝ) :
    IsPartitionSolvable a ↔
      ∃ x : EuclideanSpace ℝ (Fin (m + m)),
        (∀ j : Fin (m + m), 0 ≤ x j) ∧
        upObjective (partitionMatrix a) (partitionRhs m) lam x ≤ optValG m lam := by
  rw [nonneg_unconstrained_partition_iff hm hlam0 hlam2 a]
  constructor
  · rintro ⟨u, v, ⟨hu, hv⟩, hle⟩
    exact ⟨joinPair u v, (joinPair_nonneg_iff u v).mpr ⟨hu, hv⟩, hle⟩
  · rintro ⟨x, hx, hle⟩
    have hjoin : joinPair (splitLeft x) (splitRight x) = x := joinPair_splitLeft_splitRight x
    have hnonneg : (∀ i : Fin m, 0 ≤ splitLeft x i) ∧ (∀ i : Fin m, 0 ≤ splitRight x i) :=
      (joinPair_nonneg_iff (splitLeft x) (splitRight x)).mp (by rwa [hjoin])
    exact ⟨splitLeft x, splitRight x, hnonneg, by rwa [hjoin]⟩

/-! ### Lemma 3: Optimal Solution Set of the Unconstrained Relaxed Problem -/

private lemma relaxed_strict_decrease_of_sum_neg {m : ℕ} (lam : ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) (i : Fin m) (hneg : u i + v i < 0) :
    ∃ u' v' : EuclideanSpace ℝ (Fin m),
      upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u' v') <
        upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) := by
  let u' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Function.update u.ofLp i (-u i))
  let v' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Function.update v.ofLp i (-v i))
  refine ⟨u', v', ?_⟩
  simp only [upObjective_partitionMatrix_zero_joinPair]
  have habs_eq : (∑ j : Fin m, (|u' j| + |v' j|)) = ∑ j : Fin m, (|u j| + |v j|) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [u', v']
    · simp [u', v', Function.update_of_ne hji]
  have hsq_eq : (∑ j : Fin m, (u' j ^ 2 + v' j ^ 2)) = ∑ j : Fin m, (u j ^ 2 + v j ^ 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [u', v']
    · simp [u', v', Function.update_of_ne hji]
  have hquad_diff : (∑ j : Fin m, (u j + v j - 1) ^ 2) - (∑ j : Fin m, (u' j + v' j - 1) ^ 2) =
      (u i + v i - 1) ^ 2 - (-u i + -v i - 1) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have her : (∑ j ∈ Finset.univ.erase i, (u' j + v' j - 1) ^ 2) =
        ∑ j ∈ Finset.univ.erase i, (u j + v j - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne := Finset.ne_of_mem_erase hj
      simp [u', v', Function.update_of_ne hne]
    simp only [u', v', Function.update_self, her]
    ring
  rw [habs_eq, hsq_eq]
  nlinarith

private lemma relaxed_strict_decrease_of_both_zero {m : ℕ} {lam : ℝ}
    (hlam0 : 0 < lam) (hlam2 : lam < 2)
    (u v : EuclideanSpace ℝ (Fin m)) (i : Fin m) (hu0 : u i = 0) (hv0 : v i = 0) :
    ∃ u' v' : EuclideanSpace ℝ (Fin m),
      upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u' v') <
        upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) := by
  let u' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Function.update u.ofLp i (1 - lam / 2))
  let v' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Function.update v.ofLp i 0)
  refine ⟨u', v', ?_⟩
  simp only [upObjective_partitionMatrix_zero_joinPair]
  set C : ℝ := ∑ j ∈ Finset.univ.erase i, (u j ^ 2 + v j ^ 2)
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ by positivity
  have hq1 : (∑ j : Fin m, (u j + v j - 1) ^ 2) =
      1 + ∑ j ∈ Finset.univ.erase i, (u j + v j - 1) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hu0, hv0]
    ring
  have hq2 : (∑ j : Fin m, (u' j + v' j - 1) ^ 2) =
      lam ^ 2 / 4 + ∑ j ∈ Finset.univ.erase i, (u j + v j - 1) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have her : (∑ j ∈ Finset.univ.erase i, (u' j + v' j - 1) ^ 2) =
        ∑ j ∈ Finset.univ.erase i, (u j + v j - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne := Finset.ne_of_mem_erase hj
      simp [u', v', Function.update_of_ne hne]
    simp only [u', v', Function.update_self, her]
    ring
  have ha1 : (∑ j : Fin m, (|u j| + |v j|)) = ∑ j ∈ Finset.univ.erase i, (|u j| + |v j|) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hu0, hv0]
    simp
  have ha2 : (∑ j : Fin m, (|u' j| + |v' j|)) =
      (1 - lam / 2) + ∑ j ∈ Finset.univ.erase i, (|u j| + |v j|) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have her : (∑ j ∈ Finset.univ.erase i, (|u' j| + |v' j|)) =
        ∑ j ∈ Finset.univ.erase i, (|u j| + |v j|) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne := Finset.ne_of_mem_erase hj
      simp [u', v', Function.update_of_ne hne]
    simp only [u', v', Function.update_self, abs_zero, add_zero, her,
      abs_of_pos (show 0 < 1 - lam / 2 by linarith)]
  have hn1 : (∑ j : Fin m, (u j ^ 2 + v j ^ 2)) = C := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hu0, hv0]
    simp [C]
  have hn2 : (∑ j : Fin m, (u' j ^ 2 + v' j ^ 2)) = (1 - lam / 2) ^ 2 + C := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have her : (∑ j ∈ Finset.univ.erase i, (u' j ^ 2 + v' j ^ 2)) = C := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne := Finset.ne_of_mem_erase hj
      simp [u', v', Function.update_of_ne hne]
    simp only [u', v', Function.update_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, her]
  rw [hq1, hq2, ha1, ha2, hn1, hn2]
  have hsqrt_lt : Real.sqrt C < Real.sqrt ((1 - lam / 2) ^ 2 + C) :=
    Real.sqrt_lt_sqrt hC_nonneg (by nlinarith [sq_pos_of_pos (show 0 < 1 - lam / 2 by linarith)])
  have hlam_sqrt : 0 < lam * (Real.sqrt ((1 - lam / 2) ^ 2 + C) - Real.sqrt C) :=
    mul_pos hlam0 (sub_pos.mpr hsqrt_lt)
  have hquad_pos : 0 < (2 - lam) ^ 2 / 4 := by positivity
  linarith

private lemma relaxed_strict_decrease_of_both_pos {m : ℕ} {lam : ℝ} (hlam0 : 0 < lam)
    (u v : EuclideanSpace ℝ (Fin m)) (i : Fin m) (hu_pos : 0 < u i) (hv_pos : 0 < v i) :
    ∃ u' v' : EuclideanSpace ℝ (Fin m),
      upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u' v') <
        upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) := by
  let u' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Function.update u.ofLp i (u i + v i))
  let v' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Function.update v.ofLp i 0)
  refine ⟨u', v', ?_⟩
  simp only [upObjective_partitionMatrix_zero_joinPair]
  set C : ℝ := ∑ j ∈ Finset.univ.erase i, (u j ^ 2 + v j ^ 2)
  have hq_eq : (∑ j : Fin m, (u' j + v' j - 1) ^ 2) = ∑ j : Fin m, (u j + v j - 1) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [u', v']
    · simp [u', v', Function.update_of_ne hji]
  have ha_eq : (∑ j : Fin m, (|u' j| + |v' j|)) = ∑ j : Fin m, (|u j| + |v j|) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp only [u', v', Function.update_self, abs_zero, add_zero,
        abs_of_pos hu_pos, abs_of_pos hv_pos, abs_of_pos (add_pos hu_pos hv_pos)]
    · simp [u', v', Function.update_of_ne hji]
  have hn1 : (∑ j : Fin m, (u j ^ 2 + v j ^ 2)) = u i ^ 2 + v i ^ 2 + C := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hn2 : (∑ j : Fin m, (u' j ^ 2 + v' j ^ 2)) = (u i + v i) ^ 2 + C := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have her : (∑ j ∈ Finset.univ.erase i, (u' j ^ 2 + v' j ^ 2)) = C := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne := Finset.ne_of_mem_erase hj
      simp [u', v', Function.update_of_ne hne]
    simp only [u', v', Function.update_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, her]
  rw [hq_eq, ha_eq, hn1, hn2]
  have hsqrt_lt : Real.sqrt (u i ^ 2 + v i ^ 2 + C) < Real.sqrt ((u i + v i) ^ 2 + C) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith [mul_pos hu_pos hv_pos])
  have hdiff := mul_pos hlam0 (sub_pos.mpr hsqrt_lt)
  linarith

private lemma unconstrained_minimizer_nonneg_of_swap {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2)
    {u v : EuclideanSpace ℝ (Fin m)}
    (hmin : ∀ u' v' : EuclideanSpace ℝ (Fin m),
      upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) ≤
        upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u' v')) :
    (∀ i : Fin m, 0 ≤ u i) ∧ (∀ i : Fin m, 0 ≤ v i) := by
  let uSwap : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i ↦ if u i < v i then v i else u i)
  let vSwap : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i ↦ if u i < v i then u i else v i)
  have hswap_eq : upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair uSwap vSwap) =
      upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) := by
    simp only [upObjective_partitionMatrix_zero_joinPair, uSwap, vSwap]
    have h1 : (∑ i : Fin m,
        ((if u i < v i then v i else u i) + (if u i < v i then u i else v i) - 1) ^ 2) =
        ∑ i : Fin m, (u i + v i - 1) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have h2 : (∑ i : Fin m,
        (|if u i < v i then v i else u i| + |if u i < v i then u i else v i|)) =
        ∑ i : Fin m, (|u i| + |v i|) :=
      Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have h3 : (∑ i : Fin m,
        ((if u i < v i then v i else u i) ^ 2 + (if u i < v i then u i else v i) ^ 2)) =
        ∑ i : Fin m, (u i ^ 2 + v i ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [h1, h2, h3]
  have hmin_swap : ∀ u' v' : EuclideanSpace ℝ (Fin m),
      upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair uSwap vSwap) ≤
        upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u' v') := by
    intro u' v'; rw [hswap_eq]; exact hmin u' v'
  have hcoord_cases : ∀ i : Fin m, 0 < uSwap i ∧ (vSwap i = 0 ∨ vSwap i < 0) := by
    intro i
    have hsum_nonneg : 0 ≤ uSwap i + vSwap i := by
      by_contra! hneg
      obtain ⟨u', v', hlt⟩ := relaxed_strict_decrease_of_sum_neg lam uSwap vSwap i hneg
      linarith [hmin_swap u' v']
    have hnot_zero : ¬(uSwap i = 0 ∧ vSwap i = 0) := by
      rintro ⟨hu0, hv0⟩
      obtain ⟨u', v', hlt⟩ := relaxed_strict_decrease_of_both_zero hlam0 hlam2 uSwap vSwap i hu0 hv0
      linarith [hmin_swap u' v']
    have hnot_pos : ¬(0 < uSwap i ∧ 0 < vSwap i) := by
      rintro ⟨hup, hvp⟩
      obtain ⟨u', v', hlt⟩ := relaxed_strict_decrease_of_both_pos hlam0 uSwap vSwap i hup hvp
      linarith [hmin_swap u' v']
    have hv_le_u : vSwap i ≤ uSwap i := by
      dsimp only [uSwap, vSwap]
      split_ifs with hlt
      · exact hlt.le
      · exact not_lt.mp hlt
    have hu_pos : 0 < uSwap i := by
      by_contra! hu_le
      rcases lt_or_eq_of_le hu_le with hu_neg | hu_zero
      · linarith
      · have hv_le0 : vSwap i ≤ 0 := by linarith
        rcases lt_or_eq_of_le hv_le0 with hv_neg | hv_zero
        · linarith
        · exact hnot_zero ⟨hu_zero, hv_zero⟩
    refine ⟨hu_pos, ?_⟩
    rcases lt_trichotomy (vSwap i) 0 with hv_neg | hv_zero | hv_pos
    · exact Or.inr hv_neg
    · exact Or.inl hv_zero
    · exfalso; exact hnot_pos ⟨hu_pos, hv_pos⟩
  have hsum_pos : 0 < ∑ j : Fin m, (uSwap j ^ 2 + vSwap j ^ 2) := by
    have hk : Fin m := ⟨0, by omega⟩
    have hu_pos := (hcoord_cases hk).1
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (f := fun j : Fin m ↦ uSwap j ^ 2 + vSwap j ^ 2)
        (fun j _ ↦ by positivity) (Finset.mem_univ hk))
  set R : ℝ := Real.sqrt (∑ j : Fin m, (uSwap j ^ 2 + vSwap j ^ 2))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hsum_pos
  have hv_zero_all : ∀ i : Fin m, vSwap i = 0 := by
    intro i
    rcases (hcoord_cases i).2 with hv0 | hv_neg
    · exact hv0
    · exfalso
      have hu_pos := (hcoord_cases i).1
      have hnorm_u : uSwap i ^ 2 + vSwap i ^ 2 +
          ∑ j ∈ Finset.univ.erase i, (uSwap j ^ 2 + vSwap j ^ 2) =
          ∑ j : Fin m, (uSwap j ^ 2 + vSwap j ^ 2) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_assoc]
      have hd_u := hasDerivAt_coord_obj lam uSwap vSwap i (x0 := uSwap i) (sign := 1)
        (hasDerivAt_abs_pos hu_pos) (by linarith)
      set φ_u : ℝ → ℝ := fun x ↦ upObjective (partitionMatrix 0) (partitionRhs m) lam
        (joinPair (WithLp.toLp 2 (Function.update uSwap.ofLp i x)) vSwap)
      have hloc_u : IsLocalMin φ_u (uSwap i) :=
        Filter.Eventually.of_forall fun x ↦ by
          dsimp only [φ_u]
          have hself : WithLp.toLp 2 (Function.update uSwap.ofLp i (uSwap i)) = uSwap := by
            ext j
            by_cases hji : j = i
            · subst hji; simp
            · simp [Function.update_of_ne hji]
          rw [hself]
          exact hmin_swap (WithLp.toLp 2 (Function.update uSwap.ofLp i x)) vSwap
      have hFOC_u : 2 * (uSwap i + vSwap i - 1) +
          lam * (1 - uSwap i / R) = 0 := by
        have h0 := hloc_u.hasDerivAt_eq_zero hd_u
        rw [hnorm_u] at h0
        exact h0
      have h_swap_coord : ∀ y : ℝ, upObjective (partitionMatrix 0) (partitionRhs m) lam
          (joinPair uSwap (WithLp.toLp 2 (Function.update vSwap.ofLp i y))) =
          upObjective (partitionMatrix 0) (partitionRhs m) lam
            (joinPair (WithLp.toLp 2 (Function.update vSwap.ofLp i y)) uSwap) := by
        intro y
        simp only [upObjective_partitionMatrix_zero_joinPair]
        have h1 : (∑ j : Fin m,
            (uSwap j + (WithLp.toLp 2 (Function.update vSwap.ofLp i y)) j - 1) ^ 2) =
            ∑ j : Fin m,
              ((WithLp.toLp 2 (Function.update vSwap.ofLp i y)) j + uSwap j - 1) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        have h2 : (∑ j : Fin m,
            (|uSwap j| + |(WithLp.toLp 2 (Function.update vSwap.ofLp i y)) j|)) =
            ∑ j : Fin m,
              (|(WithLp.toLp 2 (Function.update vSwap.ofLp i y)) j| + |uSwap j|) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        have h3 : (∑ j : Fin m,
            (uSwap j ^ 2 + (WithLp.toLp 2 (Function.update vSwap.ofLp i y)) j ^ 2)) =
            ∑ j : Fin m,
              ((WithLp.toLp 2 (Function.update vSwap.ofLp i y)) j ^ 2 + uSwap j ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, h2, h3]
      have hnorm_v : vSwap i ^ 2 + uSwap i ^ 2 +
          ∑ j ∈ Finset.univ.erase i, (vSwap j ^ 2 + uSwap j ^ 2) =
          ∑ j : Fin m, (uSwap j ^ 2 + vSwap j ^ 2) := by
        have hcongr : ∑ j ∈ Finset.univ.erase i, (vSwap j ^ 2 + uSwap j ^ 2) =
            ∑ j ∈ Finset.univ.erase i, (uSwap j ^ 2 + vSwap j ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ add_comm _ _
        rw [hcongr, add_comm (vSwap i ^ 2)]
        linarith
      have hd_v := hasDerivAt_coord_obj lam vSwap uSwap i (x0 := vSwap i) (sign := -1)
        (hasDerivAt_abs_neg hv_neg) (by linarith)
      set φ_v : ℝ → ℝ := fun y ↦ upObjective (partitionMatrix 0) (partitionRhs m) lam
        (joinPair (WithLp.toLp 2 (Function.update vSwap.ofLp i y)) uSwap)
      have hloc_v : IsLocalMin φ_v (vSwap i) :=
        Filter.Eventually.of_forall fun y ↦ by
          dsimp only [φ_v]
          have hself : WithLp.toLp 2 (Function.update vSwap.ofLp i (vSwap i)) = vSwap := by
            ext j
            by_cases hji : j = i
            · subst hji; simp
            · simp [Function.update_of_ne hji]
          rw [← h_swap_coord y, ← h_swap_coord (vSwap i), hself]
          exact hmin_swap uSwap (WithLp.toLp 2 (Function.update vSwap.ofLp i y))
      have hFOC_v : 2 * (vSwap i + uSwap i - 1) +
          lam * (-1 - vSwap i / R) = 0 := by
        have h0 := hloc_v.hasDerivAt_eq_zero hd_v
        rw [hnorm_v] at h0
        exact h0
      have hdiff_FOC : lam * (2 - (uSwap i - vSwap i) / R) = 0 := by
        linear_combination hFOC_u - hFOC_v
      have hdiv_eq : (uSwap i - vSwap i) / R = 2 := by
        have h2 : 2 - (uSwap i - vSwap i) / R = 0 :=
          (mul_eq_zero.mp hdiff_FOC).resolve_left hlam0.ne'
        linarith
      have hdiff_R : uSwap i - vSwap i = 2 * R := by
        rw [div_eq_iff hR_pos.ne'] at hdiv_eq
        exact hdiv_eq
      have hR_sq : R ^ 2 = ∑ j : Fin m, (uSwap j ^ 2 + vSwap j ^ 2) := Real.sq_sqrt hsum_pos.le
      have hle_R_sq : uSwap i ^ 2 + vSwap i ^ 2 ≤ R ^ 2 := by
        rw [hR_sq]
        exact Finset.single_le_sum (f := fun j : Fin m ↦ uSwap j ^ 2 + vSwap j ^ 2)
          (fun j _ ↦ by positivity) (Finset.mem_univ i)
      have hquad_contra : (2 * R) ^ 2 ≤ 2 * (uSwap i ^ 2 + vSwap i ^ 2) := by
        rw [← hdiff_R]
        nlinarith [sq_nonneg (uSwap i + vSwap i)]
      nlinarith [sq_pos_of_pos hR_pos]
  have hu_pos_all : ∀ i : Fin m, 0 < uSwap i := fun i ↦ (hcoord_cases i).1
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := hu_pos_all i
    have h2 := hv_zero_all i
    dsimp only [uSwap, vSwap] at h1 h2
    split_ifs at h1 h2 with hlt
    · exact h2.ge
    · exact h1.le
  · have h1 := hu_pos_all i
    have h2 := hv_zero_all i
    dsimp only [uSwap, vSwap] at h1 h2
    split_ifs at h1 h2 with hlt
    · exact h1.le
    · exact h2.ge

/-- **Lemma 3**: For $m \ge 1$ and $\lambda \in (0, 2)$, the unconstrained
global minimum value of the relaxed objective $g(u, v)$ in Eq. (16) is $g^*(\lambda)$
(`optValG m lam`), and equality holds if and only if $(u, v) \in Y^*$ (`scaledSupportSet m lam`). -/
theorem unconstrained_relaxed_optimal_set_eq {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2)
    (u v : EuclideanSpace ℝ (Fin m)) :
    optValG m lam ≤ upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) ∧
      (upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) = optValG m lam ↔
        (u, v) ∈ scaledSupportSet m lam) := by
  obtain ⟨uStar, vStar, hminStar⟩ :=
    exists_minimizer_unconstrained_partition (0 : Fin m → ℝ) hlam0
  obtain ⟨huStar_nonneg, hvStar_nonneg⟩ :=
    unconstrained_minimizer_nonneg_of_swap hm hlam0 hlam2 hminStar
  have hval_star : upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair uStar vStar) =
      optValG m lam := by
    have h1 :=
      (nonneg_unconstrained_relaxed_optimal_set_eq hm hlam0 hlam2 huStar_nonneg hvStar_nonneg).1
    have hc_pos := optConstC_pos hm hlam0 hlam2
    let uCand : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ optConstC m lam)
    let vCand : EuclideanSpace ℝ (Fin m) := 0
    have hcand_mem : (uCand, vCand) ∈ scaledSupportSet m lam := by
      rw [mem_scaledSupportSet_iff]; intro i; left; simp [uCand, vCand]
    have hcand_eq := (nonneg_unconstrained_relaxed_optimal_set_eq hm hlam0 hlam2
      (fun _ ↦ hc_pos.le) (fun _ ↦ le_refl 0)).2.mpr hcand_mem
    have h2 := hminStar uCand vCand
    linarith
  have hlower :
      optValG m lam ≤ upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) := by
    rw [← hval_star]; exact hminStar u v
  refine ⟨hlower, ?_⟩
  constructor
  · intro heq
    have hmin_uv : ∀ u' v' : EuclideanSpace ℝ (Fin m),
        upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) ≤
          upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u' v') := by
      intro u' v'; rw [heq, ← hval_star]; exact hminStar u' v'
    obtain ⟨hu_nonneg, hv_nonneg⟩ :=
      unconstrained_minimizer_nonneg_of_swap hm hlam0 hlam2 hmin_uv
    exact (nonneg_unconstrained_relaxed_optimal_set_eq hm hlam0 hlam2 hu_nonneg hv_nonneg).2.mp heq
  · intro hmem
    have hc_pos := optConstC_pos hm hlam0 hlam2
    rw [mem_scaledSupportSet_iff] at hmem
    have hu_nonneg : ∀ i : Fin m, 0 ≤ u i := fun i ↦ by
      rcases hmem i with ⟨hui, _⟩ | ⟨hui, _⟩ <;> linarith
    have hv_nonneg : ∀ i : Fin m, 0 ≤ v i := fun i ↦ by
      rcases hmem i with ⟨_, hvi⟩ | ⟨_, hvi⟩ <;> linarith
    exact (nonneg_unconstrained_relaxed_optimal_set_eq hm hlam0 hlam2 hu_nonneg hv_nonneg).2.mpr
      ((mem_scaledSupportSet_iff).mpr hmem)

/-! ### Proposition 4 and Theorem 4: Reduction for `(UP)` when $\lambda \in (0, 2)$ -/

/-- Lower bound $g^*(\lambda)$ on the unconstrained partition objective
Eq. (10) for $\lambda \in (0, 2)$. -/
lemma unconstrained_partition_lower_bound {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) (a : Fin m → ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    optValG m lam ≤ upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair u v) := by
  have h1 := (unconstrained_relaxed_optimal_set_eq hm hlam0 hlam2 u v).1
  rw [upObjective_partitionMatrix_zero_joinPair] at h1
  rw [upObjective_partitionMatrix_joinPair]
  have hsq : 0 ≤ (∑ i : Fin m, a i * (u i - v i)) ^ 2 := sq_nonneg _
  linarith

/-- **Proposition 4**: For $m \ge 1$ and $\lambda \in (0, 2)$,
solvability of the multiset partition instance $a \in \mathbb{R}^m$ is equivalent to the
unconstrained optimization problem Eq. (10) achieving objective value
$\le g^*(\lambda)$ (equivalently $= g^*(\lambda)$). -/
theorem unconstrained_partition_iff {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) (a : Fin m → ℝ) :
    IsPartitionSolvable a ↔
      ∃ u v : EuclideanSpace ℝ (Fin m),
        upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair u v) ≤ optValG m lam := by
  constructor
  · intro hpart
    obtain ⟨u, v, _, hle⟩ :=
      (nonneg_unconstrained_partition_iff hm hlam0 hlam2 a).mp hpart
    exact ⟨u, v, hle⟩
  · rintro ⟨u, v, hle⟩
    have hlower := unconstrained_partition_lower_bound hm hlam0 hlam2 a u v
    have heq : upObjective (partitionMatrix a) (partitionRhs m) lam (joinPair u v) =
        optValG m lam := le_antisymm hle hlower
    have hrel_lower := (unconstrained_relaxed_optimal_set_eq hm hlam0 hlam2 u v).1
    rw [upObjective_partitionMatrix_joinPair] at heq
    rw [upObjective_partitionMatrix_zero_joinPair] at hrel_lower
    have hsq_nonneg : 0 ≤ (∑ i : Fin m, a i * (u i - v i)) ^ 2 := sq_nonneg _
    have hsq_zero : (∑ i : Fin m, a i * (u i - v i)) ^ 2 = 0 := by linarith
    have hrel_eq : upObjective (partitionMatrix 0) (partitionRhs m) lam (joinPair u v) =
        optValG m lam := by
      rw [upObjective_partitionMatrix_zero_joinPair]; linarith
    have hmem := (unconstrained_relaxed_optimal_set_eq hm hlam0 hlam2 u v).2.mp hrel_eq
    have hc_pos := optConstC_pos hm hlam0 hlam2
    rw [mem_scaledSupportSet_iff] at hmem
    have hu : ∀ i : Fin m, 0 ≤ u i := fun i ↦ by
      rcases hmem i with ⟨hui, _⟩ | ⟨hui, _⟩ <;> linarith
    have hv : ∀ i : Fin m, 0 ≤ v i := fun i ↦ by
      rcases hmem i with ⟨_, hvi⟩ | ⟨_, hvi⟩ <;> linarith
    exact (nonneg_unconstrained_partition_iff hm hlam0 hlam2 a).mpr ⟨u, v, ⟨hu, hv⟩, hle⟩

/-- **Theorem 4**: Reduction equivalence on
`EuclideanSpace ℝ (Fin (m + m))` for `(UP)` with $\lambda \in (0, 2)$ and threshold
$g^*(\lambda)$. -/
theorem unconstrained_reduction_iff {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) (a : Fin m → ℝ) :
    IsPartitionSolvable a ↔
      ∃ x : EuclideanSpace ℝ (Fin (m + m)),
        upObjective (partitionMatrix a) (partitionRhs m) lam x ≤ optValG m lam := by
  rw [unconstrained_partition_iff hm hlam0 hlam2 a]
  constructor
  · rintro ⟨u, v, hle⟩
    exact ⟨joinPair u v, hle⟩
  · rintro ⟨x, hle⟩
    exact ⟨splitLeft x, splitRight x, by rwa [joinPair_splitLeft_splitRight]⟩

/-! ### Subsection 3.3: Scaling Reduction for $\lambda \ge 2$ (and Any $\lambda > 0$) -/

/-- Scaling identity from Subsection 3.3: scaling $(A, b)$ by $c$ and $\lambda$ by $c^2$ scales
the unconstrained $L_1 - L_2$ objective by $c^2$. -/
lemma upObjective_smul_matrix_rhs {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    upObjective (c • A) (fun i ↦ c * b i) (c ^ 2) x = c ^ 2 * upObjective A b 1 x := by
  simp only [upObjective_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, one_mul]
  have hsum : (∑ i : Fin p, (c * A.mulVec x.ofLp i - c * b i) ^ 2) =
      c ^ 2 * ∑ i : Fin p, (A.mulVec x.ofLp i - b i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- **Subsection 3.3 (`(UP)` for $\lambda \ge 2$)**: For any $m \ge 1$ and $\lambda > 0$
(in particular $\lambda \ge 2$), scaling $(A, b)$ by $\sqrt{\lambda}$ reduces partition
solvability to `(UP)` with parameter $\lambda$ and threshold $\lambda g^*(1)$. -/
theorem unconstrained_scaling_reduction_iff {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (a : Fin m → ℝ) :
    IsPartitionSolvable a ↔
      ∃ x : EuclideanSpace ℝ (Fin (m + m)),
        upObjective (Real.sqrt lam • partitionMatrix a)
          (fun i ↦ Real.sqrt lam * partitionRhs m i) lam x ≤ lam * optValG m 1 := by
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0.le
  have hobj : ∀ x : EuclideanSpace ℝ (Fin (m + m)),
      upObjective (Real.sqrt lam • partitionMatrix a)
        (fun i ↦ Real.sqrt lam * partitionRhs m i) lam x =
        lam * upObjective (partitionMatrix a) (partitionRhs m) 1 x := by
    intro x
    have h := upObjective_smul_matrix_rhs (partitionMatrix a) (partitionRhs m) (Real.sqrt lam) x
    rwa [hsq] at h
  simp_rw [hobj]
  have hmul_le : ∀ x : EuclideanSpace ℝ (Fin (m + m)),
      lam * upObjective (partitionMatrix a) (partitionRhs m) 1 x ≤ lam * optValG m 1 ↔
        upObjective (partitionMatrix a) (partitionRhs m) 1 x ≤ optValG m 1 :=
    fun x ↦ mul_le_mul_iff_of_pos_left hlam0
  simp_rw [hmul_le]
  exact unconstrained_reduction_iff hm (by norm_num) (by norm_num) a

/-- **Subsection 3.3 (`(NUP)` for $\lambda \ge 2$)**: For any $m \ge 1$ and $\lambda > 0$
(in particular $\lambda \ge 2$), scaling $(A, b)$ by $\sqrt{\lambda}$ reduces partition
solvability to `(NUP)` with parameter $\lambda$ and threshold $\lambda g^*(1)$. -/
theorem nonnegUnconstrained_scaling_reduction_iff {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (a : Fin m → ℝ) :
    IsPartitionSolvable a ↔
      ∃ x : EuclideanSpace ℝ (Fin (m + m)),
        (∀ j : Fin (m + m), 0 ≤ x j) ∧
        upObjective (Real.sqrt lam • partitionMatrix a)
          (fun i ↦ Real.sqrt lam * partitionRhs m i) lam x ≤ lam * optValG m 1 := by
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0.le
  have hobj : ∀ x : EuclideanSpace ℝ (Fin (m + m)),
      upObjective (Real.sqrt lam • partitionMatrix a)
        (fun i ↦ Real.sqrt lam * partitionRhs m i) lam x =
        lam * upObjective (partitionMatrix a) (partitionRhs m) 1 x := by
    intro x
    have h := upObjective_smul_matrix_rhs (partitionMatrix a) (partitionRhs m) (Real.sqrt lam) x
    rwa [hsq] at h
  simp_rw [hobj]
  have hmul_le : ∀ x : EuclideanSpace ℝ (Fin (m + m)),
      lam * upObjective (partitionMatrix a) (partitionRhs m) 1 x ≤ lam * optValG m 1 ↔
        upObjective (partitionMatrix a) (partitionRhs m) 1 x ≤ optValG m 1 :=
    fun x ↦ mul_le_mul_iff_of_pos_left hlam0
  simp_rw [hmul_le]
  exact nonnegUnconstrained_reduction_iff hm (by norm_num) (by norm_num) a

end Papers.arxiv_2411_03216
