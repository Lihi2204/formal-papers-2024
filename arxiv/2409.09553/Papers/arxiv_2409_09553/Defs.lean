module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The number of real zeros of
   polynomials with constrained coefficients", arXiv:2409.09553,
   https://arxiv.org/abs/2409.09553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskGrowth.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Definitions and Zero-Counting Utilities for Constrained Polynomials

This module defines the constrained polynomial class of equation (1.1) and zero-counting functions
on subsets of `ℂ` and `ℝ` (counted with algebraic multiplicity) for the formalization of
Tamás Erdélyi, *The number of real zeros of polynomials with constrained coefficients*
(`arXiv:2409.09553`).

## Main declarations

* `Papers.arxiv_2409_09553.IsConstrainedPoly`: predicate characterizing polynomials
  $P(z) = \sum_{j=0}^n a_j z^j \in \mathbb{C}[X]$ with $|a_0| = 1$, $|a_j| \le M$, and $M \ge 1$.
* `Papers.arxiv_2409_09553.zeroCountIn` and `Papers.arxiv_2409_09553.realZeroCountIn`:
  number of roots of a polynomial in a subset of `ℂ` or `ℝ`, counted with multiplicity.
* `Papers.arxiv_2409_09553.IsConstrainedPoly.isDiskGrowth`,
  `Papers.arxiv_2409_09553.IsConstrainedPoly.comp_neg`,
  `Papers.arxiv_2409_09553.IsConstrainedPoly.comp_unit_smul_X`,
  `Papers.arxiv_2409_09553.IsConstrainedPoly.norm_eval_le`,
  `Papers.arxiv_2409_09553.IsConstrainedPoly.norm_eval_ge_two_thirds`: structural invariance
  and pointwise bounds for constrained polynomials.
* `Papers.arxiv_2409_09553.zeroCountIn_closedBall_le_of_bound`: Jensen's inequality zero-count
  bound on closed disks.

## Source correspondence

* `main.tex` (Section 1 equation (1.1) and Section 2):
  `IsConstrainedPoly`, `zeroCountIn`, `realZeroCountIn`.
-/

public section

open Metric Set Polynomial

namespace Papers.arxiv_2409_09553

/-- A polynomial `P : ℂ[X]` has the constrained form (1.1) with degree bound `n` and coefficient
bound `M` if `1 ≤ M`, `P.natDegree ≤ n`, `‖P.coeff 0‖ = 1`, and `‖P.coeff j‖ ≤ M` for all `j`. -/
@[expose] def IsConstrainedPoly (n : ℕ) (M : ℝ) (P : ℂ[X]) : Prop :=
  1 ≤ M ∧ P.natDegree ≤ n ∧ ‖P.coeff 0‖ = 1 ∧ ∀ j, ‖P.coeff j‖ ≤ M

/-- Unfolding equation for `IsConstrainedPoly`. -/
theorem isConstrainedPoly_def (n : ℕ) (M : ℝ) (P : ℂ[X]) :
    IsConstrainedPoly n M P =
      (1 ≤ M ∧ P.natDegree ≤ n ∧ ‖P.coeff 0‖ = 1 ∧ ∀ j, ‖P.coeff j‖ ≤ M) := rfl

/-- Membership characterization for `IsConstrainedPoly`. -/
@[grind =]
theorem isConstrainedPoly_iff {n : ℕ} {M : ℝ} {P : ℂ[X]} :
    IsConstrainedPoly n M P ↔
      1 ≤ M ∧ P.natDegree ≤ n ∧ ‖P.coeff 0‖ = 1 ∧ ∀ j, ‖P.coeff j‖ ≤ M := Iff.rfl

namespace IsConstrainedPoly

theorem one_le_bound {n : ℕ} {M : ℝ} {P : ℂ[X]} (hP : IsConstrainedPoly n M P) : 1 ≤ M := hP.1

theorem natDegree_le {n : ℕ} {M : ℝ} {P : ℂ[X]} (hP : IsConstrainedPoly n M P) :
    P.natDegree ≤ n := hP.2.1

theorem norm_coeff_zero {n : ℕ} {M : ℝ} {P : ℂ[X]} (hP : IsConstrainedPoly n M P) :
    ‖P.coeff 0‖ = 1 := hP.2.2.1

theorem norm_coeff_le {n : ℕ} {M : ℝ} {P : ℂ[X]} (hP : IsConstrainedPoly n M P) (j : ℕ) :
    ‖P.coeff j‖ ≤ M := hP.2.2.2 j

theorem ne_zero {n : ℕ} {M : ℝ} {P : ℂ[X]} (hP : IsConstrainedPoly n M P) : P ≠ 0 := by
  intro h0
  have hc := hP.norm_coeff_zero
  simp [h0] at hc

theorem eval_zero_ne_zero {n : ℕ} {M : ℝ} {P : ℂ[X]} (hP : IsConstrainedPoly n M P) :
    P.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]
  exact norm_ne_zero_iff.mp (by rw [hP.norm_coeff_zero]; exact one_ne_zero)

theorem norm_eval_zero {n : ℕ} {M : ℝ} {P : ℂ[X]} (hP : IsConstrainedPoly n M P) :
    ‖P.eval 0‖ = 1 := by
  rw [← coeff_zero_eq_eval_zero, hP.norm_coeff_zero]

/-- Every constrained polynomial belongs to the disk growth class `𝒮_M`. -/
theorem isDiskGrowth {n : ℕ} {M : ℝ} {P : ℂ[X]} (hP : IsConstrainedPoly n M P) :
    Complex.IsDiskGrowth M (fun z ↦ P.eval z) :=
  Polynomial.isDiskGrowth_of_coeff_norm_le (zero_le_one.trans hP.one_le_bound) hP.norm_coeff_le

/-- Reflection `Q(z) = P(-z)` preserves `IsConstrainedPoly n M`. -/
theorem comp_neg {n : ℕ} {M : ℝ} {P : ℂ[X]} (hP : IsConstrainedPoly n M P) :
    IsConstrainedPoly n M (P.comp (-X)) := by
  have hneg : (-X : ℂ[X]) = C (-1) * X := by simp
  have hcoeff : ∀ j, (P.comp (-X)).coeff j = P.coeff j * (-1 : ℂ) ^ j := by
    intro j
    rw [hneg, comp_C_mul_X_coeff]
  refine ⟨hP.one_le_bound, ?_, ?_, fun j ↦ ?_⟩
  · exact natDegree_comp_le.trans (by simpa using hP.natDegree_le)
  · simp [hcoeff 0, hP.norm_coeff_zero]
  · simp [hcoeff j, hP.norm_coeff_le j]

/-- Rotation `Q(z) = P(u * z)` with `‖u‖ = 1` preserves `IsConstrainedPoly n M`. -/
theorem comp_unit_smul_X {n : ℕ} {M : ℝ} {P : ℂ[X]} (hP : IsConstrainedPoly n M P)
    {u : ℂ} (hu : ‖u‖ = 1) : IsConstrainedPoly n M (P.comp (C u * X)) := by
  have hcoeff : ∀ j, (P.comp (C u * X)).coeff j = P.coeff j * u ^ j := by
    intro j
    rw [comp_C_mul_X_coeff]
  have hdeg : (C u * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
  refine ⟨hP.one_le_bound, ?_, ?_, fun j ↦ ?_⟩
  · exact natDegree_comp_le.trans (by nlinarith [hP.natDegree_le, hdeg])
  · simp [hcoeff 0, hP.norm_coeff_zero]
  · rw [hcoeff j, norm_mul, norm_pow, hu, one_pow, mul_one]
    exact hP.norm_coeff_le j

/-- Global modulus bound `‖P.eval z‖ ≤ (n + 1) * M * (1 + ‖z‖) ^ n`. -/
theorem norm_eval_le {n : ℕ} {M : ℝ} {P : ℂ[X]} (hP : IsConstrainedPoly n M P) (z : ℂ) :
    ‖P.eval z‖ ≤ (n + 1 : ℝ) * M * (1 + ‖z‖) ^ n := by
  have hM0 : 0 ≤ M := zero_le_one.trans hP.one_le_bound
  have h1z : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hrange : Finset.range (P.natDegree + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ hP.natDegree_le)
  calc
    ‖P.eval z‖ = ‖∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * z ^ j‖ := by
      rw [eval_eq_sum_range]
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), ‖P.coeff j * z ^ j‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hrange fun _ _ _ ↦ norm_nonneg _
    _ = ∑ j ∈ Finset.range (n + 1), ‖P.coeff j‖ * ‖z‖ ^ j := by simp [norm_pow]
    _ ≤ ∑ j ∈ Finset.range (n + 1), M * (1 + ‖z‖) ^ n := by
      gcongr with j hj
      · exact hP.norm_coeff_le j
      · have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc
          ‖z‖ ^ j ≤ (1 + ‖z‖) ^ j := pow_le_pow_left₀ (norm_nonneg z) (by linarith) j
          _ ≤ (1 + ‖z‖) ^ n := pow_le_pow_right₀ h1z hj_le
    _ = (n + 1 : ℝ) * M * (1 + ‖z‖) ^ n := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Lower bound `2 / 3 ≤ ‖P.eval z‖` on `‖z‖ ≤ 1 / 4` when `M = 1` (equation (4.7)). -/
theorem norm_eval_ge_two_thirds {n : ℕ} {P : ℂ[X]} (hP : IsConstrainedPoly n 1 P)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : 2 / 3 ≤ ‖P.eval z‖ := by
  have hsplit : P.eval z = P.coeff 0 + ∑ j ∈ Finset.Ico 1 (P.natDegree + 1), P.coeff j * z ^ j := by
    rw [eval_eq_sum_range, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ _)]
    simp
  have htail : ‖∑ j ∈ Finset.Ico 1 (P.natDegree + 1), P.coeff j * z ^ j‖ ≤ 1 / 3 := by
    calc
      ‖∑ j ∈ Finset.Ico 1 (P.natDegree + 1), P.coeff j * z ^ j‖
        ≤ ∑ j ∈ Finset.Ico 1 (P.natDegree + 1), ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.Ico 1 (P.natDegree + 1), ‖P.coeff j‖ * ‖z‖ ^ j := by simp [norm_pow]
      _ ≤ ∑ j ∈ Finset.Ico 1 (P.natDegree + 1), (1 / 4 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc
          ‖P.coeff j‖ * ‖z‖ ^ j ≤ 1 * (1 / 4 : ℝ) ^ j :=
            mul_le_mul (hP.norm_coeff_le j) (pow_le_pow_left₀ (norm_nonneg z) hz j)
              (pow_nonneg (norm_nonneg z) j) zero_le_one
          _ = (1 / 4 : ℝ) ^ j := one_mul _
      _ ≤ 1 / 3 := by
        have hgeom : ∀ m : ℕ,
            ∑ j ∈ Finset.Ico 1 (m + 1), (1 / 4 : ℝ) ^ j + (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) =
              1 / 3 := by
          intro m
          induction m with
          | zero => simp; norm_num
          | succ k ih =>
            rw [Finset.sum_Ico_succ_top (by omega)]
            have hpow : (1 / 4 : ℝ) ^ (k + 1 + 1) = (1 / 4 : ℝ) ^ (k + 1) * (1 / 4) := by ring
            linarith
        have h1 := hgeom P.natDegree
        have h2 : 0 ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (P.natDegree + 1) := by positivity
        linarith
  have hrev := norm_sub_norm_le (P.coeff 0)
    (-∑ j ∈ Finset.Ico 1 (P.natDegree + 1), P.coeff j * z ^ j)
  rw [sub_neg_eq_add, ← hsplit, norm_neg, hP.norm_coeff_zero] at hrev
  linarith

end IsConstrainedPoly

/-- Number of roots of a polynomial `P : ℂ[X]` in `S : Set ℂ`, counted with algebraic
multiplicity. -/
noncomputable def zeroCountIn (P : ℂ[X]) (S : Set ℂ) : ℕ := by
  classical
  exact (P.roots.filter (fun z ↦ z ∈ S)).card

/-- Number of real roots of a polynomial `P : ℂ[X]` in `I : Set ℝ`, counted with algebraic
multiplicity. -/
noncomputable def realZeroCountIn (P : ℂ[X]) (I : Set ℝ) : ℕ :=
  zeroCountIn P (((↑) : ℝ → ℂ) '' I)

/-- Unfolding equation for `zeroCountIn`. -/
theorem zeroCountIn_def (P : ℂ[X]) (S : Set ℂ) [DecidablePred (· ∈ S)] :
    zeroCountIn P S = (P.roots.filter (fun z ↦ z ∈ S)).card := by
  unfold zeroCountIn
  congr!

/-- Unfolding equation for `realZeroCountIn`. -/
theorem realZeroCountIn_def (P : ℂ[X]) (I : Set ℝ) :
    realZeroCountIn P I = zeroCountIn P (((↑) : ℝ → ℂ) '' I) := by
  unfold realZeroCountIn
  rfl

/-- Monotonicity of `zeroCountIn` with respect to set inclusion. -/
theorem zeroCountIn_mono (P : ℂ[X]) {S T : Set ℂ} (hST : S ⊆ T) :
    zeroCountIn P S ≤ zeroCountIn P T := by
  classical
  rw [zeroCountIn_def, zeroCountIn_def]
  refine Multiset.card_le_card ?_
  rw [Multiset.le_iff_count]
  intro z
  rw [Multiset.count_filter, Multiset.count_filter]
  split_ifs with hzS hzT
  · exact le_rfl
  · exact (hzT (hST hzS)).elim
  · exact Nat.zero_le _
  · exact le_rfl

/-- Monotonicity of `realZeroCountIn` with respect to set inclusion. -/
theorem realZeroCountIn_mono (P : ℂ[X]) {I J : Set ℝ} (hIJ : I ⊆ J) :
    realZeroCountIn P I ≤ realZeroCountIn P J :=
  zeroCountIn_mono P (image_mono hIJ)

/-- Subadditivity of `zeroCountIn` over finite unions. -/
theorem zeroCountIn_union_le (P : ℂ[X]) (S T : Set ℂ) :
    zeroCountIn P (S ∪ T) ≤ zeroCountIn P S + zeroCountIn P T := by
  classical
  rw [zeroCountIn_def, zeroCountIn_def, zeroCountIn_def, ← Multiset.card_add]
  refine Multiset.card_le_card ?_
  rw [Multiset.le_iff_count]
  intro z
  rw [Multiset.count_add]
  by_cases hzS : z ∈ S <;> by_cases hzT : z ∈ T <;> simp [hzS, hzT]

/-- Subadditivity of `realZeroCountIn` over finite unions. -/
theorem realZeroCountIn_union_le (P : ℂ[X]) (I J : Set ℝ) :
    realZeroCountIn P (I ∪ J) ≤ realZeroCountIn P I + realZeroCountIn P J := by
  rw [realZeroCountIn_def, image_union]
  exact zeroCountIn_union_le P _ _

/-- Total number of roots in any set is bounded by `P.natDegree` for `P ≠ 0`. -/
theorem zeroCountIn_le_natDegree {P : ℂ[X]} (_hP : P ≠ 0) (S : Set ℂ) :
    zeroCountIn P S ≤ P.natDegree := by
  classical
  rw [zeroCountIn_def]
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (card_roots' P)

/-- Total number of real roots in any set is bounded by `P.natDegree` for `P ≠ 0`. -/
theorem realZeroCountIn_le_natDegree {P : ℂ[X]} (hP : P ≠ 0) (I : Set ℝ) :
    realZeroCountIn P I ≤ P.natDegree :=
  zeroCountIn_le_natDegree hP _

/-- Reflection `Q(z) = P(-z)` maps real zeros in `[-b, -a]` to real zeros in `[a, b]`. -/
theorem realZeroCountIn_Icc_le_comp_neg {P : ℂ[X]} (hP : P ≠ 0) (a b : ℝ) :
    realZeroCountIn P (Icc (-b) (-a)) ≤ realZeroCountIn (P.comp (-X)) (Icc a b) := by
  classical
  have hQ : P.comp (-X) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q : ℂ[X] ↦ q.comp (-X)) h0
    rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X, zero_comp] at h1
    exact hP h1
  rw [realZeroCountIn_def, realZeroCountIn_def, zeroCountIn_def, zeroCountIn_def]
  have hmap : ((P.roots.filter (fun z ↦ z ∈ ((↑) : ℝ → ℂ) '' Icc (-b) (-a))).map Neg.neg) ≤
      (P.comp (-X)).roots.filter (fun z ↦ z ∈ ((↑) : ℝ → ℂ) '' Icc a b) := by
    rw [Multiset.le_iff_count]
    intro z
    rw [Multiset.count_filter]
    split_ifs with hz
    · rw [← neg_neg z,
        Multiset.count_map_eq_count' Neg.neg _ neg_injective (-z),
        Multiset.count_filter]
      have hneg_mem : -z ∈ ((↑) : ℝ → ℂ) '' Icc (-b) (-a) := by
        rcases hz with ⟨x, hx, rfl⟩
        exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by push_cast; ring⟩
      simp only [hneg_mem, ↓reduceIte, count_roots]
      have hdiv : ∀ k : ℕ, (X - C (-z)) ^ k ∣ P ↔ (X - C (- -z)) ^ k ∣ P.comp (-X) := by
        intro k
        rw [neg_neg]
        constructor
        · intro hk
          obtain ⟨q, hq⟩ := hk
          refine ⟨(-1 : ℂ[X]) ^ k * q.comp (-X), ?_⟩
          have hcomp := congrArg (fun r : ℂ[X] ↦ r.comp (-X)) hq
          simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp] at hcomp
          rw [hcomp]
          have hlin : (-X - C (-z) : ℂ[X]) = (-1 : ℂ[X]) * (X - C z) := by
            simp only [map_neg]; ring
          rw [hlin, mul_pow]
          ring
        · intro hk
          obtain ⟨q, hq⟩ := hk
          refine ⟨(-1 : ℂ[X]) ^ k * q.comp (-X), ?_⟩
          have hcomp := congrArg (fun r : ℂ[X] ↦ r.comp (-X)) hq
          simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, comp_assoc, neg_comp,
            neg_neg, comp_X] at hcomp
          rw [hcomp]
          have hlin : (-X - C z : ℂ[X]) = (-1 : ℂ[X]) * (X - C (-z)) := by
            simp only [map_neg]; ring
          rw [hlin, mul_pow]
          ring
      have hrm : rootMultiplicity (-z) P = rootMultiplicity (- -z) (P.comp (-X)) := by
        apply le_antisymm
        · exact (le_rootMultiplicity_iff hQ).mpr
            ((hdiv _).mp ((le_rootMultiplicity_iff hP).mp le_rfl))
        · exact (le_rootMultiplicity_iff hP).mpr
            ((hdiv _).mpr ((le_rootMultiplicity_iff hQ).mp le_rfl))
      rw [hrm]
    · suffices h0 :
          Multiset.count z
            (Multiset.map Neg.neg
              (Multiset.filter (fun w ↦ w ∈ ((↑) : ℝ → ℂ) '' Icc (-b) (-a)) P.roots)) = 0 by
        rw [h0]
      rw [Multiset.count_eq_zero]
      intro hmem
      rcases Multiset.mem_map.mp hmem with ⟨w, hw, rfl⟩
      rw [Multiset.mem_filter] at hw
      rcases hw.2 with ⟨x, hx, rfl⟩
      exact hz ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by push_cast; ring⟩
  simpa using Multiset.card_le_card hmap

/-- Rotation `Q(z) = P(u * z)` with `‖u‖ = 1` preserves root counts under left multiplication by
`u`. -/
theorem zeroCountIn_image_mul_le_comp_unit {P : ℂ[X]} (hP : P ≠ 0) {u : ℂ} (hu : ‖u‖ = 1)
    (S : Set ℂ) :
    zeroCountIn P ((fun z ↦ u * z) '' S) ≤ zeroCountIn (P.comp (C u * X)) S := by
  classical
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hQ : P.comp (C u * X) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q : ℂ[X] ↦ q.comp (C u⁻¹ * X)) h0
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hu_ne, map_one, one_mul, comp_X, zero_comp] at h1
    exact hP h1
  rw [zeroCountIn_def, zeroCountIn_def]
  have hmap : ((P.roots.filter (fun w ↦ w ∈ (fun z ↦ u * z) '' S)).map (fun w ↦ u⁻¹ * w)) ≤
      (P.comp (C u * X)).roots.filter (fun z ↦ z ∈ S) := by
    rw [Multiset.le_iff_count]
    intro z
    rw [Multiset.count_filter]
    split_ifs with hz
    · have hz_eq : u⁻¹ * (u * z) = z := by rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
      rw [← hz_eq,
        Multiset.count_map_eq_count' (fun w ↦ u⁻¹ * w) _
          (mul_right_injective₀ (inv_ne_zero hu_ne)) (u * z),
        Multiset.count_filter]
      have huz : u * z ∈ (fun w ↦ u * w) '' S := ⟨z, hz, rfl⟩
      simp only [huz, ↓reduceIte, count_roots]
      have hdiv : ∀ k : ℕ, (X - C (u * z)) ^ k ∣ P ↔
          (X - C (u⁻¹ * (u * z))) ^ k ∣ P.comp (C u * X) := by
        intro k
        rw [hz_eq]
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨C (u ^ k) * q.comp (C u * X), ?_⟩
          have hcomp := congrArg (fun r : ℂ[X] ↦ r.comp (C u * X)) hq
          simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp] at hcomp
          rw [hcomp]
          have hlin : (C u * X - C (u * z) : ℂ[X]) = C u * (X - C z) := by
            simp only [map_mul]; ring
          rw [hlin, mul_pow, ← map_pow]
          ring
        · rintro ⟨q, hq⟩
          refine ⟨C (u⁻¹ ^ k) * q.comp (C u⁻¹ * X), ?_⟩
          have hcomp := congrArg (fun r : ℂ[X] ↦ r.comp (C u⁻¹ * X)) hq
          rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
            mul_inv_cancel₀ hu_ne, map_one, one_mul, comp_X,
            mul_comp, pow_comp, sub_comp, X_comp, C_comp] at hcomp
          rw [hcomp]
          have hlin : (C u⁻¹ * X - C z : ℂ[X]) = C u⁻¹ * (X - C (u * z)) := by
            rw [mul_sub, ← C_mul, hz_eq]
          rw [hlin, mul_pow, ← map_pow]
          ring
      have hrm : rootMultiplicity (u * z) P =
          rootMultiplicity (u⁻¹ * (u * z)) (P.comp (C u * X)) := by
        apply le_antisymm
        · exact (le_rootMultiplicity_iff hQ).mpr
            ((hdiv _).mp ((le_rootMultiplicity_iff hP).mp le_rfl))
        · exact (le_rootMultiplicity_iff hP).mpr
            ((hdiv _).mpr ((le_rootMultiplicity_iff hQ).mp le_rfl))
      rw [hrm]
    · suffices h0 :
          Multiset.count z
            (Multiset.map (fun w ↦ u⁻¹ * w)
              (Multiset.filter (fun w ↦ w ∈ (fun x ↦ u * x) '' S) P.roots)) = 0 by
        rw [h0]
      rw [Multiset.count_eq_zero]
      intro hmem
      rcases Multiset.mem_map.mp hmem with ⟨w, hw, hEq⟩
      rw [Multiset.mem_filter] at hw
      rcases hw.2 with ⟨x, hx, rfl⟩
      have hx_eq : x = z := by
        calc
          x = u⁻¹ * (u * x) := by rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
          _ = z := hEq
      exact hz (hx_eq ▸ hx)
  simpa using Multiset.card_le_card hmap

private lemma analyticOrderAt_eval_eq_rootMultiplicity {P : ℂ[X]} (hP : P ≠ 0) (u : ℂ) :
    analyticOrderAt (fun z ↦ P.eval z) u = (P.rootMultiplicity u : ℕ∞) := by
  have han : AnalyticAt ℂ (fun z ↦ P.eval z) u := AnalyticOnNhd.eval_polynomial P u (mem_univ u)
  obtain ⟨Q, hQ_eq, hQ_not_dvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP u
  have hQu : Q.eval u ≠ 0 := fun h0 ↦ hQ_not_dvd (dvd_iff_isRoot.mpr h0)
  refine han.analyticOrderAt_eq_natCast.mpr ⟨fun z ↦ Q.eval z,
    AnalyticOnNhd.eval_polynomial Q u (mem_univ u), hQu, Filter.Eventually.of_forall fun z ↦ ?_⟩
  have hval := congrArg (fun r : ℂ[X] ↦ r.eval z) hQ_eq
  simpa [eval_mul, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul] using hval

private lemma card_filter_eq_sum_toFinset {α : Type*} [DecidableEq α] (s : Multiset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ u ∈ s.toFinset, if p u then s.count u else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    by_cases ha : a ∈ s
    · have hto : (a ::ₘ s).toFinset = s.toFinset := by
        ext x; simp [ha]
      rw [hto, Multiset.filter_cons]
      split_ifs with hpa
      · simp only [Multiset.card_add, Multiset.card_singleton, ih,
          ← Finset.sum_erase_add _ _ (Multiset.mem_toFinset.mpr ha), hpa, ↓reduceIte,
          Multiset.count_cons_self]
        have heq : ∀ x ∈ s.toFinset.erase a,
            (if p x then Multiset.count x (a ::ₘ s) else 0) =
              if p x then Multiset.count x s else 0 := by
          intro x hx
          have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
          simp [Multiset.count_cons_of_ne hxa]
        rw [Finset.sum_congr rfl heq]
        ring
      · simp only [zero_add, ih]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hxa : x = a
        · subst hxa; simp [hpa]
        · simp [Multiset.count_cons_of_ne hxa]
    · have ha_not : a ∉ s.toFinset := by simpa using ha
      have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x; simp
      rw [hto, Finset.sum_insert ha_not, Multiset.filter_cons]
      split_ifs with hpa
      · simp only [Multiset.card_add, Multiset.card_singleton, ih,
          Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha]
        have heq : ∀ x ∈ s.toFinset,
            (if p x then Multiset.count x (a ::ₘ s) else 0) =
              if p x then Multiset.count x s else 0 := by
          intro x hx
          have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hx)
          simp [Multiset.count_cons_of_ne hxa]
        rw [Finset.sum_congr rfl heq]
      · simp only [zero_add, ih]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hx)
        simp [Multiset.count_cons_of_ne hxa]

/-- Bridge between `zeroCountIn P (closedBall c r)` and Mathlib's `divisor` sum. -/
theorem zeroCountIn_closedBall_eq_finsum_divisor {P : ℂ[X]} (hP : P ≠ 0) (c : ℂ) (r : ℝ) :
    (zeroCountIn P (closedBall c r) : ℝ) =
      ∑ᶠ u, (MeromorphicOn.divisor (fun z ↦ P.eval z) (closedBall c r) u : ℝ) := by
  classical
  have han : AnalyticOnNhd ℂ (fun z ↦ P.eval z) (closedBall c r) :=
    (AnalyticOnNhd.eval_polynomial P).mono (subset_univ _)
  have hsupp :
      (fun u ↦ (MeromorphicOn.divisor (fun z ↦ P.eval z) (closedBall c r) u : ℝ)).support ⊆
        P.roots.toFinset := by
    intro u hu
    simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hu
    by_cases hmem : u ∈ closedBall c r
    · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han hmem,
        analyticOrderAt_eval_eq_rootMultiplicity hP u] at hu
      have hrm_ne : P.rootMultiplicity u ≠ 0 := by
        simpa using hu
      exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr ((rootMultiplicity_pos hP).mp
        (Nat.pos_of_ne_zero hrm_ne)))
    · have h0 : MeromorphicOn.divisor (fun z ↦ P.eval z) (closedBall c r) u = 0 := by
        rw [MeromorphicOn.divisor_def]
        exact ite_eq_right_iff.mpr fun h ↦ (hmem h.2).elim
      exact (hu (by simp [h0])).elim
  rw [finsum_eq_sum_of_support_subset _ hsupp, zeroCountIn_def, card_filter_eq_sum_toFinset]
  push_cast
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hmem : u ∈ closedBall c r
  · simp [hmem, MeromorphicOn.AnalyticOnNhd.divisor_apply han hmem,
      analyticOrderAt_eval_eq_rootMultiplicity hP u, count_roots]
  · have h0 : MeromorphicOn.divisor (fun z ↦ P.eval z) (closedBall c r) u = 0 := by
      rw [MeromorphicOn.divisor_def]
      exact ite_eq_right_iff.mpr fun h ↦ (hmem h.2).elim
    simp [hmem, h0]

/-- Jensen's inequality bound on `zeroCountIn P (closedBall c r)` for `P ≠ 0`. -/
theorem zeroCountIn_closedBall_le_of_bound {P : ℂ[X]} (hP : P ≠ 0) {c : ℂ} {r R B : ℝ}
    (hr : 0 < r) (hrR : r < R) (hB : 1 ≤ B) (hc0 : P.eval c ≠ 0)
    (hbound : ∀ z ∈ closedBall c R, ‖P.eval z‖ ≤ B) :
    (zeroCountIn P (closedBall c r) : ℝ) ≤ Real.log (B / ‖P.eval c‖) / Real.log (R / r) := by
  have hR0 : 0 < R := hr.trans hrR
  have han : AnalyticOnNhd ℂ (fun z ↦ P.eval z) (closedBall c |R|) :=
    (AnalyticOnNhd.eval_polynomial P).mono (subset_univ _)
  have hjensen := han.sum_divisor_le (r := r) (R := R) (M := B)
    (abs_pos.mpr hr.ne') (by rw [abs_of_pos hr, abs_of_pos hR0]; exact hrR) hB hc0
    (fun z hz ↦ hbound z (by rw [abs_of_pos hR0] at hz; exact sphere_subset_closedBall hz))
  rw [abs_of_pos hr] at hjensen
  have hcast : ((∑ᶠ u, MeromorphicOn.divisor (fun z ↦ P.eval z) (closedBall c r) u : ℤ) : ℝ) =
      ∑ᶠ u, (MeromorphicOn.divisor (fun z ↦ P.eval z) (closedBall c r) u : ℝ) :=
    map_finsum (Int.castRingHom ℝ)
      ((MeromorphicOn.divisor (fun z ↦ P.eval z) (closedBall c r)).finiteSupport
        (isCompact_closedBall c r))
  rw [zeroCountIn_closedBall_eq_finsum_divisor hP c r, ← hcast]
  exact hjensen

end Papers.arxiv_2409_09553
