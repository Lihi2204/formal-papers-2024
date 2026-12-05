/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18153.FivePointExample

import Mathlib.Tactic.FinCases

/-!
# Four-Element Partial-Symmetry Counterexample and Dynamics

Formalizes the $4$-point rank matrix `\ref{R2}` and partial-symmetry invariant distribution
dynamics of Section 5.1 under standard Lean axioms:

1. **Rank matrix `\ref{R2}` and realization (`FourPointVertex`, `fourPointRankR2`,
   `fourPointDistR2`)**:
   Verifies pairwise distinct distances and feasibility of the $4 \times 4$ rank matrix
   `\ref{R2}` via an explicit $[1, 2]$-metric realization `FourPointVertex`.
2. **Exact `(1/6, 1/6, 2/6, 2/6)` stationary distribution (`fourPointInvProb`, `fourPointInvK`)**:
   Computes the exact $\pi_{1,2}$-transition matrix `fourPointInvK` and proves invariance of
   `fourPointInvProb` with weights `(1/6, 1/6, 2/6, 2/6)` under both $\pi_{1,2}$ and
   $\pi_{2,2}$.
3. **Partial-symmetry 1D dynamics (`fourPointSymProb`, `fourPointUpdateOneTwo`,
   `fourPointUpdateTwoTwo`)**:
   Derives the exact 1D update maps along the symmetric slice
   `fourPointSymProb p = (p, p, 1/2 - p, 1/2 - p)`, and proves instability of $\pi_{1,2}$
   iterates (`tendsto_iterate_fourPoint_one_two_left`, `tendsto_iterate_fourPoint_one_two_right`)
   versus convergence of $\pi_{2,2}$ iterates (`tendsto_iterate_fourPoint_two_two`).

## Main declarations

* `Papers.arxiv_2403_18153.FourPointVertex`, `Papers.arxiv_2403_18153.fourPointRankR2`,
  `Papers.arxiv_2403_18153.fourPointDistR2`,
  `Papers.arxiv_2403_18153.hasDistinctPairwiseDist_fourPoint`,
  `Papers.arxiv_2403_18153.rankMatrixOfSpace_fourPoint`,
  `Papers.arxiv_2403_18153.isFeasibleRankMatrix_fourPoint`: $4$-point rank matrix `\ref{R2}` and
  realizing metric space.
* `Papers.arxiv_2403_18153.fourPointInvProb`, `Papers.arxiv_2403_18153.fourPointInvK`,
  `Papers.arxiv_2403_18153.nearestKernel_fourPointInvProb_one_two`,
  `Papers.arxiv_2403_18153.nearestStationary_fourPointInvProb_one_two`,
  `Papers.arxiv_2403_18153.nearestStationary_fourPointInvProb_two_two`: exact `(1/6, 1/6, 2/6,
  2/6)` invariant distribution and transition matrix `K`.
* `Papers.arxiv_2403_18153.fourPointSymProb`,
  `Papers.arxiv_2403_18153.nearestStationary_fourPointSymProb_one_two`,
  `Papers.arxiv_2403_18153.nearestStationary_fourPointSymProb_two_two`,
  `Papers.arxiv_2403_18153.tendsto_iterate_fourPoint_one_two_left`,
  `Papers.arxiv_2403_18153.tendsto_iterate_fourPoint_one_two_right`,
  `Papers.arxiv_2403_18153.tendsto_iterate_fourPoint_two_two`: partial-symmetry 1D dynamics,
  $\pi_{1,2}$ instability, and $\pi_{2,2}$ convergence.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 5.1
  (`\label{sec:non-uniform}`, lines 623–672), eq. `\ref{R2}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory Finset
open scoped ENNReal NNReal ProbabilityTheory

section FourPointExample

/-- $4 \times 4$ rank matrix `R` from eq. `\ref{R2}` (`mappings_long.tex`). -/
@[expose] def fourPointRankR2 : Fin 4 → Fin 4 → ℕ :=
  ![![1, 2, 4, 3],
    ![2, 1, 3, 4],
    ![4, 2, 1, 3],
    ![2, 4, 3, 1]]

/-- Definitional unfolding of `fourPointRankR2`. -/
theorem fourPointRankR2_def :
    fourPointRankR2 =
      ![![1, 2, 4, 3], ![2, 1, 3, 4], ![4, 2, 1, 3], ![2, 4, 3, 1]] := rfl

/-- Integer-scaled $4 \times 4$ distance matrix `10 * D` realizing `fourPointRankR2`. -/
@[expose] def fourPointIntDistR2 : Fin 4 → Fin 4 → ℕ :=
  ![![0, 10, 14, 12],
    ![10, 0, 11, 15],
    ![14, 11, 0, 13],
    ![12, 15, 13, 0]]

/-- Rational distance matrix on `Fin 4` realizing `fourPointRankR2`. -/
@[expose] def fourPointDistR2 (i j : Fin 4) : ℝ := (fourPointIntDistR2 i j : ℝ) / 10

/-- Definitional unfolding of `fourPointDistR2`. -/
theorem fourPointDistR2_def (i j : Fin 4) :
    fourPointDistR2 i j = (fourPointIntDistR2 i j : ℝ) / 10 := rfl

private lemma fourPointIntDistR2_diag (i : Fin 4) : fourPointIntDistR2 i i = 0 := by
  fin_cases i <;> decide

private lemma fourPointIntDistR2_symm (i j : Fin 4) :
    fourPointIntDistR2 i j = fourPointIntDistR2 j i := by
  fin_cases i <;> fin_cases j <;> decide

private lemma fourPointIntDistR2_bound (i j : Fin 4) (hij : i ≠ j) :
    10 ≤ fourPointIntDistR2 i j ∧ fourPointIntDistR2 i j ≤ 20 := by
  revert hij; fin_cases i <;> fin_cases j <;> decide

private lemma fourPointIntDistR2_distinct (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬(a = c ∧ b = d ∨ a = d ∧ b = c)) :
    fourPointIntDistR2 a b ≠ fourPointIntDistR2 c d := by
  revert hab hcd hne
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- Diagonal entries of `fourPointDistR2` vanish. -/
theorem fourPointDistR2_diag (i : Fin 4) : fourPointDistR2 i i = 0 := by
  simp [fourPointDistR2_def, fourPointIntDistR2_diag i]

/-- Symmetry of `fourPointDistR2`. -/
theorem fourPointDistR2_symm (i j : Fin 4) : fourPointDistR2 i j = fourPointDistR2 j i := by
  simp [fourPointDistR2_def, fourPointIntDistR2_symm i j]

/-- Off-diagonal entries of `fourPointDistR2` lie in `[1, 2]`. -/
theorem fourPointDistR2_bound (i j : Fin 4) (hij : i ≠ j) :
    1 ≤ fourPointDistR2 i j ∧ fourPointDistR2 i j ≤ 2 := by
  have h := fourPointIntDistR2_bound i j hij
  have h1 : (10 : ℝ) ≤ (fourPointIntDistR2 i j : ℝ) := by exact_mod_cast h.1
  have h2 : (fourPointIntDistR2 i j : ℝ) ≤ 20 := by exact_mod_cast h.2
  rw [fourPointDistR2_def]; exact ⟨by linarith, by linarith⟩

/-- Four-element finite metric space vertex type realizing `fourPointRankR2`. -/
@[ext]
structure FourPointVertex where
  /-- Underlying `Fin 4` index. -/
  val : Fin 4

instance : Fintype FourPointVertex :=
  Fintype.ofEquiv (Fin 4)
    ⟨FourPointVertex.mk, FourPointVertex.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

instance : DecidableEq FourPointVertex :=
  fun a b ↦ decidable_of_iff (a.val = b.val) FourPointVertex.ext_iff.symm

instance : Nonempty FourPointVertex := ⟨{ val := 0 }⟩

instance : MetricSpace FourPointVertex :=
  metricSpaceOfBoundedMatrix (fun i j ↦ fourPointDistR2 i.val j.val)
    (fun i ↦ fourPointDistR2_diag i.val) (fun i j ↦ fourPointDistR2_symm i.val j.val)
    (fun i j hij ↦ fourPointDistR2_bound i.val j.val (mt (congrArg FourPointVertex.mk) hij))

/-- Distance on `FourPointVertex` agrees with `fourPointDistR2`. -/
@[simp]
theorem fourPointVertex_dist (i j : FourPointVertex) :
    dist i j = fourPointDistR2 i.val j.val := rfl

/-- Cardinality of `FourPointVertex` equals `4`. -/
@[simp]
theorem card_fourPointVertex : Fintype.card FourPointVertex = 4 := by
  rw [Fintype.card_congr ⟨FourPointVertex.val, FourPointVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩,
    Fintype.card_fin]

instance : DiscreteTopology FourPointVertex :=
  discreteTopology_iff_isOpen_singleton.mpr fun x ↦
    Metric.isOpen_iff.mpr fun y hy ↦ ⟨1 / 2, by norm_num, fun z hz ↦ by
      rw [Set.mem_singleton_iff] at hy ⊢; subst hy
      by_contra hne
      have h1 : (1 : ℝ) ≤ dist z y :=
        (fourPointDistR2_bound z.val y.val (mt (congrArg FourPointVertex.mk) hne)).1
      rw [Metric.mem_ball] at hz; linarith⟩

instance : MeasurableSpace FourPointVertex := ⊤

instance : DiscreteMeasurableSpace FourPointVertex := ⟨fun _ ↦ trivial⟩

instance : BorelSpace FourPointVertex := ⟨borel_eq_top_of_discrete.symm⟩

/-- All `6` unordered pairwise distances of `FourPointVertex` are strictly distinct. -/
theorem hasDistinctPairwiseDist_fourPoint : HasDistinctPairwiseDist FourPointVertex := by
  rw [hasDistinctPairwiseDist_iff]
  intro a b c d hab hcd hne heq
  have hne' : ¬(a.val = c.val ∧ b.val = d.val ∨ a.val = d.val ∧ b.val = c.val) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hne (Or.inl ⟨FourPointVertex.ext h1, FourPointVertex.ext h2⟩)
    · exact hne (Or.inr ⟨FourPointVertex.ext h1, FourPointVertex.ext h2⟩)
  have hnat : fourPointIntDistR2 a.val b.val = fourPointIntDistR2 c.val d.val := by
    have hreal : (fourPointIntDistR2 a.val b.val : ℝ) / 10 =
        (fourPointIntDistR2 c.val d.val : ℝ) / 10 := by
      simpa only [fourPointVertex_dist, fourPointDistR2_def] using heq
    exact Nat.cast_injective ((div_left_inj₀ (by norm_num : (10 : ℝ) ≠ 0)).mp hreal)
  exact fourPointIntDistR2_distinct a.val b.val c.val d.val
    (mt FourPointVertex.ext hab) (mt FourPointVertex.ext hcd) hne' hnat

private lemma fourPointRankR2_eq_count (i j : Fin 4) :
    1 + #{u : Fin 4 | fourPointIntDistR2 i u < fourPointIntDistR2 i j} = fourPointRankR2 i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The distance-induced rank matrix of `FourPointVertex` equals `fourPointRankR2`. -/
theorem rankMatrixOfSpace_fourPoint (i j : FourPointVertex) :
    rankMatrixOfSpace FourPointVertex i j = fourPointRankR2 i.val j.val := by
  rw [rankMatrixOfSpace_apply]
  have heq : (Finset.univ.filter fun u : FourPointVertex ↦ dist i u < dist i j) =
      (Finset.univ.filter fun u : Fin 4 ↦
        fourPointIntDistR2 i.val u < fourPointIntDistR2 i.val j.val).map
          ⟨FourPointVertex.mk, fun _ _ h ↦ congrArg FourPointVertex.val h⟩ := by
    ext ⟨u⟩
    rw [Finset.mem_filter, Finset.mem_map]
    simp only [Finset.mem_univ, true_and,
      fourPointVertex_dist, fourPointDistR2_def, Finset.mem_filter]
    constructor
    · intro hlt
      refine ⟨u, ?_, rfl⟩
      exact_mod_cast (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10)).mp hlt
    · rintro ⟨w, hlt, hw⟩
      have hweq : w = u := congrArg FourPointVertex.val hw
      subst hweq
      exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10)).mpr (by exact_mod_cast hlt)
  rw [heq, Finset.card_map]
  exact fourPointRankR2_eq_count i.val j.val

/-- Feasibility of the rank matrix `fourPointRankR2`. -/
theorem isFeasibleRankMatrix_fourPoint :
    IsFeasibleRankMatrix (fun i j : FourPointVertex ↦ fourPointRankR2 i.val j.val) := by
  have heq : rankMatrixOfSpace FourPointVertex = fun i j : FourPointVertex ↦
      fourPointRankR2 i.val j.val := funext fun i ↦ funext fun j ↦ rankMatrixOfSpace_fourPoint i j
  rw [← heq]
  exact IsFeasibleRankMatrix.of_hasDistinctPairwiseDist hasDistinctPairwiseDist_fourPoint

/-- Symmetric weight vector `(p, p, 1/2 - p, 1/2 - p)` on `FourPointVertex`. -/
@[expose] def fourPointSymWeight (p : ℝ) (i : FourPointVertex) : ℝ :=
  if i.val.val < 2 then p else 1 / 2 - p

/-- Definitional unfolding of `fourPointSymWeight`. -/
theorem fourPointSymWeight_def (p : ℝ) (i : FourPointVertex) :
    fourPointSymWeight p i = if i.val.val < 2 then p else 1 / 2 - p := rfl

private lemma fourPointSymWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (i : FourPointVertex) : 0 ≤ fourPointSymWeight p i := by
  rcases i with ⟨v⟩; fin_cases v <;> simp [fourPointSymWeight_def] <;> linarith

private lemma sum_fourPointSymWeight (p : ℝ) :
    ∑ i : FourPointVertex, fourPointSymWeight p i = 1 := by
  have heq : ∑ i : FourPointVertex, fourPointSymWeight p i =
      ∑ v : Fin 4, fourPointSymWeight p ⟨v⟩ :=
    Fintype.sum_equiv ⟨FourPointVertex.val, FourPointVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
      _ _ fun _ ↦ rfl
  rw [heq, Fin.sum_univ_four]
  simp only [fourPointSymWeight_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

/-- Symmetric probability measure `(p, p, 1/2 - p, 1/2 - p)` on `FourPointVertex`. -/
def fourPointSymProb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    ProbabilityMeasure FourPointVertex :=
  probOfWeights (fourPointSymWeight p) (fourPointSymWeight_nonneg hp0 hp1)
    (sum_fourPointSymWeight p)

/-- Singleton real mass of `fourPointSymProb p`. -/
theorem fourPointSymProb_real_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (i : FourPointVertex) :
    (fourPointSymProb p hp0 hp1 : Measure FourPointVertex).real {i} = fourPointSymWeight p i :=
  probOfWeights_real_singleton _ _ _ i

/-- Boundary value `p = 0` equals `twoPointProb ⟨2⟩ ⟨3⟩`. -/
theorem fourPointSymProb_zero :
    fourPointSymProb 0 (le_refl 0) (by norm_num) = twoPointProb ⟨2⟩ ⟨3⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [Measure.ext_iff_singleton]
  intro ⟨v⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, fourPointSymProb_real_singleton,
    measureReal_def, coe_twoPointProb, smul_apply, add_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_add
      (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  fin_cases v <;> simp [fourPointSymWeight_def, show (⟨2⟩ : FourPointVertex) ≠ ⟨3⟩ by decide,
    show (⟨2⟩ : FourPointVertex) ≠ ⟨0⟩ by decide, show (⟨2⟩ : FourPointVertex) ≠ ⟨1⟩ by decide,
    show (⟨3⟩ : FourPointVertex) ≠ ⟨0⟩ by decide, show (⟨3⟩ : FourPointVertex) ≠ ⟨1⟩ by decide]

/-- Boundary value `p = 1/2` equals `twoPointProb ⟨0⟩ ⟨1⟩`. -/
theorem fourPointSymProb_half :
    fourPointSymProb (1 / 2) (by norm_num) (le_refl _) = twoPointProb ⟨0⟩ ⟨1⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [Measure.ext_iff_singleton]
  intro ⟨v⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, fourPointSymProb_real_singleton,
    measureReal_def, coe_twoPointProb, smul_apply, add_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_add
      (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  fin_cases v <;> simp [fourPointSymWeight_def, show (⟨0⟩ : FourPointVertex) ≠ ⟨1⟩ by decide,
    show (⟨0⟩ : FourPointVertex) ≠ ⟨2⟩ by decide, show (⟨0⟩ : FourPointVertex) ≠ ⟨3⟩ by decide,
    show (⟨1⟩ : FourPointVertex) ≠ ⟨2⟩ by decide, show (⟨1⟩ : FourPointVertex) ≠ ⟨3⟩ by decide]

/-- Invariant distribution `(1/6, 1/6, 2/6, 2/6)` on `FourPointVertex`. -/
@[expose] def fourPointInvProb : ProbabilityMeasure FourPointVertex :=
  fourPointSymProb (1 / 6) (by norm_num) (by norm_num)

/-- Definitional unfolding of `fourPointInvProb`. -/
theorem fourPointInvProb_def :
    fourPointInvProb = fourPointSymProb (1 / 6) (by norm_num) (by norm_num) := rfl

/-- Exact $\pi_{1,2}$ transition matrix `K` for `fourPointInvProb` in `mappings_long.tex` lines
643–650. -/
@[expose] def fourPointInvK : Fin 4 → Fin 4 → ℝ :=
  ![![11 / 36, 1 / 4, 1 / 9, 1 / 3],
    ![1 / 4, 11 / 36, 1 / 3, 1 / 9],
    ![1 / 36, 7 / 36, 5 / 9, 2 / 9],
    ![7 / 36, 1 / 36, 2 / 9, 5 / 9]]

/-- Definitional unfolding of `fourPointInvK`. -/
theorem fourPointInvK_def :
    fourPointInvK =
      ![![11 / 36, 1 / 4, 1 / 9, 1 / 3],
        ![1 / 4, 11 / 36, 1 / 3, 1 / 9],
        ![1 / 36, 7 / 36, 5 / 9, 2 / 9],
        ![7 / 36, 1 / 36, 2 / 9, 5 / 9]] := rfl

private lemma nearestKernel_fourPoint_one_two (θ : ProbabilityMeasure FourPointVertex)
    (i j : FourPointVertex) :
    (nearestKernel θ 1 2 i).real {j} =
      2 * (θ : Measure FourPointVertex).real {j} * (∑ u : Fin 4,
          if fourPointRankR2 i.val j.val < fourPointRankR2 i.val u then
            (θ : Measure FourPointVertex).real {⟨u⟩} else 0) +
        (θ : Measure FourPointVertex).real {j} ^ 2 := by
  rw [nearestKernel_one_two_real_singleton θ
    (fun _ _ ↦ hasDistinctPairwiseDist_fourPoint.dist_ne_of_ne i) j,
    Finset.sum_filter]
  congr 1; congr 1
  refine Fintype.sum_equiv ⟨FourPointVertex.val, FourPointVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
    _ _ fun ⟨u⟩ ↦ ?_
  simp [rankMatrixOfSpace_fourPoint]

private lemma nearestKernel_fourPoint_two_two (θ : ProbabilityMeasure FourPointVertex)
    (i j : FourPointVertex) :
    (nearestKernel θ 2 2 i).real {j} =
      2 * (θ : Measure FourPointVertex).real {j} * (∑ u : Fin 4,
          if fourPointRankR2 i.val u < fourPointRankR2 i.val j.val then
            (θ : Measure FourPointVertex).real {⟨u⟩} else 0) +
        (θ : Measure FourPointVertex).real {j} ^ 2 := by
  rw [nearestKernel_two_two_real_singleton θ
    (fun _ _ ↦ hasDistinctPairwiseDist_fourPoint.dist_ne_of_ne i) j,
    Finset.sum_filter]
  congr 1; congr 1
  refine Fintype.sum_equiv ⟨FourPointVertex.val, FourPointVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
    _ _ fun ⟨u⟩ ↦ ?_
  simp [rankMatrixOfSpace_fourPoint]

/-- Exact entrywise transition matrix `K` for `fourPointInvProb` under $\pi_{1,2}$. -/
theorem nearestKernel_fourPointInvProb_one_two (i j : FourPointVertex) :
    (nearestKernel fourPointInvProb 1 2 i).real {j} = fourPointInvK i.val j.val := by
  rw [nearestKernel_fourPoint_one_two]
  simp only [fourPointInvProb_def, fourPointSymProb_real_singleton, Fin.sum_univ_four]
  rcases i with ⟨iv⟩; rcases j with ⟨jv⟩
  fin_cases iv <;> fin_cases jv <;>
    norm_num [fourPointRankR2, fourPointSymWeight_def, fourPointInvK_def]

/-- `fourPointInvProb` is a fixed point of $\pi_{1,2}$ on `FourPointVertex`. -/
theorem nearestStationary_fourPointInvProb_one_two :
    nearestStationary fourPointInvProb 1 2 = fourPointInvProb := by
  refine eq_nearestStationary_of_balance fourPointInvProb fourPointInvProb
    (by decide) (by decide) (by decide) fun v ↦ ?_
  simp_rw [nearestKernel_fourPointInvProb_one_two]
  have heq : ∑ i : FourPointVertex,
      (fourPointInvProb : Measure FourPointVertex).real {i} * fourPointInvK i.val v.val =
      ∑ iv : Fin 4, (fourPointInvProb : Measure FourPointVertex).real {⟨iv⟩} *
        fourPointInvK iv v.val :=
    Fintype.sum_equiv ⟨FourPointVertex.val, FourPointVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
      _ _ fun _ ↦ rfl
  rw [heq, Fin.sum_univ_four]
  simp only [fourPointInvProb_def, fourPointSymProb_real_singleton, fourPointSymWeight_def,
    fourPointInvK_def]
  rcases v with ⟨vv⟩
  fin_cases vv <;> norm_num

/-- `fourPointInvProb` is also a fixed point of $\pi_{2,2}$ on `FourPointVertex`. -/
theorem nearestStationary_fourPointInvProb_two_two :
    nearestStationary fourPointInvProb 2 2 = fourPointInvProb :=
  (nearestStationary_one_two_eq_iff_two_two fourPointInvProb).mp
    nearestStationary_fourPointInvProb_one_two

/-- Exact 1D update function for $\pi_{1,2}$ on the symmetric slice `fourPointSymProb p`. -/
@[expose] def fourPointUpdateOneTwo (p : ℝ) : ℝ :=
  p * (1 + 2 * p) / (2 * (1 - 3 * p + 6 * p ^ 2))

/-- Definitional unfolding of `fourPointUpdateOneTwo`. -/
theorem fourPointUpdateOneTwo_def (p : ℝ) :
    fourPointUpdateOneTwo p = p * (1 + 2 * p) / (2 * (1 - 3 * p + 6 * p ^ 2)) := rfl

private lemma fourPoint_den_one_two_pos (p : ℝ) : 0 < 1 - 3 * p + 6 * p ^ 2 := by
  nlinarith [sq_nonneg (p - 1 / 4)]

/-- Preservation of `0 ≤ p` under `fourPointUpdateOneTwo`. -/
theorem fourPointUpdateOneTwo_nonneg {p : ℝ} (hp0 : 0 ≤ p) :
    0 ≤ fourPointUpdateOneTwo p := by
  rw [fourPointUpdateOneTwo_def]
  exact div_nonneg (mul_nonneg hp0 (by linarith)) (mul_nonneg (by norm_num)
    (fourPoint_den_one_two_pos p).le)

/-- Universal upper bound `fourPointUpdateOneTwo p ≤ 1 / 2`. -/
theorem fourPointUpdateOneTwo_le_half {p : ℝ} :
    fourPointUpdateOneTwo p ≤ 1 / 2 := by
  rw [fourPointUpdateOneTwo_def, div_le_iff₀ (mul_pos (by norm_num) (fourPoint_den_one_two_pos p))]
  nlinarith [sq_nonneg (1 - 2 * p)]

/-- Exact 1D update function for $\pi_{2,2}$ on the symmetric slice `fourPointSymProb p`. -/
@[expose] def fourPointUpdateTwoTwo (p : ℝ) : ℝ :=
  p * (3 - 2 * p) / (2 * (1 + 3 * p - 6 * p ^ 2))

/-- Definitional unfolding of `fourPointUpdateTwoTwo`. -/
theorem fourPointUpdateTwoTwo_def (p : ℝ) :
    fourPointUpdateTwoTwo p = p * (3 - 2 * p) / (2 * (1 + 3 * p - 6 * p ^ 2)) := rfl

private lemma fourPoint_den_two_two_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    1 ≤ 1 + 3 * p - 6 * p ^ 2 := by
  have h : 3 * p * (1 - 2 * p) = 3 * p - 6 * p ^ 2 := by ring
  nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * p) (by linarith : 0 ≤ 1 - 2 * p)]

/-- Preservation of `0 ≤ p` under `fourPointUpdateTwoTwo`. -/
theorem fourPointUpdateTwoTwo_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    0 ≤ fourPointUpdateTwoTwo p := by
  rw [fourPointUpdateTwoTwo_def]
  exact div_nonneg (mul_nonneg hp0 (by linarith))
    (by linarith [fourPoint_den_two_two_pos hp0 hp1])

/-- Preservation of `p ≤ 1/2` under `fourPointUpdateTwoTwo`. -/
theorem fourPointUpdateTwoTwo_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    fourPointUpdateTwoTwo p ≤ 1 / 2 := by
  have hden : 0 < 2 * (1 + 3 * p - 6 * p ^ 2) := by
    linarith [fourPoint_den_two_two_pos hp0 hp1]
  rw [fourPointUpdateTwoTwo_def, div_le_iff₀ hden]
  nlinarith [sq_nonneg (1 - 2 * p)]

/-- Exact image of `fourPointSymProb p` under `nearestStationary · 1 2`. -/
theorem nearestStationary_fourPointSymProb_one_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    nearestStationary (fourPointSymProb p hp0 hp1) 1 2 =
      fourPointSymProb (fourPointUpdateOneTwo p) (fourPointUpdateOneTwo_nonneg hp0)
        fourPointUpdateOneTwo_le_half := by
  refine eq_nearestStationary_of_balance _ _ (by decide) (by decide) (by decide) fun v ↦ ?_
  have heq : ∑ i : FourPointVertex,
      (fourPointSymProb (fourPointUpdateOneTwo p) (fourPointUpdateOneTwo_nonneg hp0)
        fourPointUpdateOneTwo_le_half : Measure FourPointVertex).real {i} *
        (nearestKernel (fourPointSymProb p hp0 hp1) 1 2 i).real {v} =
      ∑ iv : Fin 4, fourPointSymWeight (fourPointUpdateOneTwo p) ⟨iv⟩ *
        (nearestKernel (fourPointSymProb p hp0 hp1) 1 2 ⟨iv⟩).real {v} :=
    Fintype.sum_equiv ⟨FourPointVertex.val, FourPointVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
      _ _ fun ⟨iv⟩ ↦ by dsimp; rw [fourPointSymProb_real_singleton]
  rw [heq, Fin.sum_univ_four, fourPointSymProb_real_singleton]
  simp_rw [nearestKernel_fourPoint_one_two, fourPointSymProb_real_singleton, Fin.sum_univ_four]
  have hden : 1 - p * 3 + p ^ 2 * 6 ≠ 0 := by linarith [fourPoint_den_one_two_pos p]
  rcases v with ⟨vv⟩
  fin_cases vv <;>
    simp only [fourPointRankR2, fourPointSymWeight_def, fourPointUpdateOneTwo_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;> field_simp <;> ring

/-- Exact image of `fourPointSymProb p` under `nearestStationary · 2 2`. -/
theorem nearestStationary_fourPointSymProb_two_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    nearestStationary (fourPointSymProb p hp0 hp1) 2 2 =
      fourPointSymProb (fourPointUpdateTwoTwo p) (fourPointUpdateTwoTwo_nonneg hp0 hp1)
        (fourPointUpdateTwoTwo_le_half hp0 hp1) := by
  refine eq_nearestStationary_of_balance _ _ (by decide) (by decide) (by decide) fun v ↦ ?_
  have heq : ∑ i : FourPointVertex,
      (fourPointSymProb (fourPointUpdateTwoTwo p) (fourPointUpdateTwoTwo_nonneg hp0 hp1)
        (fourPointUpdateTwoTwo_le_half hp0 hp1) : Measure FourPointVertex).real {i} *
        (nearestKernel (fourPointSymProb p hp0 hp1) 2 2 i).real {v} =
      ∑ iv : Fin 4, fourPointSymWeight (fourPointUpdateTwoTwo p) ⟨iv⟩ *
        (nearestKernel (fourPointSymProb p hp0 hp1) 2 2 ⟨iv⟩).real {v} :=
    Fintype.sum_equiv ⟨FourPointVertex.val, FourPointVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
      _ _ fun ⟨iv⟩ ↦ by dsimp; rw [fourPointSymProb_real_singleton]
  rw [heq, Fin.sum_univ_four, fourPointSymProb_real_singleton]
  simp_rw [nearestKernel_fourPoint_two_two, fourPointSymProb_real_singleton, Fin.sum_univ_four]
  have hden : 1 + p * 3 - p ^ 2 * 6 ≠ 0 := by linarith [fourPoint_den_two_two_pos hp0 hp1]
  rcases v with ⟨vv⟩
  fin_cases vv <;>
    simp only [fourPointRankR2, fourPointSymWeight_def, fourPointUpdateTwoTwo_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;> field_simp <;> ring

/-- Invariance of `[0, 1/2]` under iterates of `fourPointUpdateOneTwo`. -/
theorem iterate_fourPointUpdateOneTwo_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (n : ℕ) :
    0 ≤ fourPointUpdateOneTwo^[n] p ∧ fourPointUpdateOneTwo^[n] p ≤ 1 / 2 := by
  induction n with
  | zero => exact ⟨hp0, hp1⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fourPointUpdateOneTwo_nonneg ih.1, fourPointUpdateOneTwo_le_half⟩

/-- Invariance of `[0, 1/2]` under iterates of `fourPointUpdateTwoTwo`. -/
theorem iterate_fourPointUpdateTwoTwo_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (n : ℕ) :
    0 ≤ fourPointUpdateTwoTwo^[n] p ∧ fourPointUpdateTwoTwo^[n] p ≤ 1 / 2 := by
  induction n with
  | zero => exact ⟨hp0, hp1⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fourPointUpdateTwoTwo_nonneg ih.1 ih.2, fourPointUpdateTwoTwo_le_half ih.1 ih.2⟩

/-- $n$-th iterate of `fourPointSymProb p` under `nearestStationary · 1 2`. -/
theorem iterate_nearestStationary_fourPointSymProb_one_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (n : ℕ) :
    (fun μ ↦ nearestStationary μ 1 2)^[n] (fourPointSymProb p hp0 hp1) =
      fourPointSymProb (fourPointUpdateOneTwo^[n] p)
        (iterate_fourPointUpdateOneTwo_mem hp0 hp1 n).1
        (iterate_fourPointUpdateOneTwo_mem hp0 hp1 n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, nearestStationary_fourPointSymProb_one_two]
    simp only [Function.iterate_succ_apply']

/-- $n$-th iterate of `fourPointSymProb p` under `nearestStationary · 2 2`. -/
theorem iterate_nearestStationary_fourPointSymProb_two_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (n : ℕ) :
    (fun μ ↦ nearestStationary μ 2 2)^[n] (fourPointSymProb p hp0 hp1) =
      fourPointSymProb (fourPointUpdateTwoTwo^[n] p)
        (iterate_fourPointUpdateTwoTwo_mem hp0 hp1 n).1
        (iterate_fourPointUpdateTwoTwo_mem hp0 hp1 n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, nearestStationary_fourPointSymProb_two_two]
    simp only [Function.iterate_succ_apply']

private lemma fourPoint_one_two_left_bound {p p₀ : ℝ} (hp0 : 0 ≤ p) (hp_le : p ≤ p₀)
    (hp₀ : p₀ < 1 / 6) :
    let r := (1 + 2 * p₀) / (2 * (1 - 3 * p₀ + 6 * p₀ ^ 2))
    0 ≤ fourPointUpdateOneTwo p ∧ fourPointUpdateOneTwo p ≤ r * p ∧ r < 1 := by
  intro r
  have hd : 0 < 1 - 3 * p + 6 * p ^ 2 := fourPoint_den_one_two_pos p
  have hd0 : 0 < 1 - 3 * p₀ + 6 * p₀ ^ 2 := fourPoint_den_one_two_pos p₀
  have h1 : 0 ≤ fourPointUpdateOneTwo p :=
    fourPointUpdateOneTwo_nonneg hp0
  have hr_lt : r < 1 := by
    rw [show r = (1 + 2 * p₀) / (2 * (1 - 3 * p₀ + 6 * p₀ ^ 2)) from rfl, div_lt_one (by linarith)]
    nlinarith
  have hstep : fourPointUpdateOneTwo p ≤ r * p := by
    rw [fourPointUpdateOneTwo_def]
    have hmul : (1 + 2 * p) / (2 * (1 - 3 * p + 6 * p ^ 2)) ≤ r := by
      dsimp [r]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hp_le)
        (by nlinarith : 0 ≤ 5 - 6 * p - 6 * p₀ - 12 * p * p₀)]
    calc
      p * (1 + 2 * p) / (2 * (1 - 3 * p + 6 * p ^ 2))
        = p * ((1 + 2 * p) / (2 * (1 - 3 * p + 6 * p ^ 2))) := by ring
      _ ≤ p * r := mul_le_mul_of_nonneg_left hmul hp0
      _ = r * p := mul_comm _ _
  exact ⟨h1, hstep, hr_lt⟩

/-- Instability under $\pi_{1,2}$: perturbations `1/6 + ε` with `-1/6 < ε < 0` converge to
`twoPointProb ⟨2⟩ ⟨3⟩`. -/
theorem tendsto_iterate_fourPoint_one_two_left {ε : ℝ} (hε : ε ∈ Set.Ioo (-1 / 6) 0) :
    Tendsto
      (fun n ↦ (fun μ ↦ nearestStationary μ 1 2)^[n]
        (fourPointSymProb (1 / 6 + ε) (by linarith [hε.1]) (by linarith [hε.2])))
      atTop (𝓝 (twoPointProb ⟨2⟩ ⟨3⟩)) := by
  let p₀ : ℝ := 1 / 6 + ε
  have hp0 : 0 ≤ p₀ := by dsimp only [p₀]; linarith [hε.1]
  have hp1 : p₀ ≤ 1 / 2 := by dsimp only [p₀]; linarith [hε.2]
  have hp₀_lt : p₀ < 1 / 6 := by dsimp only [p₀]; linarith [hε.2]
  let r : ℝ := (1 + 2 * p₀) / (2 * (1 - 3 * p₀ + 6 * p₀ ^ 2))
  have hd0 : 0 < 1 - 3 * p₀ + 6 * p₀ ^ 2 := fourPoint_den_one_two_pos p₀
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr1 : r < 1 := (fourPoint_one_two_left_bound hp0 le_rfl hp₀_lt).2.2
  have hiter : ∀ n : ℕ, 0 ≤ fourPointUpdateOneTwo^[n] p₀ ∧
      fourPointUpdateOneTwo^[n] p₀ ≤ r ^ n * p₀ := by
    intro n; induction n with
    | zero => simp [hp0]
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      have hle_p0 : fourPointUpdateOneTwo^[n] p₀ ≤ p₀ :=
        ih.2.trans (mul_le_of_le_one_left hp0 (pow_le_one₀ hr0 hr1.le))
      have hb := fourPoint_one_two_left_bound ih.1 hle_p0 hp₀_lt
      exact ⟨hb.1, hb.2.1.trans (mul_le_mul_of_nonneg_left ih.2 hr0)⟩
  have hlim_p : Tendsto (fun n ↦ fourPointUpdateOneTwo^[n] p₀) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hiter n).1) (fun n ↦ (hiter n).2)
      (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const p₀)
  rw [← fourPointSymProb_zero]
  rw [show fourPointSymProb (1 / 6 + ε) (by linarith [hε.1]) (by linarith [hε.2]) =
    fourPointSymProb p₀ hp0 hp1 from rfl]
  simp_rw [iterate_nearestStationary_fourPointSymProb_one_two hp0 hp1]
  refine tendsto_probabilityMeasure_of_fintype fun ⟨v⟩ ↦ ?_
  simp only [fourPointSymProb_real_singleton, fourPointSymWeight_def]
  fin_cases v
  · exact hlim_p
  · exact hlim_p
  · simpa [sub_zero] using tendsto_const_nhds.sub hlim_p
  · simpa [sub_zero] using tendsto_const_nhds.sub hlim_p

private lemma fourPoint_one_two_right_bound {p p₀ : ℝ} (hp₀ : 1 / 6 < p₀) (hp_ge : p₀ ≤ p)
    (hp1 : p ≤ 1 / 2) :
    let r := (1 - 2 * p₀) / (1 - 3 * p₀ + 6 * p₀ ^ 2)
    0 ≤ 1 / 2 - fourPointUpdateOneTwo p ∧
      1 / 2 - fourPointUpdateOneTwo p ≤ r * (1 / 2 - p) ∧ r < 1 := by
  intro r
  have hd : 0 < 1 - 3 * p + 6 * p ^ 2 := fourPoint_den_one_two_pos p
  have hd0 : 0 < 1 - 3 * p₀ + 6 * p₀ ^ 2 := fourPoint_den_one_two_pos p₀
  have h1 : 0 ≤ 1 / 2 - fourPointUpdateOneTwo p :=
    sub_nonneg.mpr fourPointUpdateOneTwo_le_half
  have hr_lt : r < 1 := by
    rw [show r = (1 - 2 * p₀) / (1 - 3 * p₀ + 6 * p₀ ^ 2) from rfl, div_lt_one hd0]
    nlinarith
  have hid : 1 / 2 - fourPointUpdateOneTwo p =
      (1 / 2 - p) * ((1 - 2 * p) / (1 - 3 * p + 6 * p ^ 2)) := by
    rw [fourPointUpdateOneTwo_def]
    have hne : 1 - p * 3 + p ^ 2 * 6 ≠ 0 := by linarith [hd]
    field_simp; ring
  have hmul : (1 - 2 * p) / (1 - 3 * p + 6 * p ^ 2) ≤ r := by
    dsimp [r]
    rw [div_le_div_iff₀ hd hd0]
    have hpos : 0 ≤ 6 * p * (1 - p₀) + 6 * p₀ * (1 - p) - 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hp_ge) hpos]
  refine ⟨h1, ?_, hr_lt⟩
  rw [hid]
  exact (mul_le_mul_of_nonneg_left hmul (sub_nonneg.mpr hp1)).trans_eq (mul_comm _ _)

/-- Instability under $\pi_{1,2}$: perturbations `1/6 + ε` with `0 < ε < 1/3` converge to
`twoPointProb ⟨0⟩ ⟨1⟩`. -/
theorem tendsto_iterate_fourPoint_one_two_right {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 3)) :
    Tendsto
      (fun n ↦ (fun μ ↦ nearestStationary μ 1 2)^[n]
        (fourPointSymProb (1 / 6 + ε) (by linarith [hε.1]) (by linarith [hε.2])))
      atTop (𝓝 (twoPointProb ⟨0⟩ ⟨1⟩)) := by
  let p₀ : ℝ := 1 / 6 + ε
  have hp0 : 0 ≤ p₀ := by dsimp only [p₀]; linarith [hε.1]
  have hp1 : p₀ ≤ 1 / 2 := by dsimp only [p₀]; linarith [hε.2]
  have hp₀_gt : 1 / 6 < p₀ := by dsimp only [p₀]; linarith [hε.1]
  let r : ℝ := (1 - 2 * p₀) / (1 - 3 * p₀ + 6 * p₀ ^ 2)
  have hd0 : 0 < 1 - 3 * p₀ + 6 * p₀ ^ 2 := fourPoint_den_one_two_pos p₀
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hd0.le
  have hr1 : r < 1 := (fourPoint_one_two_right_bound hp₀_gt le_rfl hp1).2.2
  have hiter : ∀ n : ℕ, 0 ≤ 1 / 2 - fourPointUpdateOneTwo^[n] p₀ ∧
      1 / 2 - fourPointUpdateOneTwo^[n] p₀ ≤ r ^ n * (1 / 2 - p₀) := by
    intro n; induction n with
    | zero => exact ⟨sub_nonneg.mpr hp1, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hge_p0 : p₀ ≤ fourPointUpdateOneTwo^[n] p₀ := by
        have hmul : r ^ n * (1 / 2 - p₀) ≤ 1 / 2 - p₀ :=
          mul_le_of_le_one_left (sub_nonneg.mpr hp1) (pow_le_one₀ hr0 hr1.le)
        linarith [ih.2]
      have hle_half : fourPointUpdateOneTwo^[n] p₀ ≤ 1 / 2 := by linarith [ih.1]
      have hb := fourPoint_one_two_right_bound hp₀_gt hge_p0 hle_half
      rw [pow_succ', mul_assoc]
      exact ⟨hb.1, hb.2.1.trans (mul_le_mul_of_nonneg_left ih.2 hr0)⟩
  have hlim_diff : Tendsto (fun n ↦ 1 / 2 - fourPointUpdateOneTwo^[n] p₀) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hiter n).1) (fun n ↦ (hiter n).2)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (1 / 2 - p₀))
  have hlim_p : Tendsto (fun n ↦ fourPointUpdateOneTwo^[n] p₀) atTop (𝓝 (1 / 2)) := by
    have hsub : (fun n ↦ fourPointUpdateOneTwo^[n] p₀) =
        fun n ↦ 1 / 2 - (1 / 2 - fourPointUpdateOneTwo^[n] p₀) := by ext n; ring
    rw [hsub]
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim_diff
  rw [← fourPointSymProb_half]
  rw [show fourPointSymProb (1 / 6 + ε) (by linarith [hε.1]) (by linarith [hε.2]) =
    fourPointSymProb p₀ hp0 hp1 from rfl]
  simp_rw [iterate_nearestStationary_fourPointSymProb_one_two hp0 hp1]
  refine tendsto_probabilityMeasure_of_fintype fun ⟨v⟩ ↦ ?_
  simp only [fourPointSymProb_real_singleton, fourPointSymWeight_def]
  fin_cases v
  · exact hlim_p
  · exact hlim_p
  · exact tendsto_const_nhds.sub hlim_p
  · exact tendsto_const_nhds.sub hlim_p

private lemma fourPoint_two_two_contr {m p : ℝ} (hm0 : 0 < m) (hm_p : m ≤ p)
    (hp_m : p ≤ 1 / 2 - m) (hm_sixth : m ≤ 1 / 6) :
    let r := 1 / (1 + 6 * m ^ 2)
    m ≤ fourPointUpdateTwoTwo p ∧ fourPointUpdateTwoTwo p ≤ 1 / 2 - m ∧
      |fourPointUpdateTwoTwo p - 1 / 6| ≤ r * |p - 1 / 6| ∧ 0 ≤ r ∧ r < 1 := by
  intro r
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p ≤ 1 / 2 := by linarith
  have hden1 : 1 + 6 * m ^ 2 ≤ 1 + 3 * p - 6 * p ^ 2 := by
    have hid : 1 + 3 * p - 6 * p ^ 2 = 1 + 6 * p * (1 / 2 - p) := by ring
    rw [hid]
    have hmul : m * m ≤ p * (1 / 2 - p) := by gcongr; linarith
    nlinarith
  have hgt1 : 1 ≤ 1 + 3 * p - 6 * p ^ 2 := fourPoint_den_two_two_pos hp0 hp1
  have hden_pos : 0 < 1 + 3 * p - 6 * p ^ 2 := by linarith
  have hm_den_pos : 0 < 1 + 6 * m ^ 2 := by positivity
  have hid : fourPointUpdateTwoTwo p - 1 / 6 = (p - 1 / 6) / (1 + 3 * p - 6 * p ^ 2) := by
    rw [fourPointUpdateTwoTwo_def]
    have hne : 1 + p * 3 - p ^ 2 * 6 ≠ 0 := by linarith [hden_pos]
    field_simp; ring
  have hm_le : m ≤ fourPointUpdateTwoTwo p := by
    by_cases h : p ≤ 1 / 6
    · have hdiv : (1 / 6 - p) / (1 + 3 * p - 6 * p ^ 2) ≤ 1 / 6 - p :=
        div_le_self (by linarith) hgt1
      have hdiv' : -((p - 1 / 6) / (1 + 3 * p - 6 * p ^ 2)) ≤ 1 / 6 - p := by
        rw [← neg_div, neg_sub]; exact hdiv
      linarith [hid, hdiv', hm_p]
    · have : 0 ≤ (p - 1 / 6) / (1 + 3 * p - 6 * p ^ 2) := div_nonneg (by linarith) hden_pos.le
      linarith [hid, hm_sixth]
  have hle_m : fourPointUpdateTwoTwo p ≤ 1 / 2 - m := by
    by_cases h : 1 / 6 ≤ p
    · have hdiv : (p - 1 / 6) / (1 + 3 * p - 6 * p ^ 2) ≤ p - 1 / 6 :=
        div_le_self (by linarith) hgt1
      linarith [hid, hp_m]
    · have : (p - 1 / 6) / (1 + 3 * p - 6 * p ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
      linarith [hid, hm_sixth]
  have hcontr : |fourPointUpdateTwoTwo p - 1 / 6| ≤ r * |p - 1 / 6| := by
    rw [hid, abs_div, abs_of_pos hden_pos, div_eq_inv_mul]
    have hinv : (1 + 3 * p - 6 * p ^ 2)⁻¹ ≤ r := by
      dsimp [r]; rw [one_div]; exact inv_anti₀ hm_den_pos hden1
    exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
  exact ⟨hm_le, hle_m, hcontr, by positivity, by dsimp [r]; rw [div_lt_one hm_den_pos]; nlinarith⟩

/-- Partial-symmetry stability under $\pi_{2,2}$: perturbations `1/6 + ε` with `-1/6 < ε < 1/3`
converge to `fourPointInvProb`. -/
theorem tendsto_iterate_fourPoint_two_two {ε : ℝ} (hε : ε ∈ Set.Ioo (-1 / 6) (1 / 3)) :
    Tendsto
      (fun n ↦ (fun μ ↦ nearestStationary μ 2 2)^[n]
        (fourPointSymProb (1 / 6 + ε) (by linarith [hε.1]) (by linarith [hε.2])))
      atTop (𝓝 fourPointInvProb) := by
  let p₀ : ℝ := 1 / 6 + ε
  have hp0 : 0 ≤ p₀ := by dsimp only [p₀]; linarith [hε.1]
  have hp1 : p₀ ≤ 1 / 2 := by dsimp only [p₀]; linarith [hε.2]
  let m : ℝ := min (min p₀ (1 / 2 - p₀)) (1 / 6)
  have hm0 : 0 < m :=
    lt_min (lt_min (by dsimp only [p₀]; linarith [hε.1]) (by dsimp only [p₀]; linarith [hε.2]))
      (by norm_num)
  have hm_p0 : m ≤ p₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hp0_m : p₀ ≤ 1 / 2 - m := by
    linarith [(min_le_left (min p₀ (1 / 2 - p₀)) (1 / 6)).trans (min_le_right p₀ (1 / 2 - p₀))]
  have hm_sixth : m ≤ 1 / 6 := min_le_right _ _
  let r : ℝ := 1 / (1 + 6 * m ^ 2)
  have hr0 : 0 ≤ r := (fourPoint_two_two_contr hm0 hm_p0 hp0_m hm_sixth).2.2.2.1
  have hr1 : r < 1 := (fourPoint_two_two_contr hm0 hm_p0 hp0_m hm_sixth).2.2.2.2
  have hiter : ∀ n : ℕ, m ≤ fourPointUpdateTwoTwo^[n] p₀ ∧
      fourPointUpdateTwoTwo^[n] p₀ ≤ 1 / 2 - m ∧
      |fourPointUpdateTwoTwo^[n] p₀ - 1 / 6| ≤ r ^ n * |p₀ - 1 / 6| := by
    intro n; induction n with
    | zero => exact ⟨hm_p0, hp0_m, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      have hc := fourPoint_two_two_contr hm0 ih.1 ih.2.1 hm_sixth
      exact ⟨hc.1, hc.2.1, hc.2.2.1.trans (mul_le_mul_of_nonneg_left ih.2.2 hr0)⟩
  have hlim_abs : Tendsto (fun n ↦ |fourPointUpdateTwoTwo^[n] p₀ - 1 / 6|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ (hiter n).2.2)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const |p₀ - 1 / 6|)
  have hlim_p : Tendsto (fun n ↦ fourPointUpdateTwoTwo^[n] p₀) atTop (𝓝 (1 / 6)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hlim_abs)
  rw [fourPointInvProb_def]
  rw [show fourPointSymProb (1 / 6 + ε) (by linarith [hε.1]) (by linarith [hε.2]) =
    fourPointSymProb p₀ hp0 hp1 from rfl]
  simp_rw [iterate_nearestStationary_fourPointSymProb_two_two hp0 hp1]
  refine tendsto_probabilityMeasure_of_fintype fun ⟨v⟩ ↦ ?_
  simp only [fourPointSymProb_real_singleton, fourPointSymWeight_def]
  fin_cases v
  · exact hlim_p
  · exact hlim_p
  · simpa [show (1 / 2 - 1 / 6 : ℝ) = 1 / 3 by norm_num] using tendsto_const_nhds.sub hlim_p
  · simpa [show (1 / 2 - 1 / 6 : ℝ) = 1 / 3 by norm_num] using tendsto_const_nhds.sub hlim_p

end FourPointExample

end Papers.arxiv_2403_18153
