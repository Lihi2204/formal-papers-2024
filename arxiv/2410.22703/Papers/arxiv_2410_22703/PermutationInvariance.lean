module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22703.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Permutation Invariance of Ordered Inhomogeneous Random Networks

This module formalizes Lemma 1 (`\label{lem:perm}`) of Cirkovic, Wang, and Cline,
*"On tail inference in scale-free inhomogeneous random graphs"* (`arXiv:2410.22703`): applying a
uniformly random node permutation to the ordered Norros-Reittu or Chung-Lu inhomogeneous random
network recovers the adjacency-matrix law of the corresponding unordered model.

## Main declarations

* `Papers.«arxiv-2410.22703».permuteAdj`, `Papers.«arxiv-2410.22703».permuteWeights`:
  action of a vertex permutation `σ : Equiv.Perm (Fin n)` on symmetric upper-triangular adjacency
  matrices and weight vectors.
* `Papers.«arxiv-2410.22703».norrosReittuAdjMeasure_map_permuteAdj`,
  `Papers.«arxiv-2410.22703».chungLuAdjMeasure_map_permuteAdj`: conditional permutation covariance
  of the ordered Norros-Reittu and Chung-Lu adjacency laws.
* `Papers.«arxiv-2410.22703».uniformPermMeasure`,
  `Papers.«arxiv-2410.22703».uniformPerm_decreasingOrderStat_hasLaw`: uniform random permutation
  of the decreasing order statistics of an i.i.d. atomless sample recovers the i.i.d. product law.
* `Papers.«arxiv-2410.22703».lem_perm_norrosReittu`, `Papers.«arxiv-2410.22703».lem_perm_chungLu`:
  Lemma 1 (`\label{lem:perm}`) for the Norros-Reittu and Chung-Lu random network models.

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Section 2.1 Lemma 1 `\label{lem:perm}`, lines 100–103, and Section 6.1 `\label{sec:perm}`,
lines 366–389).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_22703

/-- Discrete `MeasurableSpace` instance on the finite symmetric group `Equiv.Perm (Fin n)`. -/
scoped instance instMeasurableSpacePermFin (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Proof that `instMeasurableSpacePermFin` is discrete. -/
scoped instance instDiscreteMeasurableSpacePermFin (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) :=
  ⟨fun _ ↦ trivial⟩

/-! ### 1. Permutation Action on Adjacency Matrices and Weights -/

section PermutationAction

/-- Action of a vertex permutation `σ : Equiv.Perm (Fin n)` on a symmetric upper-triangular
adjacency configuration `a : UpperTriIdx n → ℕ`, sending `{i, j}` to `a_{σ(i), σ(j)}`. -/
@[expose] def permuteAdj (n : ℕ) (σ : Equiv.Perm (Fin n)) (a : UpperTriIdx n → ℕ) :
    UpperTriIdx n → ℕ :=
  fun e ↦ a (upperTriPair n (σ e.1.1) (σ e.1.2))

/-- Function-level unfolding of `permuteAdj`. -/
theorem permuteAdj_def (n : ℕ) (σ : Equiv.Perm (Fin n)) (a : UpperTriIdx n → ℕ) :
    permuteAdj n σ a = fun e ↦ a (upperTriPair n (σ e.1.1) (σ e.1.2)) :=
  rfl

/-- Pointwise evaluation of `permuteAdj`. -/
@[simp, grind =]
theorem permuteAdj_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (a : UpperTriIdx n → ℕ)
    (e : UpperTriIdx n) :
    permuteAdj n σ a e = a (upperTriPair n (σ e.1.1) (σ e.1.2)) :=
  rfl

/-- Action of a vertex permutation `σ : Equiv.Perm (Fin n)` on a weight vector `w : Fin n → ℝ`. -/
@[expose] def permuteWeights (n : ℕ) (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ w (σ i)

/-- Function-level unfolding of `permuteWeights`. -/
theorem permuteWeights_def (n : ℕ) (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) :
    permuteWeights n σ w = fun i ↦ w (σ i) :=
  rfl

/-- Pointwise evaluation of `permuteWeights`. -/
@[simp, grind =]
theorem permuteWeights_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) (i : Fin n) :
    permuteWeights n σ w i = w (σ i) :=
  rfl

/-- Measurability of `permuteAdj n σ`. -/
@[fun_prop]
theorem measurable_permuteAdj (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Measurable (permuteAdj n σ) :=
  Measurable.of_eval fun e ↦ measurable_pi_apply (upperTriPair n (σ e.1.1) (σ e.1.2))

/-- Measurability of `permuteWeights n σ`. -/
@[fun_prop]
theorem measurable_permuteWeights (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Measurable (permuteWeights n σ) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)

/-- Total node weight is invariant under vertex permutation. -/
theorem totalWeight_permuteWeights (n : ℕ) (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) :
    totalWeight n (permuteWeights n σ w) = totalWeight n w := by
  simp only [totalWeight_apply, permuteWeights_apply]
  exact Equiv.sum_comp σ w

/-- Permuting weights by `σ` and `σ⁻¹` cancels. -/
theorem permuteWeights_symm_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) :
    permuteWeights n σ (permuteWeights n σ⁻¹ w) = w := by
  ext i
  simp

/-- Permuting weights by `σ⁻¹` and `σ` cancels. -/
theorem permuteWeights_apply_symm (n : ℕ) (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) :
    permuteWeights n σ⁻¹ (permuteWeights n σ w) = w := by
  ext i
  simp

private lemma upperTriPair_self_of_le (n : ℕ) (e : UpperTriIdx n) :
    upperTriPair n e.1.1 e.1.2 = e := by
  ext <;> simp [min_eq_left e.2, max_eq_right e.2]

private lemma upperTriPair_map_upperTriPair (n : ℕ) (f : Fin n → Fin n) (i j : Fin n) :
    upperTriPair n (f (upperTriPair n i j).1.1) (f (upperTriPair n i j).1.2) =
      upperTriPair n (f i) (f j) := by
  rcases le_total i j with hij | hji
  · simp [min_eq_left hij, max_eq_right hij]
  · simp only [upperTriPair_apply, min_eq_right hji, max_eq_left hji]
    exact upperTriPair_comm n (f j) (f i)

/-- Equivalence on `UpperTriIdx n` induced by a vertex permutation `σ : Equiv.Perm (Fin n)`. -/
private def permUpperTri (n : ℕ) (σ : Equiv.Perm (Fin n)) : UpperTriIdx n ≃ UpperTriIdx n where
  toFun e := upperTriPair n (σ e.1.1) (σ e.1.2)
  invFun e := upperTriPair n (σ⁻¹ e.1.1) (σ⁻¹ e.1.2)
  left_inv e := by
    simp only [upperTriPair_map_upperTriPair, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact upperTriPair_self_of_le n e
  right_inv e := by
    simp only [upperTriPair_map_upperTriPair, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact upperTriPair_self_of_le n e

private lemma measure_pi_map_permuteAdj (n : ℕ) (σ : Equiv.Perm (Fin n))
    (ν : UpperTriIdx n → Measure ℕ) [∀ e, SigmaFinite (ν e)] :
    (Measure.pi ν).map (permuteAdj n σ) = Measure.pi fun e ↦ ν (permUpperTri n σ e) := by
  have hmp := measurePreserving_piCongrLeft (fun e : UpperTriIdx n ↦ ν (permUpperTri n σ e))
    (permUpperTri n σ).symm
  have hpi : (Measure.pi fun e' : UpperTriIdx n ↦
      ν (permUpperTri n σ ((permUpperTri n σ).symm e'))) = Measure.pi ν := by
    congr 1; ext e'; simp
  have hcoe : (MeasurableEquiv.piCongrLeft (fun _ : UpperTriIdx n ↦ ℕ)
      (permUpperTri n σ).symm : (UpperTriIdx n → ℕ) → UpperTriIdx n → ℕ) = permuteAdj n σ := by
    ext a e
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, permUpperTri]
  rw [← hpi, ← hcoe]
  exact hmp.map_eq

end PermutationAction

/-! ### 2. Conditional Permutation Covariance of Adjacency Measures -/

section ConditionalCovariance

private lemma norrosReittuRate_permUpperTri (n : ℕ) (σ : Equiv.Perm (Fin n))
    (w : Fin n → ℝ) (e : UpperTriIdx n) :
    norrosReittuRate n w (permUpperTri n σ e) =
      unorderedNorrosReittuRate n (fun i ↦ decreasingOrderStat n w (σ i)) e := by
  have hsum : totalWeight n (fun i ↦ decreasingOrderStat n w (σ i)) = totalWeight n w := by
    calc
      totalWeight n (fun i ↦ decreasingOrderStat n w (σ i)) =
          ∑ i : Fin n, decreasingOrderStat n w i := Equiv.sum_comp σ (decreasingOrderStat n w)
      _ = totalWeight n w := sum_decreasingOrderStat_eq_totalWeight n w
  change (if 0 < totalWeight n w then
      decreasingOrderStat n w (permUpperTri n σ e).1.1 *
        decreasingOrderStat n w (permUpperTri n σ e).1.2 / totalWeight n w
    else 0) =
    if 0 < totalWeight n (fun i ↦ decreasingOrderStat n w (σ i)) then
      decreasingOrderStat n w (σ e.1.1) * decreasingOrderStat n w (σ e.1.2) /
        totalWeight n (fun i ↦ decreasingOrderStat n w (σ i))
    else 0
  rw [hsum]
  split_ifs with hpos
  · rcases le_total (σ e.1.1) (σ e.1.2) with hle | hge
    · have hp1 : (permUpperTri n σ e).1.1 = σ e.1.1 := by
        change (upperTriPair n (σ e.1.1) (σ e.1.2)).1.1 = σ e.1.1
        simp [min_eq_left hle]
      have hp2 : (permUpperTri n σ e).1.2 = σ e.1.2 := by
        change (upperTriPair n (σ e.1.1) (σ e.1.2)).1.2 = σ e.1.2
        simp [max_eq_right hle]
      rw [hp1, hp2]
    · have hp1 : (permUpperTri n σ e).1.1 = σ e.1.2 := by
        change (upperTriPair n (σ e.1.1) (σ e.1.2)).1.1 = σ e.1.2
        simp [min_eq_right hge]
      have hp2 : (permUpperTri n σ e).1.2 = σ e.1.1 := by
        change (upperTriPair n (σ e.1.1) (σ e.1.2)).1.2 = σ e.1.1
        simp [max_eq_left hge]
      rw [hp1, hp2]
      ring
  · rfl

/-- Applying a vertex permutation `σ` to the ordered Norros-Reittu adjacency measure given weights
`w` yields the unordered Norros-Reittu adjacency measure with permuted order-statistic weights
`i ↦ W_{(σ(i))}(n)`. -/
theorem norrosReittuAdjMeasure_map_permuteAdj (n : ℕ) (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (norrosReittuAdjMeasure n w).map (permuteAdj n σ) =
      unorderedNorrosReittuAdjMeasure n (fun i ↦ decreasingOrderStat n w (σ i)) := by
  change (Measure.pi fun e : UpperTriIdx n ↦
      ProbabilityTheory.poissonMeasure (Real.toNNReal (norrosReittuRate n w e))).map
      (permuteAdj n σ) =
    Measure.pi fun e : UpperTriIdx n ↦
      ProbabilityTheory.poissonMeasure
        (Real.toNNReal (unorderedNorrosReittuRate n (fun i ↦ decreasingOrderStat n w (σ i)) e))
  rw [measure_pi_map_permuteAdj]
  congr 1; ext e
  rw [norrosReittuRate_permUpperTri]

/-- Applying a vertex permutation `σ` to the ordered Chung-Lu adjacency measure given weights `w`
yields the unordered Chung-Lu adjacency measure with permuted order-statistic weights
`i ↦ W_{(σ(i))}(n)`. -/
theorem chungLuAdjMeasure_map_permuteAdj (n : ℕ) (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (chungLuAdjMeasure n w).map (permuteAdj n σ) =
      unorderedChungLuAdjMeasure n (fun i ↦ decreasingOrderStat n w (σ i)) := by
  change (Measure.pi fun e : UpperTriIdx n ↦
      ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (chungLuProb n w e)).map
      (permuteAdj n σ) =
    Measure.pi fun e : UpperTriIdx n ↦
      ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ)
        (unorderedChungLuProb n (fun i ↦ decreasingOrderStat n w (σ i)) e)
  rw [measure_pi_map_permuteAdj]
  congr 1; ext e
  have hprob : chungLuProb n w (permUpperTri n σ e) =
      unorderedChungLuProb n (fun i ↦ decreasingOrderStat n w (σ i)) e := by
    ext
    change max 0 (min (norrosReittuRate n w (permUpperTri n σ e)) 1) =
      max 0 (min (unorderedNorrosReittuRate n (fun i ↦ decreasingOrderStat n w (σ i)) e) 1)
    rw [norrosReittuRate_permUpperTri]
  rw [hprob]

end ConditionalCovariance

/-! ### 3. Uniform Random Permutation Recovery of I.I.D. Weights -/

section UniformPermutation

/-- Uniform probability measure on the symmetric group `Equiv.Perm (Fin n)`. -/
@[expose] noncomputable def uniformPermMeasure (n : ℕ) : Measure (Equiv.Perm (Fin n)) :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ • Measure.count

/-- Function-level unfolding of `uniformPermMeasure`. -/
theorem uniformPermMeasure_def (n : ℕ) :
    uniformPermMeasure n = (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ • Measure.count :=
  rfl

instance instIsProbabilityMeasureUniformPerm (n : ℕ) :
    IsProbabilityMeasure (uniformPermMeasure n) where
  measure_univ := by
    have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [uniformPermMeasure, ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _)]

private lemma measurableSet_strictAnti_fin (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | StrictAnti y} := by
  have heq : {y : Fin n → ℝ | StrictAnti y} =
      (fun y : Fin n → ℝ ↦ fun i : Fin n ↦ y i.rev) ⁻¹' {x : Fin n → ℝ | StrictMono x} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, StrictMono, StrictAnti]
    refine ⟨fun h a b hab ↦ h (Fin.rev_lt_rev.mpr hab), fun h a b hab ↦ ?_⟩
    have hrev : b.rev < a.rev := Fin.rev_lt_rev.mpr hab
    simpa using h hrev
  rw [heq]
  exact TauCeti.measurableSet_setOf_strictMono.preimage
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.rev)

private lemma map_decreasingOrderStat_pi (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (Measure.pi fun _ : Fin n ↦ μ).map (decreasingOrderStat n) =
      (n.factorial : ℝ≥0∞) • (Measure.pi fun _ : Fin n ↦ μ).restrict {y | StrictAnti y} := by
  let revEquiv : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm
  have hrev_coe : (revEquiv : (Fin n → ℝ) → Fin n → ℝ) = fun y i ↦ y i.rev := by
    ext y i
    have hi : revEquiv y (Fin.revPerm i.rev) = y i.rev :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) Fin.revPerm y i.rev
    simpa [Fin.revPerm_apply, Fin.rev_rev] using hi
  have hrev_mp : MeasurePreserving revEquiv
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) Fin.revPerm
  have hcomp : decreasingOrderStat n =
      (revEquiv : (Fin n → ℝ) → Fin n → ℝ) ∘ (fun w i ↦ TauCeti.orderStatistic i w) := by
    ext w i
    rw [Function.comp_apply, hrev_coe, decreasingOrderStat_apply]
  have hmeas_inc : Measurable (fun w : Fin n → ℝ ↦ fun i : Fin n ↦ TauCeti.orderStatistic i w) :=
    Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i
  have hres : ((Measure.pi fun _ : Fin n ↦ μ).restrict {x | StrictMono x}).map revEquiv =
      (Measure.pi fun _ : Fin n ↦ μ).restrict {y | StrictAnti y} := by
    have hpre : (revEquiv : (Fin n → ℝ) → Fin n → ℝ) ⁻¹' {y | StrictAnti y} =
        {x | StrictMono x} := by
      ext y
      rw [Set.mem_preimage, hrev_coe]
      simp only [Set.mem_ofPred_eq, StrictMono, StrictAnti]
      refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ h (Fin.rev_lt_rev.mpr hab)⟩
      have hrev : b.rev < a.rev := Fin.rev_lt_rev.mpr hab
      simpa using h hrev
    conv_rhs =>
      rw [← hrev_mp.map_eq, Measure.restrict_map revEquiv.measurable
        (measurableSet_strictAnti_fin n), hpre]
  rw [hcomp, ← Measure.map_map revEquiv.measurable hmeas_inc,
    TauCeti.Probability.map_orderStatistics_pi, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    Measure.map_smul (f := (revEquiv : (Fin n → ℝ) → Fin n → ℝ))]
  · rw [hres]
  · exact revEquiv.measurable.aemeasurable

private lemma pairwise_disjoint_antiChamber (n : ℕ) :
    Pairwise fun σ τ : Equiv.Perm (Fin n) ↦
      Disjoint ((permuteWeights n σ⁻¹) ⁻¹' {y : Fin n → ℝ | StrictAnti y})
        ((permuteWeights n τ⁻¹) ⁻¹' {y : Fin n → ℝ | StrictAnti y}) := by
  intro σ τ hστ
  refine Set.disjoint_left.mpr fun w hwσ hwτ ↦ hστ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hwσ hwτ
  have hmonoσ : StrictMono (w ∘ (σ⁻¹ * Fin.revPerm : Equiv.Perm (Fin n))) := by
    intro a b hab
    exact hwσ (Fin.rev_lt_rev.mpr hab)
  have hmonoτ : StrictMono (w ∘ (τ⁻¹ * Fin.revPerm : Equiv.Perm (Fin n))) := by
    intro a b hab
    exact hwτ (Fin.rev_lt_rev.mpr hab)
  have heq := Tuple.unique_monotone hmonoσ.monotone hmonoτ.monotone
  have hinj : Function.Injective w := hwσ.injective.of_comp_right σ⁻¹.surjective
  have hinv : σ⁻¹ = τ⁻¹ := by
    ext i
    have hi := congrFun heq i.rev
    simp only [Function.comp_apply, Equiv.Perm.coe_mul, Fin.revPerm_apply, Fin.rev_rev] at hi
    exact congrArg Fin.val (hinj hi)
  exact inv_injective hinv

/-- Applying a uniformly random permutation `σ ~ uniformPermMeasure n` to the decreasing order
statistics `W_{(1)}(n) ≥ … ≥ W_{(n)}(n)` of `n` i.i.d. draws from an atomless probability measure
`μ` recovers the i.i.d. product law `Measure.pi fun _ : Fin n ↦ μ`. -/
theorem uniformPerm_decreasingOrderStat_hasLaw (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ((uniformPermMeasure n).prod (Measure.pi fun _ : Fin n ↦ μ)).map
        (fun p : Equiv.Perm (Fin n) × (Fin n → ℝ) ↦
          fun i : Fin n ↦ decreasingOrderStat n p.2 (p.1 i)) =
      Measure.pi fun _ : Fin n ↦ μ := by
  let ρ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have : IsProbabilityMeasure ρ := Measure.pi.instIsProbabilityMeasure _
  let D : Equiv.Perm (Fin n) → Set (Fin n → ℝ) :=
    fun σ ↦ (permuteWeights n σ⁻¹) ⁻¹' {y : Fin n → ℝ | StrictAnti y}
  have hanti_meas : MeasurableSet {y : Fin n → ℝ | StrictAnti y} := measurableSet_strictAnti_fin n
  have hD_meas (σ : Equiv.Perm (Fin n)) : MeasurableSet (D σ) :=
    hanti_meas.preimage (measurable_permuteWeights n σ⁻¹)
  have hperm_mp (σ : Equiv.Perm (Fin n)) : MeasurePreserving (permuteWeights n σ) ρ ρ := by
    convert measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm using 1
    ext w i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hfact_ne_zero : (n.factorial : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfact_ne_top : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n.factorial
  have hanti_mass : ρ {y : Fin n → ℝ | StrictAnti y} = (n.factorial : ℝ≥0∞)⁻¹ := by
    have huniv : (ρ.map (decreasingOrderStat n)) Set.univ = 1 := by
      rw [Measure.map_apply (Measurable.of_eval fun i ↦ measurable_decreasingOrderStat n i)
        MeasurableSet.univ, Set.preimage_univ, measure_univ]
    rw [map_decreasingOrderStat_pi, smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at huniv
    calc
      ρ {y : Fin n → ℝ | StrictAnti y} =
          (n.factorial : ℝ≥0∞)⁻¹ * ((n.factorial : ℝ≥0∞) * ρ {y : Fin n → ℝ | StrictAnti y}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfact_ne_zero hfact_ne_top, one_mul]
      _ = (n.factorial : ℝ≥0∞)⁻¹ := by rw [huniv, mul_one]
  have hunion_mass : ρ (⋃ σ : Equiv.Perm (Fin n), D σ) = 1 := by
    rw [measure_iUnion (pairwise_disjoint_antiChamber n) hD_meas, tsum_fintype]
    have hterm (σ : Equiv.Perm (Fin n)) : ρ (D σ) = (n.factorial : ℝ≥0∞)⁻¹ := by
      rw [← (hperm_mp σ⁻¹).measure_preimage hanti_meas.nullMeasurableSet] at hanti_mass
      exact hanti_mass
    have hsum_const : ∑ _ : Equiv.Perm (Fin n), (n.factorial : ℝ≥0∞)⁻¹ =
        (n.factorial : ℝ≥0∞) * (n.factorial : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, hsum_const]
    exact ENNReal.mul_inv_cancel hfact_ne_zero hfact_ne_top
  have hae_union : ∀ᵐ w ∂ρ, w ∈ ⋃ σ : Equiv.Perm (Fin n), D σ := by
    rw [ae_iff]
    have hcompl : ρ ((⋃ σ : Equiv.Perm (Fin n), D σ)ᶜ) = 0 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.iUnion hD_meas)]
      exact hunion_mass
    exact hcompl
  have hmeas_dec : Measurable (decreasingOrderStat n) :=
    Measurable.of_eval fun i ↦ measurable_decreasingOrderStat n i
  have hmeas_comb : Measurable (fun p : Equiv.Perm (Fin n) × (Fin n → ℝ) ↦
      fun i : Fin n ↦ decreasingOrderStat n p.2 (p.1 i)) := by
    refine measurable_from_prod_countable_right fun σ ↦ ?_
    exact (measurable_permuteWeights n σ).comp hmeas_dec
  ext s hs
  rw [Measure.map_apply hmeas_comb hs, Measure.prod_apply (hmeas_comb hs)]
  have hunif_lint (f : Equiv.Perm (Fin n) → ℝ≥0∞) :
      ∫⁻ σ, f σ ∂uniformPermMeasure n =
        (n.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin n), f σ := by
    rw [uniformPermMeasure_def, lintegral_smul_measure, lintegral_fintype, hcard]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Measure.count_singleton, mul_one]
  rw [hunif_lint]
  have hterm (σ : Equiv.Perm (Fin n)) :
      ρ (Prod.mk σ ⁻¹' ((fun p : Equiv.Perm (Fin n) × (Fin n → ℝ) ↦
        fun i : Fin n ↦ decreasingOrderStat n p.2 (p.1 i)) ⁻¹' s)) =
      (n.factorial : ℝ≥0∞) * ρ (D σ ∩ s) := by
    have hpre : Prod.mk σ ⁻¹' ((fun p : Equiv.Perm (Fin n) × (Fin n → ℝ) ↦
        fun i : Fin n ↦ decreasingOrderStat n p.2 (p.1 i)) ⁻¹' s) =
        (decreasingOrderStat n) ⁻¹' ((permuteWeights n σ) ⁻¹' s) := rfl
    rw [hpre, ← Measure.map_apply hmeas_dec ((measurable_permuteWeights n σ) hs),
      map_decreasingOrderStat_pi, smul_apply,
      Measure.restrict_apply ((measurable_permuteWeights n σ) hs), smul_eq_mul]
    congr 1
    have hset : (permuteWeights n σ) ⁻¹' s ∩ {y : Fin n → ℝ | StrictAnti y} =
        (permuteWeights n σ) ⁻¹' (D σ ∩ s) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, D,
        permuteWeights_apply_symm]
      exact and_comm
    rw [hset, (hperm_mp σ).measure_preimage ((hD_meas σ).inter hs).nullMeasurableSet]
  have hsum_eq :
      ∑ σ : Equiv.Perm (Fin n), ρ (Prod.mk σ ⁻¹' ((fun p : Equiv.Perm (Fin n) × (Fin n → ℝ) ↦
        fun i : Fin n ↦ decreasingOrderStat n p.2 (p.1 i)) ⁻¹' s)) =
      ∑ σ : Equiv.Perm (Fin n), (n.factorial : ℝ≥0∞) * ρ (D σ ∩ s) :=
    Finset.sum_congr rfl fun σ _ ↦ hterm σ
  rw [hsum_eq, ← Finset.mul_sum]
  have hsum_union : ∑ σ : Equiv.Perm (Fin n), ρ (D σ ∩ s) = ρ s := by
    have hdisj_s : Pairwise fun σ τ : Equiv.Perm (Fin n) ↦ Disjoint (D σ ∩ s) (D τ ∩ s) :=
      fun σ τ hστ ↦ ((pairwise_disjoint_antiChamber n) hστ).mono Set.inter_subset_left
        Set.inter_subset_left
    have hunion_s : (⋃ σ : Equiv.Perm (Fin n), D σ ∩ s) = (⋃ σ : Equiv.Perm (Fin n), D σ) ∩ s := by
      ext w; simp
    rw [← tsum_fintype (L := SummationFilter.unconditional _),
      ← measure_iUnion hdisj_s fun σ ↦ (hD_meas σ).inter hs, hunion_s]
    exact Measure.measure_inter_eq_of_ae hae_union
  rw [hsum_union, ← mul_assoc, ENNReal.inv_mul_cancel hfact_ne_zero hfact_ne_top, one_mul]

end UniformPermutation

/-! ### 4. Main Permutation Invariance Lemma (Lemma 1) -/

section MainLemma

private lemma lem_perm_kernel (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (κ_ord κ_unord : ProbabilityTheory.Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ))
    [ProbabilityTheory.IsMarkovKernel κ_ord] [ProbabilityTheory.IsMarkovKernel κ_unord]
    (hcov : ∀ (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
      (κ_ord w).map (permuteAdj n σ) = κ_unord (fun i ↦ decreasingOrderStat n w (σ i))) :
    ((uniformPermMeasure n).prod
        ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ_ord)).map
        (fun p : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
          permuteAdj n p.1 p.2.2) =
      (((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ_unord)).map Prod.snd := by
  let ρ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have : IsProbabilityMeasure ρ := Measure.pi.instIsProbabilityMeasure _
  have hmeas_act : Measurable (fun p : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
      permuteAdj n p.1 p.2.2) := by
    refine measurable_from_prod_countable_right fun σ ↦ ?_
    exact (measurable_permuteAdj n σ).comp measurable_snd
  have hmeas_perm_w : Measurable (fun p : Equiv.Perm (Fin n) × (Fin n → ℝ) ↦
      fun i : Fin n ↦ decreasingOrderStat n p.2 (p.1 i)) := by
    refine measurable_from_prod_countable_right fun σ ↦ ?_
    exact (measurable_permuteWeights n σ).comp
      (Measurable.of_eval fun i ↦ measurable_decreasingOrderStat n i)
  ext s hs
  rw [Measure.map_apply hmeas_act hs, Measure.prod_apply (hmeas_act hs),
    Measure.map_apply measurable_snd hs,
    Measure.compProd_apply (hs.preimage (measurable_snd (α := Fin n → ℝ)))]
  have hinner (σ : Equiv.Perm (Fin n)) :
      (ρ ⊗ₘ κ_ord) ((Prod.mk σ) ⁻¹'
        ((fun p : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
          permuteAdj n p.1 p.2.2) ⁻¹' s)) =
      ∫⁻ w : Fin n → ℝ, κ_unord (fun i ↦ decreasingOrderStat n w (σ i)) s ∂ρ := by
    have hset : MeasurableSet ((Prod.mk σ) ⁻¹'
        ((fun p : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
          permuteAdj n p.1 p.2.2) ⁻¹' s)) :=
      (hmeas_act hs).preimage measurable_prodMk_left
    rw [Measure.compProd_apply hset]
    refine lintegral_congr fun w ↦ ?_
    have hpre : (Prod.mk w) ⁻¹' ((Prod.mk σ) ⁻¹'
        ((fun p : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
          permuteAdj n p.1 p.2.2) ⁻¹' s)) = (permuteAdj n σ) ⁻¹' s := rfl
    rw [hpre, ← Measure.map_apply (measurable_permuteAdj n σ) hs, hcov w σ]
  have hl_congr :
      (∫⁻ σ, (ρ ⊗ₘ κ_ord) ((Prod.mk σ) ⁻¹'
        ((fun p : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
          permuteAdj n p.1 p.2.2) ⁻¹' s)) ∂uniformPermMeasure n) =
      ∫⁻ σ, ∫⁻ w : Fin n → ℝ,
        κ_unord (fun i ↦ decreasingOrderStat n w (σ i)) s ∂ρ ∂uniformPermMeasure n :=
    lintegral_congr hinner
  rw [hl_congr, ← lintegral_prod (fun p : Equiv.Perm (Fin n) × (Fin n → ℝ) ↦
      κ_unord (fun i ↦ decreasingOrderStat n p.2 (p.1 i)) s)
      ((κ_unord.measurable_coe hs).comp hmeas_perm_w).aemeasurable,
    ← lintegral_map (κ_unord.measurable_coe hs) hmeas_perm_w,
    uniformPerm_decreasingOrderStat_hasLaw n μ]
  rfl

/-- **Lemma 1** (`\label{lem:perm}`, Norros-Reittu model): applying a uniformly random node
permutation `σ ~ uniformPermMeasure n` to the ordered Norros-Reittu random graph recovers the
adjacency-matrix distribution of the unordered Norros-Reittu random graph. -/
theorem lem_perm_norrosReittu (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ((uniformPermMeasure n).prod (orderedNorrosReittuMeasure μ n)).map
        (fun p : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
          permuteAdj n p.1 p.2.2) =
      (unorderedNorrosReittuMeasure μ n).map Prod.snd :=
  lem_perm_kernel n μ (norrosReittuKernel n) (unorderedNorrosReittuKernel n)
    (norrosReittuAdjMeasure_map_permuteAdj n)

/-- **Lemma 1** (`\label{lem:perm}`, Chung-Lu model): applying a uniformly random node permutation
`σ ~ uniformPermMeasure n` to the ordered Chung-Lu random graph recovers the adjacency-matrix
distribution of the unordered Chung-Lu random graph. -/
theorem lem_perm_chungLu (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ((uniformPermMeasure n).prod (orderedChungLuMeasure μ n)).map
        (fun p : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
          permuteAdj n p.1 p.2.2) =
      (unorderedChungLuMeasure μ n).map Prod.snd :=
  lem_perm_kernel n μ (chungLuKernel n) (unorderedChungLuKernel n)
    (chungLuAdjMeasure_map_permuteAdj n)

end MainLemma

end Papers.arxiv_2410_22703
