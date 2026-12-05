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

public import Papers.arxiv_2403_18153.FiniteSpaces

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Finite-Measure Helpers and the Five-Element Counterexample

Formalizes finite-space probability measure helpers together with the $5$-point non-uniform
stationary distribution counterexample of Section 5.1 under standard Lean axioms:

1. **Finite-space probability measure helpers**:
   Constructs `probOfWeights` from nonnegative weights summing to `1` on any finite measurable
   space, characterizes its singleton masses (`probOfWeights_apply_singleton`,
   `probOfWeights_real_singleton`), proves stationarity from discrete detailed/global balance
   (`eq_nearestStationary_of_balance`), and characterizes weak convergence of probability measures
   on finite discrete spaces via singleton convergence (`tendsto_probabilityMeasure_of_fintype`).
2. **Five-element counterexample (`FivePointVertex`, `fivePointDist`, `fivePointRank`)**:
   Verifies pairwise distinct distances and the exact rank matrix `fivePointRank` for the $5$-point
   $[1, 2]$-metric space `D`, constructs an exact full-support non-uniform $\pi_{1,2}$-invariant
   probability distribution `fivePointInvProb` via the Banach contraction theorem on a closed ball
   around `fivePointX0` (with purely algebraic trilinear splitting), verifies the 3-decimal match
   to `(0.149, 0.188, 0.203, 0.298, 0.162)` and the transition matrix `K`, and proves
   `exists_nonuniform_fullSupport_invariant_fivePoint`.

## Main declarations

* `Papers.arxiv_2403_18153.probOfWeights`,
  `Papers.arxiv_2403_18153.probOfWeights_apply_singleton`,
  `Papers.arxiv_2403_18153.probOfWeights_real_singleton`,
  `Papers.arxiv_2403_18153.eq_nearestStationary_of_balance`,
  `Papers.arxiv_2403_18153.tendsto_probabilityMeasure_of_fintype`: reusable finite-space
  probability measure construction, balance-to-stationarity criterion, and weak convergence.
* `Papers.arxiv_2403_18153.FivePointVertex`, `Papers.arxiv_2403_18153.fivePointDist`,
  `Papers.arxiv_2403_18153.fivePointRank`,
  `Papers.arxiv_2403_18153.hasDistinctPairwiseDist_fivePoint`,
  `Papers.arxiv_2403_18153.rankMatrixOfSpace_fivePoint`: $5$-point metric space and rank matrix.
* `Papers.arxiv_2403_18153.fivePointInvProb`,
  `Papers.arxiv_2403_18153.exists_nonuniform_fullSupport_invariant_fivePoint`,
  `Papers.arxiv_2403_18153.fivePointInvProb_approx`,
  `Papers.arxiv_2403_18153.fivePointInvProb_kernel_approx`: exact non-uniform full-support
  $\pi_{1,2}$-invariant distribution on `FivePointVertex` and 3-decimal verification of $\theta$
  and `K`.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 5.1
  (`\label{sec:non-uniform}`, lines 576–622).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory Finset
open scoped ENNReal NNReal ProbabilityTheory

section FiniteMeasureHelpers

private lemma probOfWeights_isProb {S : Type*} [Fintype S] [MeasurableSpace S] (w : S → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hsum : ∑ s, w s = 1) :
    IsProbabilityMeasure (∑ s : S, ENNReal.ofReal (w s) • Measure.dirac s) := ⟨by
  classical
  have huniv : (∑ s : S, ENNReal.ofReal (w s) • Measure.dirac s) Set.univ =
      ∑ s : S, ENNReal.ofReal (w s) := by
    induction (Finset.univ : Finset S) using Finset.induction_on with
    | empty => simp
    | insert a t hat ih => simp [Finset.sum_insert hat, ih]
  rw [huniv, ← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hw s, hsum, ENNReal.ofReal_one]⟩

/-- Construct a `ProbabilityMeasure` on a finite measurable space from nonnegative weights
summing to `1`. -/
def probOfWeights {S : Type*} [Fintype S] [MeasurableSpace S] (w : S → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hsum : ∑ s, w s = 1) : ProbabilityMeasure S :=
  ⟨∑ s : S, ENNReal.ofReal (w s) • Measure.dirac s, probOfWeights_isProb w hw hsum⟩

/-- Extended-real singleton mass of `probOfWeights w hw hsum`. -/
theorem probOfWeights_apply_singleton {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hsum : ∑ s, w s = 1) (j : S) :
    (probOfWeights w hw hsum : Measure S) {j} = ENNReal.ofReal (w j) := by
  classical
  change (∑ s : S, ENNReal.ofReal (w s) • Measure.dirac s) {j} = ENNReal.ofReal (w j)
  have happ : (∑ s : S, ENNReal.ofReal (w s) • Measure.dirac s) {j} =
      ∑ s : S, (ENNReal.ofReal (w s) • Measure.dirac s) {j} := by
    induction (Finset.univ : Finset S) using Finset.induction_on with
    | empty => simp
    | insert a t hat ih => simp [Finset.sum_insert hat, ih]
  rw [happ]
  have hterm : ∀ s : S, (ENNReal.ofReal (w s) • Measure.dirac s) {j} =
      if s = j then ENNReal.ofReal (w j) else 0 := fun s ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton j)]
    by_cases hsj : s = j
    · subst hsj; simp
    · simp [hsj]
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ j, Finset.mem_univ]
  simp

/-- Real-valued singleton mass of `probOfWeights w hw hsum`. -/
theorem probOfWeights_real_singleton {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hsum : ∑ s, w s = 1) (j : S) :
    (probOfWeights w hw hsum : Measure S).real {j} = w j := by
  rw [measureReal_def, probOfWeights_apply_singleton, ENNReal.toReal_ofReal (hw j)]

/-- Global balance on singletons implies `nearestStationary θ j k = π` on a finite metric space. -/
theorem eq_nearestStationary_of_balance {S : Type*} [Fintype S] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] (θ π : ProbabilityMeasure S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k)
    (hbal : ∀ v : S,
      ∑ i : S, (π : Measure S).real {i} * (nearestKernel θ j k i).real {v} =
        (π : Measure S).real {v}) :
    nearestStationary θ j k = π := by
  refine (eq_nearestStationary_of_invariant θ hj1 hjk hk ?_).symm
  rw [Kernel.Invariant, Measure.ext_iff_singleton]
  intro v
  rw [Measure.bind_apply (measurableSet_singleton v) (Kernel.aemeasurable _), lintegral_fintype]
  have hne : ∀ i ∈ (Finset.univ : Finset S),
      nearestKernel θ j k i {v} * (π : Measure S) {i} ≠ ⊤ :=
    fun i _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr hne) (measure_ne_top _ _),
    ENNReal.toReal_sum hne]
  simpa only [ENNReal.toReal_mul, ← measureReal_def, mul_comm] using hbal v

/-- Weak convergence of `ProbabilityMeasure` sequences on finite discrete spaces from pointwise
singleton mass convergence. -/
theorem tendsto_probabilityMeasure_of_fintype {S : Type*} [Finite S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {μs : ℕ → ProbabilityMeasure S} {μ : ProbabilityMeasure S}
    (h : ∀ s : S, Tendsto (fun n ↦ (μs n : Measure S).real {s}) atTop
      (𝓝 ((μ : Measure S).real {s}))) :
    Tendsto μs atTop (𝓝 μ) := by
  have := Fintype.ofFinite S
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint : ∀ (ν : ProbabilityMeasure S),
      ∫ x, f x ∂(ν : Measure S) = ∑ x : S, (ν : Measure S).real {x} * f x := fun ν ↦ by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul]
  simp_rw [hint]
  classical
  induction (Finset.univ : Finset S) using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact ((h a).mul_const (f a)).add ih

end FiniteMeasureHelpers

section FivePointExample

/-- Integer-scaled $5 \times 5$ distance matrix `1000 * D` from Section 5.1. -/
@[expose] def fivePointIntDist : Fin 5 → Fin 5 → ℕ :=
  ![![0, 1714, 1341, 1656, 1740],
    ![1714, 0, 1298, 1794, 1030],
    ![1341, 1298, 0, 1715, 1844],
    ![1656, 1794, 1715, 0, 1524],
    ![1740, 1030, 1844, 1524, 0]]

/-- Symmetric rational distance matrix `D` on `Fin 5` from Section 5.1 (`mappings_long.tex`). -/
@[expose] def fivePointDist (i j : Fin 5) : ℝ := (fivePointIntDist i j : ℝ) / 1000

/-- Definitional unfolding of `fivePointDist`. -/
theorem fivePointDist_def (i j : Fin 5) :
    fivePointDist i j = (fivePointIntDist i j : ℝ) / 1000 := rfl

private lemma fivePointIntDist_diag (i : Fin 5) : fivePointIntDist i i = 0 := by
  fin_cases i <;> decide

private lemma fivePointIntDist_symm (i j : Fin 5) :
    fivePointIntDist i j = fivePointIntDist j i := by
  fin_cases i <;> fin_cases j <;> decide

private lemma fivePointIntDist_bound (i j : Fin 5) (hij : i ≠ j) :
    1000 ≤ fivePointIntDist i j ∧ fivePointIntDist i j ≤ 2000 := by
  revert hij; fin_cases i <;> fin_cases j <;> decide

private lemma fivePointIntDist_distinct (a b c d : Fin 5) (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬(a = c ∧ b = d ∨ a = d ∧ b = c)) :
    fivePointIntDist a b ≠ fivePointIntDist c d := by
  revert hab hcd hne
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- Diagonal entries of `fivePointDist` vanish. -/
theorem fivePointDist_diag (i : Fin 5) : fivePointDist i i = 0 := by
  simp [fivePointDist_def, fivePointIntDist_diag i]

/-- Symmetry of `fivePointDist`. -/
theorem fivePointDist_symm (i j : Fin 5) : fivePointDist i j = fivePointDist j i := by
  simp [fivePointDist_def, fivePointIntDist_symm i j]

/-- Off-diagonal entries of `fivePointDist` lie in `[1, 2]`. -/
theorem fivePointDist_bound (i j : Fin 5) (hij : i ≠ j) :
    1 ≤ fivePointDist i j ∧ fivePointDist i j ≤ 2 := by
  have h := fivePointIntDist_bound i j hij
  have h1 : (1000 : ℝ) ≤ (fivePointIntDist i j : ℝ) := by exact_mod_cast h.1
  have h2 : (fivePointIntDist i j : ℝ) ≤ 2000 := by exact_mod_cast h.2
  rw [fivePointDist_def]; exact ⟨by linarith, by linarith⟩

/-- Five-element finite metric space vertex type realizing `fivePointDist`. -/
@[ext]
structure FivePointVertex where
  /-- Underlying `Fin 5` index. -/
  val : Fin 5

instance : Fintype FivePointVertex :=
  Fintype.ofEquiv (Fin 5)
    ⟨FivePointVertex.mk, FivePointVertex.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

instance : DecidableEq FivePointVertex :=
  fun a b ↦ decidable_of_iff (a.val = b.val) FivePointVertex.ext_iff.symm

instance : Nonempty FivePointVertex := ⟨{ val := 0 }⟩

instance : MetricSpace FivePointVertex :=
  metricSpaceOfBoundedMatrix (fun i j ↦ fivePointDist i.val j.val)
    (fun i ↦ fivePointDist_diag i.val) (fun i j ↦ fivePointDist_symm i.val j.val)
    (fun i j hij ↦ fivePointDist_bound i.val j.val (mt (congrArg FivePointVertex.mk) hij))

/-- Distance on `FivePointVertex` agrees with `fivePointDist`. -/
@[simp]
theorem fivePointVertex_dist (i j : FivePointVertex) :
    dist i j = fivePointDist i.val j.val := rfl

/-- Cardinality of `FivePointVertex` equals `5`. -/
@[simp]
theorem card_fivePointVertex : Fintype.card FivePointVertex = 5 := by
  rw [Fintype.card_congr ⟨FivePointVertex.val, FivePointVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩,
    Fintype.card_fin]

instance : DiscreteTopology FivePointVertex :=
  discreteTopology_iff_isOpen_singleton.mpr fun x ↦
    Metric.isOpen_iff.mpr fun y hy ↦ ⟨1 / 2, by norm_num, fun z hz ↦ by
      rw [Set.mem_singleton_iff] at hy ⊢; subst hy
      by_contra hne
      have h1 : (1 : ℝ) ≤ dist z y :=
        (fivePointDist_bound z.val y.val (mt (congrArg FivePointVertex.mk) hne)).1
      rw [Metric.mem_ball] at hz; linarith⟩

instance : MeasurableSpace FivePointVertex := ⊤

instance : DiscreteMeasurableSpace FivePointVertex := ⟨fun _ ↦ trivial⟩

instance : BorelSpace FivePointVertex := ⟨borel_eq_top_of_discrete.symm⟩

/-- All `10` unordered pairwise distances of `FivePointVertex` are strictly distinct. -/
theorem hasDistinctPairwiseDist_fivePoint : HasDistinctPairwiseDist FivePointVertex := by
  rw [hasDistinctPairwiseDist_iff]
  intro a b c d hab hcd hne heq
  have hne' : ¬(a.val = c.val ∧ b.val = d.val ∨ a.val = d.val ∧ b.val = c.val) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hne (Or.inl ⟨FivePointVertex.ext h1, FivePointVertex.ext h2⟩)
    · exact hne (Or.inr ⟨FivePointVertex.ext h1, FivePointVertex.ext h2⟩)
  have hnat : fivePointIntDist a.val b.val = fivePointIntDist c.val d.val := by
    have hreal : (fivePointIntDist a.val b.val : ℝ) / 1000 =
        (fivePointIntDist c.val d.val : ℝ) / 1000 := by
      simpa only [fivePointVertex_dist, fivePointDist_def] using heq
    exact Nat.cast_injective ((div_left_inj₀ (by norm_num : (1000 : ℝ) ≠ 0)).mp hreal)
  exact fivePointIntDist_distinct a.val b.val c.val d.val
    (mt FivePointVertex.ext hab) (mt FivePointVertex.ext hcd) hne' hnat

/-- Exact $5 \times 5$ rank matrix `R` of `fivePointDist`. -/
@[expose] def fivePointRank : Fin 5 → Fin 5 → ℕ :=
  ![![1, 4, 2, 3, 5],
    ![4, 1, 3, 5, 2],
    ![3, 2, 1, 4, 5],
    ![3, 5, 4, 1, 2],
    ![4, 2, 5, 3, 1]]

/-- Definitional unfolding of `fivePointRank`. -/
theorem fivePointRank_def :
    fivePointRank =
      ![![1, 4, 2, 3, 5], ![4, 1, 3, 5, 2], ![3, 2, 1, 4, 5], ![3, 5, 4, 1, 2],
        ![4, 2, 5, 3, 1]] := rfl

private lemma fivePointRank_eq_count (i j : Fin 5) :
    1 + #{u : Fin 5 | fivePointIntDist i u < fivePointIntDist i j} = fivePointRank i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The distance-induced rank matrix of `FivePointVertex` equals `fivePointRank`. -/
theorem rankMatrixOfSpace_fivePoint (i j : FivePointVertex) :
    rankMatrixOfSpace FivePointVertex i j = fivePointRank i.val j.val := by
  rw [rankMatrixOfSpace_apply]
  have heq : (Finset.univ.filter fun u : FivePointVertex ↦ dist i u < dist i j) =
      (Finset.univ.filter fun u : Fin 5 ↦
        fivePointIntDist i.val u < fivePointIntDist i.val j.val).map
          ⟨FivePointVertex.mk, fun _ _ h ↦ congrArg FivePointVertex.val h⟩ := by
    ext ⟨u⟩
    rw [Finset.mem_filter, Finset.mem_map]
    simp only [Finset.mem_univ, true_and,
      fivePointVertex_dist, fivePointDist_def, Finset.mem_filter]
    constructor
    · intro hlt
      refine ⟨u, ?_, rfl⟩
      exact_mod_cast (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1000)).mp hlt
    · rintro ⟨w, hlt, hw⟩
      have hweq : w = u := congrArg FivePointVertex.val hw
      subst hweq
      exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1000)).mpr (by exact_mod_cast hlt)
  rw [heq, Finset.card_map]
  exact fivePointRank_eq_count i.val j.val

/-- Feasibility of `rankMatrixOfSpace FivePointVertex`. -/
theorem isFeasibleRankMatrix_fivePoint :
    IsFeasibleRankMatrix (rankMatrixOfSpace FivePointVertex) :=
  IsFeasibleRankMatrix.of_hasDistinctPairwiseDist hasDistinctPairwiseDist_fivePoint

private def fivePointX0Int : Fin 4 → ℤ :=
  ![14896209, 18843555, 20290308, 29770860]

private def fivePointX0 : Fin 4 → ℝ :=
  ![14896209 / 10 ^ 8, 18843555 / 10 ^ 8, 20290308 / 10 ^ 8, 29770860 / 10 ^ 8]

private lemma fivePointX0_eq_cast (i : Fin 4) :
    fivePointX0 i = (fivePointX0Int i : ℝ) / 10 ^ 8 := by
  fin_cases i <;> norm_num [fivePointX0, fivePointX0Int]

private def fivePointAInt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of
    ![![6071, -4699, -7072, -6082],
      ![-11593, -19918, -9709, -16654],
      ![8652, 24417, 16407, 19874],
      ![-9879, -13326, -2532, -5856]]

private def fivePointA : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦ (fivePointAInt i j : ℝ) / 1000

private lemma fivePointA_det_ne_zero : fivePointA.det ≠ 0 := by
  have h : fivePointA.det = -2180053968721470 / 10 ^ 12 := by
    rw [Matrix.det_fin_four]
    norm_num [fivePointA, fivePointAInt]
  rw [h]; norm_num

private def fivePointTheta (x : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.snoc x (1 - ∑ i : Fin 4, x i)

private def fivePointTheta0 : Fin 5 → ℝ := fivePointTheta fivePointX0

private def fivePointTheta0Int : Fin 5 → ℤ :=
  Fin.snoc fivePointX0Int (10 ^ 8 - ∑ i : Fin 4, fivePointX0Int i)

private lemma fivePointTheta0_eq_cast (i : Fin 5) :
    fivePointTheta0 i = (fivePointTheta0Int i : ℝ) / 10 ^ 8 := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [fivePointTheta0, fivePointTheta, fivePointTheta0Int, Fin.snoc_last, Fin.snoc_last]
    simp_rw [fivePointX0_eq_cast, ← Finset.sum_div]
    push_cast; ring
  · simp only [fivePointTheta0, fivePointTheta, fivePointTheta0Int, Fin.snoc_castSucc,
      fivePointX0_eq_cast]

private def fivePointLift (v : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.snoc v (- ∑ i : Fin 4, v i)

private def fivePointLiftInt (v : Fin 4 → ℤ) : Fin 5 → ℤ :=
  Fin.snoc v (- ∑ i : Fin 4, v i)

private lemma fivePointLift_cast (v : Fin 4 → ℤ) (i : Fin 5) :
    fivePointLift (fun k ↦ (v k : ℝ)) i = (fivePointLiftInt v i : ℝ) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [fivePointLift, fivePointLiftInt, Fin.snoc_last, Fin.snoc_last]
    push_cast; rfl
  · simp [fivePointLift, fivePointLiftInt]

private lemma fivePointTheta_eq_add_lift (x : Fin 4 → ℝ) :
    fivePointTheta x = fivePointTheta0 + fivePointLift (x - fivePointX0) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Pi.add_apply, fivePointTheta, fivePointTheta0, fivePointTheta, fivePointLift,
      Fin.snoc_last, Fin.snoc_last, Fin.snoc_last, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [Pi.sub_apply]; ring
  · simp [fivePointTheta, fivePointTheta0, fivePointLift]

private lemma fivePointLift_sub (x y : Fin 4 → ℝ) :
    fivePointLift (x - y) = fivePointLift x - fivePointLift y := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Pi.sub_apply, fivePointLift, Fin.snoc_last, Fin.sum_univ_four]; ring
  · simp [fivePointLift]

private lemma fivePointLift_add (x y : Fin 4 → ℝ) :
    fivePointLift (x + y) = fivePointLift x + fivePointLift y := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Pi.add_apply, fivePointLift, Fin.snoc_last, Fin.sum_univ_four]; ring
  · simp [fivePointLift]

private lemma fivePointLift_smul (c : ℝ) (x : Fin 4 → ℝ) :
    fivePointLift (c • x) = c • fivePointLift x := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Pi.smul_apply, smul_eq_mul, fivePointLift, Fin.snoc_last, Fin.sum_univ_four]; ring
  · simp [fivePointLift]

private lemma norm_fivePointLift_le (v : Fin 4 → ℝ) : ‖fivePointLift v‖ ≤ 4 * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  refine Fin.lastCases ?_ (fun j ↦ ?_)
  · simp only [fivePointLift, Fin.snoc_last, Real.norm_eq_abs, abs_neg]
    calc
      |∑ i : Fin 4, v i| ≤ ∑ i : Fin 4, |v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 4, ‖v‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm v i
      _ = 4 * ‖v‖ := by simp
  · simp only [fivePointLift, Fin.snoc_castSucc]
    exact (norm_le_pi_norm v j).trans (by linarith [norm_nonneg v])

private def fivePointTrilin (a b c : Fin 5 → ℝ) : Fin 4 → ℝ :=
  fun j ↦ ∑ i : Fin 5, a i *
    (2 * b j.castSucc *
      (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c u else 0) +
      b j.castSucc * c j.castSucc)

private def fivePointTrilinInt (a b c : Fin 5 → ℤ) : Fin 4 → ℤ :=
  fun j ↦ ∑ i : Fin 5, a i *
    (2 * b j.castSucc *
      (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c u else 0) +
      b j.castSucc * c j.castSucc)

private lemma fivePointTrilin_cast_scale (a b c : Fin 5 → ℤ) (sa sb sc : ℝ) (j : Fin 4) :
    fivePointTrilin (fun i ↦ (a i : ℝ) / sa) (fun i ↦ (b i : ℝ) / sb)
        (fun i ↦ (c i : ℝ) / sc) j =
      (fivePointTrilinInt a b c j : ℝ) / (sa * sb * sc) := by
  simp only [fivePointTrilin, fivePointTrilinInt]
  have hs : ∀ i : Fin 5, (∑ u : Fin 5,
      if fivePointRank i j.castSucc < fivePointRank i u then (c u : ℝ) / sc else 0) =
      (∑ u : Fin 5,
        if fivePointRank i j.castSucc < fivePointRank i u then (c u : ℝ) else 0) / sc := fun i ↦ by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
  simp_rw [hs]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma fivePointTrilin_sub_left (a₁ a₂ b c : Fin 5 → ℝ) :
    fivePointTrilin (a₁ - a₂) b c = fivePointTrilin a₁ b c - fivePointTrilin a₂ b c := by
  ext j; simp only [fivePointTrilin, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma fivePointTrilin_sub_mid (a b₁ b₂ c : Fin 5 → ℝ) :
    fivePointTrilin a (b₁ - b₂) c = fivePointTrilin a b₁ c - fivePointTrilin a b₂ c := by
  ext j; simp only [fivePointTrilin, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma fivePointTrilin_sub_right (a b c₁ c₂ : Fin 5 → ℝ) :
    fivePointTrilin a b (c₁ - c₂) = fivePointTrilin a b c₁ - fivePointTrilin a b c₂ := by
  ext j; simp only [fivePointTrilin, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c₁ u - c₂ u
      else 0) =
      (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c₁ u else 0) -
      (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c₂ u else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
  rw [hs]; ring

private lemma fivePointTrilin_add_left (a₁ a₂ b c : Fin 5 → ℝ) :
    fivePointTrilin (a₁ + a₂) b c = fivePointTrilin a₁ b c + fivePointTrilin a₂ b c := by
  ext j; simp only [fivePointTrilin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma fivePointTrilin_add_mid (a b₁ b₂ c : Fin 5 → ℝ) :
    fivePointTrilin a (b₁ + b₂) c = fivePointTrilin a b₁ c + fivePointTrilin a b₂ c := by
  ext j; simp only [fivePointTrilin, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma fivePointTrilin_add_right (a b c₁ c₂ : Fin 5 → ℝ) :
    fivePointTrilin a b (c₁ + c₂) = fivePointTrilin a b c₁ + fivePointTrilin a b c₂ := by
  ext j; simp only [fivePointTrilin, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c₁ u + c₂ u
      else 0) =
      (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c₁ u else 0) +
      (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c₂ u else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
  rw [hs]; ring

private lemma fivePointTrilin_smul_left (t : ℝ) (a b c : Fin 5 → ℝ) :
    fivePointTrilin (t • a) b c = t • fivePointTrilin a b c := by
  ext j; simp only [fivePointTrilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma fivePointTrilin_smul_mid (t : ℝ) (a b c : Fin 5 → ℝ) :
    fivePointTrilin a (t • b) c = t • fivePointTrilin a b c := by
  ext j; simp only [fivePointTrilin, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma fivePointTrilin_smul_right (t : ℝ) (a b c : Fin 5 → ℝ) :
    fivePointTrilin a b (t • c) = t • fivePointTrilin a b c := by
  ext j; simp only [fivePointTrilin, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then t * c u else 0) =
      t * (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c u else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
  rw [hs]; ring

private lemma norm_fivePointTrilin_le (a b c : Fin 5 → ℝ) :
    ‖fivePointTrilin a b c‖ ≤ 55 * ‖a‖ * ‖b‖ * ‖c‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs]
  have hsum_c : ∀ i : Fin 5,
      |∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c u else 0| ≤
        5 * ‖c‖ := fun i ↦ by
    calc
      |∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c u else 0|
        ≤ ∑ u : Fin 5, |if fivePointRank i j.castSucc < fivePointRank i u then c u else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : Fin 5, ‖c‖ := Finset.sum_le_sum fun u _ ↦ by
          split_ifs
          · exact norm_le_pi_norm c u
          · simpa only [abs_zero] using norm_nonneg c
      _ = 5 * ‖c‖ := by simp
  have hterm : ∀ i : Fin 5,
      |a i * (2 * b j.castSucc *
        (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c u else 0) +
        b j.castSucc * c j.castSucc)| ≤ 11 * ‖a‖ * ‖b‖ * ‖c‖ := fun i ↦ by
    rw [abs_mul]
    have ha : |a i| ≤ ‖a‖ := norm_le_pi_norm a i
    have hb : |b j.castSucc| ≤ ‖b‖ := norm_le_pi_norm b j.castSucc
    have hc : |c j.castSucc| ≤ ‖c‖ := norm_le_pi_norm c j.castSucc
    have hmid : |2 * b j.castSucc *
        (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c u else 0) +
        b j.castSucc * c j.castSucc| ≤ 11 * ‖b‖ * ‖c‖ := by
      calc
        |2 * b j.castSucc *
            (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c u else 0) +
            b j.castSucc * c j.castSucc|
          ≤ |2 * b j.castSucc *
              (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c u else 0)| +
              |b j.castSucc * c j.castSucc| := abs_add_le _ _
        _ = 2 * |b j.castSucc| *
              |∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c u else 0| +
              |b j.castSucc| * |c j.castSucc| := by
            simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * ‖b‖ * (5 * ‖c‖) + ‖b‖ * ‖c‖ := by
            gcongr; exact hsum_c i
        _ = 11 * ‖b‖ * ‖c‖ := by ring
    calc
      |a i| * |2 * b j.castSucc *
          (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c u else 0) +
          b j.castSucc * c j.castSucc|
        ≤ ‖a‖ * (11 * ‖b‖ * ‖c‖) := by gcongr
      _ = 11 * ‖a‖ * ‖b‖ * ‖c‖ := by ring
  calc
    |fivePointTrilin a b c j|
      ≤ ∑ i : Fin 5, |a i * (2 * b j.castSucc *
          (∑ u : Fin 5, if fivePointRank i j.castSucc < fivePointRank i u then c u else 0) +
          b j.castSucc * c j.castSucc)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 5, (11 * ‖a‖ * ‖b‖ * ‖c‖) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 55 * ‖a‖ * ‖b‖ * ‖c‖ := by simp; ring

private def fivePointF (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fivePointTrilin (fivePointTheta x) (fivePointTheta x) (fivePointTheta x) - x

private def fivePointLinF (h : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fivePointTrilin (fivePointLift h) fivePointTheta0 fivePointTheta0 +
    fivePointTrilin fivePointTheta0 (fivePointLift h) fivePointTheta0 +
    fivePointTrilin fivePointTheta0 fivePointTheta0 (fivePointLift h) - h

private lemma fivePointLinF_add (x y : Fin 4 → ℝ) :
    fivePointLinF (x + y) = fivePointLinF x + fivePointLinF y := by
  simp only [fivePointLinF, fivePointLift_add, fivePointTrilin_add_left,
    fivePointTrilin_add_mid, fivePointTrilin_add_right]
  ext j; simp only [Pi.add_apply, Pi.sub_apply]; ring

private lemma fivePointLinF_smul (c : ℝ) (x : Fin 4 → ℝ) :
    fivePointLinF (c • x) = c • fivePointLinF x := by
  simp only [fivePointLinF, fivePointLift_smul, fivePointTrilin_smul_left,
    fivePointTrilin_smul_mid, fivePointTrilin_smul_right]
  ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

private def fivePointBasis (k : Fin 4) : Fin 4 → ℝ := fun i ↦ if i = k then 1 else 0

private def fivePointDF : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i k ↦ fivePointLinF (fivePointBasis k) i

private lemma fivePointLinF_eq_mulVec (h : Fin 4 → ℝ) :
    fivePointLinF h = Matrix.mulVec fivePointDF h := by
  have hdec : h = ∑ k : Fin 4, h k • fivePointBasis k := by
    ext i; simp [fivePointBasis]
  have hsum : fivePointLinF (∑ k : Fin 4, h k • fivePointBasis k) =
      ∑ k : Fin 4, h k • fivePointLinF (fivePointBasis k) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [fivePointLinF_add, fivePointLinF_smul]
  conv_lhs => rw [hdec, hsum]
  ext i
  simp [Matrix.mulVec, dotProduct, fivePointDF, mul_comm]

private lemma abs_intCast_eq_natAbs (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma norm_fivePointTheta0_le : ‖fivePointTheta0‖ ≤ 1 / 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [fivePointTheta0_eq_cast, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 8), abs_intCast_eq_natAbs]
  have hnat : Int.natAbs (fivePointTheta0Int i) ≤ 5 * 10 ^ 7 := by
    fin_cases i <;> decide
  have hreal : (Int.natAbs (fivePointTheta0Int i) : ℝ) ≤ 5 * 10 ^ 7 := by
    exact_mod_cast hnat
  calc
    (Int.natAbs (fivePointTheta0Int i) : ℝ) / 10 ^ 8 ≤ (5 * 10 ^ 7 : ℝ) / 10 ^ 8 := by gcongr
    _ = 1 / 2 := by norm_num

private lemma fivePointF_split (x y : Fin 4 → ℝ) :
    let u := fivePointLift (x - fivePointX0)
    let v := fivePointLift (y - fivePointX0)
    let a := fivePointTheta0 + u
    let b := fivePointTheta0 + v
    let δ := fivePointLift (x - y)
    fivePointF x - fivePointF y - fivePointLinF (x - y) =
      fivePointTrilin δ u a + fivePointTrilin δ fivePointTheta0 u +
        fivePointTrilin v δ a + fivePointTrilin fivePointTheta0 δ u +
        fivePointTrilin v b δ + fivePointTrilin fivePointTheta0 v δ := by
  intro u v a b δ
  have ha : fivePointTheta x = a := fivePointTheta_eq_add_lift x
  have hb : fivePointTheta y = b := fivePointTheta_eq_add_lift y
  have hδ : a - b = δ := by
    have hxy : (x - fivePointX0) - (y - fivePointX0) = x - y := by ext i; simp
    change fivePointTheta0 + u - (fivePointTheta0 + v) = fivePointLift (x - y)
    rw [← hxy, fivePointLift_sub]
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hau : a - fivePointTheta0 = u := by ext i; simp [a]
  have hbv : b - fivePointTheta0 = v := by ext i; simp [b]
  have h1 : fivePointTrilin a a a - fivePointTrilin b b b =
      fivePointTrilin δ a a + fivePointTrilin b δ a + fivePointTrilin b b δ := by
    have hsub1 : fivePointTrilin a a a - fivePointTrilin b a a = fivePointTrilin δ a a := by
      rw [← hδ, fivePointTrilin_sub_left]
    have hsub2 : fivePointTrilin b a a - fivePointTrilin b b a = fivePointTrilin b δ a := by
      rw [← hδ, fivePointTrilin_sub_mid]
    have hsub3 : fivePointTrilin b b a - fivePointTrilin b b b = fivePointTrilin b b δ := by
      rw [← hδ, fivePointTrilin_sub_right]
    ext j
    have h1j := congrFun hsub1 j
    have h2j := congrFun hsub2 j
    have h3j := congrFun hsub3 j
    simp only [Pi.sub_apply] at h1j h2j h3j
    simp only [Pi.sub_apply, Pi.add_apply]; linarith
  have hlin1 : fivePointTrilin δ a a - fivePointTrilin δ fivePointTheta0 fivePointTheta0 =
      fivePointTrilin δ u a + fivePointTrilin δ fivePointTheta0 u := by
    have s1 : fivePointTrilin δ a a - fivePointTrilin δ fivePointTheta0 a =
        fivePointTrilin δ u a := by rw [← hau, fivePointTrilin_sub_mid]
    have s2 : fivePointTrilin δ fivePointTheta0 a -
        fivePointTrilin δ fivePointTheta0 fivePointTheta0 =
        fivePointTrilin δ fivePointTheta0 u := by rw [← hau, fivePointTrilin_sub_right]
    ext j
    have s1j := congrFun s1 j; have s2j := congrFun s2 j
    simp only [Pi.sub_apply] at s1j s2j
    simp only [Pi.sub_apply, Pi.add_apply]; linarith
  have hlin2 : fivePointTrilin b δ a - fivePointTrilin fivePointTheta0 δ fivePointTheta0 =
      fivePointTrilin v δ a + fivePointTrilin fivePointTheta0 δ u := by
    have s1 : fivePointTrilin b δ a - fivePointTrilin fivePointTheta0 δ a =
        fivePointTrilin v δ a := by rw [← hbv, fivePointTrilin_sub_left]
    have s2 : fivePointTrilin fivePointTheta0 δ a -
        fivePointTrilin fivePointTheta0 δ fivePointTheta0 =
        fivePointTrilin fivePointTheta0 δ u := by rw [← hau, fivePointTrilin_sub_right]
    ext j
    have s1j := congrFun s1 j; have s2j := congrFun s2 j
    simp only [Pi.sub_apply] at s1j s2j
    simp only [Pi.sub_apply, Pi.add_apply]; linarith
  have hlin3 : fivePointTrilin b b δ - fivePointTrilin fivePointTheta0 fivePointTheta0 δ =
      fivePointTrilin v b δ + fivePointTrilin fivePointTheta0 v δ := by
    have s1 : fivePointTrilin b b δ - fivePointTrilin fivePointTheta0 b δ =
        fivePointTrilin v b δ := by rw [← hbv, fivePointTrilin_sub_left]
    have s2 : fivePointTrilin fivePointTheta0 b δ -
        fivePointTrilin fivePointTheta0 fivePointTheta0 δ =
        fivePointTrilin fivePointTheta0 v δ := by rw [← hbv, fivePointTrilin_sub_mid]
    ext j
    have s1j := congrFun s1 j; have s2j := congrFun s2 j
    simp only [Pi.sub_apply] at s1j s2j
    simp only [Pi.sub_apply, Pi.add_apply]; linarith
  ext j
  simp only [fivePointF, fivePointLinF, ha, hb, Pi.sub_apply, Pi.add_apply]
  have h1j := congrFun h1 j
  have hl1 := congrFun hlin1 j
  have hl2 := congrFun hlin2 j
  have hl3 := congrFun hlin3 j
  simp only [Pi.sub_apply, Pi.add_apply] at h1j hl1 hl2 hl3
  change (fivePointTrilin a a a j - x j) - (fivePointTrilin b b b j - y j) -
      (fivePointTrilin δ fivePointTheta0 fivePointTheta0 j +
        fivePointTrilin fivePointTheta0 δ fivePointTheta0 j +
        fivePointTrilin fivePointTheta0 fivePointTheta0 δ j - (x j - y j)) = _
  linarith [h1j, hl1, hl2, hl3]

private def fivePointT (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  x - Matrix.mulVec fivePointA (fivePointF x)

private lemma norm_fivePointA_mulVec_le (v : Fin 4 → ℝ) :
    ‖Matrix.mulVec fivePointA v‖ ≤ 70 * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  have hrow : ∑ j : Fin 4, |fivePointA i j| ≤ 70 := by
    fin_cases i <;> norm_num [fivePointA, fivePointAInt, Fin.sum_univ_four]
  calc
    |∑ j : Fin 4, fivePointA i j * v j|
      ≤ ∑ j : Fin 4, |fivePointA i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 4, |fivePointA i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin 4, |fivePointA i j| * ‖v‖ := by
        gcongr with j; exact norm_le_pi_norm v j
    _ = (∑ j : Fin 4, |fivePointA i j|) * ‖v‖ := by rw [← Finset.sum_mul]
    _ ≤ 70 * ‖v‖ := by gcongr

private def fivePointBasisInt (k : Fin 4) : Fin 4 → ℤ := fun i ↦ if i = k then 1 else 0

private def fivePointLinFInt (h : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun j ↦
    fivePointTrilinInt (fivePointLiftInt h) fivePointTheta0Int fivePointTheta0Int j +
      fivePointTrilinInt fivePointTheta0Int (fivePointLiftInt h) fivePointTheta0Int j +
      fivePointTrilinInt fivePointTheta0Int fivePointTheta0Int (fivePointLiftInt h) j -
      10 ^ 16 * h j

private def fivePointDFInt : Fin 4 → Fin 4 → ℤ :=
  fun i k ↦ fivePointLinFInt (fivePointBasisInt k) i

private def fivePointOneSubADFInt (i j : Fin 4) : ℤ :=
  (if i = j then 10 ^ 19 else 0) - ∑ k : Fin 4, fivePointAInt i k * fivePointDFInt k j

private lemma fivePointDF_eq_cast (i k : Fin 4) :
    fivePointDF i k = (fivePointDFInt i k : ℝ) / 10 ^ 16 := by
  have hb : fivePointBasis k = fun m ↦ (fivePointBasisInt k m : ℝ) / 1 := funext fun m ↦ by
    dsimp [fivePointBasis, fivePointBasisInt]; split_ifs <;> simp
  have hl : ∀ m : Fin 5, fivePointLift (fivePointBasis k) m =
      (fivePointLiftInt (fivePointBasisInt k) m : ℝ) / 1 := fun m ↦ by
    have hb1 : fivePointBasis k = fun t ↦ (fivePointBasisInt k t : ℝ) := funext fun t ↦ by
      dsimp [fivePointBasis, fivePointBasisInt]; split_ifs <;> simp
    rw [hb1, fivePointLift_cast, div_one]
  have hth : fivePointTheta0 = fun m ↦ (fivePointTheta0Int m : ℝ) / 10 ^ 8 :=
    funext fivePointTheta0_eq_cast
  have hlin : fivePointLinF (fivePointBasis k) i =
      (fivePointLinFInt (fivePointBasisInt k) i : ℝ) / 10 ^ 16 := by
    simp only [fivePointLinF, fivePointLinFInt, Pi.sub_apply, Pi.add_apply]
    conv_lhs =>
      rw [funext hl, hth, fivePointTrilin_cast_scale, fivePointTrilin_cast_scale,
        fivePointTrilin_cast_scale, hb]
    push_cast; ring
  exact hlin

private lemma fivePointOneSubADF_eq_cast (i j : Fin 4) :
    ((1 : Matrix (Fin 4) (Fin 4) ℝ) - fivePointA * fivePointDF) i j =
      (fivePointOneSubADFInt i j : ℝ) / 10 ^ 19 := by
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, fivePointA,
    fivePointDF_eq_cast, fivePointOneSubADFInt]
  have hsum : (∑ k : Fin 4, ((fivePointAInt i k : ℝ) / 1000) *
      ((fivePointDFInt k j : ℝ) / 10 ^ 16)) =
      ((∑ k : Fin 4, fivePointAInt i k * fivePointDFInt k j : ℤ) : ℝ) / 10 ^ 19 := by
    calc (∑ k : Fin 4, ((fivePointAInt i k : ℝ) / 1000) *
          ((fivePointDFInt k j : ℝ) / 10 ^ 16))
        = ∑ k : Fin 4, ((fivePointAInt i k : ℝ) * (fivePointDFInt k j : ℝ)) / 10 ^ 19 :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ((∑ k : Fin 4, fivePointAInt i k * fivePointDFInt k j : ℤ) : ℝ) / 10 ^ 19 := by
          rw [← Finset.sum_div]; push_cast; rfl
  rw [hsum]
  split_ifs <;> push_cast <;> ring

private def fivePointF0Int : Fin 4 → ℤ :=
  fun j ↦ fivePointTrilinInt fivePointTheta0Int fivePointTheta0Int fivePointTheta0Int j -
    10 ^ 16 * fivePointX0Int j

private lemma fivePointF_x0_eq_cast (j : Fin 4) :
    fivePointF fivePointX0 j = (fivePointF0Int j : ℝ) / 10 ^ 24 := by
  have hth : fivePointTheta fivePointX0 = fun m ↦ (fivePointTheta0Int m : ℝ) / 10 ^ 8 :=
    funext fivePointTheta0_eq_cast
  simp only [fivePointF, fivePointF0Int, Pi.sub_apply]
  rw [hth, fivePointTrilin_cast_scale, fivePointX0_eq_cast]
  push_cast; ring

private lemma norm_one_sub_A_mul_DF_le (v : Fin 4 → ℝ) :
    ‖Matrix.mulVec ((1 : Matrix (Fin 4) (Fin 4) ℝ) - fivePointA * fivePointDF) v‖ ≤
      (1 / 100 : ℝ) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  have hrow :
      ∑ j : Fin 4, |((1 : Matrix (Fin 4) (Fin 4) ℝ) - fivePointA * fivePointDF) i j| ≤
        1 / 100 := by
    simp_rw [fivePointOneSubADF_eq_cast, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 19),
      ← Finset.sum_div]
    have hnat : ∑ j : Fin 4, Int.natAbs (fivePointOneSubADFInt i j) ≤ 10 ^ 17 := by
      fin_cases i <;> decide
    have hreal : (∑ j : Fin 4, (Int.natAbs (fivePointOneSubADFInt i j) : ℝ)) ≤ 10 ^ 17 := by
      exact_mod_cast hnat
    simp_rw [abs_intCast_eq_natAbs]
    calc
      (∑ j : Fin 4, (Int.natAbs (fivePointOneSubADFInt i j) : ℝ)) / 10 ^ 19
        ≤ (10 ^ 17 : ℝ) / 10 ^ 19 := by gcongr
      _ = 1 / 100 := by norm_num
  calc
    |∑ j : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℝ) - fivePointA * fivePointDF) i j * v j|
      ≤ ∑ j : Fin 4, |((1 : Matrix (Fin 4) (Fin 4) ℝ) - fivePointA * fivePointDF) i j * v j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 4,
          |((1 : Matrix (Fin 4) (Fin 4) ℝ) - fivePointA * fivePointDF) i j| * |v j| := by
        simp_rw [abs_mul]
    _ ≤ ∑ j : Fin 4,
          |((1 : Matrix (Fin 4) (Fin 4) ℝ) - fivePointA * fivePointDF) i j| * ‖v‖ := by
        gcongr with j; exact norm_le_pi_norm v j
    _ = (∑ j : Fin 4,
          |((1 : Matrix (Fin 4) (Fin 4) ℝ) - fivePointA * fivePointDF) i j|) * ‖v‖ := by
        rw [← Finset.sum_mul]
    _ ≤ (1 / 100 : ℝ) * ‖v‖ := by gcongr

private lemma norm_fivePointT_x0_sub_x0_le :
    ‖fivePointT fivePointX0 - fivePointX0‖ ≤ 5 / 10 ^ 9 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply, fivePointT, Pi.sub_apply, sub_sub_cancel_left, abs_neg,
    Matrix.mulVec, dotProduct]
  have heq : ∑ j : Fin 4, fivePointA i j * fivePointF fivePointX0 j =
      ((∑ j : Fin 4, fivePointAInt i j * fivePointF0Int j : ℤ) : ℝ) / 10 ^ 27 := by
    simp_rw [fivePointA, fivePointF_x0_eq_cast]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 27), abs_intCast_eq_natAbs]
  have hnat : Int.natAbs (∑ j : Fin 4, fivePointAInt i j * fivePointF0Int j) ≤ 5 * 10 ^ 18 := by
    fin_cases i <;> decide
  have hreal : (Int.natAbs (∑ j : Fin 4, fivePointAInt i j * fivePointF0Int j) : ℝ) ≤
      5 * 10 ^ 18 := by
    exact_mod_cast hnat
  calc
    (Int.natAbs (∑ j : Fin 4, fivePointAInt i j * fivePointF0Int j) : ℝ) / 10 ^ 27
      ≤ (5 * 10 ^ 18 : ℝ) / 10 ^ 27 := by gcongr
    _ = 5 / 10 ^ 9 := by norm_num

private lemma fivePointT_lipschitz_on_ball {x y : Fin 4 → ℝ}
    (hx : x ∈ Metric.closedBall fivePointX0 (1 / 10 ^ 6 : ℝ))
    (hy : y ∈ Metric.closedBall fivePointX0 (1 / 10 ^ 6 : ℝ)) :
    dist (fivePointT x) (fivePointT y) ≤ (1 / 2 : ℝ) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have hx' : ‖x - fivePointX0‖ ≤ 1 / 10 ^ 6 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hy' : ‖y - fivePointX0‖ ≤ 1 / 10 ^ 6 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  let u := fivePointLift (x - fivePointX0)
  let v := fivePointLift (y - fivePointX0)
  let a := fivePointTheta0 + u
  let b := fivePointTheta0 + v
  let δ := fivePointLift (x - y)
  have hu : ‖u‖ ≤ 4 / 10 ^ 6 := (norm_fivePointLift_le _).trans (by linarith)
  have hv : ‖v‖ ≤ 4 / 10 ^ 6 := (norm_fivePointLift_le _).trans (by linarith)
  have ha : ‖a‖ ≤ 1 :=
    (norm_add_le _ _).trans (by linarith [norm_fivePointTheta0_le, hu])
  have hb : ‖b‖ ≤ 1 :=
    (norm_add_le _ _).trans (by linarith [norm_fivePointTheta0_le, hv])
  have hth0 : ‖fivePointTheta0‖ ≤ 1 / 2 := norm_fivePointTheta0_le
  have hδ : ‖δ‖ ≤ 4 * ‖x - y‖ := norm_fivePointLift_le _
  have hrem_norm : ‖fivePointF x - fivePointF y - fivePointLinF (x - y)‖ ≤
      55 * ‖δ‖ * (18 / 10 ^ 6 : ℝ) := by
    rw [fivePointF_split x y]
    have h1 := norm_fivePointTrilin_le δ u a
    have h2 := norm_fivePointTrilin_le δ fivePointTheta0 u
    have h3 := norm_fivePointTrilin_le v δ a
    have h4 := norm_fivePointTrilin_le fivePointTheta0 δ u
    have h5 := norm_fivePointTrilin_le v b δ
    have h6 := norm_fivePointTrilin_le fivePointTheta0 v δ
    have n1 : 55 * ‖δ‖ * ‖u‖ * ‖a‖ ≤ 55 * ‖δ‖ * (4 / 10 ^ 6) * 1 := by gcongr
    have n2 : 55 * ‖δ‖ * ‖fivePointTheta0‖ * ‖u‖ ≤ 55 * ‖δ‖ * (1 / 2) * (4 / 10 ^ 6) := by
      gcongr
    have n3 : 55 * ‖v‖ * ‖δ‖ * ‖a‖ ≤ 55 * (4 / 10 ^ 6) * ‖δ‖ * 1 := by gcongr
    have n4 : 55 * ‖fivePointTheta0‖ * ‖δ‖ * ‖u‖ ≤ 55 * (1 / 2) * ‖δ‖ * (4 / 10 ^ 6) := by
      gcongr
    have n5 : 55 * ‖v‖ * ‖b‖ * ‖δ‖ ≤ 55 * (4 / 10 ^ 6) * 1 * ‖δ‖ := by gcongr
    have n6 : 55 * ‖fivePointTheta0‖ * ‖v‖ * ‖δ‖ ≤ 55 * (1 / 2) * (4 / 10 ^ 6) * ‖δ‖ := by
      gcongr
    have hadd := norm_add_le
      (fivePointTrilin δ u a + fivePointTrilin δ fivePointTheta0 u +
        fivePointTrilin v δ a + fivePointTrilin fivePointTheta0 δ u + fivePointTrilin v b δ)
      (fivePointTrilin fivePointTheta0 v δ)
    have hadd2 := norm_add_le (fivePointTrilin δ u a + fivePointTrilin δ fivePointTheta0 u +
        fivePointTrilin v δ a + fivePointTrilin fivePointTheta0 δ u) (fivePointTrilin v b δ)
    have hadd3 := norm_add_le (fivePointTrilin δ u a + fivePointTrilin δ fivePointTheta0 u +
        fivePointTrilin v δ a) (fivePointTrilin fivePointTheta0 δ u)
    have hadd4 := norm_add_le (fivePointTrilin δ u a + fivePointTrilin δ fivePointTheta0 u)
        (fivePointTrilin v δ a)
    have hadd5 := norm_add_le (fivePointTrilin δ u a) (fivePointTrilin δ fivePointTheta0 u)
    linarith
  have hsplit : fivePointT x - fivePointT y =
      Matrix.mulVec ((1 : Matrix (Fin 4) (Fin 4) ℝ) - fivePointA * fivePointDF) (x - y) -
        Matrix.mulVec fivePointA (fivePointF x - fivePointF y - fivePointLinF (x - y)) := by
    have hlin : Matrix.mulVec fivePointA (Matrix.mulVec fivePointDF (x - y)) =
        Matrix.mulVec fivePointA (fivePointLinF (x - y)) := by
      rw [← fivePointLinF_eq_mulVec]
    simp only [fivePointT, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hlin]
    simp only [Matrix.mulVec_sub]
    ext i; simp only [Pi.sub_apply]; ring
  rw [hsplit]
  have hlin_b := norm_one_sub_A_mul_DF_le (x - y)
  have hnonlin_b :
      ‖Matrix.mulVec fivePointA (fivePointF x - fivePointF y - fivePointLinF (x - y))‖ ≤
        70 * (55 * (4 * ‖x - y‖) * (18 / 10 ^ 6)) := by
    refine (norm_fivePointA_mulVec_le _).trans ?_
    have hmul : 55 * ‖δ‖ * (18 / 10 ^ 6 : ℝ) ≤ 55 * (4 * ‖x - y‖) * (18 / 10 ^ 6) := by gcongr
    linarith [hrem_norm, hmul]
  calc
    ‖Matrix.mulVec ((1 : Matrix (Fin 4) (Fin 4) ℝ) - fivePointA * fivePointDF) (x - y) -
        Matrix.mulVec fivePointA (fivePointF x - fivePointF y - fivePointLinF (x - y))‖
      ≤ ‖Matrix.mulVec ((1 : Matrix (Fin 4) (Fin 4) ℝ) - fivePointA * fivePointDF) (x - y)‖ +
          ‖Matrix.mulVec fivePointA (fivePointF x - fivePointF y - fivePointLinF (x - y))‖ :=
        norm_sub_le _ _
    _ ≤ (1 / 100 : ℝ) * ‖x - y‖ + 70 * (55 * (4 * ‖x - y‖) * (18 / 10 ^ 6)) := by linarith
    _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]

private lemma fivePointT_mapsTo :
    Set.MapsTo fivePointT (Metric.closedBall fivePointX0 (1 / 10 ^ 6 : ℝ))
      (Metric.closedBall fivePointX0 (1 / 10 ^ 6 : ℝ)) := by
  intro x hx
  rw [Metric.mem_closedBall] at hx ⊢
  have hx0 : fivePointX0 ∈ Metric.closedBall fivePointX0 (1 / 10 ^ 6 : ℝ) :=
    Metric.mem_closedBall_self (by norm_num)
  have hlip := fivePointT_lipschitz_on_ball hx hx0
  have h0 : dist (fivePointT fivePointX0) fivePointX0 ≤ 5 / 10 ^ 9 := by
    rw [dist_eq_norm]; exact norm_fivePointT_x0_sub_x0_le
  calc
    dist (fivePointT x) fivePointX0
      ≤ dist (fivePointT x) (fivePointT fivePointX0) +
          dist (fivePointT fivePointX0) fivePointX0 := dist_triangle _ _ _
    _ ≤ (1 / 2 : ℝ) * dist x fivePointX0 + 5 / 10 ^ 9 := by linarith
    _ ≤ (1 / 2 : ℝ) * (1 / 10 ^ 6) + 5 / 10 ^ 9 := by linarith
    _ ≤ 1 / 10 ^ 6 := by norm_num

private lemma exists_fivePoint_root :
    ∃ x : Fin 4 → ℝ, dist x fivePointX0 ≤ 10 ^ (-8 : ℤ) ∧ fivePointF x = 0 := by
  let s : Set (Fin 4 → ℝ) := Metric.closedBall fivePointX0 (1 / 10 ^ 6 : ℝ)
  have hsc : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hsf : Set.MapsTo fivePointT s s := fivePointT_mapsTo
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (hsf.restrict fivePointT s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    exact fivePointT_lipschitz_on_ball hx hy
  obtain ⟨x, hxs, hfix, _⟩ := hcon.exists_fixedPoint' hsc hsf
    (Metric.mem_closedBall_self (by norm_num)) (edist_ne_top _ _)
  have hdist_le : dist x fivePointX0 ≤ 10 ^ (-8 : ℤ) := by
    have hx0 : fivePointX0 ∈ s := Metric.mem_closedBall_self (by norm_num)
    have hlip := fivePointT_lipschitz_on_ball hxs hx0
    rw [hfix, dist_comm x (fivePointT fivePointX0)] at hlip
    have h0 : dist (fivePointT fivePointX0) fivePointX0 ≤ 5 / 10 ^ 9 := by
      rw [dist_eq_norm]; exact norm_fivePointT_x0_sub_x0_le
    have htri : dist x fivePointX0 ≤
        dist (fivePointT fivePointX0) x + dist (fivePointT fivePointX0) fivePointX0 := by
      simpa only [dist_comm x (fivePointT fivePointX0)] using
        dist_triangle x (fivePointT fivePointX0) fivePointX0
    calc dist x fivePointX0 ≤ 2 * (5 / 10 ^ 9) := by linarith
      _ = 10 ^ (-8 : ℤ) := by norm_num
  have hAx : Matrix.mulVec fivePointA (fivePointF x) = 0 := by
    have hsub : x - Matrix.mulVec fivePointA (fivePointF x) = x := hfix
    ext i
    have hi := congrFun hsub i
    simp only [Pi.sub_apply] at hi
    simp only [Pi.zero_apply]
    linarith
  exact ⟨x, hdist_le, Matrix.eq_zero_of_mulVec_eq_zero fivePointA_det_ne_zero hAx⟩

private noncomputable def fivePointInvVec : Fin 4 → ℝ := exists_fivePoint_root.choose

private lemma fivePointInvVec_dist_le :
    dist fivePointInvVec fivePointX0 ≤ 10 ^ (-8 : ℤ) :=
  exists_fivePoint_root.choose_spec.1

private lemma fivePointF_invVec : fivePointF fivePointInvVec = 0 :=
  exists_fivePoint_root.choose_spec.2

private lemma fivePointTheta_invVec_pos (i : FivePointVertex) :
    0 < fivePointTheta fivePointInvVec i.val := by
  have hdist : ‖fivePointInvVec - fivePointX0‖ ≤ 1 / 10 ^ 8 := by
    rw [← dist_eq_norm]
    exact fivePointInvVec_dist_le.trans_eq (by norm_num)
  have hcomp : ∀ k : Fin 4, |fivePointInvVec k - fivePointX0 k| ≤ 1 / 10 ^ 8 :=
    fun k ↦ (Real.norm_eq_abs _ ▸ norm_le_pi_norm (fivePointInvVec - fivePointX0) k).trans hdist
  have h0 := abs_le.mp (hcomp 0)
  have h1 := abs_le.mp (hcomp 1)
  have h2 := abs_le.mp (hcomp 2)
  have h3 := abs_le.mp (hcomp 3)
  have hx00 : fivePointX0 0 = 14896209 / 10 ^ 8 := rfl
  have hx01 : fivePointX0 1 = 18843555 / 10 ^ 8 := rfl
  have hx02 : fivePointX0 2 = 20290308 / 10 ^ 8 := rfl
  have hx03 : fivePointX0 3 = 29770860 / 10 ^ 8 := rfl
  rcases i with ⟨v⟩
  fin_cases v
  · change 0 < fivePointTheta fivePointInvVec (0 : Fin 4).castSucc
    rw [fivePointTheta, Fin.snoc_castSucc]; linarith
  · change 0 < fivePointTheta fivePointInvVec (1 : Fin 4).castSucc
    rw [fivePointTheta, Fin.snoc_castSucc]; linarith
  · change 0 < fivePointTheta fivePointInvVec (2 : Fin 4).castSucc
    rw [fivePointTheta, Fin.snoc_castSucc]; linarith
  · change 0 < fivePointTheta fivePointInvVec (3 : Fin 4).castSucc
    rw [fivePointTheta, Fin.snoc_castSucc]; linarith
  · change 0 < fivePointTheta fivePointInvVec (Fin.last 4)
    rw [fivePointTheta, Fin.snoc_last, Fin.sum_univ_four]; linarith

private lemma sum_fivePointTheta (x : Fin 4 → ℝ) :
    ∑ i : FivePointVertex, fivePointTheta x i.val = 1 := by
  have heq : ∑ i : FivePointVertex, fivePointTheta x i.val = ∑ i : Fin 5, fivePointTheta x i :=
    Fintype.sum_equiv ⟨FivePointVertex.val, FivePointVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
      _ _ fun _ ↦ rfl
  rw [heq, Fin.sum_univ_castSucc, fivePointTheta, Fin.snoc_last]
  simp only [Fin.snoc_castSucc]; ring

/-- Non-uniform full-support $\pi_{1,2}$-invariant probability measure on `FivePointVertex`. -/
def fivePointInvProb : ProbabilityMeasure FivePointVertex :=
  probOfWeights (fun i ↦ fivePointTheta fivePointInvVec i.val)
    (fun i ↦ (fivePointTheta_invVec_pos i).le) (sum_fivePointTheta fivePointInvVec)

private lemma fivePointInvProb_real_singleton (i : FivePointVertex) :
    (fivePointInvProb : Measure FivePointVertex).real {i} =
      fivePointTheta fivePointInvVec i.val :=
  probOfWeights_real_singleton _ _ _ i

/-- `fivePointInvProb` has strictly positive mass at every vertex of `FivePointVertex`. -/
theorem fivePointInvProb_fullSupport (i : FivePointVertex) :
    0 < (fivePointInvProb : Measure FivePointVertex) {i} := by
  change 0 < (probOfWeights (fun j ↦ fivePointTheta fivePointInvVec j.val)
    (fun j ↦ (fivePointTheta_invVec_pos j).le) (sum_fivePointTheta fivePointInvVec) :
      Measure FivePointVertex) {i}
  rw [probOfWeights_apply_singleton, ENNReal.ofReal_pos]
  exact fivePointTheta_invVec_pos i

private lemma nearestKernel_fivePoint_eq_trilin (θ : ProbabilityMeasure FivePointVertex)
    (i j : FivePointVertex) :
    (nearestKernel θ 1 2 i).real {j} =
      let w : Fin 5 → ℝ := fun u ↦ (θ : Measure FivePointVertex).real {⟨u⟩}
      2 * w j.val * (∑ u : Fin 5,
          if fivePointRank i.val j.val < fivePointRank i.val u then w u else 0) +
        w j.val ^ 2 := by
  rw [nearestKernel_one_two_real_singleton θ
    (fun _ _ ↦ hasDistinctPairwiseDist_fivePoint.dist_ne_of_ne i) j]
  have hsum : (∑ u ∈ Finset.univ.filter (fun u : FivePointVertex ↦
        rankMatrixOfSpace FivePointVertex i j < rankMatrixOfSpace FivePointVertex i u),
        (θ : Measure FivePointVertex).real {u}) =
      ∑ u : Fin 5, if fivePointRank i.val j.val < fivePointRank i.val u then
        (θ : Measure FivePointVertex).real {⟨u⟩} else 0 := by
    rw [Finset.sum_filter]
    refine Fintype.sum_equiv
      ⟨FivePointVertex.val, FivePointVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun ⟨u⟩ ↦ ?_
    simp [rankMatrixOfSpace_fivePoint]
  rw [hsum]

/-- `fivePointInvProb` is a fixed point of $\pi_{1,2}$ on `FivePointVertex`. -/
theorem nearestStationary_fivePointInvProb :
    nearestStationary fivePointInvProb 1 2 = fivePointInvProb := by
  refine eq_nearestStationary_of_balance fivePointInvProb fivePointInvProb
    (by decide) (by decide) (by decide) fun v ↦ ?_
  let w : Fin 5 → ℝ := fun u ↦ fivePointTheta fivePointInvVec u
  have hker : ∀ i u : FivePointVertex,
      (nearestKernel fivePointInvProb 1 2 i).real {u} =
        2 * w u.val *
            (∑ s : Fin 5, if fivePointRank i.val u.val < fivePointRank i.val s then w s else 0) +
          w u.val ^ 2 := fun i u ↦ by
    rw [nearestKernel_fivePoint_eq_trilin]
    simp only [fivePointInvProb_real_singleton, w]
  have hfirst4 : ∀ k : Fin 4,
      ∑ i : FivePointVertex, (fivePointInvProb : Measure FivePointVertex).real {i} *
          (nearestKernel fivePointInvProb 1 2 i).real {⟨k.castSucc⟩} = w k.castSucc := fun k ↦ by
    simp_rw [fivePointInvProb_real_singleton, hker]
    have htri : ∑ i : FivePointVertex, w i.val *
          (2 * w k.castSucc * (∑ s : Fin 5,
            if fivePointRank i.val k.castSucc < fivePointRank i.val s then w s else 0) +
            w k.castSucc ^ 2) =
        fivePointTrilin w w w k := by
      have heq := Fintype.sum_equiv
        ⟨FivePointVertex.val, FivePointVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
        (fun i : FivePointVertex ↦ w i.val * (2 * w k.castSucc * (∑ s : Fin 5,
          if fivePointRank i.val k.castSucc < fivePointRank i.val s then w s else 0) +
          w k.castSucc ^ 2))
        (fun i : Fin 5 ↦ w i * (2 * w k.castSucc * (∑ s : Fin 5,
          if fivePointRank i k.castSucc < fivePointRank i s then w s else 0) +
          w k.castSucc * w k.castSucc))
        fun ⟨i⟩ ↦ by dsimp; simp only [sq]
      exact heq
    rw [htri]
    have hwk : w k.castSucc = fivePointInvVec k := Fin.snoc_castSucc _ _ k
    have hfk := congrFun fivePointF_invVec k
    simp only [fivePointF, Pi.sub_apply, Pi.zero_apply] at hfk
    change fivePointTrilin w w w k - fivePointInvVec k = 0 at hfk
    linarith
  rcases v with ⟨j⟩
  have hfirst4' : ∀ k : Fin 4,
      ∑ i : FivePointVertex, (fivePointInvProb : Measure FivePointVertex).real {i} *
          (nearestKernel fivePointInvProb 1 2 i).real {⟨k.castSucc⟩} =
        (fivePointInvProb : Measure FivePointVertex).real {⟨k.castSucc⟩} := fun k ↦
    (hfirst4 k).trans (fivePointInvProb_real_singleton ⟨k.castSucc⟩).symm
  refine Fin.lastCases ?_ hfirst4' j
  have htot_prob : ∀ i : FivePointVertex,
      ∑ u : FivePointVertex, (nearestKernel fivePointInvProb 1 2 i).real {u} = 1 := fun i ↦
    (sum_measureReal_singleton Finset.univ (μ := nearestKernel fivePointInvProb 1 2 i)).trans
      (by simp)
  have hsum_all :
      ∑ u : FivePointVertex, ∑ i : FivePointVertex,
        (fivePointInvProb : Measure FivePointVertex).real {i} *
          (nearestKernel fivePointInvProb 1 2 i).real {u} = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, htot_prob, mul_one]
    rw [sum_measureReal_singleton]
    simp
  have hsplit_u : ∀ f : FivePointVertex → ℝ,
      ∑ u : FivePointVertex, f u =
        (∑ k : Fin 4, f ⟨k.castSucc⟩) + f ⟨Fin.last 4⟩ := fun f ↦ by
    have heq := Fintype.sum_equiv
      ⟨FivePointVertex.val, FivePointVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
      f (fun j : Fin 5 ↦ f ⟨j⟩) fun ⟨_⟩ ↦ rfl
    rw [heq, Fin.sum_univ_castSucc]
  rw [hsplit_u] at hsum_all
  have hw_tot : (∑ k : Fin 4, w k.castSucc) + w (Fin.last 4) = 1 := by
    have hs := sum_fivePointTheta fivePointInvVec
    rw [hsplit_u] at hs; exact hs
  have hsum4 : ∑ k : Fin 4, ∑ i : FivePointVertex,
      (fivePointInvProb : Measure FivePointVertex).real {i} *
        (nearestKernel fivePointInvProb 1 2 i).real {⟨k.castSucc⟩} = ∑ k : Fin 4, w k.castSucc :=
    Finset.sum_congr rfl fun k _ ↦ hfirst4 k
  rw [fivePointInvProb_real_singleton]
  change _ = w (Fin.last 4)
  linarith

/-- `fivePointInvProb` is distinct from the uniform distribution on `FivePointVertex`. -/
theorem fivePointInvProb_ne_uniformProb :
    fivePointInvProb ≠ uniformProb FivePointVertex := by
  intro heq
  have h0 := congrArg
    (fun μ : ProbabilityMeasure FivePointVertex ↦ (μ : Measure FivePointVertex).real {⟨0⟩}) heq
  rw [fivePointInvProb_real_singleton, measureReal_def, uniformProb_singleton, card_fivePointVertex,
    ENNReal.toReal_inv, ENNReal.toReal_natCast] at h0
  have hdist : ‖fivePointInvVec - fivePointX0‖ ≤ 1 / 10 ^ 8 := by
    rw [← dist_eq_norm]; exact fivePointInvVec_dist_le.trans_eq (by norm_num)
  have hcomp : |fivePointInvVec 0 - fivePointX0 0| ≤ 1 / 10 ^ 8 :=
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm (fivePointInvVec - fivePointX0) 0).trans hdist
  have hlt : fivePointTheta fivePointInvVec 0 < 1 / 5 := by
    have hle := (abs_le.mp hcomp).2
    have ht0 : fivePointTheta fivePointInvVec 0 = fivePointInvVec 0 := Fin.snoc_castSucc _ _ 0
    have hx00 : fivePointX0 0 = 14896209 / 10 ^ 8 := rfl
    rw [ht0]; linarith
  linarith

/-- Existence of a non-uniform full-support $\pi_{1,2}$-invariant distribution on
`FivePointVertex`. -/
theorem exists_nonuniform_fullSupport_invariant_fivePoint :
    ∃ θ : ProbabilityMeasure FivePointVertex,
      nearestStationary θ 1 2 = θ ∧
        (∀ i : FivePointVertex, 0 < (θ : Measure FivePointVertex) {i}) ∧
        θ ≠ uniformProb FivePointVertex :=
  ⟨fivePointInvProb, nearestStationary_fivePointInvProb, fivePointInvProb_fullSupport,
    fivePointInvProb_ne_uniformProb⟩

/-- Three-decimal approximation of $\theta$ from `mappings_long.tex` Section 5.1. -/
@[expose] def fivePointApproxWeights : Fin 5 → ℝ := ![0.149, 0.188, 0.203, 0.298, 0.162]

/-- Definitional unfolding of `fivePointApproxWeights`. -/
theorem fivePointApproxWeights_def :
    fivePointApproxWeights = ![0.149, 0.188, 0.203, 0.298, 0.162] := rfl

/-- Three-decimal approximation of the transition matrix `K` from `mappings_long.tex` lines
605–612. -/
@[expose] def fivePointApproxK : Fin 5 → Fin 5 → ℝ :=
  ![![0.276, 0.097, 0.304, 0.297, 0.026],
    ![0.111, 0.341, 0.222, 0.089, 0.237],
    ![0.159, 0.265, 0.365, 0.185, 0.026],
    ![0.139, 0.036, 0.118, 0.507, 0.201],
    ![0.083, 0.28, 0.041, 0.298, 0.298]]

/-- Definitional unfolding of `fivePointApproxK`. -/
theorem fivePointApproxK_def :
    fivePointApproxK =
      ![![0.276, 0.097, 0.304, 0.297, 0.026],
        ![0.111, 0.341, 0.222, 0.089, 0.237],
        ![0.159, 0.265, 0.365, 0.185, 0.026],
        ![0.139, 0.036, 0.118, 0.507, 0.201],
        ![0.083, 0.28, 0.041, 0.298, 0.298]] := rfl

private lemma fivePointInvProb_sub_theta0 (i : FivePointVertex) :
    |fivePointTheta fivePointInvVec i.val - fivePointTheta0 i.val| ≤ 4 / 10 ^ 8 := by
  have hdist : ‖fivePointInvVec - fivePointX0‖ ≤ 1 / 10 ^ 8 := by
    rw [← dist_eq_norm]; exact fivePointInvVec_dist_le.trans_eq (by norm_num)
  have heq : fivePointTheta fivePointInvVec i.val - fivePointTheta0 i.val =
      fivePointLift (fivePointInvVec - fivePointX0) i.val := by
    rw [fivePointTheta_eq_add_lift fivePointInvVec]; simp [fivePointTheta0]
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖fivePointLift (fivePointInvVec - fivePointX0) i.val‖
      ≤ ‖fivePointLift (fivePointInvVec - fivePointX0)‖ := norm_le_pi_norm _ _
    _ ≤ 4 * ‖fivePointInvVec - fivePointX0‖ := norm_fivePointLift_le _
    _ ≤ 4 / 10 ^ 8 := by linarith

private def fivePointApproxWeightsInt : Fin 5 → ℤ := ![149, 188, 203, 298, 162]

private lemma fivePointApproxWeights_eq_cast (i : Fin 5) :
    fivePointApproxWeights i = (fivePointApproxWeightsInt i : ℝ) / 1000 := by
  fin_cases i <;> norm_num [fivePointApproxWeights, fivePointApproxWeightsInt]

/-- Each entry of `fivePointInvProb` agrees with `fivePointApproxWeights` to 3 decimal places. -/
theorem fivePointInvProb_approx (i : FivePointVertex) :
    |(fivePointInvProb : Measure FivePointVertex).real {i} -
        fivePointApproxWeights i.val| < 5 / 10 ^ 4 := by
  rw [fivePointInvProb_real_singleton]
  have h1 := fivePointInvProb_sub_theta0 i
  have h2 : |fivePointTheta0 i.val - fivePointApproxWeights i.val| ≤ 45 / 10 ^ 5 := by
    rw [fivePointTheta0_eq_cast, fivePointApproxWeights_eq_cast]
    have hdiff : (fivePointTheta0Int i.val : ℝ) / 10 ^ 8 -
        (fivePointApproxWeightsInt i.val : ℝ) / 1000 =
        ((fivePointTheta0Int i.val - 10 ^ 5 * fivePointApproxWeightsInt i.val : ℤ) : ℝ) /
          10 ^ 8 := by
      push_cast; ring
    rw [hdiff, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 8), abs_intCast_eq_natAbs]
    have hnat : Int.natAbs (fivePointTheta0Int i.val - 10 ^ 5 * fivePointApproxWeightsInt i.val) ≤
        45000 := by
      rcases i with ⟨v⟩; fin_cases v <;> decide
    have hreal : (Int.natAbs (fivePointTheta0Int i.val -
        10 ^ 5 * fivePointApproxWeightsInt i.val) : ℝ) ≤ 45000 := by
      exact_mod_cast hnat
    calc
      (Int.natAbs (fivePointTheta0Int i.val - 10 ^ 5 * fivePointApproxWeightsInt i.val) : ℝ) /
          10 ^ 8
        ≤ 45000 / 10 ^ 8 := by gcongr
      _ = 45 / 10 ^ 5 := by norm_num
  calc
    |fivePointTheta fivePointInvVec i.val - fivePointApproxWeights i.val|
      ≤ |fivePointTheta fivePointInvVec i.val - fivePointTheta0 i.val| +
          |fivePointTheta0 i.val - fivePointApproxWeights i.val| := abs_sub_le _ _ _
    _ ≤ 4 / 10 ^ 8 + 45 / 10 ^ 5 := by linarith
    _ < 5 / 10 ^ 4 := by norm_num

private def fivePointApproxKInt : Fin 5 → Fin 5 → ℤ :=
  ![![276, 97, 304, 297, 26],
    ![111, 341, 222, 89, 237],
    ![159, 265, 365, 185, 26],
    ![139, 36, 118, 507, 201],
    ![83, 280, 41, 298, 298]]

private lemma fivePointApproxK_eq_cast (i j : Fin 5) :
    fivePointApproxK i j = (fivePointApproxKInt i j : ℝ) / 1000 := by
  fin_cases i <;> fin_cases j <;> norm_num [fivePointApproxK, fivePointApproxKInt]

/-- Each entry of the $\pi_{1,2}$ transition matrix for `fivePointInvProb` agrees with
`fivePointApproxK` to 3 decimal places. -/
theorem fivePointInvProb_kernel_approx (i j : FivePointVertex) :
    |(nearestKernel fivePointInvProb 1 2 i).real {j} -
        fivePointApproxK i.val j.val| < 5 / 10 ^ 4 := by
  rw [nearestKernel_fivePoint_eq_trilin]
  simp only [fivePointInvProb_real_singleton]
  let w := fivePointTheta fivePointInvVec
  let w0 := fivePointTheta0
  let s : (Fin 5 → ℝ) → ℝ := fun f ↦
    ∑ u : Fin 5, if fivePointRank i.val j.val < fivePointRank i.val u then f u else 0
  let k0 : ℝ := 2 * w0 j.val * s w0 + w0 j.val ^ 2
  have hw0_b : ∀ u : Fin 5, |w0 u| ≤ 1 := fun u ↦
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm w0 u).trans (norm_fivePointTheta0_le.trans (by norm_num))
  have hdiff_u : ∀ u : Fin 5, |w u - w0 u| ≤ 4 / 10 ^ 8 := fun u ↦
    fivePointInvProb_sub_theta0 ⟨u⟩
  have hw_b : ∀ u : Fin 5, |w u| ≤ 2 := fun u ↦ by
    have hle := abs_sub_le (w u) (w0 u) 0
    simp only [sub_zero] at hle
    linarith [hdiff_u u, hw0_b u]
  have hs0_b : |s w0| ≤ 5 := by
    calc
      |s w0| ≤ ∑ u : Fin 5,
          |if fivePointRank i.val j.val < fivePointRank i.val u then w0 u else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : Fin 5, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ by
          split_ifs; exacts [hw0_b u, by norm_num]
      _ = 5 := by simp
  have hs_diff : |s w - s w0| ≤ 20 / 10 ^ 8 := by
    have hsub : s w - s w0 = ∑ u : Fin 5,
        if fivePointRank i.val j.val < fivePointRank i.val u then w u - w0 u else 0 := by
      dsimp [s]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
    rw [hsub]
    calc
      |∑ u : Fin 5, if fivePointRank i.val j.val < fivePointRank i.val u then w u - w0 u else 0|
        ≤ ∑ u : Fin 5,
            |if fivePointRank i.val j.val < fivePointRank i.val u then w u - w0 u else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : Fin 5, (4 / 10 ^ 8 : ℝ) := Finset.sum_le_sum fun u _ ↦ by
          split_ifs; exacts [hdiff_u u, by norm_num]
      _ = 20 / 10 ^ 8 := by simp; ring
  have hk_diff : |2 * w j.val * s w + w j.val ^ 2 - k0| ≤ 2 / 10 ^ 6 := by
    have hid : 2 * w j.val * s w + w j.val ^ 2 - k0 =
        2 * w j.val * (s w - s w0) + (w j.val - w0 j.val) * (2 * s w0 + w j.val + w0 j.val) := by
      dsimp [k0]; ring
    rw [hid]
    have hadd := abs_add_le (2 * w j.val * (s w - s w0))
      ((w j.val - w0 j.val) * (2 * s w0 + w j.val + w0 j.val))
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hadd
    have hmid : |2 * s w0 + w j.val + w0 j.val| ≤ 13 := by
      have ha1 := abs_add_le (2 * s w0 + w j.val) (w0 j.val)
      have ha2 := abs_add_le (2 * s w0) (w j.val)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha2
      linarith [hs0_b, hw_b j.val, hw0_b j.val]
    have hm1 : 2 * |w j.val| * |s w - s w0| ≤ 2 * 2 * (20 / 10 ^ 8) := by gcongr; exact hw_b j.val
    have hm2 : |w j.val - w0 j.val| * |2 * s w0 + w j.val + w0 j.val| ≤ (4 / 10 ^ 8) * 13 := by
      gcongr; exact hdiff_u j.val
    linarith
  have hk0_approx : |k0 - fivePointApproxK i.val j.val| ≤ 495 / 10 ^ 6 := by
    let k0Int : ℤ :=
      2 * fivePointTheta0Int j.val *
          (∑ u : Fin 5, if fivePointRank i.val j.val < fivePointRank i.val u then
            fivePointTheta0Int u else 0) +
        fivePointTheta0Int j.val ^ 2
    have hk0_eq : k0 = (k0Int : ℝ) / 10 ^ 16 := by
      have hs0_eq : s w0 = ((∑ u : Fin 5,
          if fivePointRank i.val j.val < fivePointRank i.val u then
            fivePointTheta0Int u else 0 : ℤ) : ℝ) / 10 ^ 8 := by
        dsimp [s, w0]
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs
        · exact fivePointTheta0_eq_cast u
        · simp
      dsimp [k0, k0Int, w0]
      rw [hs0_eq, fivePointTheta0_eq_cast j.val]
      push_cast; ring
    rw [hk0_eq, fivePointApproxK_eq_cast]
    have hdiff : (k0Int : ℝ) / 10 ^ 16 - (fivePointApproxKInt i.val j.val : ℝ) / 1000 =
        ((k0Int - 10 ^ 13 * fivePointApproxKInt i.val j.val : ℤ) : ℝ) / 10 ^ 16 := by
      push_cast; ring
    rw [hdiff, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 16), abs_intCast_eq_natAbs]
    have hnat : Int.natAbs (k0Int - 10 ^ 13 * fivePointApproxKInt i.val j.val) ≤
        495 * 10 ^ 10 := by
      rcases i with ⟨iv⟩; rcases j with ⟨jv⟩
      fin_cases iv <;> fin_cases jv <;> decide
    have hreal : (Int.natAbs (k0Int - 10 ^ 13 * fivePointApproxKInt i.val j.val) : ℝ) ≤
        495 * 10 ^ 10 := by
      exact_mod_cast hnat
    calc
      (Int.natAbs (k0Int - 10 ^ 13 * fivePointApproxKInt i.val j.val) : ℝ) / 10 ^ 16
        ≤ 495 * 10 ^ 10 / 10 ^ 16 := by gcongr
      _ = 495 / 10 ^ 6 := by norm_num
  calc
    |2 * w j.val * s w + w j.val ^ 2 - fivePointApproxK i.val j.val|
      ≤ |2 * w j.val * s w + w j.val ^ 2 - k0| + |k0 - fivePointApproxK i.val j.val| :=
        abs_sub_le _ _ _
    _ ≤ 2 / 10 ^ 6 + 495 / 10 ^ 6 := by linarith
    _ < 5 / 10 ^ 4 := by norm_num

end FivePointExample

end Papers.arxiv_2403_18153
