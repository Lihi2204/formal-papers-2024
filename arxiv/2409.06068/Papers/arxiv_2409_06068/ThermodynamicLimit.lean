module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "The nerd
   snipers problem", arXiv:2409.06068, https://arxiv.org/abs/2409.06068. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import PaperLib.Probability.StochasticGeometry.UnitSquareGeometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2409_06068.PoissonModel

import PaperLib.Probability.Distributions.PoissonFactorialLimit
import PaperLib.Probability.Distributions.CountConvergence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Finite-$N$ Square Model and Thermodynamic Limit

This module formalizes the finite-$N$ nearest-neighbor sniping model on $[-L/2, L/2]^2$ and
$[0, 1]^2$, and proves the thermodynamic limit theorem $P = \lim_{N \to \infty} P_N$ connecting the
finite-$N$ unscathed proportion to the unit-intensity planar Poisson point-process probability
`unscathedProb` (and hence to $c_2 - c_3 + c_4 - c_5$).

## Main declarations

- Finite-$N$ model: `SnipesInTuple`, `IsUnscathedInTuple`, `unscathedProportion`,
  `expectedUnscathedProp`, `expectedUnscathedProp_zero`, `expectedUnscathedProp_one`,
  `expectedUnscathedProp_two`, `expectedUnscathedProp_three`, `expectedUnscathedProp_eq_one`,
  `expectedUnscathedProp_eq_standardUnitSquareMeasure`,
  `expectedUnscathedProp_eq_measureReal_isUnscathedInTuple` (in `Papers.«arxiv-2409.06068»`).
- Shield geometry: `shieldCenter`, `shieldBall`, `shieldOpenBall`, `exists_shieldBall_dist_lt_norm`,
  `snipeOriginSet_restrict_ball_eq_of_shield`, `SnipesOrigin`, `originUnscathedTuple`,
  `forall_not_snipesOrigin_iff_restrict_of_shield`.
- Thermodynamic limit: `tendsto_expectedUnscathedProp_one`, `tendsto_expectedUnscathedProp`,
  `tendsto_expectedUnscathedProp_seq`, `tendsto_expectedUnscathedProp_alternating_sum`.

## Source correspondence

- `main.tex`, Section 1 (`\label{prob.main}`).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped BigOperators ENNReal NNReal Real ProbabilityTheory Topology

namespace Papers.arxiv_2409_06068

/-! ### 1. Finite-$N$ Square Nearest-Neighbor Sniping Model -/

section FiniteModel

/-- Point `i` strictly snipes point `j` in `x : Fin N → ℝ²` when `i ≠ j` and `x j` is strictly
closer to `x i` than any other `x k`. -/
def SnipesInTuple {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i j : Fin N) : Prop :=
  i ≠ j ∧ ∀ k : Fin N, k ≠ i → k ≠ j → dist (x i) (x j) < dist (x i) (x k)
theorem snipesInTuple_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i j : Fin N) :
    SnipesInTuple x i j =
      (i ≠ j ∧ ∀ k : Fin N, k ≠ i → k ≠ j → dist (x i) (x j) < dist (x i) (x k)) := rfl
@[simp, grind =] theorem snipesInTuple_iff {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (i j : Fin N) : SnipesInTuple x i j ↔
      i ≠ j ∧ ∀ k : Fin N, k ≠ i → k ≠ j → dist (x i) (x j) < dist (x i) (x k) := Iff.rfl

/-- Point `j` is unscathed in `x` when no point `i` snipes `j`. -/
def IsUnscathedInTuple {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin N) : Prop :=
  ∀ i : Fin N, ¬ SnipesInTuple x i j
theorem isUnscathedInTuple_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin N) :
    IsUnscathedInTuple x j = (∀ i : Fin N, ¬ SnipesInTuple x i j) := rfl
@[simp, grind =] theorem isUnscathedInTuple_iff {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (j : Fin N) : IsUnscathedInTuple x j ↔ ∀ i : Fin N, ¬ SnipesInTuple x i j := Iff.rfl

theorem snipesInTuple_comp_isometry {N : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Isometry f)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i j : Fin N) :
    SnipesInTuple (f ∘ x) i j ↔ SnipesInTuple x i j := by
  simp only [snipesInTuple_iff, Function.comp_apply, hf.dist_eq]
theorem isUnscathedInTuple_comp_isometry {N : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Isometry f)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin N) :
    IsUnscathedInTuple (f ∘ x) j ↔ IsUnscathedInTuple x j := by
  simp only [isUnscathedInTuple_iff, snipesInTuple_comp_isometry hf]
theorem snipesInTuple_smul {N : ℕ} {c : ℝ} (hc : 0 < c)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i j : Fin N) :
    SnipesInTuple (fun t ↦ c • x t) i j ↔ SnipesInTuple x i j := by
  simp only [snipesInTuple_iff, dist_smul₀, Real.norm_of_nonneg hc.le, mul_lt_mul_iff_right₀ hc]
theorem isUnscathedInTuple_smul {N : ℕ} {c : ℝ} (hc : 0 < c)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin N) :
    IsUnscathedInTuple (fun t ↦ c • x t) j ↔ IsUnscathedInTuple x j := by
  simp only [isUnscathedInTuple_iff, snipesInTuple_smul hc]

theorem snipesInTuple_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N))
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (i j : Fin N) :
    SnipesInTuple (x ∘ σ) i j ↔ SnipesInTuple x (σ i) (σ j) := by
  refine ⟨fun ⟨hij, hk⟩ ↦ ⟨σ.injective.ne hij, fun k hki hkj ↦ ?_⟩,
    fun ⟨hij, hk⟩ ↦ ⟨fun h ↦ hij (congrArg σ h), fun k hki hkj ↦ ?_⟩⟩
  · simpa using hk (σ.symm k) (fun h ↦ hki (by simp [← h])) (fun h ↦ hkj (by simp [← h]))
  · exact hk (σ k) (σ.injective.ne hki) (σ.injective.ne hkj)
theorem isUnscathedInTuple_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N))
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin N) :
    IsUnscathedInTuple (x ∘ σ) j ↔ IsUnscathedInTuple x (σ j) :=
  ⟨fun h i hi ↦ h (σ.symm i) ((snipesInTuple_comp_perm σ x (σ.symm i) j).mpr (by simpa using hi)),
    fun h i hi ↦ h (σ i) ((snipesInTuple_comp_perm σ x i j).mp hi)⟩

theorem isOpen_snipesInTuple (N : ℕ) (i j : Fin N) :
    IsOpen {x : Fin N → EuclideanSpace ℝ (Fin 2) | SnipesInTuple x i j} := by
  by_cases hij : i = j
  · simp [SnipesInTuple, hij]
  · rw [show {x : Fin N → EuclideanSpace ℝ (Fin 2) | SnipesInTuple x i j} =
        ⋂ (k : Fin N) (_ : k ≠ i) (_ : k ≠ j), {x | dist (x i) (x j) < dist (x i) (x k)} by
      ext x; simp [SnipesInTuple, hij]]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt ((continuous_apply i).dist (continuous_apply j))
        ((continuous_apply i).dist (continuous_apply k))
theorem measurableSet_snipesInTuple (N : ℕ) (i j : Fin N) :
    MeasurableSet {x : Fin N → EuclideanSpace ℝ (Fin 2) | SnipesInTuple x i j} :=
  (isOpen_snipesInTuple N i j).measurableSet
theorem isClosed_isUnscathedInTuple (N : ℕ) (j : Fin N) :
    IsClosed {x : Fin N → EuclideanSpace ℝ (Fin 2) | IsUnscathedInTuple x j} := by
  rw [show {x : Fin N → EuclideanSpace ℝ (Fin 2) | IsUnscathedInTuple x j} =
      ⋂ i : Fin N, {x | SnipesInTuple x i j}ᶜ by ext x; simp [IsUnscathedInTuple]]
  exact isClosed_iInter fun i ↦ (isOpen_snipesInTuple N i j).isClosed_compl
theorem measurableSet_isUnscathedInTuple (N : ℕ) (j : Fin N) :
    MeasurableSet {x : Fin N → EuclideanSpace ℝ (Fin 2) | IsUnscathedInTuple x j} :=
  (isClosed_isUnscathedInTuple N j).measurableSet

/-- Proportion of unscathed points in `x : Fin N → ℝ²` (totalized to `0` for `N = 0`). -/
def unscathedProportion {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ j : Fin N, {y | IsUnscathedInTuple y j}.indicator (fun _ ↦ (1 : ℝ)) x) / (N : ℝ)
theorem unscathedProportion_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    unscathedProportion x =
      (∑ j : Fin N, {y | IsUnscathedInTuple y j}.indicator (fun _ ↦ (1 : ℝ)) x) / (N : ℝ) := rfl
theorem unscathedProportion_eq_card_div {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    [DecidablePred (IsUnscathedInTuple x)] :
    unscathedProportion x =
      ((Finset.univ.filter fun j ↦ IsUnscathedInTuple x j).card : ℝ) / (N : ℝ) := by
  rw [unscathedProportion_def, Finset.card_filter, Nat.cast_sum]
  refine congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun j _ ↦ ?_)
  by_cases h : IsUnscathedInTuple x j <;>
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte, Nat.cast_one, Nat.cast_zero]
theorem unscathedProportion_nonneg {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ unscathedProportion x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (Nat.cast_nonneg N)
theorem unscathedProportion_le_one {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    unscathedProportion x ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [unscathedProportion_def]
  · refine (div_le_one (Nat.cast_pos.mpr hN)).mpr
      ((Finset.sum_le_sum fun j _ ↦
        show {y | IsUnscathedInTuple y j}.indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 from by
          rw [Set.indicator_apply]; split_ifs <;> norm_num).trans_eq (by simp))
@[simp] theorem unscathedProportion_zero (x : Fin 0 → EuclideanSpace ℝ (Fin 2)) :
    unscathedProportion x = 0 := by simp [unscathedProportion_def]
@[simp] theorem unscathedProportion_one (x : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    unscathedProportion x = 1 := by
  have hu : IsUnscathedInTuple x 0 := fun i hi ↦ hi.1 (Subsingleton.elim i 0)
  rw [unscathedProportion_def, Fin.sum_univ_one,
    Set.indicator_of_mem (show x ∈ {y | IsUnscathedInTuple y 0} from hu), Nat.cast_one, div_one]
@[simp] theorem unscathedProportion_two (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    unscathedProportion x = 0 := by
  have hnu (j : Fin 2) : ¬ IsUnscathedInTuple x j := by
    fin_cases j
    · exact fun h ↦ h 1 ⟨by decide, fun k _ _ ↦ by fin_cases k <;> contradiction⟩
    · exact fun h ↦ h 0 ⟨by decide, fun k _ _ ↦ by fin_cases k <;> contradiction⟩
  rw [unscathedProportion_def]; simp only [Fin.sum_univ_two,
    Set.indicator_of_notMem (show x ∉ {y | IsUnscathedInTuple y 0} from hnu 0),
    Set.indicator_of_notMem (show x ∉ {y | IsUnscathedInTuple y 1} from hnu 1), add_zero, zero_div]
private lemma unscathedProportion_congr {N : ℕ} {x y : Fin N → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ j, IsUnscathedInTuple x j ↔ IsUnscathedInTuple y j) :
    unscathedProportion x = unscathedProportion y := by
  classical
  rw [unscathedProportion_def, unscathedProportion_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Set.indicator_apply, Set.indicator_apply]; simp only [mem_ofPred_eq, h j]
theorem unscathedProportion_comp_isometry {N : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Isometry f)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    unscathedProportion (f ∘ x) = unscathedProportion x :=
  unscathedProportion_congr fun j ↦ isUnscathedInTuple_comp_isometry hf x j
theorem unscathedProportion_smul {N : ℕ} {c : ℝ} (hc : 0 < c)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    unscathedProportion (fun t ↦ c • x t) = unscathedProportion x :=
  unscathedProportion_congr fun j ↦ isUnscathedInTuple_smul hc x j
@[fun_prop] theorem measurable_unscathedProportion (N : ℕ) :
    Measurable (unscathedProportion (N := N)) :=
  (Finset.measurable_sum _ fun j _ ↦
    measurable_const.indicator (measurableSet_isUnscathedInTuple N j)).div_const _
theorem integrable_unscathedProportion (N : ℕ)
    (μ : Measure (Fin N → EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ] :
    Integrable (unscathedProportion (N := N)) μ :=
  Integrable.of_bound (measurable_unscathedProportion N).aestronglyMeasurable 1 (ae_of_all _ fun x ↦
    by rw [Real.norm_of_nonneg (unscathedProportion_nonneg x)]; exact unscathedProportion_le_one x)

/-- Expected unscathed proportion `P_N` for `N` i.i.d. uniform points in `[-L/2, L/2]^2`. -/
def expectedUnscathedProp (N : ℕ) (L : ℝ) : ℝ :=
  ∫ x : Fin N → EuclideanSpace ℝ (Fin 2), unscathedProportion x
    ∂uniformSampleMeasure (Fin N) (uniformSquareMeasure L)
theorem expectedUnscathedProp_def (N : ℕ) (L : ℝ) :
    expectedUnscathedProp N L =
      ∫ x : Fin N → EuclideanSpace ℝ (Fin 2), unscathedProportion x
        ∂uniformSampleMeasure (Fin N) (uniformSquareMeasure L) := rfl
theorem expectedUnscathedProp_nonneg (N : ℕ) (L : ℝ) : 0 ≤ expectedUnscathedProp N L :=
  integral_nonneg fun x ↦ unscathedProportion_nonneg x
theorem expectedUnscathedProp_le_one (N : ℕ) {L : ℝ} (hL : 0 < L) :
    expectedUnscathedProp N L ≤ 1 := by
  have := isProbabilityMeasure_uniformSquareMeasure hL; rw [expectedUnscathedProp_def]
  exact (integral_mono (integrable_unscathedProportion N _) (integrable_const 1)
    fun x ↦ unscathedProportion_le_one x).trans_eq (by simp)
@[simp] theorem expectedUnscathedProp_zero (L : ℝ) : expectedUnscathedProp 0 L = 0 := by
  simp [expectedUnscathedProp_def]
theorem expectedUnscathedProp_one {L : ℝ} (hL : 0 < L) : expectedUnscathedProp 1 L = 1 := by
  have := isProbabilityMeasure_uniformSquareMeasure hL; simp [expectedUnscathedProp_def]
@[simp] theorem expectedUnscathedProp_two (L : ℝ) : expectedUnscathedProp 2 L = 0 := by
  simp [expectedUnscathedProp_def]

/-- Exact finite-`N` witness for `N = 3`: for almost every triple in `[-L/2, L/2]^2` (`0 < L`),
the closest pair snipe each other and the third point is unscathed, giving `P_3(L) = 1 / 3`. -/
theorem expectedUnscathedProp_three {L : ℝ} (hL : 0 < L) : expectedUnscathedProp 3 L = 1 / 3 := by
  have := isProbabilityMeasure_uniformSquareMeasure hL
  have hae : (fun x : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ unscathedProportion x) =ᵐ[
      uniformSampleMeasure (Fin 3) (uniformSquareMeasure L)] fun _ ↦ (1 / 3 : ℝ) := by
    classical
    filter_upwards [ae_pairwise_dist_ne_uniformSquareMeasure (ι := Fin 3) hL] with x hdist
    have hcase (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
        (h1 : dist (x a) (x b) < dist (x a) (x c))
        (h2 : dist (x a) (x b) < dist (x b) (x c)) : unscathedProportion x = 1 / 3 := by
      have hu (k : Fin 3) : k = a ∨ k = b ∨ k = c := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          first | contradiction | (fin_cases k <;> simp)
      have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ IsUnscathedInTuple x j) = {c} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hj ↦ ?_, fun hj i hi ↦ ?_⟩
        · rcases hu j with rfl | rfl | rfl
          · exact (hj b ⟨hab.symm, fun k hkb hka ↦ by
              rcases hu k with rfl | rfl | rfl <;>
                first | contradiction | simpa [dist_comm] using h2⟩).elim
          · exact (hj a ⟨hab, fun k hka hkb ↦ by
              rcases hu k with rfl | rfl | rfl <;> first | contradiction | exact h1⟩).elim
          · rfl
        · subst hj; rcases hu i with rfl | rfl | rfl
          · exact (hi.2 b hab.symm hbc).not_gt h1
          · exact (hi.2 a hab hac).not_gt (by simpa [dist_comm] using h2)
          · exact hi.1 rfl
      rw [unscathedProportion_eq_card_div, hfilt, Finset.card_singleton]; norm_num
    have hneq (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
        dist (x a) (x b) ≠ dist (x a) (x c) := hdist a b a c hab hac fun h ↦ by
      rcases (h ▸ Set.mem_insert_of_mem a rfl : b ∈ ({a, c} : Set (Fin 3))) with rfl | rfl <;>
        contradiction
    rcases lt_or_gt_of_ne (hneq 0 1 2 (by decide) (by decide) (by decide)) with h012 | h021
    · rcases lt_or_gt_of_ne (show dist (x 0) (x 1) ≠ dist (x 1) (x 2) by
          simpa [dist_comm] using hneq 1 0 2 (by decide) (by decide) (by decide)) with h12 | h21
      · exact hcase 0 1 2 (by decide) (by decide) (by decide) h012 h12
      · exact hcase 1 2 0 (by decide) (by decide) (by decide)
          (by simpa [dist_comm] using h21) (by simpa [dist_comm] using h21.trans h012)
    · rcases lt_or_gt_of_ne (show dist (x 0) (x 2) ≠ dist (x 1) (x 2) by
          simpa [dist_comm] using hneq 2 0 1 (by decide) (by decide) (by decide)) with h02 | h12
      · exact hcase 0 2 1 (by decide) (by decide) (by decide) h021 (by simpa [dist_comm] using h02)
      · exact hcase 1 2 0 (by decide) (by decide) (by decide)
          (by simpa [dist_comm] using h12.trans h021) (by simpa [dist_comm] using h12)
  rw [expectedUnscathedProp_def, integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul,
    one_mul]

private lemma isFiniteMeasure_uniformSquareMeasure (L : ℝ) :
    IsFiniteMeasure (uniformSquareMeasure L) := by
  rcases le_or_gt L 0 with hL | hL
  · rw [uniformSquareMeasure_of_nonpos hL]; infer_instance
  · have := isProbabilityMeasure_uniformSquareMeasure hL; infer_instance

private lemma centeredSquare_eq_set (L : ℝ) :
    EuclideanGeometry.centeredSquare L =
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ p 1 ∈ Set.Icc (-(L / 2)) (L / 2)} := by
  ext p; simp [EuclideanGeometry.mem_centeredSquare_iff, neg_div]

private lemma measurePreserving_smul_uniformSquareMeasure {L : ℝ} (hL : 0 < L) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦ L • p)
      (uniformSquareMeasure 1) (uniformSquareMeasure L) := by
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦ L • p :=
    (continuous_const_smul L).measurable
  refine ⟨hm, ?_⟩
  have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ L • p) ⁻¹' EuclideanGeometry.centeredSquare L =
      EuclideanGeometry.centeredSquare 1 := by
    ext p; simp only [mem_preimage, EuclideanGeometry.mem_centeredSquare_iff, mem_Icc,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨fun ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ ↦ ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith,
      by nlinarith⟩⟩, fun ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ ↦ ⟨⟨by nlinarith, by nlinarith⟩,
      ⟨by nlinarith, by nlinarith⟩⟩⟩
  ext s hs
  rw [uniformSquareMeasure_def, Measure.map_smul _ hm.aemeasurable, smul_apply,
    Measure.map_apply hm hs, Measure.restrict_apply (hm hs), ← centeredSquare_eq_set, ← hpre,
    ← preimage_inter,
    ← Measure.map_apply hm (hs.inter (EuclideanGeometry.measurableSet_centeredSquare L)),
    show Measure.map (fun p : EuclideanSpace ℝ (Fin 2) ↦ L • p) volume =
      ENNReal.ofReal |(L ^ 2)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin 2))) by
      simpa [finrank_euclideanSpace_fin] using
        Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin 2))) hL.ne',
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hL.le 2)), smul_apply, smul_eq_mul, smul_eq_mul]
  conv_rhs => rw [uniformSquareMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    ← centeredSquare_eq_set]
  simp [ENNReal.ofReal_inv_of_pos (pow_pos hL 2)]

/-- Scale invariance of the finite-$N$ expected unscathed proportion: `P_N(L) = P_N(1)` for all
`0 < L`. -/
theorem expectedUnscathedProp_eq_one {N : ℕ} {L : ℝ} (hL : 0 < L) :
    expectedUnscathedProp N L = expectedUnscathedProp N 1 := by
  have := isProbabilityMeasure_uniformSquareMeasure hL
  have hmp : MeasurePreserving (fun (x : Fin N → EuclideanSpace ℝ (Fin 2)) i ↦ L • x i)
      (uniformSampleMeasure (Fin N) (uniformSquareMeasure 1))
      (uniformSampleMeasure (Fin N) (uniformSquareMeasure L)) := by
    rw [uniformSampleMeasure_def, uniformSampleMeasure_def]
    exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_smul_uniformSquareMeasure hL
  rw [expectedUnscathedProp_def, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (measurable_unscathedProportion N).aestronglyMeasurable, expectedUnscathedProp_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ unscathedProportion_smul hL x)

/-- Equivalence with the standard unit square `[0, 1]^2` under `standardUnitSquareMeasure`. -/
theorem expectedUnscathedProp_eq_standardUnitSquareMeasure (N : ℕ) :
    expectedUnscathedProp N 1 =
      ∫ x : Fin N → EuclideanSpace ℝ (Fin 2), unscathedProportion x
        ∂uniformSampleMeasure (Fin N) standardUnitSquareMeasure := by
  have hmp : MeasurePreserving (fun (x : Fin N → EuclideanSpace ℝ (Fin 2)) i ↦
      unitSquareShiftEquiv (x i))
      (uniformSampleMeasure (Fin N) (uniformSquareMeasure 1))
      (uniformSampleMeasure (Fin N) standardUnitSquareMeasure) := by
    rw [uniformSampleMeasure_def, uniformSampleMeasure_def]
    exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_unitSquareShiftEquiv
  rw [expectedUnscathedProp_def, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (measurable_unscathedProportion N).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun x ↦
    (unscathedProportion_comp_isometry unitSquareShiftEquiv.isometry x).symm)

/-- Index-symmetry reduction: for `1 ≤ N` and any `j : Fin N`, `expectedUnscathedProp N L` equals
the probability that vertex `j` is unscathed. -/
theorem expectedUnscathedProp_eq_measureReal_isUnscathedInTuple {N : ℕ} (hN : 1 ≤ N) (L : ℝ)
    (j : Fin N) :
    expectedUnscathedProp N L =
      (uniformSampleMeasure (Fin N) (uniformSquareMeasure L)).real
        {x | IsUnscathedInTuple x j} := by
  have := isFiniteMeasure_uniformSquareMeasure L
  have : IsFiniteMeasure (uniformSampleMeasure (Fin N) (uniformSquareMeasure L)) := by
    rw [uniformSampleMeasure_def]; infer_instance
  have hsym (i : Fin N) :
      (uniformSampleMeasure (Fin N) (uniformSquareMeasure L)).real {x | IsUnscathedInTuple x i} =
        (uniformSampleMeasure (Fin N) (uniformSquareMeasure L)).real
          {x | IsUnscathedInTuple x j} := by
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2))
        (Equiv.swap i j)) ⁻¹' {x | IsUnscathedInTuple x i} = {x | IsUnscathedInTuple x j} := by
      ext x; simp only [mem_preimage, mem_ofPred_eq, show
        (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2))
          (Equiv.swap i j) x) = x ∘ (Equiv.swap i j).symm from funext fun k ↦ by
            simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft],
        isUnscathedInTuple_comp_perm, Equiv.symm_swap, Equiv.swap_apply_left]
    rw [measureReal_def, measureReal_def, ← hpre, uniformSampleMeasure_def,
      (measurePreserving_piCongrLeft (fun _ : Fin N ↦ uniformSquareMeasure L)
        (Equiv.swap i j)).measure_preimage
        (measurableSet_isUnscathedInTuple N i).nullMeasurableSet]
  rw [expectedUnscathedProp_def, show unscathedProportion (N := N) = fun x ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, {y | IsUnscathedInTuple y i}.indicator (fun _ ↦ (1 : ℝ)) x by
    ext x; rw [unscathedProportion_def, div_eq_inv_mul], integral_const_mul,
    integral_finsetSum _ fun i _ ↦
      (integrable_const (1 : ℝ)).indicator (measurableSet_isUnscathedInTuple N i)]
  simp_rw [integral_indicator (measurableSet_isUnscathedInTuple N _), setIntegral_const,
    smul_eq_mul, mul_one, hsym, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)]

/-- Almost-sure equivalence between strict `<` and non-strict `≤` sniping under
`uniformSampleMeasure (Fin N) (uniformSquareMeasure L)` (`0 < L`). -/
theorem ae_snipesInTuple_iff_le {N : ℕ} {L : ℝ} (hL : 0 < L) :
    ∀ᵐ x ∂uniformSampleMeasure (Fin N) (uniformSquareMeasure L), ∀ i j : Fin N,
      SnipesInTuple x i j ↔
        (i ≠ j ∧ ∀ k : Fin N, k ≠ i → k ≠ j → dist (x i) (x j) ≤ dist (x i) (x k)) := by
  filter_upwards [ae_pairwise_dist_ne_uniformSquareMeasure (ι := Fin N) hL] with x hdist i j
  refine ⟨fun ⟨hij, hk⟩ ↦ ⟨hij, fun k hki hkj ↦ (hk k hki hkj).le⟩,
    fun ⟨hij, hk⟩ ↦ ⟨hij, fun k hki hkj ↦ lt_of_le_of_ne (hk k hki hkj) ?_⟩⟩
  refine hdist i j i k hij hki.symm fun hset ↦ ?_
  rcases hset ▸ Set.mem_insert_of_mem i rfl with rfl | rfl <;> contradiction

/-- Almost-sure tie-free equivalence for `IsUnscathedInTuple` (`0 < L`). -/
theorem ae_isUnscathedInTuple_iff_le {N : ℕ} {L : ℝ} (hL : 0 < L) :
    ∀ᵐ x ∂uniformSampleMeasure (Fin N) (uniformSquareMeasure L), ∀ j : Fin N,
      IsUnscathedInTuple x j ↔
        ∀ i : Fin N, ¬ (i ≠ j ∧ ∀ k : Fin N, k ≠ i → k ≠ j →
          dist (x i) (x j) ≤ dist (x i) (x k)) := by
  filter_upwards [ae_snipesInTuple_iff_le (N := N) hL] with x hx j
  simp only [isUnscathedInTuple_iff, hx]

end FiniteModel

/-! ### 2. Twelve-Ball Shield Geometry and Localization -/

section ShieldGeometry

/-- Center `(s / 2) • unitDir (k * π / 6)` of the `k`-th angular shield ball at scale `s`. -/
def shieldCenter (s : ℝ) (k : Fin 12) : EuclideanSpace ℝ (Fin 2) :=
  (s / 2) • EuclideanGeometry.unitDir ((k : ℝ) * (Real.pi / 6))
theorem shieldCenter_def (s : ℝ) (k : Fin 12) :
    shieldCenter s k = (s / 2) • EuclideanGeometry.unitDir ((k : ℝ) * (Real.pi / 6)) := rfl

/-- Closed shield ball `Metric.closedBall (shieldCenter s k) (s / 8)` at scale `s`. -/
def shieldBall (s : ℝ) (k : Fin 12) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (shieldCenter s k) (s / 8)
theorem shieldBall_def (s : ℝ) (k : Fin 12) :
    shieldBall s k = Metric.closedBall (shieldCenter s k) (s / 8) := rfl
@[simp, grind =] theorem mem_shieldBall_iff (s : ℝ) (k : Fin 12) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ shieldBall s k ↔ dist q (shieldCenter s k) ≤ s / 8 := Iff.rfl

/-- Open shield ball `Metric.ball (shieldCenter s k) (s / 8)` at scale `s`. -/
def shieldOpenBall (s : ℝ) (k : Fin 12) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (shieldCenter s k) (s / 8)
theorem shieldOpenBall_def (s : ℝ) (k : Fin 12) :
    shieldOpenBall s k = Metric.ball (shieldCenter s k) (s / 8) := rfl
@[simp, grind =] theorem mem_shieldOpenBall_iff (s : ℝ) (k : Fin 12)
    (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ shieldOpenBall s k ↔ dist q (shieldCenter s k) < s / 8 := Iff.rfl
theorem isOpen_shieldOpenBall (s : ℝ) (k : Fin 12) : IsOpen (shieldOpenBall s k) :=
  Metric.isOpen_ball
theorem measurableSet_shieldOpenBall (s : ℝ) (k : Fin 12) : MeasurableSet (shieldOpenBall s k) :=
  (isOpen_shieldOpenBall s k).measurableSet
theorem shieldOpenBall_subset_shieldBall (s : ℝ) (k : Fin 12) :
    shieldOpenBall s k ⊆ shieldBall s k := Metric.ball_subset_closedBall
theorem norm_shieldCenter {s : ℝ} (hs : 0 ≤ s) (k : Fin 12) : ‖shieldCenter s k‖ = s / 2 := by
  rw [shieldCenter_def, norm_smul, Real.norm_of_nonneg (by linarith),
    EuclideanGeometry.norm_unitDir, mul_one]
theorem shieldBall_subset_ball {s : ℝ} (hs : 0 < s) (k : Fin 12) :
    shieldBall s k ⊆ Metric.ball 0 s := fun q hq ↦ by
  rw [Metric.mem_ball, dist_zero_right]
  have htr : ‖q‖ ≤ dist q (shieldCenter s k) + ‖shieldCenter s k‖ := by
    simpa [dist_zero_right] using dist_triangle q (shieldCenter s k) 0
  linarith [mem_shieldBall_iff s k q |>.mp hq, norm_shieldCenter hs.le k]
theorem shieldBall_subset_ball_two_mul {s : ℝ} (hs : 0 < s) (k : Fin 12) :
    shieldBall s k ⊆ Metric.ball 0 (2 * s) :=
  (shieldBall_subset_ball hs k).trans (Metric.ball_subset_ball (by linarith))
theorem shieldOpenBall_subset_ball_two_mul {s : ℝ} (hs : 0 < s) (k : Fin 12) :
    shieldOpenBall s k ⊆ Metric.ball 0 (2 * s) :=
  (shieldOpenBall_subset_shieldBall s k).trans (shieldBall_subset_ball_two_mul hs k)
theorem volume_shieldOpenBall {s : ℝ} (hs : 0 ≤ s) (k : Fin 12) :
    volume (shieldOpenBall s k) = ENNReal.ofReal (Real.pi * (s / 8) ^ 2) := by
  rw [shieldOpenBall_def, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (pow_nonneg (by linarith) 2), mul_comm]
theorem volume_real_shieldOpenBall {s : ℝ} (hs : 0 ≤ s) (k : Fin 12) :
    volume.real (shieldOpenBall s k) = Real.pi * (s / 8) ^ 2 := by
  rw [measureReal_def, volume_shieldOpenBall hs k,
    ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (sq_nonneg _))]
private lemma cos_pi_div_twelve_gt : (17 / 20 : ℝ) < Real.cos (Real.pi / 12) := by
  have h1 : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 12) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hsq : (17 / 10 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith [Real.cos_pi_div_six]

/-- **Twelve-ball shield lemma**: if `0 < s`, `s ≤ ‖z‖`, and `q k ∈ shieldBall s k` for all
`k : Fin 12`, then some `q k` satisfies `dist z (q k) < ‖z‖`. -/
theorem exists_shieldBall_dist_lt_norm {s : ℝ} (hs : 0 < s)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : s ≤ ‖z‖)
    {q : Fin 12 → EuclideanSpace ℝ (Fin 2)} (hq : ∀ k, q k ∈ shieldBall s k) :
    ∃ k : Fin 12, dist z (q k) < ‖z‖ := by
  set θ : ℝ := arg02pi z; have hθ : θ ∈ Set.Ico 0 (2 * Real.pi) := arg02pi_mem_Ico z
  have hz_eq : z = ‖z‖ • EuclideanGeometry.unitDir θ := by
    ext i; fin_cases i <;> dsimp
    · rw [EuclideanGeometry.unitDir_apply_zero]; exact (eq_norm_mul_cos_sin_arg02pi z).1
    · rw [EuclideanGeometry.unitDir_apply_one]; exact (eq_norm_mul_cos_sin_arg02pi z).2
  set m : ℕ := Nat.floor (θ / (Real.pi / 6) + 1 / 2)
  have hm_nn : 0 ≤ θ / (Real.pi / 6) + 1 / 2 :=
    add_nonneg (div_nonneg hθ.1 (by positivity)) (by norm_num)
  have hm_lo : (m : ℝ) ≤ θ / (Real.pi / 6) + 1 / 2 := Nat.floor_le hm_nn
  have hm_hi : θ / (Real.pi / 6) + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_le12 : m ≤ 12 := Nat.lt_succ_iff.mp ((Nat.floor_lt hm_nn).mpr (by
    have : θ / (Real.pi / 6) < 12 := (div_lt_iff₀ (by positivity)).mpr (by linarith [hθ.2])
    linarith))
  let k : Fin 12 := ⟨m % 12, Nat.mod_lt m (by decide)⟩
  have hdiff_abs : |θ - (m : ℝ) * (Real.pi / 6)| ≤ Real.pi / 12 := by
    have hsub : |θ / (Real.pi / 6) - m| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |θ - (m : ℝ) * (Real.pi / 6)|
        = |(θ / (Real.pi / 6) - m) * (Real.pi / 6)| := by congr 1; field_simp
      _ = |θ / (Real.pi / 6) - m| * (Real.pi / 6) := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 6)]
      _ ≤ (1 / 2) * (Real.pi / 6) := mul_le_mul_of_nonneg_right hsub (by positivity)
      _ = Real.pi / 12 := by ring
  have hcos_ge : (17 / 20 : ℝ) < Real.cos (θ - (k : ℝ) * (Real.pi / 6)) := by
    have hcos_per : Real.cos (θ - (k : ℝ) * (Real.pi / 6)) =
        Real.cos (θ - (m : ℝ) * (Real.pi / 6)) := by
      rcases lt_or_eq_of_le hm_le12 with hm12 | hm12
      · simp [k, Nat.mod_eq_of_lt hm12]
      · have hk0 : (k : ℝ) = 0 := by simp [k, hm12]
        rw [hm12, hk0, zero_mul, sub_zero, show ((12 : ℕ) : ℝ) * (Real.pi / 6) = 2 * Real.pi
          by norm_num; ring, Real.cos_sub_two_pi]
    have hcos_mono := Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hdiff_abs.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hdiff_abs
    rw [Real.cos_abs] at hcos_mono; exact cos_pi_div_twelve_gt.trans_le (hcos_per ▸ hcos_mono)
  have hdist_c_sq : dist z (shieldCenter s k) ^ 2 < (‖z‖ - s / 4) ^ 2 := by
    have hinner : inner ℝ z (shieldCenter s k) =
        ‖z‖ * (s / 2) * Real.cos (θ - (k : ℝ) * (Real.pi / 6)) := by
      conv_lhs => rw [hz_eq, shieldCenter_def]
      rw [inner_smul_left, inner_smul_right, EuclideanGeometry.inner_unitDir_unitDir]
      simp only [conj_trivial]; ring
    rw [dist_eq_norm, norm_sub_sq_real, norm_shieldCenter hs.le k, hinner]
    have := mul_le_mul_of_nonneg_left hcos_ge.le (mul_nonneg (norm_nonneg z) hs.le)
    nlinarith [sq_nonneg s]
  have hdist_c : dist z (shieldCenter s k) < ‖z‖ - s / 4 := by
    by_contra hge; push Not at hge; exact hdist_c_sq.not_ge (by nlinarith)
  have hqk := (mem_shieldBall_iff s k (q k)).mp (hq k); rw [dist_comm] at hqk
  exact ⟨k, lt_of_le_of_lt (dist_triangle z (shieldCenter s k) (q k)) (by linarith)⟩

/-- Measure-level localization: if every `shieldBall s k` (`0 < s`) intersects `μ.support`, then
`snipeOriginSet μ = snipeOriginSet (μ.restrict (Metric.ball 0 (2 * s)))`. -/
theorem snipeOriginSet_restrict_ball_eq_of_shield {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {s : ℝ} (hs : 0 < s) (hshield : ∀ k : Fin 12, ∃ q ∈ μ.support, q ∈ shieldBall s k) :
    snipeOriginSet μ = snipeOriginSet (μ.restrict (Metric.ball 0 (2 * s))) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 * s)
  choose q hq_supp hq_ball using hshield
  have hmem {w : EuclideanSpace ℝ (Fin 2)} (hwB : w ∈ B) (hw : w ∈ μ.support) :
      w ∈ (μ.restrict B).support := by
    rw [Measure.mem_support_iff_forall] at hw ⊢; intro U hU
    exact (hw (U ∩ B) (Filter.inter_mem hU (Metric.isOpen_ball.mem_nhds hwB))).trans_eq
      (Measure.restrict_apply' Metric.isOpen_ball.measurableSet).symm
  have hlt_s {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hqν : ∀ k : Fin 12, q k ∈ ν.support)
      {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ snipeOriginSet ν) : ‖x‖ < s := by
    by_contra hge; push Not at hge; obtain ⟨k, hk⟩ := exists_shieldBall_dist_lt_norm hs hge hq_ball
    have hq_norm : ‖q k‖ < s := by
      simpa [Metric.mem_ball, dist_zero_right] using shieldBall_subset_ball hs k (hq_ball k)
    exact hk.not_gt (hx.2.2 (q k) (hqν k) fun heq ↦ by linarith [heq ▸ hge])
  ext x; constructor
  · intro hx; exact ⟨hmem (Metric.ball_subset_ball (by linarith)
        (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hlt_s hq_supp hx))) hx.1,
      hx.2.1, fun y hy hyx ↦ hx.2.2 y (Measure.support_restrict_subset hy).2 hyx⟩
  · intro hx
    have hxs := hlt_s (fun k ↦ hmem (shieldBall_subset_ball_two_mul hs k (hq_ball k)) (hq_supp k))
      hx
    refine ⟨(Measure.support_restrict_subset hx.1).2, hx.2.1, fun y hy hyx ↦ ?_⟩
    by_cases hyB : y ∈ B
    · exact hx.2.2 y (hmem hyB hy) hyx
    · have hy_ge : 2 * s ≤ ‖y‖ := by simpa [B, Metric.mem_ball, dist_zero_right] using hyB
      have htr : ‖y‖ ≤ ‖x‖ + dist x y := by simpa [dist_zero_right] using dist_triangle 0 x y
      linarith

/-- Point `i` snipes the origin in `y : Fin n → ℝ²` when `‖y i‖ < dist (y i) (y j)` for `j ≠ i`. -/
def SnipesOrigin {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) : Prop :=
  ∀ j : Fin n, j ≠ i → ‖y i‖ < dist (y i) (y j)

theorem snipesOrigin_def {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    SnipesOrigin y i = (∀ j : Fin n, j ≠ i → ‖y i‖ < dist (y i) (y j)) := rfl

@[simp, grind =] theorem snipesOrigin_iff {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) : SnipesOrigin y i ↔ ∀ j : Fin n, j ≠ i → ‖y i‖ < dist (y i) (y j) := Iff.rfl

/-- Tuple-level unscathedness at the origin: no `y i` snipes `0`. -/
def originUnscathedTuple {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i : Fin n, ¬ SnipesOrigin y i

theorem originUnscathedTuple_def {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    originUnscathedTuple y = (∀ i : Fin n, ¬ SnipesOrigin y i) := rfl

@[simp, grind =] theorem originUnscathedTuple_iff {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    originUnscathedTuple y ↔ ∀ i : Fin n, ¬ SnipesOrigin y i := Iff.rfl

theorem isClosed_originUnscathedTuple (n : ℕ) :
    IsClosed {y : Fin n → EuclideanSpace ℝ (Fin 2) | originUnscathedTuple y} := by
  rw [show {y : Fin n → EuclideanSpace ℝ (Fin 2) | originUnscathedTuple y} =
      ⋂ i : Fin n, (⋂ (j : Fin n) (_ : j ≠ i), {y | ‖y i‖ < dist (y i) (y j)})ᶜ by
    ext y; simp [originUnscathedTuple, SnipesOrigin]]
  exact isClosed_iInter fun i ↦ (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_lt (continuous_apply i).norm
      ((continuous_apply i).dist (continuous_apply j))).isClosed_compl

theorem measurableSet_originUnscathedTuple (n : ℕ) :
    MeasurableSet {y : Fin n → EuclideanSpace ℝ (Fin 2) | originUnscathedTuple y} :=
  (isClosed_originUnscathedTuple n).measurableSet

theorem isUnscathedInTuple_zero_iff_originUnscathedTuple {m : ℕ}
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsUnscathedInTuple x 0 ↔ originUnscathedTuple (fun i : Fin m ↦ x i.succ - x 0) := by
  simp only [isUnscathedInTuple_iff, originUnscathedTuple_iff, snipesInTuple_iff, snipesOrigin_iff]
  refine ⟨fun h i hi ↦ h i.succ ⟨Fin.succ_ne_zero i, fun k hks hk0 ↦ ?_⟩, fun h a ha ↦ ?_⟩
  · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · exact absurd rfl hk0
    · simpa [dist_eq_norm] using hi j (fun hji ↦ hks (congrArg Fin.succ hji))
  · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · exact ha.1 rfl
    · exact h i fun j hji ↦ by
        simpa [dist_eq_norm] using
          ha.2 j.succ (fun heq ↦ hji (Fin.succ_injective _ heq)) (Fin.succ_ne_zero j)

/-- Tuple-level localization: if every `shieldBall s j` (`0 < s`) contains some `y i`, then
`originUnscathedTuple y` depends only on the points inside `Metric.ball 0 (2 * s)`. -/
theorem forall_not_snipesOrigin_iff_restrict_of_shield {m : ℕ} {s : ℝ} (hs : 0 < s)
    (y : Fin m → EuclideanSpace ℝ (Fin 2)) (T : Finset (Fin m))
    (hT : ∀ i : Fin m, i ∈ T ↔ y i ∈ Metric.ball 0 (2 * s))
    (e : Fin T.card ≃ T) (hshield : ∀ j : Fin 12, ∃ i : Fin m, y i ∈ shieldBall s j) :
    originUnscathedTuple y ↔ originUnscathedTuple (fun a : Fin T.card ↦ y (e a).1) := by
  choose idx hidx using hshield
  have hidx_T (j : Fin 12) : idx j ∈ T :=
    (hT (idx j)).mpr (shieldBall_subset_ball_two_mul hs j (hidx j))
  have hidx_norm (j : Fin 12) : ‖y (idx j)‖ < s := by
    simpa [Metric.mem_ball, dist_zero_right] using shieldBall_subset_ball hs j (hidx j)
  constructor
  · intro hy a ha; apply hy (e a).1; intro b hba
    have hnorm_lt : ‖y (e a).1‖ < s := by
      by_contra hge; push Not at hge; obtain ⟨j, hj⟩ := exists_shieldBall_dist_lt_norm hs hge hidx
      let a' : Fin T.card := e.symm ⟨idx j, hidx_T j⟩
      have hv : (e a').1 = idx j :=
        congrArg (fun t : T ↦ t.1) (e.apply_symm_apply ⟨idx j, hidx_T j⟩)
      have hlt := ha a' (fun heq ↦ by linarith [hidx_norm j, (heq ▸ hv).symm ▸ hge])
      dsimp only at hlt; rw [hv] at hlt; exact hj.not_gt hlt
    by_cases hb : b ∈ T
    · simpa using ha (e.symm ⟨b, hb⟩) fun heq ↦ hba <| by
        simpa using congrArg (fun t : T ↦ t.1) (congrArg e heq)
    · have hge : 2 * s ≤ ‖y b‖ := by
        simpa [Metric.mem_ball, dist_zero_right] using mt (hT b).mpr hb
      have htr : ‖y b‖ ≤ ‖y (e a).1‖ + dist (y (e a).1) (y b) := by
        simpa [dist_zero_right] using dist_triangle 0 (y (e a).1) (y b)
      linarith
  · intro hz i hi
    have hnorm_lt : ‖y i‖ < s := by
      by_contra hge; push Not at hge; obtain ⟨j, hj⟩ := exists_shieldBall_dist_lt_norm hs hge hidx
      exact hj.not_gt (hi (idx j) fun heq ↦ by linarith [hidx_norm j, heq ▸ hge])
    refine hz (e.symm ⟨i, (hT i).mpr (Metric.ball_subset_ball (by linarith : s ≤ 2 * s)
      (Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hnorm_lt)))⟩) fun b hb ↦ ?_
    simpa using hi (e b).1 fun heq ↦ hb (e.symm_apply_eq.mpr (Subtype.ext heq.symm)).symm

end ShieldGeometry

/-! ### 3. Measurable Witness and Poisson Side Localization -/

section PoissonSide

private def snipeWitnessBall (q : ℚ × ℚ) (r : ℚ) :
    Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
  let c := EuclideanGeometry.planarPoint (q.1 : ℝ) (q.2 : ℝ)
  {ν | ν (Metric.ball c (r : ℝ)) = 1 ∧ ν (Metric.ball c (‖c‖ + 2 * (r : ℝ))) = 1}

private def snipeWitnessEvent : Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
  ⋃ (q : ℚ × ℚ) (r : ℚ),
    if 0 < (r : ℝ) ∧ (r : ℝ) < ‖EuclideanGeometry.planarPoint (q.1 : ℝ) (q.2 : ℝ)‖ then
      snipeWitnessBall q r else ∅

private lemma measurableSet_snipeWitnessEvent : MeasurableSet snipeWitnessEvent := by
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun r ↦ ?_; split_ifs
  · exact (measurableSet_eq_fun (Measure.measurable_coe Metric.isOpen_ball.measurableSet)
      measurable_const).inter
      (measurableSet_eq_fun (Measure.measurable_coe Metric.isOpen_ball.measurableSet)
        measurable_const)
  · exact MeasurableSet.empty

private lemma mem_snipeWitnessEvent_iff_snipeOriginSet_nonempty
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} [IsLocallyFiniteMeasure ν]
    (hInt : ν.IsIntegerValued) (hSimple : ∀ z, ν {z} ≤ 1) :
    ν ∈ snipeWitnessEvent ↔ (snipeOriginSet ν).Nonempty := by
  have hmass_one : ∀ x ∈ ν.support, ν {x} = 1 := fun x hx ↦ le_antisymm (hSimple x)
    (hInt.one_le_apply ((Measure.mem_positiveSingletons_iff ν x).mp
      (hInt.support_eq_positiveSingletons ▸ hx)))
  constructor
  · intro hmem; simp only [snipeWitnessEvent, mem_iUnion] at hmem
    obtain ⟨q, r, hqr⟩ := hmem; split_ifs at hqr with hr
    · obtain ⟨hB1, hB2⟩ := hqr; set c := EuclideanGeometry.planarPoint (q.1 : ℝ) (q.2 : ℝ)
      obtain ⟨x, hx_ball, hx_supp⟩ :=
        Measure.nonempty_inter_support_of_pos (by rw [hB1]; norm_num : 0 < ν (Metric.ball c r))
      have hx0 : x ≠ 0 := fun h0 ↦ by
        subst h0; rw [Metric.mem_ball, dist_zero_left] at hx_ball; linarith [hr.2]
      refine ⟨x, hx_supp, hx0, fun y hy_supp hyx ↦ ?_⟩; by_contra hle; push Not at hle
      have hle2 : 2 ≤ ν (Metric.ball c (‖c‖ + 2 * (r : ℝ))) := calc
        (2 : ℝ≥0∞) = ν {x} + ν {y} := by rw [hmass_one x hx_supp, hmass_one y hy_supp]; norm_num
        _ = ν ({x} ∪ {y}) := (measure_union (disjoint_singleton.mpr hyx.symm)
            (measurableSet_singleton y)).symm
        _ ≤ ν (Metric.ball c (‖c‖ + 2 * (r : ℝ))) := measure_mono (union_subset
            (singleton_subset_iff.mpr (Metric.ball_subset_ball (by linarith [hr.1, hr.2]) hx_ball))
            (singleton_subset_iff.mpr (Metric.mem_ball.mpr (by
              have htr1 := dist_triangle y x c; rw [dist_comm y x] at htr1
              have htr2 := dist_triangle x c 0; simp only [dist_zero_right] at htr2
              linarith [Metric.mem_ball.mp hx_ball]))))
      rw [hB2] at hle2; exact absurd hle2 (by norm_num)
    · exact False.elim hqr
  · rintro ⟨x, hx_supp, hx0, hsnipe⟩
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall x ‖x‖
    let A (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball x (‖x‖ + 1 / ((n : ℝ) + 1))
    have hK_one : ν K = 1 := by
      dsimp only [K]
      rw [← Set.union_sdiff_cancel (singleton_subset_iff.mpr (Metric.mem_closedBall_self
            (norm_nonneg x))), measure_union disjoint_sdiff_self_right
          (Metric.isClosed_closedBall.measurableSet.diff (measurableSet_singleton x)),
        hmass_one x hx_supp, measure_mono_null (show Metric.closedBall x ‖x‖ \ {x} ⊆ ν.supportᶜ from
          fun y hy hy_s ↦ (hsnipe y hy_s hy.2).not_ge (by simpa [dist_comm] using hy.1))
          Measure.measure_compl_support, add_zero]
    have hlim : Tendsto (fun n : ℕ ↦ ν (A n)) atTop (𝓝 1) := by
      rw [← hK_one, ← show (⋂ n : ℕ, A n) = K by
        ext z; simp only [mem_iInter, A, K, Metric.mem_ball, Metric.mem_closedBall]
        refine ⟨fun hz ↦ le_of_forall_pos_le_add fun ε hε ↦
          let ⟨N, _⟩ := exists_nat_one_div_lt hε; by linarith [hz N], fun hz n ↦
          lt_of_le_of_lt hz (lt_add_of_pos_right _ (by positivity))⟩]
      exact tendsto_measure_iInter_atTop
        (fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet)
        (fun m n hmn z hz ↦ Metric.mem_ball.mpr (by
          have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
          linarith [Metric.mem_ball.mp hz]))
        ⟨0, ((measure_mono fun z hz ↦ Metric.mem_closedBall.mpr
          (by simpa [A] using (Metric.mem_ball.mp hz).le)).trans_lt
          (isCompact_closedBall x _).measure_lt_top).ne⟩
    obtain ⟨n, hn_lt⟩ := (hlim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ≥0∞) < 2))).exists
    have hAn_one : ν (A n) = 1 := by
      obtain ⟨m, hm⟩ := hInt.exists_eq_natCast Metric.isOpen_ball.measurableSet
        (hn_lt.trans (by norm_num))
      have h1 : (1 : ℝ≥0∞) ≤ ν (A n) := hmass_one x hx_supp ▸
        measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self (by positivity)))
      rw [hm] at h1 hn_lt
      have hm1 : m = 1 :=
        le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast hn_lt)) (by exact_mod_cast h1)
      rw [hm, hm1, Nat.cast_one]
    have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let δ : ℝ := min (1 / ((n : ℝ) + 1)) (‖x‖ / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨r, hr_pos, hr_lt⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < δ / 4)
    obtain ⟨q₀, _, _⟩ := exists_rat_btwn (by linarith : x 0 - (r : ℝ) / 2 < x 0)
    obtain ⟨q₁, _, _⟩ := exists_rat_btwn (by linarith : x 1 - (r : ℝ) / 2 < x 1)
    set c : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint (q₀ : ℝ) (q₁ : ℝ)
    have hdist_cx : dist c x < (r : ℝ) := by
      rw [EuclideanSpace.dist_eq]; refine (Real.sqrt_lt' (by exact_mod_cast hr_pos)).mpr ?_
      have h0 : |(q₀ : ℝ) - x 0| < (r : ℝ) / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h1 : |(q₁ : ℝ) - x 1| < (r : ℝ) / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      simp only [Fin.sum_univ_two, Real.dist_eq, c, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one]
      nlinarith [abs_nonneg ((q₀ : ℝ) - x 0), abs_nonneg ((q₁ : ℝ) - x 1)]
    have hr_lt_c : (r : ℝ) < ‖c‖ := by
      have : ‖x‖ ≤ dist c x + ‖c‖ := by
        simpa [dist_zero_right, dist_comm x c] using dist_triangle x c 0
      linarith [min_le_right (1 / ((n : ℝ) + 1)) (‖x‖ / 2)]
    have hsub1 : Metric.ball c (r : ℝ) ⊆ Metric.ball c (‖c‖ + 2 * (r : ℝ)) :=
      Metric.ball_subset_ball (by linarith [norm_nonneg c])
    have hsub2 : Metric.ball c (‖c‖ + 2 * (r : ℝ)) ⊆ A n := fun z hz ↦ by
      have := dist_triangle z c x
      have : ‖c‖ ≤ dist c x + ‖x‖ := by simpa [dist_zero_right] using dist_triangle c x 0
      exact Metric.mem_ball.mpr (by
        linarith [Metric.mem_ball.mp hz, min_le_left (1 / ((n : ℝ) + 1)) (‖x‖ / 2)])
    have hB1 : ν (Metric.ball c (r : ℝ)) = 1 := le_antisymm
      ((measure_mono (hsub1.trans hsub2)).trans_eq hAn_one) (hmass_one x hx_supp ▸
        measure_mono (singleton_subset_iff.mpr (Metric.mem_ball.mpr (dist_comm c x ▸ hdist_cx))))
    simp only [snipeWitnessEvent, mem_iUnion]
    exact ⟨(q₀, q₁), r, by rw [ite_eq_left ⟨by exact_mod_cast hr_pos, hr_lt_c⟩]; exact ⟨hB1,
      le_antisymm ((measure_mono hsub2).trans_eq hAn_one) (hB1 ▸ measure_mono hsub1)⟩⟩

private lemma mem_snipeWitnessEvent_compl_iff {ν : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsLocallyFiniteMeasure ν] (hInt : ν.IsIntegerValued) (hSimple : ∀ z, ν {z} ≤ 1) :
    ν ∈ snipeWitnessEventᶜ ↔ snipeOriginSet ν = ∅ := by
  simp only [mem_compl_iff, mem_snipeWitnessEvent_iff_snipeOriginSet_nonempty hInt hSimple,
    Set.not_nonempty_iff_eq_empty]
private lemma support_finsetSum_dirac {ι : Type*} (s : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    (∑ i ∈ s, Measure.dirac (x i)).support = x '' (s : Set ι) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.support_add, Measure.support_dirac, closure_singleton, ih,
      Finset.coe_insert, Set.image_insert_eq, Set.singleton_union]
private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
private lemma snipeOriginSet_sum_dirac_empty_iff {k : ℕ}
    {z : Fin k → EuclideanSpace ℝ (Fin 2)} (hinj : Function.Injective z) (hne0 : ∀ i, z i ≠ 0) :
    snipeOriginSet (∑ i : Fin k, Measure.dirac (z i)) = ∅ ↔ originUnscathedTuple z := by
  have hsupp : (∑ i : Fin k, Measure.dirac (z i)).support = Set.range z := by
    simpa using support_finsetSum_dirac Finset.univ z
  rw [eq_empty_iff_forall_notMem]
  simp only [mem_snipeOriginSet_iff, hsupp, mem_range, originUnscathedTuple_iff, snipesOrigin_iff]
  exact ⟨fun h i hi ↦ h (z i) ⟨⟨i, rfl⟩, hne0 i, fun _ ⟨j, hj⟩ hyi ↦
      hj ▸ hi j fun heq ↦ hyi (hj ▸ congrArg z heq)⟩,
    fun h _ ⟨⟨i, hi⟩, _, hz⟩ ↦ by subst hi; exact h i fun j hij ↦ hz (z j) ⟨j, rfl⟩ (hinj.ne hij)⟩
private def ballMeasure (s : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * s)))⁻¹ •
    volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * s))
private def ballRate (s : ℝ) : ℝ≥0 := (4 * Real.pi * s ^ 2).toNNReal
private lemma volume_ball_two_mul {s : ℝ} (hs : 0 < s) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * s)) =
      ENNReal.ofReal (4 * Real.pi * s ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (pow_nonneg (by linarith) 2)]; congr 1; ring
private lemma ballRate_coe (s : ℝ) : ((ballRate s : ℝ≥0) : ℝ) = 4 * Real.pi * s ^ 2 :=
  Real.coe_toNNReal _ (by positivity)
private lemma ballRate_ennreal {s : ℝ} (hs : 0 < s) :
    ((ballRate s : ℝ≥0) : ℝ≥0∞) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * s)) := by
  rw [volume_ball_two_mul hs, ← ENNReal.ofReal_coe_nnreal, ballRate_coe]
private lemma isProbabilityMeasure_ballMeasure {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (ballMeasure s) := isProbabilityMeasure_iff.mpr <| by
  rw [ballMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel]
  · rw [volume_ball_two_mul hs]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [volume_ball_two_mul hs]; exact ENNReal.ofReal_ne_top
private lemma nullSingletonClass_ballMeasure {s : ℝ} (_hs : 0 < s) :
    NullSingletonClass (ballMeasure s) := ⟨fun x ↦ by
  rw [ballMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x),
    measure_mono_null inter_subset_left (measure_singleton x), mul_zero]⟩
private lemma poissonLaw_map_restrict_ball_eq_finitePoissonLaw {s : ℝ} (hs : 0 < s) :
    ((volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw).map
        (fun μ ↦ μ.restrict (Metric.ball 0 (2 * s))) =
      finitePoissonLaw (ballRate s) (ballMeasure s) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 * s)
  have hres := (isPoissonRandomMeasure_poissonLaw volume).restrict
    (s := B) Metric.isOpen_ball.measurableSet
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr (volume_ball_two_mul hs ▸ ENNReal.ofReal_ne_top)
  have hm_eq := hres.map_eq (isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ hf ↦ Measure.laplaceFunctional_finitePoissonLawOf (volume.restrict B) hf)
  change ((volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw).map (fun μ ↦ μ.restrict B) =
    (volume.restrict B).finitePoissonLawOf.map id at hm_eq
  rw [hm_eq, Measure.finitePoissonLawOf_def, Measure.restrict_apply_univ, ← ballRate_ennreal hs,
    ENNReal.toNNReal_coe, Measure.map_id, show ((ballRate s : ℝ≥0) : ℝ≥0∞)⁻¹ •
      volume.restrict B = ballMeasure s by rw [ballMeasure, ballRate_ennreal hs]]
private def poissonShieldEvent (s : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
  {μ | ∀ j : Fin 12, 0 < μ (shieldOpenBall s j)}
private lemma measurableSet_poissonShieldEvent (s : ℝ) :
    MeasurableSet (poissonShieldEvent s) := by
  rw [show poissonShieldEvent s = ⋂ j : Fin 12, {μ | 0 < μ (shieldOpenBall s j)} by
    ext μ; simp [poissonShieldEvent]]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_lt measurable_const (Measure.measurable_coe (measurableSet_shieldOpenBall s j))
private lemma preimage_restrict_ball_poissonShieldEvent {s : ℝ} (hs : 0 < s) :
    (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ.restrict (Metric.ball 0 (2 * s))) ⁻¹'
        poissonShieldEvent s = poissonShieldEvent s := by
  ext μ; simp only [mem_preimage, poissonShieldEvent, mem_ofPred_eq]
  exact forall_congr' fun j ↦ by rw [Measure.restrict_apply (measurableSet_shieldOpenBall s j),
    inter_eq_self_of_subset_left (shieldOpenBall_subset_ball_two_mul hs j)]
private def shieldTupleEvent (s : ℝ) {k : ℕ} : Set (Fin k → EuclideanSpace ℝ (Fin 2)) :=
  {z | ∀ j : Fin 12, ∃ i : Fin k, z i ∈ shieldOpenBall s j}
private lemma measurableSet_shieldTupleEvent (s : ℝ) (k : ℕ) :
    MeasurableSet (shieldTupleEvent s (k := k)) := by
  rw [show shieldTupleEvent s (k := k) =
      ⋂ j : Fin 12, ⋃ i : Fin k, {z | z i ∈ shieldOpenBall s j} by ext z; simp [shieldTupleEvent]]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun i ↦
    (measurableSet_shieldOpenBall s j).preimage (measurable_pi_apply i)
private def ballUnscathedProb (s : ℝ) (k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin k ↦ ballMeasure s).real
    (shieldTupleEvent s ∩ {z | originUnscathedTuple z})
private lemma ballUnscathedProb_nonneg (s : ℝ) (k : ℕ) : 0 ≤ ballUnscathedProb s k :=
  measureReal_nonneg
private lemma ballUnscathedProb_le_one {s : ℝ} (hs : 0 < s) (k : ℕ) : ballUnscathedProb s k ≤ 1 :=
  have := isProbabilityMeasure_ballMeasure hs; measureReal_le_one
private lemma poissonLaw_real_poissonShieldEvent_compl_le {s : ℝ} (hs : 0 < s) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw.real (poissonShieldEvent s)ᶜ ≤
      12 * Real.exp (-Real.pi * (s / 8) ^ 2) := by
  let P := (volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw
  have hp : IsPoissonRandomMeasure P id volume := isPoissonRandomMeasure_poissonLaw volume
  rw [show (poissonShieldEvent s)ᶜ = ⋃ j ∈ (Finset.univ : Finset (Fin 12)),
      {μ | μ (shieldOpenBall s j) = 0} by ext μ; simp [poissonShieldEvent]]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Fin 12 ↦ Real.exp (-Real.pi * (s / 8) ^ 2)) fun j _ ↦ ?_).trans_eq (by simp))
  have hvp := hp.voidProb_eq (measurableSet_shieldOpenBall s j)
  rw [Measure.voidProb_def] at hvp; change P.real {μ | id μ (shieldOpenBall s j) = 0} ≤ _
  have hvol : volume (shieldOpenBall s j) = (((Real.pi * (s / 8) ^ 2).toNNReal : ℝ≥0) : ℝ≥0∞) :=
    by rw [volume_shieldOpenBall hs.le j, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (by positivity)]
  rw [measureReal_def, hvp, hvol, ENNReal.expNeg_coe, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal _ (by positivity), neg_mul]

private lemma ae_injective_and_ne_zero_measure_pi {Q : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure Q] [NullSingletonClass Q] (k : ℕ) :
    (∀ᵐ z ∂Measure.pi (fun _ : Fin k ↦ Q), Function.Injective z) ∧
      (∀ᵐ z ∂Measure.pi (fun _ : Fin k ↦ Q), ∀ i : Fin k, z i ≠ 0) := by
  refine ⟨?_, ae_all_iff.mpr fun i ↦ Measure.ae_eval_ne (fun _ : Fin k ↦ Q) i 0⟩
  have hdiag : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have hpair (i j : Fin k) (hij : i ≠ j) :
      ∀ᵐ z ∂Measure.pi (fun _ : Fin k ↦ Q), z i ≠ z j := by
    simp only [ae_iff, ne_eq, not_not]; change (Measure.pi fun _ : Fin k ↦ Q)
      ((fun z ↦ (z i, z j)) ⁻¹' {p : EuclideanSpace ℝ (Fin 2) × _ | p.1 = p.2}) = 0
    rw [(TauCeti.measurePreserving_eval_pair (fun _ : Fin k ↦ Q) hij).measure_preimage
        hdiag.nullMeasurableSet, Measure.prod_apply hdiag]
    exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ by
      have hsec : Prod.mk x ⁻¹' {p : EuclideanSpace ℝ (Fin 2) × _ | p.1 = p.2} = {x} := by
        ext w; simp [eq_comm]
      dsimp only; rw [hsec, measure_singleton]; rfl)
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    if hij : i = j then ae_of_all _ fun _ _ ↦ hij
    else (hpair i j hij).mono fun _ hne heq ↦ absurd heq hne] with z hz i j heq
  exact hz i j heq

private lemma finitePoissonLaw_real_shield_eq_integral {s : ℝ} (hs : 0 < s) :
    (finitePoissonLaw (ballRate s) (ballMeasure s)).real
        (snipeWitnessEventᶜ ∩ poissonShieldEvent s) =
      ∫ k : ℕ, ballUnscathedProb s k ∂poissonMeasure (ballRate s) := by
  have := isProbabilityMeasure_ballMeasure hs; have := nullSingletonClass_ballMeasure hs
  let Q := ballMeasure s
  let S : Set (Measure (EuclideanSpace ℝ (Fin 2))) := snipeWitnessEventᶜ ∩ poissonShieldEvent s
  have hS : MeasurableSet S :=
    measurableSet_snipeWitnessEvent.compl.inter (measurableSet_poissonShieldEvent s)
  have hreal_k (k : ℕ) : (Measure.infinitePi (fun _ : ℕ ↦ Q)).real
      {y | (∑ i ∈ Finset.range k, Measure.dirac (y i)) ∈ S} = ballUnscathedProb s k := by
    let e : Fin k ≃ Finset.range k := ⟨fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩,
      fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩, fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    let proj : (ℕ → EuclideanSpace ℝ (Fin 2)) → (Fin k → EuclideanSpace ℝ (Fin 2)) :=
      fun y i ↦ y i.1
    have hmp_proj : MeasurePreserving proj (Measure.infinitePi (fun _ : ℕ ↦ Q))
        (Measure.pi (fun _ : Fin k ↦ Q)) := ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1,
      by rw [show proj = ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin 2)) e.symm)
            ∘ (Finset.range k).restrict by
              ext y i; simp [proj, e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft],
          ← Measure.map_map (MeasurableEquiv.piCongrLeft _ e.symm).measurable
            (Finset.measurable_restrict _), Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ Q),
          (measurePreserving_piCongrLeft (fun _ : Fin k ↦ Q) e.symm).map_eq]⟩
    have hpre : proj ⁻¹' {z : Fin k → EuclideanSpace ℝ (Fin 2) |
        (∑ i : Fin k, Measure.dirac (z i)) ∈ S} =
        {y | (∑ i ∈ Finset.range k, Measure.dirac (y i)) ∈ S} := by
      ext y; simp only [mem_preimage, mem_ofPred_eq, proj]
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (y i)) k]
    obtain ⟨hae_inj, hae_ne0⟩ := ae_injective_and_ne_zero_measure_pi (Q := Q) k
    have hae_set : {z : Fin k → EuclideanSpace ℝ (Fin 2) |
        (∑ i : Fin k, Measure.dirac (z i)) ∈ S} =ᵐ[Measure.pi fun _ : Fin k ↦ Q]
        (shieldTupleEvent s ∩ {z | originUnscathedTuple z}) := by
      filter_upwards [hae_inj, hae_ne0] with z hinj hne0
      let ν := ∑ i : Fin k, Measure.dirac (z i)
      have hSimple : ∀ x, ν {x} ≤ 1 := fun x ↦ by
        rw [measure_finset_sum_apply]; by_cases hx : ∃ i, z i = x
        · obtain ⟨i, rfl⟩ := hx; rw [Finset.sum_eq_single i (fun j _ hji ↦ by
            simp [Measure.dirac_apply' _ (measurableSet_singleton _), (hinj.ne hji).symm])
            (by simp)]; simp
        · push Not at hx; exact (Finset.sum_eq_zero fun i _ ↦ by
            simp [Measure.dirac_apply' _ (measurableSet_singleton x), Ne.symm (hx i)]).le.trans
            zero_le_one
      have hsh : ν ∈ poissonShieldEvent s ↔ z ∈ shieldTupleEvent s := by
        simp only [poissonShieldEvent, shieldTupleEvent, mem_ofPred_eq]
        refine forall_congr' fun j ↦ ?_; rw [measure_finset_sum_apply]
        refine ⟨fun hlt ↦ by_contra fun hno ↦ ?_, fun ⟨i, hi⟩ ↦ lt_of_lt_of_le zero_lt_one ((by
            simp [Measure.dirac_apply' _ (measurableSet_shieldOpenBall s j), hi] :
              (1 : ℝ≥0∞) ≤ Measure.dirac (z i) (shieldOpenBall s j)).trans
            (Finset.single_le_sum (f := fun i : Fin k ↦ Measure.dirac (z i) (shieldOpenBall s j))
              (fun _ _ ↦ bot_le) (Finset.mem_univ i)))⟩
        push Not at hno
        rw [Finset.sum_eq_zero fun i _ ↦ by
          simp [Measure.dirac_apply' _ (measurableSet_shieldOpenBall s j), hno i]] at hlt
        exact lt_irrefl 0 hlt
      change (ν ∈ snipeWitnessEventᶜ ∧ ν ∈ poissonShieldEvent s) ↔
        (z ∈ shieldTupleEvent s ∧ originUnscathedTuple z)
      rw [mem_snipeWitnessEvent_compl_iff
          (Finset.isIntegerValued_sum _ fun _ _ ↦ Measure.isIntegerValued_dirac _) hSimple,
        snipeOriginSet_sum_dirac_empty_iff hinj hne0, hsh, and_comm]
    have hpre_meas : MeasurableSet
        {z : Fin k → EuclideanSpace ℝ (Fin 2) | (∑ i : Fin k, Measure.dirac (z i)) ∈ S} :=
      hS.preimage (Finset.measurable_sum _ fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i))
    rw [measureReal_def, ← hpre, hmp_proj.measure_preimage hpre_meas.nullMeasurableSet]
    exact measureReal_congr hae_set
  have hint : Integrable (fun k : ℕ ↦ ballUnscathedProb s k) (poissonMeasure (ballRate s)) :=
    Integrable.of_bound AEStronglyMeasurable.of_discrete 1 (ae_of_all _ fun k ↦ by
      rw [Real.norm_of_nonneg (ballUnscathedProb_nonneg s k)]; exact ballUnscathedProb_le_one hs k)
  have hlin : (∫⁻ k : ℕ, (Measure.infinitePi (fun _ : ℕ ↦ Q))
      {y | (∑ i ∈ Finset.range k, Measure.dirac (y i)) ∈ S} ∂poissonMeasure (ballRate s)) =
      ∫⁻ k : ℕ, ENNReal.ofReal (ballUnscathedProb s k) ∂poissonMeasure (ballRate s) :=
    lintegral_congr fun k ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hreal_k k]
  rw [measureReal_def, finitePoissonLaw_apply (ballRate s) Q hS, hlin,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (ballUnscathedProb_nonneg s)),
    ENNReal.toReal_ofReal (integral_nonneg (ballUnscathedProb_nonneg s))]

private lemma abs_unscathedProb_sub_integral_poissonMeasure_le {s : ℝ} (hs : 0 < s) :
    |unscathedProb - ∫ k : ℕ, ballUnscathedProb s k ∂poissonMeasure (ballRate s)| ≤
      12 * Real.exp (-Real.pi * (s / 8) ^ 2) := by
  let P := (volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw
  have hp := isPoissonRandomMeasure_poissonLaw (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  have := hp.isProbabilityMeasure; let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 * s)
  have hae_simple := IsPoissonRandomMeasure.ae_isSimple hp
  have hae_self : {μ : Measure (EuclideanSpace ℝ (Fin 2)) | snipeOriginSet μ = ∅} =ᵐ[P]
      snipeWitnessEventᶜ := by
    filter_upwards [hp.ae_isLocallyFiniteMeasure, hp.ae_isIntegerValued, hae_simple] with
      μ hLF hInt hSimple
    have := hLF; exact (mem_snipeWitnessEvent_compl_iff hInt hSimple).symm
  have hae_res : {μ : Measure (EuclideanSpace ℝ (Fin 2)) | snipeOriginSet (μ.restrict B) = ∅} =ᵐ[P]
      (fun μ ↦ μ.restrict B) ⁻¹' snipeWitnessEventᶜ := by
    filter_upwards [hp.ae_isLocallyFiniteMeasure, hp.ae_isIntegerValued, hae_simple] with
      μ hLF hInt hSimple
    have hLF_r : IsLocallyFiniteMeasure (μ.restrict B) := ⟨fun x ↦
      let ⟨U, hxU, hfin⟩ := hLF.finiteAtNhds x
      ⟨U, hxU, (Measure.restrict_apply_le B U).trans_lt hfin⟩⟩
    exact (mem_snipeWitnessEvent_compl_iff (hInt.restrict)
      fun z ↦ (Measure.restrict_apply_le B {z}).trans (hSimple z)).symm
  have hP_inter : P.real ({μ | snipeOriginSet μ = ∅} ∩ poissonShieldEvent s) =
      ∫ k : ℕ, ballUnscathedProb s k ∂poissonMeasure (ballRate s) := by
    have hae_inter : ({μ : Measure (EuclideanSpace ℝ (Fin 2)) | snipeOriginSet μ = ∅} ∩
        poissonShieldEvent s) =ᵐ[P]
        (fun μ ↦ μ.restrict B) ⁻¹' (snipeWitnessEventᶜ ∩ poissonShieldEvent s) := by
      rw [show ({μ : Measure (EuclideanSpace ℝ (Fin 2)) | snipeOriginSet μ = ∅} ∩
          poissonShieldEvent s) = ({μ | snipeOriginSet (μ.restrict B) = ∅} ∩ poissonShieldEvent s)
        by ext μ; simp only [mem_inter_iff, mem_ofPred_eq]; exact and_congr_left fun hsh ↦ by
            rw [snipeOriginSet_restrict_ball_eq_of_shield hs fun k ↦
              let ⟨q, hq_ball, hq_supp⟩ := Measure.nonempty_inter_support_of_pos (hsh k)
              ⟨q, hq_supp, shieldOpenBall_subset_shieldBall s k hq_ball⟩],
        preimage_inter, preimage_restrict_ball_poissonShieldEvent hs]
      exact hae_res.inter (ae_of_all P fun _ ↦ Iff.rfl :
        poissonShieldEvent s =ᵐ[P] poissonShieldEvent s)
    rw [measureReal_congr hae_inter, ← map_measureReal_apply (Measure.measurable_measure.mpr
        fun A hA ↦ by simpa only [Measure.restrict_apply hA, Function.comp_def] using
          Measure.measurable_coe (hA.inter Metric.isOpen_ball.measurableSet))
      (measurableSet_snipeWitnessEvent.compl.inter (measurableSet_poissonShieldEvent s)),
      poissonLaw_map_restrict_ball_eq_finitePoissonLaw hs,
      finitePoissonLaw_real_shield_eq_integral hs]
  have h1 : P.real (snipeWitnessEventᶜ ∩ poissonShieldEvent s) ≤ P.real snipeWitnessEventᶜ :=
    measureReal_mono inter_subset_left
  have h2 : P.real snipeWitnessEventᶜ ≤ P.real (snipeWitnessEventᶜ ∩ poissonShieldEvent s) +
      P.real (poissonShieldEvent s)ᶜ :=
    (measureReal_mono (s₂ := (snipeWitnessEventᶜ ∩ poissonShieldEvent s) ∪
      (poissonShieldEvent s)ᶜ) fun μ hμ ↦ by
        by_cases hsμ : μ ∈ poissonShieldEvent s
        · exact Or.inl ⟨hμ, hsμ⟩
        · exact Or.inr hsμ).trans (measureReal_union_le _ _)
  rw [unscathedProb_def, measureReal_congr hae_self, ← hP_inter,
    measureReal_congr (hae_self.inter
      (ae_of_all P fun _ ↦ Iff.rfl : poissonShieldEvent s =ᵐ[P] poissonShieldEvent s)), abs_le]
  constructor <;> linarith [poissonLaw_real_poissonShieldEvent_compl_le hs]

end PoissonSide

/-! ### 4. Finite-$N$ Binomial Coupling and Thermodynamic Limit -/

section Limit

private lemma isProbabilityMeasure_map_sub (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ] (u : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (μ.map (· - u)) :=
  ⟨by rw [Measure.map_apply (continuous_sub_right u).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

private lemma ball_add_subset_centeredSquare {L s : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ EuclideanGeometry.centeredSquare (L - 4 * s)) :
    {z : EuclideanSpace ℝ (Fin 2) | z - u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * s)} ⊆
      EuclideanGeometry.centeredSquare L := fun z hz ↦ by
  rw [mem_ofPred_eq, Metric.mem_ball, dist_zero_right] at hz
  have hc0 := abs_lt.mp ((PiLp.norm_apply_le (z - u) 0).trans_lt hz)
  have hc1 := abs_lt.mp ((PiLp.norm_apply_le (z - u) 1).trans_lt hz)
  simp only [PiLp.sub_apply] at hc0 hc1
  simp only [EuclideanGeometry.mem_centeredSquare_iff, mem_Icc] at hu ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma uniformSquareMeasure_real_innerSquare_compl {L s : ℝ} (hL : 0 < L)
    (_hs : 0 ≤ s) (hsL : 4 * s ≤ L) :
    (uniformSquareMeasure L).real (EuclideanGeometry.centeredSquare (L - 4 * s))ᶜ =
      1 - (1 - 4 * s / L) ^ 2 := by
  have := isProbabilityMeasure_uniformSquareMeasure hL
  rw [probReal_compl_eq_one_sub (EuclideanGeometry.measurableSet_centeredSquare _),
    uniformSquareMeasure_real_apply hL (EuclideanGeometry.measurableSet_centeredSquare _),
    ← centeredSquare_eq_set, inter_eq_left.mpr (fun u hu ↦ by
      simp only [EuclideanGeometry.mem_centeredSquare_iff, mem_Icc] at hu ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩),
    EuclideanGeometry.volume_real_centeredSquare (by linarith)]
  field_simp [hL.ne']

private lemma ball_ennreal_cancel {m : ℕ} {s : ℝ} (hs : 0 < s) (hm : 0 < (m : ℝ)) :
    ENNReal.ofReal (4 * Real.pi * s ^ 2 / (m : ℝ)) * (ENNReal.ofReal (4 * Real.pi * s ^ 2))⁻¹ =
      (ENNReal.ofReal (m : ℝ))⁻¹ := by
  rw [ENNReal.ofReal_div_of_pos hm, div_eq_mul_inv, mul_right_comm,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    one_mul]

private lemma shiftedMeasure_ball_eq {m : ℕ} {s : ℝ} (hs : 0 < s) (hm : 16 * s ^ 2 < (m : ℝ))
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ EuclideanGeometry.centeredSquare (Real.sqrt m - 4 * s)) :
    let L := Real.sqrt (m : ℝ)
    let ν := (uniformSquareMeasure L).map (· - u)
    ν (Metric.ball 0 (2 * s)) = ENNReal.ofReal (4 * Real.pi * s ^ 2 / (m : ℝ)) ∧
      ν.restrict (Metric.ball 0 (2 * s)) =
        ENNReal.ofReal (4 * Real.pi * s ^ 2 / (m : ℝ)) • ballMeasure s := by
  intro L ν; have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm
  have hres : ν.restrict (Metric.ball 0 (2 * s)) =
      ENNReal.ofReal (4 * Real.pi * s ^ 2 / (m : ℝ)) • ballMeasure s := by
    ext A hA; have hAB : MeasurableSet (A ∩ Metric.ball 0 (2 * s)) :=
      hA.inter Metric.isOpen_ball.measurableSet
    rw [Measure.restrict_apply hA, Measure.map_apply (continuous_sub_right u).measurable hAB,
      uniformSquareMeasure_apply L ((continuous_sub_right u).measurable hAB),
      ← centeredSquare_eq_set, Real.sq_sqrt hm_pos.le,
      inter_eq_left.mpr (fun _ (hz : _ ∈ _ ⁻¹' (A ∩ Metric.ball 0 (2 * s))) ↦
        ball_add_subset_centeredSquare hu hz.2),
      (measurePreserving_sub_right volume u).measure_preimage hAB.nullMeasurableSet,
      ballMeasure, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.restrict_apply hA,
      volume_ball_two_mul hs, ← mul_assoc, ball_ennreal_cancel hs hm_pos, mul_comm]
  have := isProbabilityMeasure_ballMeasure hs
  exact ⟨by simpa [Measure.restrict_apply_univ] using congrArg (· Set.univ) hres, hres⟩

private lemma shiftedMeasure_shieldFail_le {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hm : 16 * s ^ 2 < (m : ℝ)) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ EuclideanGeometry.centeredSquare (Real.sqrt m - 4 * s)) :
    let L := Real.sqrt (m : ℝ)
    let ν := (uniformSquareMeasure L).map (· - u)
    (Measure.pi fun _ : Fin m ↦ ν).real (shieldTupleEvent s (k := m))ᶜ ≤
      12 * Real.exp (-Real.pi * (s / 8) ^ 2) := by
  intro L ν; have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm
  have := isProbabilityMeasure_uniformSquareMeasure (Real.sqrt_pos.mpr hm_pos)
  have := isProbabilityMeasure_map_sub (uniformSquareMeasure L) u
  have hball_prob (j : Fin 12) :
      ν.real (shieldOpenBall s j) = Real.pi * (s / 8) ^ 2 / (m : ℝ) := by
    have h1 := congrArg (· (shieldOpenBall s j)) (shiftedMeasure_ball_eq hs hm hu).2
    rw [Measure.restrict_apply (measurableSet_shieldOpenBall s j),
      inter_eq_left.mpr (shieldOpenBall_subset_ball_two_mul hs j), smul_apply, smul_eq_mul,
      ballMeasure, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_shieldOpenBall s j),
      inter_eq_left.mpr (shieldOpenBall_subset_ball_two_mul hs j), volume_ball_two_mul hs,
      volume_shieldOpenBall hs.le j, ← mul_assoc, ball_ennreal_cancel hs hm_pos, mul_comm,
      ← ENNReal.ofReal_inv_of_pos hm_pos, ← ENNReal.ofReal_mul (by positivity)] at h1
    rw [measureReal_def, h1, ENNReal.toReal_ofReal (by positivity)]; ring
  rw [show (shieldTupleEvent s (k := m))ᶜ = ⋃ j ∈ (Finset.univ : Finset (Fin 12)),
      {y : Fin m → EuclideanSpace ℝ (Fin 2) | ∀ i : Fin m, y i ∉ shieldOpenBall s j} by
    ext y; simp [shieldTupleEvent]]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Fin 12 ↦ Real.exp (-Real.pi * (s / 8) ^ 2)) fun j _ ↦ ?_).trans_eq
    (by simp))
  have hform := measureReal_forall_not_mem_uniformSample (ι := Fin m) ν
    (measurableSet_shieldOpenBall s j)
  rw [uniformSampleMeasure_def, Fintype.card_fin] at hform; rw [hform, hball_prob j]
  have hnonneg : 0 ≤ 1 - Real.pi * (s / 8) ^ 2 / (m : ℝ) := by
    have := Real.pi_lt_four; have hnum : Real.pi * (s / 8) ^ 2 < (m : ℝ) := by nlinarith
    linarith [div_le_one_of_le₀ hnum.le hm_pos.le]
  calc (1 - Real.pi * (s / 8) ^ 2 / (m : ℝ)) ^ m
      ≤ (Real.exp (-(Real.pi * (s / 8) ^ 2 / (m : ℝ)))) ^ m := pow_le_pow_left₀ hnonneg
        (by linarith [Real.add_one_le_exp (-(Real.pi * (s / 8) ^ 2 / (m : ℝ)))]) m
    _ = Real.exp (-Real.pi * (s / 8) ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hm_pos.ne']

private lemma measure_pi_smul_const {α X : Type*} [Fintype α] [MeasurableSpace X]
    (c : ℝ≥0∞) (hc : c ≠ ∞) (μ : Measure X) [IsFiniteMeasure μ] :
    (Measure.pi fun _ : α ↦ c • μ) = (c ^ Fintype.card α) • Measure.pi (fun _ : α ↦ μ) := by
  refine @Measure.pi_eq α (fun _ ↦ X) _ _ (fun _ ↦ c • μ)
    (fun _ ↦ (Measure.smul_finite μ hc).toSigmaFinite) _ fun s _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]

private lemma shiftedMeasure_shieldSuccess_eq_integral_binomial {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hm : 16 * s ^ 2 < (m : ℝ)) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ EuclideanGeometry.centeredSquare (Real.sqrt m - 4 * s)) :
    let L := Real.sqrt (m : ℝ)
    let ν := (uniformSquareMeasure L).map (· - u)
    let p_m : unitInterval := Set.projIcc 0 1 zero_le_one (4 * Real.pi * s ^ 2 / (m : ℝ))
    (Measure.pi fun _ : Fin m ↦ ν).real
        (shieldTupleEvent s (k := m) ∩ {y | originUnscathedTuple y}) =
      ∫ k : ℕ, ballUnscathedProb s k ∂binomial m p_m := by
  classical
  intro L ν p_m; have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm
  have := isProbabilityMeasure_uniformSquareMeasure (Real.sqrt_pos.mpr hm_pos)
  have := isProbabilityMeasure_map_sub (uniformSquareMeasure L) u
  have := isProbabilityMeasure_ballMeasure hs
  have hpm_mem : 4 * Real.pi * s ^ 2 / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have := Real.pi_lt_four; exact ⟨by positivity, (div_le_one hm_pos).mpr (by nlinarith)⟩
  have hpm_coe : (p_m : ℝ) = 4 * Real.pi * s ^ 2 / (m : ℝ) := by
    simp [p_m, Set.projIcc_of_mem zero_le_one hpm_mem]
  obtain ⟨hνB, hν_res⟩ := shiftedMeasure_ball_eq hs hm hu
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 * s)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hνBc : ν Bᶜ = ENNReal.ofReal (1 - (p_m : ℝ)) := by
    rw [measure_compl hB (measure_ne_top _ _), measure_univ, hνB, hpm_coe,
      ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hpm_mem.1, ENNReal.ofReal_one]
  let E : Set (Fin m → EuclideanSpace ℝ (Fin 2)) :=
    shieldTupleEvent s (k := m) ∩ {y | originUnscathedTuple y}
  let B_T (T : Finset (Fin m)) : Set (Fin m → EuclideanSpace ℝ (Fin 2)) :=
    Set.univ.pi fun i ↦ if i ∈ T then B else Bᶜ
  have hterm_T (T : Finset (Fin m)) :
      (Measure.pi fun _ : Fin m ↦ ν).real (E ∩ B_T T) =
        (p_m : ℝ) ^ T.card * (1 - (p_m : ℝ)) ^ (m - T.card) * ballUnscathedProb s T.card := by
    let e : Fin T.card ≃ T := T.equivFin.symm; let p : Fin m → Prop := fun i ↦ i ∈ T
    let S₁' : Set (T → EuclideanSpace ℝ (Fin 2)) :=
      {z | (fun a ↦ z (e a)) ∈ shieldTupleEvent s (k := T.card) ∩ {w | originUnscathedTuple w}}
    let S₁ : Set (T → EuclideanSpace ℝ (Fin 2)) := (Set.univ.pi fun _ ↦ B) ∩ S₁'
    let S₂ : Set ({i : Fin m // ¬ p i} → EuclideanSpace ℝ (Fin 2)) := Set.univ.pi fun _ ↦ Bᶜ
    have hS₁' : MeasurableSet S₁' := ((measurableSet_shieldTupleEvent s T.card).inter
      (measurableSet_originUnscathedTuple T.card)).preimage
      (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (e a))
    have hS₁ : MeasurableSet S₁ := (MeasurableSet.univ_pi fun _ ↦ hB).inter hS₁'
    have hpre_split : MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) p ⁻¹' (S₁ ×ˢ S₂) = E ∩ B_T T := by
      ext y; simp only [mem_preimage, mem_prod, S₁, S₁', S₂, mem_inter_iff, mem_ofPred_eq,
        Set.mem_pi, mem_univ, forall_true_left, MeasurableEquiv.piEquivPiSubtypeProd_apply, p]
      constructor
      · rintro ⟨⟨hzB, ⟨hz_sh, hz_un⟩⟩, hzc⟩
        have hy_T (i : Fin m) : i ∈ T ↔ y i ∈ B :=
          if hi : i ∈ T then iff_of_true hi (hzB ⟨i, hi⟩) else iff_of_false hi (hzc ⟨i, hi⟩)
        have hy_sh : y ∈ shieldTupleEvent s (k := m) := fun j ↦
          let ⟨a, ha⟩ := hz_sh j; ⟨(e a).1, ha⟩
        refine ⟨⟨hy_sh, (forall_not_snipesOrigin_iff_restrict_of_shield hs y T hy_T e fun j ↦
            let ⟨i, hi⟩ := hy_sh j; ⟨i, shieldOpenBall_subset_shieldBall s j hi⟩).mpr hz_un⟩,
          fun i _ ↦ ?_⟩
        by_cases hi : i ∈ T <;> [simp [hi, hzB ⟨i, hi⟩]; simp [hi, hzc ⟨i, hi⟩]]
      · rintro ⟨⟨hy_sh, hy_un⟩, hyB⟩
        have hy_T (i : Fin m) : i ∈ T ↔ y i ∈ B := by
          have hmem : y i ∈ (if i ∈ T then B else Bᶜ) := hyB i (mem_univ i)
          split_ifs at hmem with hi <;> [exact iff_of_true hi hmem; exact iff_of_false hi hmem]
        have hz_sh : (fun a ↦ y (e a).1) ∈ shieldTupleEvent s (k := T.card) := fun j ↦
          let ⟨i, hi⟩ := hy_sh j
          ⟨e.symm ⟨i, (hy_T i).mpr (shieldOpenBall_subset_ball_two_mul hs j hi)⟩, by simpa using hi⟩
        exact ⟨⟨fun i ↦ (hy_T i.1).mp i.2, hz_sh,
          (forall_not_snipesOrigin_iff_restrict_of_shield hs y T hy_T e fun j ↦
            let ⟨i, hi⟩ := hy_sh j; ⟨i, shieldOpenBall_subset_shieldBall s j hi⟩).mp hy_un⟩,
          fun i ↦ mt (hy_T i.1).mpr i.2⟩
    have hF1 : (Measure.pi fun _ : T ↦ ν) S₁ = ENNReal.ofReal ((p_m : ℝ) ^ T.card) *
        (Measure.pi fun _ : Fin T.card ↦ ballMeasure s)
          (shieldTupleEvent s ∩ {w | originUnscathedTuple w}) := by
      have hmp_e := (measurePreserving_piCongrLeft (fun _ : T ↦ ballMeasure s) e).symm
      rw [show S₁ = (Set.univ.pi fun _ ↦ B) ∩ S₁' from rfl, inter_comm,
        ← Measure.restrict_apply hS₁', Measure.restrict_pi_pi,
        show (fun i : T ↦ ν.restrict ((fun _ : T ↦ B) i)) =
          (fun _ : T ↦ ENNReal.ofReal (4 * Real.pi * s ^ 2 / (m : ℝ)) • ballMeasure s) from
          funext fun _ ↦ hν_res,
        measure_pi_smul_const _ ENNReal.ofReal_ne_top (ballMeasure s), smul_apply, smul_eq_mul,
        Fintype.card_coe, ← hpm_coe, ← ENNReal.ofReal_pow p_m.2.1,
        ← show (MeasurableEquiv.piCongrLeft (fun _ : T ↦ EuclideanSpace ℝ (Fin 2)) e).symm ⁻¹'
            (shieldTupleEvent s (k := T.card) ∩ {w | originUnscathedTuple w}) = S₁' from rfl,
        hmp_e.measure_preimage ((measurableSet_shieldTupleEvent s T.card).inter
          (measurableSet_originUnscathedTuple T.card)).nullMeasurableSet]
    rw [measureReal_def, ← hpre_split,
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ ν) p).measure_preimage
        (hS₁.prod (MeasurableSet.univ_pi fun _ ↦ hB.compl)).nullMeasurableSet,
      Measure.prod_prod, Subsingleton.elim (Subtype.fintype p) (Finset.Subtype.fintype T), hF1,
      Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      show Fintype.card {i : Fin m // ¬ p i} = m - T.card by simp [p, Fintype.card_fin], hνBc,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr p_m.2.2), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg p_m.2.1 _),
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr p_m.2.2) _)]
    change _ = _ * (Measure.pi fun _ : Fin T.card ↦ ballMeasure s).real _
    rw [measureReal_def]; ring
  have hpart : E = ⋃ T : Finset (Fin m), E ∩ B_T T := by
    ext y; simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hy ↦ ⟨Finset.univ.filter (y · ∈ B), hy, fun i _ ↦ by
      by_cases h : y i ∈ B <;> simp [h]⟩, fun ⟨_, hy, _⟩ ↦ hy⟩
  have hdisj : Pairwise (Disjoint on fun T : Finset (Fin m) ↦ E ∩ B_T T) := fun T₁ T₂ hne ↦
    Set.disjoint_left.mpr fun y ⟨_, hy1⟩ ⟨_, hy2⟩ ↦ hne (Finset.ext fun i ↦ by
      dsimp only [B_T, Set.mem_pi, Set.mem_univ, forall_true_left] at hy1 hy2
      have h1 := hy1 i (mem_univ i); have h2 := hy2 i (mem_univ i); by_cases hi1 : i ∈ T₁
      · by_cases hi2 : i ∈ T₂
        · exact iff_of_true hi1 hi2
        · simp only [hi1, hi2, ↓reduceIte] at h1 h2; exact absurd h1 h2
      · by_cases hi2 : i ∈ T₂
        · simp only [hi1, hi2, ↓reduceIte] at h1 h2; exact absurd h2 h1
        · exact iff_of_false hi1 hi2)
  have hmeas_T (T : Finset (Fin m)) : MeasurableSet (E ∩ B_T T) :=
    ((measurableSet_shieldTupleEvent s m).inter (measurableSet_originUnscathedTuple m)).inter
      (MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> [exact hB; exact hB.compl])
  change (Measure.pi fun _ : Fin m ↦ ν).real E = _
  rw [measureReal_def, hpart, measure_iUnion hdisj hmeas_T, tsum_fintype,
    ENNReal.toReal_sum fun T _ ↦ measure_ne_top _ _]
  change (∑ T : Finset (Fin m), (Measure.pi fun _ : Fin m ↦ ν).real (E ∩ B_T T)) = _
  simp_rw [hterm_T]
  have hfib : (∑ k ∈ Finset.Iic m, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) ↦ T.card = k),
      (p_m : ℝ) ^ T.card * (1 - (p_m : ℝ)) ^ (m - T.card) * ballUnscathedProb s T.card) =
      ∑ T : Finset (Fin m),
        (p_m : ℝ) ^ T.card * (1 - (p_m : ℝ)) ^ (m - T.card) * ballUnscathedProb s T.card :=
    Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (fun T _ ↦ Finset.mem_Iic.mpr ((Finset.card_le_univ T).trans_eq (Fintype.card_fin m))) _
  rw [← hfib, integral_binomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]), Finset.sum_const,
    show (Finset.univ.filter (fun T : Finset (Fin m) ↦ T.card = k)).card = m.choose k by
      rw [show Finset.univ.filter (fun T : Finset (Fin m) ↦ T.card = k) =
          Finset.powersetCard k Finset.univ by ext T; simp [Finset.mem_powersetCard],
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin],
    nsmul_eq_mul, smul_eq_mul]; ring

private def sliceOriginSet (m : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2) × (Fin m → EuclideanSpace ℝ (Fin 2))) :=
  {p | originUnscathedTuple (fun i : Fin m ↦ p.2 i - p.1)}
private lemma measurableSet_sliceOriginSet (m : ℕ) : MeasurableSet (sliceOriginSet m) :=
  (isClosed_originUnscathedTuple m).measurableSet.preimage
    (continuous_pi fun i ↦ ((continuous_apply i).comp continuous_snd).sub continuous_fst).measurable

private lemma shiftedMeasure_pi_originUnscathedTuple (m : ℕ) (hm : 1 ≤ m)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (Measure.pi fun _ : Fin m ↦ (uniformSquareMeasure (Real.sqrt m)).map (· - u))
        {y : Fin m → EuclideanSpace ℝ (Fin 2) | originUnscathedTuple y} =
      (uniformSampleMeasure (Fin m) (uniformSquareMeasure (Real.sqrt m)))
        {x' : Fin m → EuclideanSpace ℝ (Fin 2) | originUnscathedTuple (fun i ↦ x' i - u)} := by
  have := isProbabilityMeasure_uniformSquareMeasure (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
  have := isProbabilityMeasure_map_sub (uniformSquareMeasure (Real.sqrt m)) u
  have hmp : MeasurePreserving (fun (x' : Fin m → EuclideanSpace ℝ (Fin 2)) i ↦ x' i - u)
      (Measure.pi fun _ : Fin m ↦ uniformSquareMeasure (Real.sqrt m))
      (Measure.pi fun _ : Fin m ↦ (uniformSquareMeasure (Real.sqrt m)).map (· - u)) :=
    measurePreserving_pi _ _ fun _ ↦ ⟨(continuous_sub_right u).measurable, rfl⟩
  rw [uniformSampleMeasure_def,
    ← hmp.measure_preimage (measurableSet_originUnscathedTuple m).nullMeasurableSet]; rfl

private lemma integrable_shifted_originUnscathedTuple (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      (Measure.pi fun _ : Fin m ↦ (uniformSquareMeasure (Real.sqrt m)).map (· - u)).real
        {y : Fin m → EuclideanSpace ℝ (Fin 2) | originUnscathedTuple y})
      (uniformSquareMeasure (Real.sqrt m)) := by
  have := isProbabilityMeasure_uniformSquareMeasure (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
  have : IsFiniteMeasure (uniformSampleMeasure (Fin m) (uniformSquareMeasure (Real.sqrt m))) := by
    rw [uniformSampleMeasure_def]; infer_instance
  have hmeas : Measurable fun u : EuclideanSpace ℝ (Fin 2) ↦
      (Measure.pi fun _ : Fin m ↦ (uniformSquareMeasure (Real.sqrt m)).map (· - u)).real
        {y : Fin m → EuclideanSpace ℝ (Fin 2) | originUnscathedTuple y} := by
    simp_rw [measureReal_def, shiftedMeasure_pi_originUnscathedTuple m hm]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left
      (ν := uniformSampleMeasure (Fin m) (uniformSquareMeasure (Real.sqrt m)))
      (measurableSet_sliceOriginSet m))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ ?_)
  have := isProbabilityMeasure_map_sub (uniformSquareMeasure (Real.sqrt m)) u
  rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one

private lemma expectedUnscathedProp_succ_eq_integral_slice (m : ℕ) (hm : 1 ≤ m) :
    let L := Real.sqrt (m : ℝ)
    expectedUnscathedProp (m + 1) L =
      ∫ u : EuclideanSpace ℝ (Fin 2),
        (Measure.pi fun _ : Fin m ↦ (uniformSquareMeasure L).map (· - u)).real
          {y : Fin m → EuclideanSpace ℝ (Fin 2) | originUnscathedTuple y}
        ∂uniformSquareMeasure L := by
  intro L
  have := isProbabilityMeasure_uniformSquareMeasure (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
  have hmp_succ :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ uniformSquareMeasure L) 0).symm
  have hpre : (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 2)) 0).symm ⁻¹'
      {x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) | IsUnscathedInTuple x 0} = sliceOriginSet m := by
    ext ⟨u, x'⟩; simp only [mem_preimage, mem_ofPred_eq, sliceOriginSet,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_zero,
      isUnscathedInTuple_zero_iff_originUnscathedTuple]; rfl
  rw [expectedUnscathedProp_eq_measureReal_isUnscathedInTuple (by omega) L 0, measureReal_def,
    uniformSampleMeasure_def, ← hmp_succ.measure_preimage
      (measurableSet_isUnscathedInTuple (m + 1) 0).nullMeasurableSet,
    hpre, Measure.prod_apply (measurableSet_sliceOriginSet m)]
  have hlin : (∫⁻ u : EuclideanSpace ℝ (Fin 2),
      (Measure.pi fun _ : Fin m ↦ uniformSquareMeasure L) (Prod.mk u ⁻¹' sliceOriginSet m)
      ∂uniformSquareMeasure L) = ∫⁻ u : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal
        ((Measure.pi fun _ : Fin m ↦ (uniformSquareMeasure L).map (· - u)).real
          {y | originUnscathedTuple y}) ∂uniformSquareMeasure L := by
    refine lintegral_congr fun u ↦ ?_
    have hpi : (Measure.pi fun _ : Fin m ↦ uniformSquareMeasure L)
        (Prod.mk u ⁻¹' sliceOriginSet m) =
        (Measure.pi fun _ : Fin m ↦ (uniformSquareMeasure L).map (· - u))
          {y | originUnscathedTuple y} := by
      dsimp only [L]; rw [← uniformSampleMeasure_def]
      exact (shiftedMeasure_pi_originUnscathedTuple m hm u).symm
    rw [hpi, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
  rw [hlin, ← ofReal_integral_eq_lintegral_ofReal (integrable_shifted_originUnscathedTuple m hm)
      (ae_of_all _ fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- **Thermodynamic limit** (`prob.main`, unit square):
`lim_{N → ∞} expectedUnscathedProp N 1 = unscathedProb`. -/
theorem tendsto_expectedUnscathedProp_one :
    Tendsto (fun N : ℕ ↦ expectedUnscathedProp N 1) atTop (𝓝 unscathedProb) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlim_exp : Tendsto (fun s : ℝ ↦ 12 * Real.exp (-Real.pi * (s / 8) ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 8))).const_mul_atTop
        Real.pi_pos)).const_mul 12
  obtain ⟨s, hs1, hs_err⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hlim_exp.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 5)))).exists
  have hs : 0 < s := by linarith
  have hP_err := (abs_unscathedProb_sub_integral_poissonMeasure_le hs).trans_lt hs_err
  let p_seq : ℕ → unitInterval := fun m ↦ Set.projIcc 0 1 zero_le_one (4 * Real.pi * s ^ 2 / m)
  have hp_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) * (p_seq m : ℝ)) atTop
      (𝓝 ((ballRate s : ℝ≥0) : ℝ)) := by
    rw [ballRate_coe]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (4 * Real.pi * s ^ 2) + 1)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [p_seq]; rw [Set.projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one hm_pos).mpr
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * Real.pi * s ^ 2) ≤ m)))⟩,
      mul_div_cancel₀ _ hm_pos.ne']
  have hbd_lim : Tendsto (fun m : ℕ ↦ 1 - (1 - 4 * s / Real.sqrt m) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).pow 2)
  obtain ⟨M, hM⟩ := (((eventually_gt_atTop (Nat.ceil (16 * s ^ 2))).and
    ((tendsto_tvDist_binomial_poissonMeasure hp_lim).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 5)))).and
    (hbd_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 5)))).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨M + 1, fun N hN ↦ ?_⟩
  let m := N - 1; have hN_eq : N = m + 1 := by omega
  obtain ⟨⟨hm_big, hm_tv⟩, hm_bd⟩ := hM m (by omega)
  have hm_lt : 16 * s ^ 2 < (m : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hm_big)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm_lt
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hm_pos
  let L := Real.sqrt (m : ℝ); have hL_pos : 0 < L := Real.sqrt_pos.mpr hm_pos
  have hsL : 4 * s ≤ L := le_of_not_gt fun hgt ↦
    (by rw [Real.sq_sqrt hm_pos.le]; linarith : (4 * s) ^ 2 < L ^ 2).not_ge (by nlinarith)
  have := isProbabilityMeasure_uniformSquareMeasure hL_pos
  let S_in : Set (EuclideanSpace ℝ (Fin 2)) := EuclideanGeometry.centeredSquare (L - 4 * s)
  have hS_in : MeasurableSet S_in := EuclideanGeometry.measurableSet_centeredSquare _
  have hS_compl : (uniformSquareMeasure L).real S_inᶜ < ε / 5 := by
    rw [uniformSquareMeasure_real_innerSquare_compl hL_pos hs.le hsL]; exact hm_bd
  let g_m : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
    (Measure.pi fun _ : Fin m ↦ (uniformSquareMeasure L).map (· - u)).real
      {y : Fin m → EuclideanSpace ℝ (Fin 2) | originUnscathedTuple y}
  have hg_m_prob (u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ g_m u ∧ g_m u ≤ 1 :=
    have := isProbabilityMeasure_map_sub (uniformSquareMeasure L) u
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hg_m_int : Integrable g_m (uniformSquareMeasure L) :=
    integrable_shifted_originUnscathedTuple m hm1
  have h1 : |∫ u, g_m u ∂uniformSquareMeasure L - ∫ u in S_in, g_m u ∂uniformSquareMeasure L| ≤
      (uniformSquareMeasure L).real S_inᶜ := by
    rw [← integral_add_compl hS_in hg_m_int, add_sub_cancel_left, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hg_m_int.norm.integrableOn
      (integrableOn_const (C := (1 : ℝ)) (by simp)) hS_in.compl fun u _ ↦ by
        rw [Real.norm_of_nonneg (hg_m_prob u).1]; exact (hg_m_prob u).2).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_one]))
  let I_bin : ℝ := ∫ k : ℕ, ballUnscathedProb s k ∂binomial m (p_seq m)
  have hI_bin_bounds : 0 ≤ I_bin ∧ I_bin ≤ 1 := ⟨integral_nonneg (ballUnscathedProb_nonneg s),
    (integral_mono (Integrable.of_bound AEStronglyMeasurable.of_discrete 1 (ae_of_all _ fun k ↦ by
      rw [Real.norm_of_nonneg (ballUnscathedProb_nonneg s k)]; exact ballUnscathedProb_le_one hs k))
      (integrable_const 1) fun k ↦ ballUnscathedProb_le_one hs k).trans_eq (by simp)⟩
  have h2 : |∫ u in S_in, g_m u ∂uniformSquareMeasure L -
      (uniformSquareMeasure L).real S_in * I_bin| < ε / 5 := by
    have h_on_S_in (u : EuclideanSpace ℝ (Fin 2)) (hu : u ∈ S_in) :
        |g_m u - I_bin| ≤ 12 * Real.exp (-Real.pi * (s / 8) ^ 2) := by
      let ν := (uniformSquareMeasure L).map (· - u)
      have := isProbabilityMeasure_map_sub (uniformSquareMeasure L) u
      have : IsFiniteMeasure (Measure.pi fun _ : Fin m ↦ ν) := inferInstance
      have hsucc := shiftedMeasure_shieldSuccess_eq_integral_binomial hs hm_lt hu
      have hsub_ge : I_bin ≤ g_m u := by
        dsimp only [I_bin, g_m]; rw [← hsucc]; exact measureReal_mono inter_subset_right
      have hu_le : g_m u ≤ I_bin + (Measure.pi fun _ : Fin m ↦ ν).real (shieldTupleEvent s)ᶜ :=
        (measureReal_mono (s₂ := (shieldTupleEvent s (k := m) ∩
            {y : Fin m → EuclideanSpace ℝ (Fin 2) | originUnscathedTuple y}) ∪
            (shieldTupleEvent s (k := m))ᶜ) (fun y hy ↦ by
          by_cases h : y ∈ shieldTupleEvent s (k := m) <;> [exact Or.inl ⟨h, hy⟩; exact Or.inr h])
          (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans_eq (by rw [hsucc]))
      rw [abs_of_nonneg (sub_nonneg.mpr hsub_ge)]
      exact (sub_le_iff_le_add'.mpr hu_le).trans (shiftedMeasure_shieldFail_le hs hm_lt hu)
    rw [show (uniformSquareMeasure L).real S_in * I_bin =
        ∫ _u in S_in, I_bin ∂uniformSquareMeasure L by rw [setIntegral_const, smul_eq_mul],
      ← integral_sub hg_m_int.integrableOn (integrableOn_const (C := I_bin) (by simp)),
      ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_lt ((setIntegral_mono_on
      (hg_m_int.sub (integrable_const I_bin)).norm.integrableOn
      (integrableOn_const (C := 12 * Real.exp (-Real.pi * (s / 8) ^ 2)) (by simp)) hS_in
      fun u hu ↦ by simpa [Real.norm_eq_abs] using h_on_S_in u hu).trans_lt
      (by rw [setIntegral_const, smul_eq_mul]
          exact (mul_le_of_le_one_left (by positivity) measureReal_le_one).trans_lt hs_err))
  have h3 : |(uniformSquareMeasure L).real S_in * I_bin - I_bin| ≤
      (uniformSquareMeasure L).real S_inᶜ := by
    rw [show (uniformSquareMeasure L).real S_in * I_bin - I_bin =
        -((uniformSquareMeasure L).real S_inᶜ * I_bin) by
          rw [probReal_compl_eq_one_sub hS_in]; ring,
      abs_neg, abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg hI_bin_bounds.1]
    exact mul_le_of_le_one_right measureReal_nonneg hI_bin_bounds.2
  let f_bcf : ℕ →ᵇ ℝ := BoundedContinuousFunction.mkOfDiscrete (ballUnscathedProb s) 1 fun j k ↦ by
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [ballUnscathedProb_nonneg s j,
      ballUnscathedProb_le_one hs j, ballUnscathedProb_nonneg s k, ballUnscathedProb_le_one hs k]
  have hf_norm : ‖f_bcf‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun k ↦ by
    change ‖ballUnscathedProb s k‖ ≤ 1
    rw [Real.norm_of_nonneg (ballUnscathedProb_nonneg s k)]; exact ballUnscathedProb_le_one hs k
  have h4 : |I_bin - ∫ k : ℕ, ballUnscathedProb s k ∂poissonMeasure (ballRate s)| < ε / 5 :=
    ((abs_integral_sub_le_norm_mul_tvDist _ _ f_bcf).trans
      (mul_le_of_le_one_left tvDist_nonneg hf_norm)).trans_lt hm_tv
  rw [Real.dist_eq, hN_eq, ← expectedUnscathedProp_eq_one hL_pos,
    expectedUnscathedProp_succ_eq_integral_slice m hm1]; rw [abs_sub_comm] at hP_err
  let a := ∫ u, g_m u ∂uniformSquareMeasure L
  let b := ∫ u in S_in, g_m u ∂uniformSquareMeasure L
  let c := (uniformSquareMeasure L).real S_in * I_bin
  let e := ∫ k : ℕ, ballUnscathedProb s k ∂poissonMeasure (ballRate s)
  linarith [h1.trans_lt hS_compl, h3.trans_lt hS_compl, abs_sub_le a b c,
    abs_sub_le a c I_bin, abs_sub_le a I_bin e, abs_sub_le a e unscathedProb]

/-- **Thermodynamic limit** for any fixed positive square side length `L > 0`. -/
theorem tendsto_expectedUnscathedProp {L : ℝ} (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ expectedUnscathedProp N L) atTop (𝓝 unscathedProb) :=
  tendsto_expectedUnscathedProp_one.congr fun _N ↦ (expectedUnscathedProp_eq_one hL).symm

/-- **Thermodynamic limit** along any eventually positive side-length sequence `L : ℕ → ℝ`
(for example `L N = √N`). -/
theorem tendsto_expectedUnscathedProp_seq {L : ℕ → ℝ} (hL : ∀ᶠ N in atTop, 0 < L N) :
    Tendsto (fun N : ℕ ↦ expectedUnscathedProp N (L N)) atTop (𝓝 unscathedProb) :=
  tendsto_expectedUnscathedProp_one.congr'
    (hL.mono fun _ hLN ↦ (expectedUnscathedProp_eq_one hLN).symm)

/-- **Thermodynamic limit** expressed via the alternating sum of expected sniping-subset counts:
`lim_{N → ∞} expectedUnscathedProp N L = cCoeff 2 - cCoeff 3 + cCoeff 4 - cCoeff 5`. -/
theorem tendsto_expectedUnscathedProp_alternating_sum {L : ℝ} (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ expectedUnscathedProp N L) atTop
      (𝓝 (cCoeff 2 - cCoeff 3 + cCoeff 4 - cCoeff 5)) := by
  simpa only [← unscathedProb_eq_alternating_sum] using tendsto_expectedUnscathedProp hL

end Limit

end Papers.arxiv_2409_06068
