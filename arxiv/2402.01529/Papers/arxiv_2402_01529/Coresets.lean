module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boniface Yogendran, Daniel Charlton, Miriam
   Beddig, Ioannis Kolotouros, Petros Wallden, "Big data applications on small quantum
   computers", arXiv:2402.01529, https://arxiv.org/abs/2402.01529. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Datasets, `ε`-Coresets, and BFL16 Importance Sampling

This module formalizes Section 2.1 (`dataset_coreset`, `main.tex:128-142`) and Appendix A.1
(`appendix:coreset`, `main.tex:361-466`) of Yogendran, Charlton, Beddig, Kolotouros, and Wallden,
*"Big data applications on small quantum computers"* (`arXiv:2402.01529`).

## Main definitions

* `Papers.arxiv_2402_01529.datasetCost`: additive empirical cost `∑ x ∈ X, g x y`
  (`main.tex:134`).
* `Papers.arxiv_2402_01529.weightedCost`: weighted coreset cost `∑ x ∈ X', w x * g x y`.
* `Papers.arxiv_2402_01529.IsEpsCoreset`: Definition 1 (`main.tex:137-140`).
* `Papers.arxiv_2402_01529.sqEuclidDist`: squared Euclidean distance `D(p, q)` (`main.tex:403`).
* `Papers.arxiv_2402_01529.bestCentroidCandidate`: best-of-`N` centroid selection
  (Algorithm 1, `main.tex:367-398`).
* `Papers.arxiv_2402_01529.bflProb`: importance-sampling distribution `Pr(x)` (Eq. 7,
  `main.tex:411`).
* `Papers.arxiv_2402_01529.IsBicriteriaApprox`: `(α, β)`-bicriteria approximation
  (`main.tex:364`).
* `Papers.arxiv_2402_01529.sampledSupport`, `Papers.arxiv_2402_01529.sampledWeight`: weighted
  coreset constructed from `m` i.i.d. draws with weights `1 / (m * Pr(q))` (`main.tex:414,457`).

## Main results

* `Papers.arxiv_2402_01529.IsEpsCoreset.approx_minimizer`: any minimizer on an `ε`-coreset is a
  `(1 + ε) / (1 - ε)`-approximation on the full dataset.
* `Papers.arxiv_2402_01529.sum_bflProb_eq_one`: Eq. 7 defines a probability distribution when
  `kmeansCost X B > 0` and every centroid is nearest to at least one data point.
* `Papers.arxiv_2402_01529.importance_sampling_unbiased`: importance-sampling coreset weights
  yield an unbiased estimator of `datasetCost`.
* `Papers.arxiv_2402_01529.bfl_sensitivity_bound`: sensitivity upper bound from an
  `(α, β)`-bicriteria approximation.
* `Papers.arxiv_2402_01529.epsCoreset_failure_prob_le`,
  `Papers.arxiv_2402_01529.exists_epsCoreset_of_sensitivity`: Hoeffding concentration and
  existence of an `ε`-coreset for finite model sets via `Cslib.Probability.PMF`.
* `Papers.arxiv_2402_01529.sum_bflProb_lt_one_counterexample` and
  `Papers.arxiv_2402_01529.algo2UnsquaredProb_sum_ne_one_counterexample`: witnesses for the
  uncovered-centroid edge case and the unsquared `sum_dist` discrepancy in Algorithm 2
  (`main.tex:445,451`).
-/

public section

namespace Papers.arxiv_2402_01529

open Finset
open scoped BigOperators ENNReal

section CoresetBasics

variable {α β : Type*}

/-- Empirical cost of model `y` on dataset `X` under per-point cost `g` (`main.tex:134`). -/
def datasetCost (X : Finset α) (g : α → β → ℝ) (y : β) : ℝ :=
  ∑ x ∈ X, g x y

/-- Weighted cost of model `y` on weighted coreset `(X', w)`. -/
def weightedCost (X' : Finset α) (w : α → ℝ) (g : α → β → ℝ) (y : β) : ℝ :=
  ∑ x ∈ X', w x * g x y

/-- Definition 1 (`main.tex:137-140`): `(X', w)` is an `ε`-coreset of `X` for model family `Y`
and per-point cost `g`. -/
def IsEpsCoreset (X X' : Finset α) (w : α → ℝ) (Y : Set β) (g : α → β → ℝ) (ε : ℝ) : Prop :=
  X' ⊆ X ∧ (∀ x ∈ X, 0 ≤ w x) ∧
    ∀ y ∈ Y, |datasetCost X g y - weightedCost X' w g y| ≤ ε * |datasetCost X g y|

/-- The empirical cost is nonnegative when the per-point cost `g` is nonnegative. -/
theorem datasetCost_nonneg {X : Finset α} {g : α → β → ℝ} {y : β}
    (hg : ∀ x ∈ X, 0 ≤ g x y) : 0 ≤ datasetCost X g y :=
  Finset.sum_nonneg hg

/-- The weighted cost is nonnegative when weights and per-point costs are nonnegative. -/
theorem weightedCost_nonneg {X' : Finset α} {w : α → ℝ} {g : α → β → ℝ} {y : β}
    (hw : ∀ x ∈ X', 0 ≤ w x) (hg : ∀ x ∈ X', 0 ≤ g x y) : 0 ≤ weightedCost X' w g y :=
  Finset.sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (hg x hx)

/-- The full dataset with unit weights is a `0`-coreset for any model family and cost function. -/
theorem isEpsCoreset_self (X : Finset α) (Y : Set β) (g : α → β → ℝ) :
    IsEpsCoreset X X (fun _ ↦ 1) Y g 0 := by
  refine ⟨Subset.rfl, fun _ _ ↦ zero_le_one, fun y _ ↦ ?_⟩
  simp [datasetCost, weightedCost]

/-- If `(X', w)` is an `ε₁`-coreset and `ε₁ ≤ ε₂`, then it is also an `ε₂`-coreset. -/
theorem IsEpsCoreset.mono {X X' : Finset α} {w : α → ℝ} {Y : Set β} {g : α → β → ℝ}
    {ε₁ ε₂ : ℝ} (h : IsEpsCoreset X X' w Y g ε₁) (hle : ε₁ ≤ ε₂) :
    IsEpsCoreset X X' w Y g ε₂ := by
  refine ⟨h.1, h.2.1, fun y hy ↦ (h.2.2 y hy).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Two-sided multiplicative approximation bounds for an `ε`-coreset when `g ≥ 0`. -/
theorem IsEpsCoreset.cost_bounds {X X' : Finset α} {w : α → ℝ} {Y : Set β} {g : α → β → ℝ}
    {ε : ℝ} (h : IsEpsCoreset X X' w Y g ε) {y : β} (hy : y ∈ Y)
    (hg : ∀ x ∈ X, 0 ≤ g x y) :
    (1 - ε) * datasetCost X g y ≤ weightedCost X' w g y ∧
      weightedCost X' w g y ≤ (1 + ε) * datasetCost X g y := by
  have hnonneg : 0 ≤ datasetCost X g y := datasetCost_nonneg hg
  have habs := h.2.2 y hy
  rw [abs_of_nonneg hnonneg, abs_le] at habs
  constructor <;> linarith

/-- Competitive optimization guarantee (Abstract & §2.1): for `ε < 1`, any model `y'` minimizing
the coreset cost over `Y` achieves empirical cost within factor `(1 + ε) / (1 - ε)` of every
model `y ∈ Y`. -/
theorem IsEpsCoreset.approx_minimizer {X X' : Finset α} {w : α → ℝ} {Y : Set β} {g : α → β → ℝ}
    {ε : ℝ} (h : IsEpsCoreset X X' w Y g ε) (hε : ε < 1)
    (hg : ∀ y ∈ Y, ∀ x ∈ X, 0 ≤ g x y) {y' : β} (hy' : y' ∈ Y)
    (hmin : ∀ y ∈ Y, weightedCost X' w g y' ≤ weightedCost X' w g y)
    {y : β} (hy : y ∈ Y) :
    datasetCost X g y' ≤ ((1 + ε) / (1 - ε)) * datasetCost X g y := by
  have hpos : 0 < 1 - ε := sub_pos.mpr hε
  have h1 := (h.cost_bounds hy' (hg y' hy')).1
  have h2 := (h.cost_bounds hy (hg y hy)).2
  have h3 := hmin y hy
  have hmul : (1 - ε) * datasetCost X g y' ≤ (1 + ε) * datasetCost X g y := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

end CoresetBasics

section SquaredEuclideanAndKMeans

/-- Squared Euclidean distance `D(p, q) = ∑ i, (p i - q i)^2` on `ℝ^d` (`main.tex:403`). -/
def sqEuclidDist {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (p i - q i) ^ 2

/-- `sqEuclidDist p q` coincides with the squared `EuclideanSpace` norm `‖p - q‖^2`. -/
theorem sqEuclidDist_eq_norm_sq {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    sqEuclidDist p q = ‖p - q‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

/-- Squared Euclidean distance is nonnegative. -/
theorem sqEuclidDist_nonneg {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sqEuclidDist p q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Euclidean distance is symmetric. -/
theorem sqEuclidDist_symm {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    sqEuclidDist p q = sqEuclidDist q p := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Squared Euclidean distance from a point to itself is zero. -/
@[simp] theorem sqEuclidDist_self {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    sqEuclidDist p p = 0 := by
  simp [sqEuclidDist]

/-- Squared Euclidean distance vanishes if and only if the two points coincide. -/
theorem sqEuclidDist_eq_zero_iff {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    sqEuclidDist p q = 0 ↔ p = q := by
  rw [sqEuclidDist_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Relaxed triangle inequality for squared Euclidean distance:
`D(p, r) ≤ 2 D(p, q) + 2 D(q, r)`. -/
theorem sqEuclidDist_relaxed_triangle {d : ℕ} (p q r : EuclideanSpace ℝ (Fin d)) :
    sqEuclidDist p r ≤ 2 * sqEuclidDist p q + 2 * sqEuclidDist q r := by
  have hterm : ∀ i : Fin d, (p i - r i) ^ 2 ≤ 2 * (p i - q i) ^ 2 + 2 * (q i - r i) ^ 2 := by
    intro i
    nlinarith [sq_nonneg ((p i - q i) - (q i - r i))]
  calc sqEuclidDist p r
      = ∑ i : Fin d, (p i - r i) ^ 2 := rfl
    _ ≤ ∑ i : Fin d, (2 * (p i - q i) ^ 2 + 2 * (q i - r i) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * sqEuclidDist p q + 2 * sqEuclidDist q r := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rfl

/-- Minimum squared Euclidean distance from `x` to a nonempty finite set of centroids `B`. -/
noncomputable def distToSet {d : ℕ} (B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  B.inf' hB fun b ↦ sqEuclidDist x b

/-- `distToSet` is nonnegative. -/
theorem distToSet_nonneg {d : ℕ} (B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ distToSet B hB x :=
  (Finset.le_inf'_iff hB _).mpr fun b _ ↦ sqEuclidDist_nonneg x b

/-- `distToSet B hB x` is bounded above by `sqEuclidDist x b` for every `b ∈ B`. -/
theorem distToSet_le {d : ℕ} {B : Finset (EuclideanSpace ℝ (Fin d))} (hB : B.Nonempty)
    {b : EuclideanSpace ℝ (Fin d)} (hb : b ∈ B) (x : EuclideanSpace ℝ (Fin d)) :
    distToSet B hB x ≤ sqEuclidDist x b :=
  Finset.inf'_le (fun c ↦ sqEuclidDist x c) hb

/-- The square of the minimum Euclidean distance equals the minimum squared Euclidean distance
(numerator identity in Eq. 7, `main.tex:411`). -/
theorem distToSet_eq_sq_min_sqrt {d : ℕ} (B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    distToSet B hB x = (B.inf' hB fun b ↦ Real.sqrt (sqEuclidDist x b)) ^ 2 := by
  have hsqrt_nonneg : 0 ≤ B.inf' hB fun b ↦ Real.sqrt (sqEuclidDist x b) :=
    (Finset.le_inf'_iff hB _).mpr fun b _ ↦ Real.sqrt_nonneg _
  obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_mem_eq_inf' hB (fun b ↦ Real.sqrt (sqEuclidDist x b))
  apply le_antisymm
  · rw [hmin, Real.sq_sqrt (sqEuclidDist_nonneg x b₀)]
    exact distToSet_le hB hb₀ x
  · unfold distToSet
    rw [Finset.le_inf'_iff]
    intro b hb
    have hle : B.inf' hB (fun c ↦ Real.sqrt (sqEuclidDist x c)) ≤
        Real.sqrt (sqEuclidDist x b) := Finset.inf'_le _ hb
    have hsq := pow_le_pow_left₀ hsqrt_nonneg hle 2
    rwa [Real.sq_sqrt (sqEuclidDist_nonneg x b)] at hsq

/-- Total `k`-means clustering cost `∑ x ∈ X, min_{b ∈ B} D(x, b)` of centroid set `B` on `X`. -/
noncomputable def kmeansCost {d : ℕ} (X B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty) :
    ℝ :=
  ∑ x ∈ X, distToSet B hB x

/-- `kmeansCost` is nonnegative. -/
theorem kmeansCost_nonneg {d : ℕ} (X B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty) :
    0 ≤ kmeansCost X B hB :=
  Finset.sum_nonneg fun x _ ↦ distToSet_nonneg B hB x

/-- Relaxed triangle inequality lifted to `distToSet`: `D(x, C) ≤ 2 D(x, y) + 2 D(y, C)`. -/
theorem distToSet_relaxed_triangle {d : ℕ} (C : Finset (EuclideanSpace ℝ (Fin d))) (hC : C.Nonempty)
    (x y : EuclideanSpace ℝ (Fin d)) :
    distToSet C hC x ≤ 2 * sqEuclidDist x y + 2 * distToSet C hC y := by
  obtain ⟨c, hc, hmin⟩ := Finset.exists_mem_eq_inf' hC (fun c ↦ sqEuclidDist y c)
  calc distToSet C hC x
      ≤ sqEuclidDist x c := distToSet_le hC hc x
    _ ≤ 2 * sqEuclidDist x y + 2 * sqEuclidDist y c := sqEuclidDist_relaxed_triangle x y c
    _ = 2 * sqEuclidDist x y + 2 * distToSet C hC y := by rw [← hmin]; rfl

/-- Algorithm 1 (`algo-D2-coreset`, `main.tex:367-398`): select the centroid set with the lowest
`k`-means cost among a nonempty list of candidate centroid sets. -/
noncomputable def bestCentroidCandidate {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) :
    (cands : List {B : Finset (EuclideanSpace ℝ (Fin d)) // B.Nonempty}) →
    cands ≠ [] → {B : Finset (EuclideanSpace ℝ (Fin d)) // B.Nonempty}
  | [c], _ => c
  | c :: c' :: rest, _ =>
      let best := bestCentroidCandidate X (c' :: rest) (List.cons_ne_nil _ _)
      if kmeansCost X c.1 c.2 < kmeansCost X best.1 best.2 then c else best

/-- Algorithm 1 returns one of the supplied candidates. -/
theorem bestCentroidCandidate_mem {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∀ (cands : List {B : Finset (EuclideanSpace ℝ (Fin d)) // B.Nonempty}) (hne : cands ≠ []),
      bestCentroidCandidate X cands hne ∈ cands
  | [c], _ => List.mem_singleton_self c
  | c :: c' :: rest, _ => by
      simp only [bestCentroidCandidate]
      split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem c (bestCentroidCandidate_mem X (c' :: rest) _)

/-- Algorithm 1 invariant (`main.tex:384-396`): the returned centroid set achieves cost at most
that of every candidate in the list. -/
theorem bestCentroidCandidate_le {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∀ (cands : List {B : Finset (EuclideanSpace ℝ (Fin d)) // B.Nonempty}) (hne : cands ≠ [])
      (C : {B : Finset (EuclideanSpace ℝ (Fin d)) // B.Nonempty}),
      C ∈ cands →
      kmeansCost X (bestCentroidCandidate X cands hne).1 (bestCentroidCandidate X cands hne).2 ≤
        kmeansCost X C.1 C.2
  | [c], _, C, hC => by
      simp only [List.mem_singleton] at hC
      subst hC
      exact le_rfl
  | c :: c' :: rest, _, C, hC => by
      simp only [bestCentroidCandidate]
      set best := bestCentroidCandidate X (c' :: rest) (List.cons_ne_nil _ _)
      have ih := bestCentroidCandidate_le X (c' :: rest) (List.cons_ne_nil _ _)
      rcases List.mem_cons.mp hC with rfl | hC'
      · split_ifs with hlt
        · exact le_rfl
        · exact le_of_not_gt hlt
      · split_ifs with hlt
        · exact (le_of_lt hlt).trans (ih C hC')
        · exact ih C hC'

/-- Canonical nearest centroid `p(x) ∈ B` minimizing `sqEuclidDist x b` (`main.tex:442,450`). -/
noncomputable def nearestCentroid {d : ℕ} (B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Finset.exists_mem_eq_inf' hB (fun b ↦ sqEuclidDist x b)).choose

/-- `nearestCentroid B hB x` belongs to `B`. -/
theorem nearestCentroid_mem {d : ℕ} (B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : nearestCentroid B hB x ∈ B :=
  (Finset.exists_mem_eq_inf' hB (fun b ↦ sqEuclidDist x b)).choose_spec.1

/-- `nearestCentroid B hB x` attains `distToSet B hB x`. -/
theorem sqEuclidDist_nearestCentroid_eq {d : ℕ} (B : Finset (EuclideanSpace ℝ (Fin d)))
    (hB : B.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    sqEuclidDist x (nearestCentroid B hB x) = distToSet B hB x :=
  (Finset.exists_mem_eq_inf' hB (fun b ↦ sqEuclidDist x b)).choose_spec.2.symm

/-- Number `ω(b)` of points in `X` whose nearest centroid in `B` is `b` (`main.tex:406,443`). -/
noncomputable def centroidCount {d : ℕ} (X B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (b : EuclideanSpace ℝ (Fin d)) : ℕ :=
  by
    classical
    exact (X.filter fun x ↦ nearestCentroid B hB x = b).card

/-- Every point `x ∈ X` contributes at least `1` to the count of its own nearest centroid. -/
theorem centroidCount_nearestCentroid_pos {d : ℕ} (X B : Finset (EuclideanSpace ℝ (Fin d)))
    (hB : B.Nonempty) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    0 < centroidCount X B hB (nearestCentroid B hB x) := by
  classical
  unfold centroidCount
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩

/-- BFL16 importance-sampling probability `Pr(x)` from Eq. 7 (`main.tex:411`). -/
noncomputable def bflProb {d : ℕ} (X B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  distToSet B hB x / (2 * kmeansCost X B hB) +
    1 / (2 * (B.card : ℝ) * (centroidCount X B hB (nearestCentroid B hB x) : ℝ))

/-- `bflProb X B hB x` is strictly positive for every `x ∈ X`. -/
theorem bflProb_pos {d : ℕ} (X B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    0 < bflProb X B hB x := by
  have h1 : 0 ≤ distToSet B hB x / (2 * kmeansCost X B hB) :=
    div_nonneg (distToSet_nonneg B hB x) (by linarith [kmeansCost_nonneg X B hB])
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hωpos : (0 : ℝ) < centroidCount X B hB (nearestCentroid B hB x) :=
    Nat.cast_pos.mpr (centroidCount_nearestCentroid_pos X B hB hx)
  have h2 : 0 < 1 / (2 * (B.card : ℝ) * (centroidCount X B hB (nearestCentroid B hB x) : ℝ)) := by
    positivity
  unfold bflProb
  linarith

/-- Sum of the second term of `bflProb` equals `|{b ∈ B | ω(b) > 0}| / (2 |B|)`. -/
theorem sum_bflProb_second_term {d : ℕ} (X B : Finset (EuclideanSpace ℝ (Fin d)))
    (hB : B.Nonempty) :
    (∑ x ∈ X,
      1 / (2 * (B.card : ℝ) * (centroidCount X B hB (nearestCentroid B hB x) : ℝ))) =
      ((B.filter fun b ↦ 0 < centroidCount X B hB b).card : ℝ) / (2 * (B.card : ℝ)) := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := X) (t := B) (g := nearestCentroid B hB)
    (f := fun x ↦ 1 / (2 * (B.card : ℝ) * (centroidCount X B hB (nearestCentroid B hB x) : ℝ)))
    (fun x _ ↦ nearestCentroid_mem B hB x)
  rw [← hfib]
  have hinner : ∀ b ∈ B,
      (∑ x ∈ X.filter (fun x ↦ nearestCentroid B hB x = b),
        1 / (2 * (B.card : ℝ) * (centroidCount X B hB (nearestCentroid B hB x) : ℝ))) =
        if 0 < centroidCount X B hB b then 1 / (2 * (B.card : ℝ)) else 0 := by
    intro b _
    have hcongr :
        (∑ x ∈ X.filter (fun x ↦ nearestCentroid B hB x = b),
          1 / (2 * (B.card : ℝ) * (centroidCount X B hB (nearestCentroid B hB x) : ℝ))) =
        (centroidCount X B hB b : ℝ) *
          (1 / (2 * (B.card : ℝ) * (centroidCount X B hB b : ℝ))) := by
      calc (∑ x ∈ X.filter (fun x ↦ nearestCentroid B hB x = b),
              1 / (2 * (B.card : ℝ) * (centroidCount X B hB (nearestCentroid B hB x) : ℝ)))
          = ∑ _x ∈ X.filter (fun x ↦ nearestCentroid B hB x = b),
              1 / (2 * (B.card : ℝ) * (centroidCount X B hB b : ℝ)) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [(Finset.mem_filter.mp hx).2]
        _ = (centroidCount X B hB b : ℝ) *
              (1 / (2 * (B.card : ℝ) * (centroidCount X B hB b : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              rfl
    rw [hcongr]
    split_ifs with hpos
    · have hne : (centroidCount X B hB b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
      have hBne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB.card_pos)
      field_simp [hne, hBne]
    · have hzero : centroidCount X B hB b = 0 := Nat.eq_zero_of_not_pos hpos
      simp [hzero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Eq. 7 (`main.tex:411`) sums to `1` whenever `kmeansCost X B hB > 0` and every centroid `b ∈ B`
is assigned at least one point of `X`. -/
theorem sum_bflProb_eq_one {d : ℕ} (X B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (hcost : 0 < kmeansCost X B hB)
    (hcover : ∀ b ∈ B, 0 < centroidCount X B hB b) :
    ∑ x ∈ X, bflProb X B hB x = 1 := by
  classical
  have h1 : (∑ x ∈ X, distToSet B hB x / (2 * kmeansCost X B hB)) = 1 / 2 := by
    rw [← Finset.sum_div]
    change kmeansCost X B hB / (2 * kmeansCost X B hB) = 1 / 2
    have hne : kmeansCost X B hB ≠ 0 := ne_of_gt hcost
    field_simp [hne]
  have hfilt : B.filter (fun b ↦ 0 < centroidCount X B hB b) = B :=
    Finset.filter_true_of_mem hcover
  have h2 : (∑ x ∈ X,
      1 / (2 * (B.card : ℝ) * (centroidCount X B hB (nearestCentroid B hB x) : ℝ))) = 1 / 2 := by
    rw [sum_bflProb_second_term, hfilt]
    have hBne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB.card_pos)
    field_simp [hBne]
  unfold bflProb
  rw [Finset.sum_add_distrib, h1, h2]
  norm_num

/-- Source note witness (`main.tex:411`): when a centroid in `B` is nearest to no point in `X`,
Eq. 7 sums strictly below `1`. -/
theorem sum_bflProb_lt_one_counterexample :
    ∃ (X B : Finset (EuclideanSpace ℝ (Fin 1))) (hB : B.Nonempty),
      0 < kmeansCost X B hB ∧ ∑ x ∈ X, bflProb X B hB x < 1 := by
  classical
  let p0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (0 : ℝ))
  let p1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let p10 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (10 : ℝ))
  have hp01 : p0 ≠ p1 := by
    intro h; have := congr_fun (congr_arg WithLp.ofLp h) 0; norm_num [p0, p1] at this
  have hp010 : p0 ≠ p10 := by
    intro h; have := congr_fun (congr_arg WithLp.ofLp h) 0; norm_num [p0, p10] at this
  let X : Finset (EuclideanSpace ℝ (Fin 1)) := {p1}
  let B : Finset (EuclideanSpace ℝ (Fin 1)) := {p0, p10}
  have hB : B.Nonempty := ⟨p0, Finset.mem_insert_self _ _⟩
  have hBcard : B.card = 2 := Finset.card_pair hp010
  have hd0 : sqEuclidDist p1 p0 = 1 := by simp [sqEuclidDist, p1, p0]
  have hd10 : sqEuclidDist p1 p10 = 81 := by
    simp only [sqEuclidDist, Fin.sum_univ_one]
    change (1 - 10 : ℝ) ^ 2 = 81
    norm_num
  have hdist : distToSet B hB p1 = 1 := by
    simp [distToSet, B, hd0, hd10]
  have hcost : kmeansCost X B hB = 1 := by
    simp [kmeansCost, X, hdist]
  have hnear : nearestCentroid B hB p1 = p0 := by
    have hmem := nearestCentroid_mem B hB p1
    have hsq := sqEuclidDist_nearestCentroid_eq B hB p1
    rw [hdist] at hsq
    rcases Finset.mem_insert.mp hmem with h | h
    · exact h
    · rw [Finset.mem_singleton.mp h, hd10] at hsq
      norm_num at hsq
  have hcount : centroidCount X B hB p0 = 1 := by
    unfold centroidCount
    rw [show X = {p1} from rfl]
    simp only [Finset.filter_singleton, hnear, ↓reduceIte, Finset.card_singleton]
  refine ⟨X, B, hB, by rw [hcost]; norm_num, ?_⟩
  rw [Finset.sum_singleton]
  unfold bflProb
  rw [hdist, hcost, hnear, hcount, hBcard]
  norm_num

/-- Literal Algorithm 2 probability (`main.tex:445,451`) using unsquared `sum_dist = ∑ min √D`. -/
noncomputable def algo2UnsquaredProb {d : ℕ} (X B : Finset (EuclideanSpace ℝ (Fin d)))
    (hB : B.Nonempty) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  distToSet B hB x / (2 * ∑ y ∈ X, Real.sqrt (distToSet B hB y)) +
    1 / (2 * (B.card : ℝ) * (centroidCount X B hB (nearestCentroid B hB x) : ℝ))

/-- Source note witness (`main.tex:445,451`): using Algorithm 2's unsquared `sum_dist` in the
denominator produces probabilities summing to `3 / 2 ≠ 1` even when all centroids are covered. -/
theorem algo2UnsquaredProb_sum_ne_one_counterexample :
    ∃ (X B : Finset (EuclideanSpace ℝ (Fin 1))) (hB : B.Nonempty),
      (∀ b ∈ B, 0 < centroidCount X B hB b) ∧
      0 < kmeansCost X B hB ∧
      ∑ x ∈ X, algo2UnsquaredProb X B hB x ≠ 1 := by
  classical
  let p0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (0 : ℝ))
  let p2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
  let X : Finset (EuclideanSpace ℝ (Fin 1)) := {p2}
  let B : Finset (EuclideanSpace ℝ (Fin 1)) := {p0}
  have hB : B.Nonempty := Finset.singleton_nonempty p0
  have hd : sqEuclidDist p2 p0 = 4 := by
    simp only [sqEuclidDist, Fin.sum_univ_one]
    change (2 - 0 : ℝ) ^ 2 = 4
    norm_num
  have hdist : distToSet B hB p2 = 4 := by simp [distToSet, B, hd]
  have hsqrt : Real.sqrt (distToSet B hB p2) = 2 := by
    rw [hdist, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnear : nearestCentroid B hB p2 = p0 := by
    have := nearestCentroid_mem B hB p2
    simpa [B] using this
  have hcount : centroidCount X B hB p0 = 1 := by
    unfold centroidCount
    rw [show X = {p2} from rfl]
    simp only [Finset.filter_singleton, hnear, ↓reduceIte, Finset.card_singleton]
  refine ⟨X, B, hB, ?_, ?_, ?_⟩
  · intro b hb
    rw [Finset.mem_singleton.mp hb, hcount]
    exact Nat.zero_lt_one
  · simp [kmeansCost, X, hdist]
  · rw [Finset.sum_singleton]
    unfold algo2UnsquaredProb
    rw [Finset.sum_singleton, hsqrt, hdist, hnear, hcount]
    norm_num [B]

/-- An `(α, β)`-bicriteria approximation `B` for `k`-means clustering on `X` (`main.tex:364`). -/
def IsBicriteriaApprox {d : ℕ} (X B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (α : ℝ) (β k : ℕ) : Prop :=
  B.card ≤ β * k ∧
    ∀ (C : Finset (EuclideanSpace ℝ (Fin d))) (hC : C.Nonempty),
      C.card ≤ k → kmeansCost X B hB ≤ α * kmeansCost X C hC

/-- BFL16 sensitivity bound (`main.tex:364,411`): for an `(α, β)`-bicriteria approximation `B`
with `0 < α` and `0 < kmeansCost X B hB`, every `k`-center set `C` and point `x ∈ X` satisfy
`D(x, C) ≤ 8 (α + 1) |B| Pr(x) · cost_X(C)`. -/
theorem bfl_sensitivity_bound {d : ℕ} {X B C : Finset (EuclideanSpace ℝ (Fin d))}
    (hB : B.Nonempty) (hC : C.Nonempty) {α : ℝ} {β k : ℕ}
    (hα : 0 < α) (hbic : IsBicriteriaApprox X B hB α β k) (hCcard : C.card ≤ k)
    (hBcost : 0 < kmeansCost X B hB) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    distToSet C hC x ≤
      8 * (α + 1) * (B.card : ℝ) * bflProb X B hB x * kmeansCost X C hC := by
  classical
  set b := nearestCentroid B hB x
  set S := X.filter fun y ↦ nearestCentroid B hB y = b
  have hScard : S.card = centroidCount X B hB b := rfl
  have hSpos : (0 : ℝ) < S.card := by
    rw [hScard]
    exact Nat.cast_pos.mpr (centroidCount_nearestCentroid_pos X B hB hx)
  have hBcard_ge_one : (1 : ℝ) ≤ B.card := by exact_mod_cast hB.card_pos
  have hcost_le : kmeansCost X B hB ≤ α * kmeansCost X C hC := hbic.2 C hC hCcard
  have hCcost_pos : 0 < kmeansCost X C hC := by nlinarith
  have hsum_bC :
      (S.card : ℝ) * distToSet C hC b ≤ 2 * kmeansCost X B hB + 2 * kmeansCost X C hC := by
    calc (S.card : ℝ) * distToSet C hC b
        = ∑ _y ∈ S, distToSet C hC b := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ S, (2 * sqEuclidDist b y + 2 * distToSet C hC y) :=
          Finset.sum_le_sum fun y _ ↦ distToSet_relaxed_triangle C hC b y
      _ = 2 * (∑ y ∈ S, distToSet B hB y) + 2 * (∑ y ∈ S, distToSet C hC y) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [sqEuclidDist_symm, ← (Finset.mem_filter.mp hy).2, sqEuclidDist_nearestCentroid_eq]
      _ ≤ 2 * kmeansCost X B hB + 2 * kmeansCost X C hC := by
          gcongr
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun y _ _ ↦ distToSet_nonneg B hB y
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun y _ _ ↦ distToSet_nonneg C hC y
  have hstep1 : distToSet C hC x ≤
      2 * distToSet B hB x +
        (4 / (S.card : ℝ)) * (kmeansCost X B hB + kmeansCost X C hC) := by
    have htri := distToSet_relaxed_triangle C hC x b
    rw [sqEuclidDist_nearestCentroid_eq] at htri
    have hdiv : distToSet C hC b ≤
        (2 * kmeansCost X B hB + 2 * kmeansCost X C hC) / (S.card : ℝ) :=
      (le_div_iff₀' hSpos).mpr hsum_bC
    calc distToSet C hC x
        ≤ 2 * distToSet B hB x + 2 * distToSet C hC b := htri
      _ ≤ 2 * distToSet B hB x +
            2 * ((2 * kmeansCost X B hB + 2 * kmeansCost X C hC) / (S.card : ℝ)) := by linarith
      _ = 2 * distToSet B hB x +
            (4 / (S.card : ℝ)) * (kmeansCost X B hB + kmeansCost X C hC) := by ring
  have hterm1 :
      2 * distToSet B hB x ≤
        8 * (α + 1) * (B.card : ℝ) * (distToSet B hB x / (2 * kmeansCost X B hB)) *
          kmeansCost X C hC := by
    have hne : kmeansCost X B hB ≠ 0 := ne_of_gt hBcost
    have hfac : 2 * kmeansCost X B hB ≤ 4 * (α + 1) * (B.card : ℝ) * kmeansCost X C hC := by
      have h1 : 2 * α ≤ 4 * (α + 1) * (B.card : ℝ) := by nlinarith
      nlinarith
    have hmul : 2 * distToSet B hB x * (2 * kmeansCost X B hB) ≤
        8 * (α + 1) * (B.card : ℝ) * distToSet B hB x * kmeansCost X C hC := by
      have hd : 0 ≤ distToSet B hB x := distToSet_nonneg B hB x
      nlinarith
    rw [show 8 * (α + 1) * (B.card : ℝ) * (distToSet B hB x / (2 * kmeansCost X B hB)) *
        kmeansCost X C hC =
      (8 * (α + 1) * (B.card : ℝ) * distToSet B hB x * kmeansCost X C hC) /
        (2 * kmeansCost X B hB) by ring]
    exact (le_div_iff₀ (by positivity)).mpr hmul
  have hterm2 :
      (4 / (S.card : ℝ)) * (kmeansCost X B hB + kmeansCost X C hC) ≤
        8 * (α + 1) * (B.card : ℝ) *
          (1 / (2 * (B.card : ℝ) * (S.card : ℝ))) * kmeansCost X C hC := by
    have hBne : (B.card : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hSne : (S.card : ℝ) ≠ 0 := ne_of_gt hSpos
    have hsimp :
        8 * (α + 1) * (B.card : ℝ) * (1 / (2 * (B.card : ℝ) * (S.card : ℝ))) *
          kmeansCost X C hC =
        (4 / (S.card : ℝ)) * ((α + 1) * kmeansCost X C hC) := by
      field_simp [hBne, hSne]
      ring
    rw [hsimp]
    have h4 : 0 ≤ 4 / (S.card : ℝ) := by positivity
    nlinarith
  unfold bflProb
  rw [← hScard]
  calc distToSet C hC x
      ≤ 2 * distToSet B hB x +
          (4 / (S.card : ℝ)) * (kmeansCost X B hB + kmeansCost X C hC) := hstep1
    _ ≤ 8 * (α + 1) * (B.card : ℝ) * (distToSet B hB x / (2 * kmeansCost X B hB)) *
          kmeansCost X C hC +
        8 * (α + 1) * (B.card : ℝ) * (1 / (2 * (B.card : ℝ) * (S.card : ℝ))) *
          kmeansCost X C hC := add_le_add hterm1 hterm2
    _ = 8 * (α + 1) * (B.card : ℝ) *
          (distToSet B hB x / (2 * kmeansCost X B hB) +
            1 / (2 * (B.card : ℝ) * (S.card : ℝ))) * kmeansCost X C hC := by ring

end SquaredEuclideanAndKMeans

section ImportanceSamplingConcentration

open Cslib.Probability.PMF

variable {α β : Type*}

/-- Construct a `PMF` on the subtype `X` from Eq. 7 probabilities (`main.tex:411`). -/
noncomputable def bflPMF {d : ℕ} (X B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (hcost : 0 < kmeansCost X B hB) (hcover : ∀ b ∈ B, 0 < centroidCount X B hB b) :
    PMF {x // x ∈ X} :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (bflProb X B hB x.1)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ le_of_lt (bflProb_pos X B hB x.2)]
    have hsum : (∑ x : {x // x ∈ X}, bflProb X B hB x.1) = ∑ x ∈ X, bflProb X B hB x :=
      Finset.sum_coe_sort X (bflProb X B hB)
    rw [hsum, sum_bflProb_eq_one X B hB hcost hcover, ENNReal.ofReal_one]

/-- Every point of `X` has strictly positive real mass under `bflPMF`. -/
theorem bflPMF_toReal_eq {d : ℕ} (X B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (hcost : 0 < kmeansCost X B hB) (hcover : ∀ b ∈ B, 0 < centroidCount X B hB b)
    (x : {x // x ∈ X}) :
    (bflPMF X B hB hcost hcover x).toReal = bflProb X B hB x.1 :=
  ENNReal.toReal_ofReal (le_of_lt (bflProb_pos X B hB x.2))

/-- The deduplicated coreset support extracted from `m` i.i.d. draws `ω : Fin m → {x // x ∈ X}`. -/
noncomputable def sampledSupport (X : Finset α) {m : ℕ} (ω : Fin m → {x // x ∈ X}) : Finset α :=
  by
    classical
    exact (Finset.univ.image fun j : Fin m ↦ (ω j).1)

/-- The sampled support is a subset of `X` of cardinality at most `m`. -/
theorem sampledSupport_subset (X : Finset α) {m : ℕ} (ω : Fin m → {x // x ∈ X}) :
    sampledSupport X ω ⊆ X := by
  classical
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
  exact (ω j).2

/-- The sampled support has cardinality at most `m`. -/
theorem sampledSupport_card_le (X : Finset α) {m : ℕ} (ω : Fin m → {x // x ∈ X}) :
    (sampledSupport X ω).card ≤ m := by
  classical
  calc (sampledSupport X ω).card
      ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := Fintype.card_fin m

/-- Aggregated importance-sampling weight assigned to each point `x ∈ X` from `m` draws `ω`
with per-draw weight `1 / (m * p(q))` (`main.tex:414,457`). -/
noncomputable def sampledWeight (X : Finset α) {m : ℕ} (p : PMF {x // x ∈ X})
    (ω : Fin m → {x // x ∈ X}) (x : α) : ℝ :=
  by
    classical
    exact if hx : x ∈ X then
      ((Finset.univ.filter fun j : Fin m ↦ (ω j).1 = x).card : ℝ) /
        ((m : ℝ) * (p ⟨x, hx⟩).toReal)
    else 0

/-- Aggregated importance-sampling weights are nonnegative. -/
theorem sampledWeight_nonneg (X : Finset α) {m : ℕ} (p : PMF {x // x ∈ X})
    (ω : Fin m → {x // x ∈ X}) (x : α) :
    0 ≤ sampledWeight X p ω x := by
  classical
  unfold sampledWeight
  split_ifs
  · positivity
  · exact le_rfl

/-- Weighted cost on `(sampledSupport X ω, sampledWeight X p ω)` equals the average over the `m`
draws of `g(ω_j, y) / p(ω_j)`. -/
theorem weightedCost_sampled_eq_sum (X : Finset α) {m : ℕ} (p : PMF {x // x ∈ X})
    (ω : Fin m → {x // x ∈ X}) (g : α → β → ℝ) (y : β) :
    weightedCost (sampledSupport X ω) (sampledWeight X p ω) g y =
      ∑ j : Fin m, (1 / ((m : ℝ) * (p (ω j)).toReal)) * g (ω j).1 y := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin m)))
    (t := sampledSupport X ω)
    (g := fun j : Fin m ↦ (ω j).1)
    (f := fun j : Fin m ↦ (1 / ((m : ℝ) * (p (ω j)).toReal)) * g (ω j).1 y)
    (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [← hfib]
  unfold weightedCost
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxX : x ∈ X := sampledSupport_subset X ω hx
  have hcongr :
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (ω j).1 = x),
        (1 / ((m : ℝ) * (p (ω j)).toReal)) * g (ω j).1 y) =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin m ↦ (ω j).1 = x),
        (1 / ((m : ℝ) * (p ⟨x, hxX⟩).toReal)) * g x y := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjeq : (ω j).1 = x := (Finset.mem_filter.mp hj).2
    have hsub : ω j = ⟨x, hxX⟩ := Subtype.ext hjeq
    rw [hsub]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  unfold sampledWeight
  simp only [hxX, ↓reduceDIte]
  ring

/-- Unbiasedness of importance-sampling weights (`main.tex:414,457`): the expectation over `m > 0`
i.i.d. draws from `p` (with full support) of the weighted coreset cost equals
`datasetCost X g y`. -/
theorem importance_sampling_unbiased (X : Finset α) {m : ℕ} (hm : 0 < m)
    (p : PMF {x // x ∈ X}) (hp : ∀ x : {x // x ∈ X}, 0 < (p x).toReal)
    (g : α → β → ℝ) (y : β) :
    ∑ ω : Fin m → {x // x ∈ X},
        ((pi fun _ : Fin m ↦ p) ω).toReal *
          weightedCost (sampledSupport X ω) (sampledWeight X p ω) g y =
      datasetCost X g y := by
  classical
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  let score : Fin m → {x // x ∈ X} → ℝ :=
    fun _ x ↦ (1 / ((m : ℝ) * (p x).toReal)) * g x.1 y
  have hrewrite :
      (∑ ω : Fin m → {x // x ∈ X},
        ((pi fun _ : Fin m ↦ p) ω).toReal *
          weightedCost (sampledSupport X ω) (sampledWeight X p ω) g y) =
      ∑ ω : Fin m → {x // x ∈ X},
        ((pi fun _ : Fin m ↦ p) ω).toReal * ∑ j : Fin m, score j (ω j) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [weightedCost_sampled_eq_sum]
  rw [hrewrite]
  have hlin :
      (∑ ω : Fin m → {x // x ∈ X},
        ((pi fun _ : Fin m ↦ p) ω).toReal * ∑ j : Fin m, score j (ω j)) =
      ∑ j : Fin m, ∑ x : {x // x ∈ X}, (p x).toReal * score j x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmap := Cslib.Probability.PMF.sum_map_mul (pi fun _ : Fin m ↦ p)
      (fun ω : Fin m → {x // x ∈ X} ↦ ω j) (score j)
    rw [Cslib.Probability.PMF.pi_map_eval] at hmap
    exact hmap.symm
  rw [hlin]
  have hcoord : ∀ j : Fin m,
      (∑ x : {x // x ∈ X}, (p x).toReal * score j x) = datasetCost X g y / (m : ℝ) := by
    intro j
    have hterm : ∀ x : {x // x ∈ X},
        (p x).toReal * score j x = g x.1 y / (m : ℝ) := by
      intro x
      have hpx : (p x).toReal ≠ 0 := ne_of_gt (hp x)
      dsimp [score]
      field_simp [hpx, hmR]
    simp_rw [hterm, ← Finset.sum_div]
    congr 1
    exact Finset.sum_coe_sort X (fun x ↦ g x y)
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hmR]

/-- Single-model Hoeffding concentration bound for importance-sampling coresets using
`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`. -/
theorem importance_sampling_model_concentration (X : Finset α) {m : ℕ} (hm : 0 < m)
    (p : PMF {x // x ∈ X}) (hp : ∀ x : {x // x ∈ X}, 0 < (p x).toReal)
    (g : α → β → ℝ) (y : β) (hg : ∀ x ∈ X, 0 ≤ g x y)
    {S ε : ℝ} (hS : 0 < S) (hε : 0 ≤ ε)
    (hsens : ∀ x : {x // x ∈ X}, g x.1 y ≤ S * (p x).toReal * datasetCost X g y) :
    ((pi fun _ : Fin m ↦ p).toOuterMeasure
      {ω | ε * |datasetCost X g y| <
        |datasetCost X g y - weightedCost (sampledSupport X ω) (sampledWeight X p ω) g y|}).toReal ≤
      2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / S ^ 2) := by
  classical
  have hcost_nonneg : 0 ≤ datasetCost X g y := datasetCost_nonneg hg
  rcases eq_or_lt_of_le hcost_nonneg with hcost0 | hcost_pos
  · have hzero : ∀ x ∈ X, g x y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hg).mp hcost0.symm
    have hempty :
        {ω : Fin m → {x // x ∈ X} | ε * |datasetCost X g y| <
          |datasetCost X g y -
            weightedCost (sampledSupport X ω) (sampledWeight X p ω) g y|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [← hcost0, weightedCost_sampled_eq_sum]
      have hsum0 : (∑ j : Fin m, (1 / ((m : ℝ) * (p (ω j)).toReal)) * g (ω j).1 y) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hzero (ω j).1 (ω j).2, mul_zero]
      rw [hsum0]
      simp
    rw [hempty]
    have hempty_meas : (pi fun _ : Fin m ↦ p).toOuterMeasure ∅ = 0 := by
      rw [PMF.toOuterMeasure_apply]
      simp
    rw [hempty_meas, ENNReal.toReal_zero]
    positivity
  · have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let score : Fin m → {x // x ∈ X} → ℝ :=
      fun _ x ↦ (1 / ((m : ℝ) * (p x).toReal)) * g x.1 y
    have hmean :
        (∑ j : Fin m, ∑ x : {x // x ∈ X}, (p x).toReal * score j x) = datasetCost X g y := by
      have hcoord : ∀ j : Fin m,
          (∑ x : {x // x ∈ X}, (p x).toReal * score j x) = datasetCost X g y / (m : ℝ) := by
        intro j
        have hterm : ∀ x : {x // x ∈ X}, (p x).toReal * score j x = g x.1 y / (m : ℝ) := by
          intro x
          have hpx : (p x).toReal ≠ 0 := ne_of_gt (hp x)
          dsimp [score]
          field_simp [hpx, ne_of_gt hmR]
        simp_rw [hterm, ← Finset.sum_div]
        congr 1
        exact Finset.sum_coe_sort X (fun x ↦ g x y)
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hmR]
    have hscore_mem : ∀ j : Fin m, ∀ x : {x // x ∈ X}, x ∈ p.support →
        score j x ∈ Set.Icc 0 (S * datasetCost X g y / (m : ℝ)) := by
      intro _ x _
      have hpx : 0 < (p x).toReal := hp x
      constructor
      · exact mul_nonneg (by positivity) (hg x.1 x.2)
      · dsimp [score]
        have h1 : (1 / ((m : ℝ) * (p x).toReal)) * g x.1 y ≤
            (1 / ((m : ℝ) * (p x).toReal)) * (S * (p x).toReal * datasetCost X g y) :=
          mul_le_mul_of_nonneg_left (hsens x) (by positivity)
        refine h1.trans_eq ?_
        field_simp [ne_of_gt hpx, ne_of_gt hmR]
    have hsub :
        {ω : Fin m → {x // x ∈ X} | ε * |datasetCost X g y| <
          |datasetCost X g y - weightedCost (sampledSupport X ω) (sampledWeight X p ω) g y|} ⊆
        {ω | ε * datasetCost X g y ≤
          |(∑ j : Fin m, score j (ω j)) -
            ∑ j : Fin m, ∑ x : {x // x ∈ X}, (p x).toReal * score j x|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hmean, abs_sub_comm]
      rw [abs_of_nonneg hcost_nonneg, weightedCost_sampled_eq_sum] at hω
      exact le_of_lt hω
    have hmono :
        ((pi fun _ : Fin m ↦ p).toOuterMeasure
          {ω | ε * |datasetCost X g y| <
            |datasetCost X g y -
              weightedCost (sampledSupport X ω) (sampledWeight X p ω) g y|}).toReal ≤
        ((pi fun _ : Fin m ↦ p).toOuterMeasure
          {ω | ε * datasetCost X g y ≤
            |(∑ j : Fin m, score j (ω j)) -
              ∑ j : Fin m, ∑ x : {x // x ∈ X}, (p x).toReal * score j x|}).toReal := by
      exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((pi fun _ : Fin m ↦ p).toOuterMeasure.mono hsub)
    have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge
      (fun _ : Fin m ↦ p) score
      (bound := S * datasetCost X g y / (m : ℝ)) (ε := ε * datasetCost X g y)
      (by positivity) hscore_mem (by positivity)
    refine hmono.trans (hhoeff.trans_eq ?_)
    congr 2
    simp only [Fintype.card_fin]
    have hSne : S ≠ 0 := ne_of_gt hS
    have hcne : datasetCost X g y ≠ 0 := ne_of_gt hcost_pos
    field_simp [ne_of_gt hmR, hSne, hcne]

private lemma outerMeasure_biUnion_finset_le {γ δ : Type*} (μ : MeasureTheory.OuterMeasure γ)
    (s : Finset δ) (f : δ → Set γ) :
    μ (⋃ y ∈ s, f y) ≤ ∑ y ∈ s, μ (f y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
      exact le_of_eq μ.empty
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl ih)

/-- Union bound over a finite model set `Y`: the probability that `m` i.i.d. importance samples
fail to form an `ε`-coreset is at most `2 |Y| exp(-2 m ε² / S²)`. -/
theorem epsCoreset_failure_prob_le (X : Finset α) (Y : Finset β) {m : ℕ} (hm : 0 < m)
    (p : PMF {x // x ∈ X}) (hp : ∀ x : {x // x ∈ X}, 0 < (p x).toReal)
    (g : α → β → ℝ) (hg : ∀ y ∈ Y, ∀ x ∈ X, 0 ≤ g x y)
    {S ε : ℝ} (hS : 0 < S) (hε : 0 ≤ ε)
    (hsens : ∀ y ∈ Y, ∀ x : {x // x ∈ X}, g x.1 y ≤ S * (p x).toReal * datasetCost X g y) :
    ((pi fun _ : Fin m ↦ p).toOuterMeasure
      {ω | ¬ IsEpsCoreset X (sampledSupport X ω) (sampledWeight X p ω) (Y : Set β) g ε}).toReal ≤
      2 * (Y.card : ℝ) * Real.exp (-2 * (m : ℝ) * ε ^ 2 / S ^ 2) := by
  classical
  let bad : β → Set (Fin m → {x // x ∈ X}) := fun y ↦
    {ω | ε * |datasetCost X g y| <
      |datasetCost X g y - weightedCost (sampledSupport X ω) (sampledWeight X p ω) g y|}
  have hsub :
      {ω | ¬ IsEpsCoreset X (sampledSupport X ω) (sampledWeight X p ω) (Y : Set β) g ε} ⊆
        ⋃ y ∈ Y, bad y := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    apply hω
    refine ⟨sampledSupport_subset X ω, fun x _ ↦ sampledWeight_nonneg X p ω x, fun y hy ↦ ?_⟩
    by_contra hgt
    exact hnot (Set.mem_biUnion hy (lt_of_not_ge hgt))
  have hμ_le :
      (pi fun _ : Fin m ↦ p).toOuterMeasure
        {ω | ¬ IsEpsCoreset X (sampledSupport X ω) (sampledWeight X p ω) (Y : Set β) g ε} ≤
      ∑ y ∈ Y, (pi fun _ : Fin m ↦ p).toOuterMeasure (bad y) :=
    ((pi fun _ : Fin m ↦ p).toOuterMeasure.mono hsub).trans
      (outerMeasure_biUnion_finset_le _ Y bad)
  have hfin : ∑ y ∈ Y, (pi fun _ : Fin m ↦ p).toOuterMeasure (bad y) ≠ ⊤ :=
    ENNReal.sum_lt_top.mpr (fun y _ ↦ (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _).lt_top)
      |>.ne
  calc ((pi fun _ : Fin m ↦ p).toOuterMeasure
          {ω | ¬ IsEpsCoreset X (sampledSupport X ω) (sampledWeight X p ω) (Y : Set β) g ε}).toReal
      ≤ (∑ y ∈ Y, (pi fun _ : Fin m ↦ p).toOuterMeasure (bad y)).toReal :=
        ENNReal.toReal_mono hfin hμ_le
    _ = ∑ y ∈ Y, ((pi fun _ : Fin m ↦ p).toOuterMeasure (bad y)).toReal :=
        ENNReal.toReal_sum fun y _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    _ ≤ ∑ _y ∈ Y, 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / S ^ 2) :=
        Finset.sum_le_sum fun y hy ↦
          importance_sampling_model_concentration X hm p hp g y (hg y hy) hS hε (hsens y hy)
    _ = 2 * (Y.card : ℝ) * Real.exp (-2 * (m : ℝ) * ε ^ 2 / S ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Existence of an `ε`-coreset of size at most `m` via the probabilistic method whenever
`2 |Y| exp(-2 m ε² / S²) < 1`. -/
theorem exists_epsCoreset_of_sensitivity (X : Finset α) (Y : Finset β) {m : ℕ} (hm : 0 < m)
    (p : PMF {x // x ∈ X}) (hp : ∀ x : {x // x ∈ X}, 0 < (p x).toReal)
    (g : α → β → ℝ) (hg : ∀ y ∈ Y, ∀ x ∈ X, 0 ≤ g x y)
    {S ε : ℝ} (hS : 0 < S) (hε : 0 ≤ ε)
    (hsens : ∀ y ∈ Y, ∀ x : {x // x ∈ X}, g x.1 y ≤ S * (p x).toReal * datasetCost X g y)
    (hprob : 2 * (Y.card : ℝ) * Real.exp (-2 * (m : ℝ) * ε ^ 2 / S ^ 2) < 1) :
    ∃ (X' : Finset α) (w : α → ℝ), X'.card ≤ m ∧ IsEpsCoreset X X' w (Y : Set β) g ε := by
  classical
  have hlt :
      ((pi fun _ : Fin m ↦ p).toOuterMeasure
        {ω | ¬ IsEpsCoreset X (sampledSupport X ω) (sampledWeight X p ω) (Y : Set β) g ε}).toReal <
      1 := (epsCoreset_failure_prob_le X Y hm p hp g hg hS hε hsens).trans_lt hprob
  by_contra hnone
  push Not at hnone
  have huniv :
      {ω : Fin m → {x // x ∈ X} |
        ¬ IsEpsCoreset X (sampledSupport X ω) (sampledWeight X p ω) (Y : Set β) g ε} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hnone (sampledSupport X ω) (sampledWeight X p ω) (sampledSupport_card_le X ω)
  have htot : (pi fun _ : Fin m ↦ p).toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply]
    simpa only [Set.indicator_univ] using (pi fun _ : Fin m ↦ p).tsum_coe
  rw [huniv, htot, ENNReal.toReal_one] at hlt
  exact lt_irrefl 1 hlt

/-- End-to-end BFL16 `k`-means coreset concentration guarantee (`main.tex:137-140,364,411-414`):
combining `bflPMF` and `bfl_sensitivity_bound` for any finite family `Y` of `k`-center sets. -/
theorem bfl_kmeans_coreset_concentration {d k : ℕ}
    (X B : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (Y : Finset {C : Finset (EuclideanSpace ℝ (Fin d)) // C.Nonempty ∧ C.card ≤ k})
    {α ε : ℝ} {β m : ℕ}
    (hα : 0 < α) (hm : 0 < m) (hε : 0 ≤ ε)
    (hbic : IsBicriteriaApprox X B hB α β k)
    (hcost : 0 < kmeansCost X B hB)
    (hcover : ∀ b ∈ B, 0 < centroidCount X B hB b) :
    ((pi fun _ : Fin m ↦ bflPMF X B hB hcost hcover).toOuterMeasure
      {ω | ¬ IsEpsCoreset X (sampledSupport X ω)
          (sampledWeight X (bflPMF X B hB hcost hcover) ω)
          (Y : Set {C : Finset (EuclideanSpace ℝ (Fin d)) // C.Nonempty ∧ C.card ≤ k})
          (fun x C ↦ distToSet C.1 C.2.1 x) ε}).toReal ≤
      2 * (Y.card : ℝ) *
        Real.exp (-2 * (m : ℝ) * ε ^ 2 / (8 * (α + 1) * (B.card : ℝ)) ^ 2) := by
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  refine epsCoreset_failure_prob_le X Y hm (bflPMF X B hB hcost hcover)
    (fun x ↦ by rw [bflPMF_toReal_eq]; exact bflProb_pos X B hB x.2)
    (fun x C ↦ distToSet C.1 C.2.1 x)
    (fun C _ x _ ↦ distToSet_nonneg C.1 C.2.1 x)
    (S := 8 * (α + 1) * (B.card : ℝ)) (by positivity) hε ?_
  intro C _ x
  rw [bflPMF_toReal_eq]
  exact bfl_sensitivity_bound hB C.2.1 hα hbic C.2.2 hcost x.2

/-- Joint non-vacuity witness for `bfl_kmeans_coreset_concentration` on a concrete non-degenerate
2-point dataset in `ℝ²` with a `1`-center bicriteria approximation. -/
theorem bfl_kmeans_coreset_nonvacuity :
    ∃ (X B : Finset (EuclideanSpace ℝ (Fin 2))) (hB : B.Nonempty),
      X.card = 2 ∧
      IsBicriteriaApprox X B hB 1 1 1 ∧
      0 < kmeansCost X B hB ∧
      (∀ b ∈ B, 0 < centroidCount X B hB b) := by
  classical
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hp12 : p1 ≠ p2 := by
    intro h; have := congr_fun (congr_arg WithLp.ofLp h) 0; norm_num [p1, p2] at this
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {p1, p2}
  let B : Finset (EuclideanSpace ℝ (Fin 2)) := {p0}
  have hB : B.Nonempty := Finset.singleton_nonempty p0
  have hd1 : sqEuclidDist p1 p0 = 1 := by
    simp [sqEuclidDist, Fin.sum_univ_two, p1, p0]
  have hd2 : sqEuclidDist p2 p0 = 1 := by
    simp [sqEuclidDist, Fin.sum_univ_two, p2, p0]
  have hBcost : kmeansCost X B hB = 2 := by
    simp [kmeansCost, X, hp12, distToSet, B, hd1, hd2]
    norm_num
  have hbic : IsBicriteriaApprox X B hB 1 1 1 := by
    refine ⟨by simp [B], fun C hC hCcard ↦ ?_⟩
    have hcard1 : C.card = 1 := le_antisymm hCcard hC.card_pos
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard1
    rw [hBcost, one_mul]
    simp only [kmeansCost, X, Finset.sum_pair hp12, distToSet, Finset.inf'_singleton,
      sqEuclidDist, Fin.sum_univ_two]
    have h0 : (p1 0 - c 0) ^ 2 + (p2 0 - c 0) ^ 2 ≥ 2 := by
      change (1 - c 0) ^ 2 + (-1 - c 0) ^ 2 ≥ 2
      nlinarith [sq_nonneg (c 0)]
    nlinarith [sq_nonneg (p1 1 - c 1), sq_nonneg (p2 1 - c 1)]
  refine ⟨X, B, hB, Finset.card_pair hp12, hbic, by rw [hBcost]; norm_num, ?_⟩
  intro b hb
  rw [Finset.mem_singleton.mp hb]
  have hnear : nearestCentroid B hB p1 = p0 := by
    have := nearestCentroid_mem B hB p1
    simpa [B] using this
  rw [← hnear]
  exact centroidCount_nearestCentroid_pos X B hB (Finset.mem_insert_self _ _)

end ImportanceSamplingConcentration

end Papers.arxiv_2402_01529
