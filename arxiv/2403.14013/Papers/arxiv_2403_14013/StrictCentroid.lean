module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhakim Abdellaoui, Loubna Benabbou,
   Issmail El Hallaoui, "Towards a connection between the capacitated vehicle routing problem
   and the constrained centroid-based clustering", arXiv:2403.14013,
   https://arxiv.org/abs/2403.14013. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import «Papers».arxiv_2403_14013.Clustering

/-!
# Strict Centroids, Nearest-Centroid Assignment Regions, and Perturbation Stability

Formalizes the general centroid-assignment, strict-centroid, and perturbation-stability theory
from Sections 4.1–4.2 of *Towards a connection between the capacitated vehicle routing problem and
the constrained centroid-based clustering* (`arXiv:2403.14013v1`, 2024-03-20) under standard Lean
axioms, reusing `PaperLib.Probability.StochasticGeometry.VoronoiTessellation`
(`Metric.voronoiCell`, `Metric.openVoronoiCell`, `Metric.openBisectorHalfSpace`):

1. **Exploration rectangles and nearest-centroid quadratic model**:
   `explorationRect`, `convex_explorationRect`, `nearestCentroidObj`,
   `IsCentroidAssignmentFeasible`, `IsNonnegCentroidAssignmentFeasible`, and
   `isCentroidAssignmentFeasible_iff_mem_voronoiCell`.
2. **Strict centroids and open perturbation stability**:
   `IsStrictCentroid`, `isStrictCentroid_openVoronoi_mem`, `strictCentroid_no_equidistant_owner`,
   `strictCentroidRegion`, `isOpen_strictCentroidRegion`, `strictCentroid_ball_subset_region`,
   `ball_subset_strictCentroidRegion_of_linear_margin`, and
   `strictCentroid_exists_open_convex_pathConnected_subregion`.
3. **Optimal CVRP clusterings and infinite optimal centroid families**:
   `IsOptimalCVRPClusters`, `YieldsOptimalCVRP`, `theorem1_infinite_optimal_centroids`, and
   `theorem1_infinite_nonneg_optimal_centroids`.
4. **Squared-distance convexity and critical ray parameter $\alpha_0$**:
   `convexOn_dist_sq`, `convex_comb_step_eq32`, `criticalAlpha0`, `psiAlpha0`,
   `criticalAlpha0_properties`, and `segment_mem_strictCentroidRegion_of_lt_min_psiAlpha0`.

Concrete counterexamples and benchmark instance $I^*$ optimality and strict-centroid witnesses are
formalized in `Papers/arxiv-2403.14013/StrictCentroidExamples.lean`.

## Main declarations

- `Papers.arxiv_2403_14013.explorationRect`, `convex_explorationRect`
- `Papers.arxiv_2403_14013.nearestCentroidObj`, `IsCentroidAssignmentFeasible`,
  `isCentroidAssignmentFeasible_iff_mem_voronoiCell`, `IsNonnegCentroidAssignmentFeasible`
- `Papers.arxiv_2403_14013.IsStrictCentroid`, `isStrictCentroid_openVoronoi_mem`,
  `strictCentroid_no_equidistant_owner`, `strictCentroidRegion`, `isOpen_strictCentroidRegion`,
  `strictCentroid_ball_subset_region`, `ball_subset_strictCentroidRegion_of_linear_margin`,
  `strictCentroid_exists_open_convex_pathConnected_subregion`
- `Papers.arxiv_2403_14013.IsOptimalCVRPClusters`, `YieldsOptimalCVRP`,
  `theorem1_infinite_optimal_centroids`, `theorem1_infinite_nonneg_optimal_centroids`
- `Papers.arxiv_2403_14013.convexOn_dist_sq`, `convex_comb_step_eq32`, `criticalAlpha0`,
  `psiAlpha0`, `criticalAlpha0_properties`, `segment_mem_strictCentroidRegion_of_lt_min_psiAlpha0`

## Source correspondence

- `paper.tex`:
  - Section 4.1, $\mathcal{RC}_0, \mathcal{RC}_1$ and Eqs. (21)–(25):
    `explorationRect`, `nearestCentroidObj`.
  - Section 4.2, Eqs. (26)–(28):
    `nearestCentroidObj`, `IsCentroidAssignmentFeasible`, `IsNonnegCentroidAssignmentFeasible`.
  - Section 4.2, Definition 1, Eq. (29): `IsStrictCentroid`,
    `isStrictCentroid_openVoronoi_mem`, `strictCentroid_no_equidistant_owner`.
  - Section 4.2, Theorem 1, Eqs. (30)–(32), and Graphical Representation ($\alpha_0,
    \psi_{\alpha_0}$):
    `theorem1_infinite_optimal_centroids`, `theorem1_infinite_nonneg_optimal_centroids`,
    `convexOn_dist_sq`, `convex_comb_step_eq32`, `criticalAlpha0_properties`,
    `segment_mem_strictCentroidRegion_of_lt_min_psiAlpha0`.
-/

public section

open Finset Function Metric
open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_14013

/-! ### Exploration Rectangles and Nearest-Centroid Assignment Model -/

section CentroidAssignment

variable {n K : ℕ}

/-- Axis-aligned closed bounding rectangle in the plane spanned by points `p` and `q`. -/
def explorationRect (p q : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {r | min (xCoord p) (xCoord q) ≤ xCoord r ∧ xCoord r ≤ max (xCoord p) (xCoord q) ∧
       min (yCoord p) (yCoord q) ≤ yCoord r ∧ yCoord r ≤ max (yCoord p) (yCoord q)}

lemma explorationRect_def (p q : EuclideanSpace ℝ (Fin 2)) :
    explorationRect p q =
      {r | min (xCoord p) (xCoord q) ≤ xCoord r ∧ xCoord r ≤ max (xCoord p) (xCoord q) ∧
           min (yCoord p) (yCoord q) ≤ yCoord r ∧ yCoord r ≤ max (yCoord p) (yCoord q)} := by
  unfold explorationRect; exact Eq.refl _

@[simp, grind =]
lemma mem_explorationRect_iff {p q r : EuclideanSpace ℝ (Fin 2)} :
    r ∈ explorationRect p q ↔
      min (xCoord p) (xCoord q) ≤ xCoord r ∧ xCoord r ≤ max (xCoord p) (xCoord q) ∧
      min (yCoord p) (yCoord q) ≤ yCoord r ∧ yCoord r ≤ max (yCoord p) (yCoord q) := by
  unfold explorationRect; exact Iff.rfl

lemma left_mem_explorationRect (p q : EuclideanSpace ℝ (Fin 2)) : p ∈ explorationRect p q :=
  mem_explorationRect_iff.mpr
    ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩

lemma right_mem_explorationRect (p q : EuclideanSpace ℝ (Fin 2)) : q ∈ explorationRect p q :=
  mem_explorationRect_iff.mpr
    ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩

/-- Every exploration rectangle `explorationRect p q` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_explorationRect (p q : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (explorationRect p q) := by
  intro r₁ hr₁ r₂ hr₂ a b ha hb hab
  rw [mem_explorationRect_iff] at hr₁ hr₂ ⊢
  simp only [xCoord_add, xCoord_smul, yCoord_add, yCoord_smul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  exact ⟨by nlinarith [mul_nonneg ha (sub_nonneg.mpr hr₁.1),
      mul_nonneg (by linarith : 0 ≤ 1 - a) (sub_nonneg.mpr hr₂.1)],
    by nlinarith [mul_nonneg ha (sub_nonneg.mpr hr₁.2.1),
      mul_nonneg (by linarith : 0 ≤ 1 - a) (sub_nonneg.mpr hr₂.2.1)],
    by nlinarith [mul_nonneg ha (sub_nonneg.mpr hr₁.2.2.1),
      mul_nonneg (by linarith : 0 ≤ 1 - a) (sub_nonneg.mpr hr₂.2.2.1)],
    by nlinarith [mul_nonneg ha (sub_nonneg.mpr hr₁.2.2.2),
      mul_nonneg (by linarith : 0 ≤ 1 - a) (sub_nonneg.mpr hr₂.2.2.2)]⟩

/-- Sum of squared Euclidean deviations $\sum_{k=1}^K d(\mu_k, \mu_k^c)^2$ between candidate
centroids `μ` and reference cluster centroids `μc`. -/
noncomputable def nearestCentroidObj (μ μc : Fin K → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin K, dist (μ k) (μc k) ^ 2

lemma nearestCentroidObj_def (μ μc : Fin K → EuclideanSpace ℝ (Fin 2)) :
    nearestCentroidObj μ μc = ∑ k : Fin K, dist (μ k) (μc k) ^ 2 := by
  unfold nearestCentroidObj; exact Eq.refl _

lemma nearestCentroidObj_eq_coord_sum (μ μc : Fin K → EuclideanSpace ℝ (Fin 2)) :
    nearestCentroidObj μ μc =
      ∑ k : Fin K,
        ((xCoord (μ k) - xCoord (μc k)) ^ 2 + (yCoord (μ k) - yCoord (μc k)) ^ 2) := by
  rw [nearestCentroidObj_def]
  exact Finset.sum_congr rfl fun k _ ↦ dist_sq_eq_sq_add_sq (μ k) (μc k)

lemma nearestCentroidObj_nonneg (μ μc : Fin K → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ nearestCentroidObj μ μc := by
  rw [nearestCentroidObj_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nearest-centroid assignment feasibility: every customer in `S k` is at least as close to `μ k`
as to any other center `μ k'`. -/
def IsCentroidAssignmentFeasible (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ k : Fin K, ∀ j ∈ S k, ∀ k' : Fin K,
    dist (coords j.succ) (μ k) ≤ dist (coords j.succ) (μ k')

lemma isCentroidAssignmentFeasible_def (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    IsCentroidAssignmentFeasible coords S μ =
      (∀ k : Fin K, ∀ j ∈ S k, ∀ k' : Fin K,
        dist (coords j.succ) (μ k) ≤ dist (coords j.succ) (μ k')) := by
  unfold IsCentroidAssignmentFeasible; exact Eq.refl _

@[simp, grind =]
lemma isCentroidAssignmentFeasible_iff (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    IsCentroidAssignmentFeasible coords S μ ↔
      ∀ k : Fin K, ∀ j ∈ S k, ∀ k' : Fin K,
        dist (coords j.succ) (μ k) ≤ dist (coords j.succ) (μ k') := by
  unfold IsCentroidAssignmentFeasible; exact Iff.rfl

/-- Squared-distance characterization of `IsCentroidAssignmentFeasible`. -/
theorem isCentroidAssignmentFeasible_iff_sq (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    IsCentroidAssignmentFeasible coords S μ ↔
      ∀ k : Fin K, ∀ j ∈ S k, ∀ k' : Fin K,
        dist (coords j.succ) (μ k) ^ 2 ≤ dist (coords j.succ) (μ k') ^ 2 := by
  rw [isCentroidAssignmentFeasible_iff]
  refine ⟨fun h k j hj k' ↦ ?_, fun h k j hj k' ↦ ?_⟩
  · nlinarith [h k j hj k', dist_nonneg (x := coords j.succ) (y := μ k),
      dist_nonneg (x := coords j.succ) (y := μ k')]
  · nlinarith [h k j hj k', dist_nonneg (x := coords j.succ) (y := μ k),
      dist_nonneg (x := coords j.succ) (y := μ k')]

/-- Closed Voronoi-cell characterization of `IsCentroidAssignmentFeasible`. -/
theorem isCentroidAssignmentFeasible_iff_mem_voronoiCell
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    IsCentroidAssignmentFeasible coords S μ ↔
      ∀ k : Fin K, ∀ j ∈ S k, coords j.succ ∈ voronoiCell (Set.range μ) (μ k) := by
  simp only [isCentroidAssignmentFeasible_iff, mem_voronoiCell_iff, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]

/-- Nonnegative-quadrant nearest-centroid assignment feasibility. -/
def IsNonnegCentroidAssignmentFeasible (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsCentroidAssignmentFeasible coords S μ ∧
    ∀ k : Fin K, 0 ≤ xCoord (μ k) ∧ 0 ≤ yCoord (μ k)

lemma isNonnegCentroidAssignmentFeasible_def (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    IsNonnegCentroidAssignmentFeasible coords S μ =
      (IsCentroidAssignmentFeasible coords S μ ∧
        ∀ k : Fin K, 0 ≤ xCoord (μ k) ∧ 0 ≤ yCoord (μ k)) := by
  unfold IsNonnegCentroidAssignmentFeasible; exact Eq.refl _

@[simp, grind =]
lemma isNonnegCentroidAssignmentFeasible_iff (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    IsNonnegCentroidAssignmentFeasible coords S μ ↔
      IsCentroidAssignmentFeasible coords S μ ∧
        ∀ k : Fin K, 0 ≤ xCoord (μ k) ∧ 0 ≤ yCoord (μ k) := by
  unfold IsNonnegCentroidAssignmentFeasible; exact Iff.rfl

end CentroidAssignment

/-! ### Strict Centroids and Open Perturbation Stability -/

section StrictCentroid

variable {n K : ℕ}

/-- Strict centroid predicate at cluster index `kStar`: every customer in `S kStar` is strictly
closer to `μ kStar` than to any `μ k` (`k ≠ kStar`), and every customer in `S k` (`k ≠ kStar`) is
strictly closer to `μ k` than to `μ kStar`. -/
def IsStrictCentroid (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) (kStar : Fin K) : Prop :=
  (∀ i ∈ S kStar, ∀ k : Fin K, k ≠ kStar →
    dist (coords i.succ) (μ kStar) < dist (coords i.succ) (μ k)) ∧
  (∀ k : Fin K, k ≠ kStar → ∀ j ∈ S k,
    dist (coords j.succ) (μ k) < dist (coords j.succ) (μ kStar))

lemma isStrictCentroid_def (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) (kStar : Fin K) :
    IsStrictCentroid coords S μ kStar =
      ((∀ i ∈ S kStar, ∀ k : Fin K, k ≠ kStar →
          dist (coords i.succ) (μ kStar) < dist (coords i.succ) (μ k)) ∧
        (∀ k : Fin K, k ≠ kStar → ∀ j ∈ S k,
          dist (coords j.succ) (μ k) < dist (coords j.succ) (μ kStar))) := by
  unfold IsStrictCentroid; exact Eq.refl _

@[simp, grind =]
lemma isStrictCentroid_iff (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) (kStar : Fin K) :
    IsStrictCentroid coords S μ kStar ↔
      (∀ i ∈ S kStar, ∀ k : Fin K, k ≠ kStar →
        dist (coords i.succ) (μ kStar) < dist (coords i.succ) (μ k)) ∧
      (∀ k : Fin K, k ≠ kStar → ∀ j ∈ S k,
        dist (coords j.succ) (μ k) < dist (coords j.succ) (μ kStar)) := by
  unfold IsStrictCentroid; exact Iff.rfl

/-- Voronoi and open-bisector characterization of `IsStrictCentroid`. -/
theorem isStrictCentroid_openVoronoi_mem {coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {S : Fin K → Finset (Fin n)} {μ : Fin K → EuclideanSpace ℝ (Fin 2)} {kStar : Fin K}
    (hstrict : IsStrictCentroid coords S μ kStar) :
    (∀ i ∈ S kStar, coords i.succ ∈ openVoronoiCell (Set.range μ) (μ kStar)) ∧
    (∀ k : Fin K, k ≠ kStar → ∀ j ∈ S k,
      coords j.succ ∈ openBisectorHalfSpace (μ k) (μ kStar) ∧
        coords j.succ ∉ voronoiCell (Set.range μ) (μ kStar)) := by
  rw [isStrictCentroid_iff] at hstrict
  refine ⟨fun i hi ↦ ?_, fun k hk j hj ↦ ?_⟩
  · rw [mem_openVoronoiCell_iff]
    rintro _ ⟨k, rfl⟩ hne
    exact hstrict.1 i hi k fun heq ↦ hne (congrArg μ heq)
  · refine ⟨dist_lt_dist_iff_mem_openBisectorHalfSpace.mp (hstrict.2 k hk j hj), ?_⟩
    rw [mem_voronoiCell_iff]; push Not
    exact ⟨μ k, ⟨k, rfl⟩, hstrict.2 k hk j hj⟩

/-- Under `IsStrictCentroid`, no customer is equidistant from `μ kStar` and its owning center. -/
theorem strictCentroid_no_equidistant_owner {coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {S : Fin K → Finset (Fin n)} {μ : Fin K → EuclideanSpace ℝ (Fin 2)} {kStar : Fin K}
    (hstrict : IsStrictCentroid coords S μ kStar) :
    (∀ i ∈ S kStar, ∀ k : Fin K, k ≠ kStar →
      dist (coords i.succ) (μ kStar) ≠ dist (coords i.succ) (μ k)) ∧
    (∀ k : Fin K, k ≠ kStar → ∀ j ∈ S k,
      dist (coords j.succ) (μ kStar) ≠ dist (coords j.succ) (μ k)) := by
  rw [isStrictCentroid_iff] at hstrict
  exact ⟨fun i hi k hk ↦ (hstrict.1 i hi k hk).ne, fun k hk j hj ↦ (hstrict.2 k hk j hj).ne'⟩

/-- Perturbation region around `μ kStar`: candidate centers `μ'` whose substitution at `kStar`
preserves `IsStrictCentroid`. -/
def strictCentroidRegion (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) (kStar : Fin K) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {μ' | IsStrictCentroid coords S (Function.update μ kStar μ') kStar}

lemma strictCentroidRegion_def (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) (kStar : Fin K) :
    strictCentroidRegion coords S μ kStar =
      {μ' | IsStrictCentroid coords S (Function.update μ kStar μ') kStar} := by
  unfold strictCentroidRegion; exact Eq.refl _

@[simp, grind =]
lemma mem_strictCentroidRegion_iff {coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {S : Fin K → Finset (Fin n)} {μ : Fin K → EuclideanSpace ℝ (Fin 2)} {kStar : Fin K}
    {μ' : EuclideanSpace ℝ (Fin 2)} :
    μ' ∈ strictCentroidRegion coords S μ kStar ↔
      (∀ i ∈ S kStar, ∀ k : Fin K, k ≠ kStar →
        dist (coords i.succ) μ' < dist (coords i.succ) (μ k)) ∧
      (∀ k : Fin K, k ≠ kStar → ∀ j ∈ S k,
        dist (coords j.succ) (μ k) < dist (coords j.succ) μ') := by
  rw [strictCentroidRegion_def, Set.mem_ofPred_eq, isStrictCentroid_iff, Function.update_self]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi k hk ↦ by simpa [Function.update_of_ne hk] using h1 i hi k hk,
      fun k hk j hj ↦ by simpa [Function.update_of_ne hk] using h2 k hk j hj⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i hi k hk ↦ by simpa [Function.update_of_ne hk] using h1 i hi k hk,
      fun k hk j hj ↦ by simpa [Function.update_of_ne hk] using h2 k hk j hj⟩⟩

/-- Any `μ'` in `strictCentroidRegion` preserves `IsCentroidAssignmentFeasible`. -/
theorem isCentroidAssignmentFeasible_update_of_mem_strictCentroidRegion
    {coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {S : Fin K → Finset (Fin n)} {μ : Fin K → EuclideanSpace ℝ (Fin 2)} {kStar : Fin K}
    (hfeas : IsCentroidAssignmentFeasible coords S μ)
    {μ' : EuclideanSpace ℝ (Fin 2)} (hμ' : μ' ∈ strictCentroidRegion coords S μ kStar) :
    IsCentroidAssignmentFeasible coords S (Function.update μ kStar μ') := by
  rw [isCentroidAssignmentFeasible_iff] at hfeas ⊢
  rw [mem_strictCentroidRegion_iff] at hμ'
  intro k j hj k'
  by_cases hk : k = kStar
  · subst hk
    by_cases hk' : k' = k
    · subst hk'; exact le_rfl
    · rw [Function.update_self, Function.update_of_ne hk']; exact (hμ'.1 j hj k' hk').le
  · rw [Function.update_of_ne hk]
    by_cases hk' : k' = kStar
    · subst hk'; rw [Function.update_self]; exact (hμ'.2 k hk j hj).le
    · rw [Function.update_of_ne hk']; exact hfeas k j hj k'

/-- `strictCentroidRegion coords S μ kStar` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_strictCentroidRegion (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) (kStar : Fin K) :
    IsOpen (strictCentroidRegion coords S μ kStar) := by
  have heq : strictCentroidRegion coords S μ kStar =
      (⋂ i ∈ (S kStar : Set (Fin n)),
        ⋂ k ∈ ({k : Fin K | k ≠ kStar} : Set (Fin K)),
          {μ' : EuclideanSpace ℝ (Fin 2) |
            dist (coords i.succ) μ' < dist (coords i.succ) (μ k)}) ∩
      (⋂ k ∈ ({k : Fin K | k ≠ kStar} : Set (Fin K)),
        ⋂ j ∈ (S k : Set (Fin n)),
          {μ' : EuclideanSpace ℝ (Fin 2) |
            dist (coords j.succ) (μ k) < dist (coords j.succ) μ'}) := by
    ext μ'
    simp only [mem_strictCentroidRegion_iff, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe,
      Set.mem_ofPred_eq]
  rw [heq]
  refine IsOpen.inter
    (Set.Finite.isOpen_biInter (S kStar).finite_toSet fun _ _ ↦
      Set.Finite.isOpen_biInter (Set.toFinite _) fun _ _ ↦
        isOpen_lt (continuous_const.dist continuous_id) continuous_const)
    (Set.Finite.isOpen_biInter (Set.toFinite _) fun _ _ ↦
      Set.Finite.isOpen_biInter (S _).finite_toSet fun _ _ ↦
        isOpen_lt continuous_const (continuous_const.dist continuous_id))

/-- Every strict centroid admits a positive radius `ρ > 0` with `Metric.ball (μ kStar) ρ` inside
`strictCentroidRegion coords S μ kStar`. -/
theorem strictCentroid_ball_subset_region {coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {S : Fin K → Finset (Fin n)} {μ : Fin K → EuclideanSpace ℝ (Fin 2)} {kStar : Fin K}
    (hstrict : IsStrictCentroid coords S μ kStar) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (μ kStar) ρ ⊆ strictCentroidRegion coords S μ kStar := by
  have hmem : μ kStar ∈ strictCentroidRegion coords S μ kStar := by
    rwa [mem_strictCentroidRegion_iff, ← isStrictCentroid_iff]
  exact Metric.isOpen_iff.mp (isOpen_strictCentroidRegion coords S μ kStar) (μ kStar) hmem

/-- Constructive linear-margin open-ball containment via the Euclidean triangle inequality. -/
theorem ball_subset_strictCentroidRegion_of_linear_margin
    {coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {S : Fin K → Finset (Fin n)} {μ : Fin K → EuclideanSpace ℝ (Fin 2)} {kStar : Fin K} {ρ : ℝ}
    (h1 : ∀ i ∈ S kStar, ∀ k : Fin K, k ≠ kStar →
      ρ ≤ dist (coords i.succ) (μ k) - dist (coords i.succ) (μ kStar))
    (h2 : ∀ k : Fin K, k ≠ kStar → ∀ j ∈ S k,
      ρ ≤ dist (coords j.succ) (μ kStar) - dist (coords j.succ) (μ k)) :
    Metric.ball (μ kStar) ρ ⊆ strictCentroidRegion coords S μ kStar := by
  intro μ' hμ'
  rw [Metric.mem_ball] at hμ'
  rw [mem_strictCentroidRegion_iff]
  refine ⟨fun i hi k hk ↦ ?_, fun k hk j hj ↦ ?_⟩
  · have htri := dist_triangle (coords i.succ) (μ kStar) μ'
    have hm := h1 i hi k hk
    rw [dist_comm] at hμ'; linarith
  · have htri := dist_triangle (coords j.succ) μ' (μ kStar)
    have hm := h2 k hk j hj; linarith

private lemma posRaySeq_injective_and_mem_ball (p : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ}
    (hρ : 0 < ρ) :
    Function.Injective (fun m : ℕ ↦ p + mkPoint (ρ / (2 * ((m : ℝ) + 1))) 0) ∧
    ∀ m : ℕ, p + mkPoint (ρ / (2 * ((m : ℝ) + 1))) 0 ∈ Metric.ball p ρ := by
  refine ⟨fun a b hab ↦ ?_, fun m ↦ ?_⟩
  · have hx := congrArg (fun q ↦ xCoord (q - p)) hab
    simp only [add_sub_cancel_left, xCoord_mkPoint] at hx
    have ha0 : (2 * ((a : ℝ) + 1)) ≠ 0 := by positivity
    have hb0 : (2 * ((b : ℝ) + 1)) ≠ 0 := by positivity
    have hdiv : ρ / (2 * ((a : ℝ) + 1)) * (2 * ((a : ℝ) + 1)) * (2 * ((b : ℝ) + 1)) =
        ρ / (2 * ((b : ℝ) + 1)) * (2 * ((a : ℝ) + 1)) * (2 * ((b : ℝ) + 1)) := by rw [hx]
    rw [div_mul_cancel₀ _ ha0, mul_right_comm, div_mul_cancel₀ _ hb0] at hdiv
    exact_mod_cast (by nlinarith : (a : ℝ) = (b : ℝ))
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right,
      ← mkPoint_zero_zero, dist_mkPoint]
    have hpos : 0 < ρ / (2 * ((m : ℝ) + 1)) := by positivity
    rw [sub_zero, sub_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos.le]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

/-- Around any strict centroid `μ kStar`, there exists an open, convex, path-connected, infinite
neighborhood `U` inside `strictCentroidRegion coords S μ kStar`. -/
theorem strictCentroid_exists_open_convex_pathConnected_subregion
    {coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {S : Fin K → Finset (Fin n)} {μ : Fin K → EuclideanSpace ℝ (Fin 2)} {kStar : Fin K}
    (hstrict : IsStrictCentroid coords S μ kStar) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
      μ kStar ∈ U ∧ U ⊆ strictCentroidRegion coords S μ kStar ∧
      IsOpen U ∧ Convex ℝ U ∧ IsPathConnected U ∧ U.Infinite := by
  obtain ⟨ρ, hρ, hsub⟩ := strictCentroid_ball_subset_region hstrict
  obtain ⟨hinj, hmem⟩ := posRaySeq_injective_and_mem_ball (μ kStar) hρ
  exact ⟨Metric.ball (μ kStar) ρ, Metric.mem_ball_self hρ, hsub, Metric.isOpen_ball,
    convex_ball (μ kStar) ρ,
    (convex_ball (μ kStar) ρ).isPathConnected ⟨μ kStar, Metric.mem_ball_self hρ⟩,
    Set.infinite_of_injective_forall_mem hinj hmem⟩

end StrictCentroid

/-! ### Optimal CVRP Clusterings and Infinite Optimal Centroid Families -/

section Theorem1

variable {n K : ℕ}

/-- Cluster partition `S` realizes an optimal CVRP solution on `inst` if `S` is capacity-feasible
and realized by a globally optimal SPP-feasible route selection `(R, θ)`. -/
def IsOptimalCVRPClusters (inst : CVRPInstance n) (K : ℕ) (S : Fin K → Finset (Fin n)) : Prop :=
  IsCCBCFeasible inst K S ∧
  ∃ (R : Finset (Route n)) (θ : Fin inst.numVehicles → Route n → ℝ),
    IsSPPFeasible inst R θ ∧
    (∀ v : Fin inst.numVehicles, ∀ r ∈ R, θ v r = 1 →
      ∃ k : Fin K, r.customers.toFinset = S k) ∧
    (∀ (R' : Finset (Route n)) (θ' : Fin inst.numVehicles → Route n → ℝ),
      IsSPPFeasible inst R' θ' → sppObjective inst R θ ≤ sppObjective inst R' θ')

lemma isOptimalCVRPClusters_def (inst : CVRPInstance n) (K : ℕ) (S : Fin K → Finset (Fin n)) :
    IsOptimalCVRPClusters inst K S =
      (IsCCBCFeasible inst K S ∧
        ∃ (R : Finset (Route n)) (θ : Fin inst.numVehicles → Route n → ℝ),
          IsSPPFeasible inst R θ ∧
          (∀ v : Fin inst.numVehicles, ∀ r ∈ R, θ v r = 1 →
            ∃ k : Fin K, r.customers.toFinset = S k) ∧
          (∀ (R' : Finset (Route n)) (θ' : Fin inst.numVehicles → Route n → ℝ),
            IsSPPFeasible inst R' θ' → sppObjective inst R θ ≤ sppObjective inst R' θ')) := by
  unfold IsOptimalCVRPClusters; exact Eq.refl _

@[simp, grind =]
lemma isOptimalCVRPClusters_iff (inst : CVRPInstance n) (K : ℕ) (S : Fin K → Finset (Fin n)) :
    IsOptimalCVRPClusters inst K S ↔
      IsCCBCFeasible inst K S ∧
        ∃ (R : Finset (Route n)) (θ : Fin inst.numVehicles → Route n → ℝ),
          IsSPPFeasible inst R θ ∧
          (∀ v : Fin inst.numVehicles, ∀ r ∈ R, θ v r = 1 →
            ∃ k : Fin K, r.customers.toFinset = S k) ∧
          (∀ (R' : Finset (Route n)) (θ' : Fin inst.numVehicles → Route n → ℝ),
            IsSPPFeasible inst R' θ' → sppObjective inst R θ ≤ sppObjective inst R' θ') := by
  unfold IsOptimalCVRPClusters; exact Iff.rfl

/-- Centroid tuple `μ` yields an optimal CVRP solution via `S` when `S` is CVRP-optimal and `μ`
induces `S` by nearest-centroid assignment. -/
def YieldsOptimalCVRP (inst : CVRPInstance n) (K : ℕ) (S : Fin K → Finset (Fin n))
    (μ : Fin K → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsOptimalCVRPClusters inst K S ∧ IsCentroidAssignmentFeasible inst.coords S μ

lemma yieldsOptimalCVRP_def (inst : CVRPInstance n) (K : ℕ) (S : Fin K → Finset (Fin n))
    (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    YieldsOptimalCVRP inst K S μ =
      (IsOptimalCVRPClusters inst K S ∧ IsCentroidAssignmentFeasible inst.coords S μ) := by
  unfold YieldsOptimalCVRP; exact Eq.refl _

@[simp, grind =]
lemma yieldsOptimalCVRP_iff (inst : CVRPInstance n) (K : ℕ) (S : Fin K → Finset (Fin n))
    (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    YieldsOptimalCVRP inst K S μ ↔
      IsOptimalCVRPClusters inst K S ∧ IsCentroidAssignmentFeasible inst.coords S μ := by
  unfold YieldsOptimalCVRP; exact Iff.rfl

/-- If a centroid tuple `μ` yields an optimal CVRP solution via `S` and includes a strict centroid
at `kStar`, then infinitely many distinct centroid tuples yield the same optimal CVRP solution. -/
theorem theorem1_infinite_optimal_centroids {inst : CVRPInstance n}
    {S : Fin K → Finset (Fin n)} {μ : Fin K → EuclideanSpace ℝ (Fin 2)}
    (hopt : YieldsOptimalCVRP inst K S μ)
    {kStar : Fin K} (hstrict : IsStrictCentroid inst.coords S μ kStar) :
    Set.Infinite {μ' : Fin K → EuclideanSpace ℝ (Fin 2) |
      YieldsOptimalCVRP inst K S μ' ∧ IsStrictCentroid inst.coords S μ' kStar} := by
  rw [yieldsOptimalCVRP_iff] at hopt
  obtain ⟨U, _, hUsub, _, _, _, hUinf⟩ :=
    strictCentroid_exists_open_convex_pathConnected_subregion hstrict
  have hinj : Function.Injective (fun p : EuclideanSpace ℝ (Fin 2) ↦ Function.update μ kStar p) :=
    fun a b hab ↦ by simpa using congrFun hab kStar
  refine (hUinf.image hinj.injOn).mono ?_
  rintro _ ⟨p, hpU, rfl⟩
  have hreg : p ∈ strictCentroidRegion inst.coords S μ kStar := hUsub hpU
  have hstrict' : IsStrictCentroid inst.coords S (Function.update μ kStar p) kStar := by
    rwa [strictCentroidRegion_def, Set.mem_ofPred_eq] at hreg
  exact ⟨(yieldsOptimalCVRP_iff inst K S _).mpr
    ⟨hopt.1, isCentroidAssignmentFeasible_update_of_mem_strictCentroidRegion hopt.2 hreg⟩,
    hstrict'⟩

/-- Nonnegative-quadrant refinement: infinitely many distinct centroid tuples in
$\mathbb{R}_{\ge 0}^2$ yield the same optimal CVRP solution and preserve strictness at `kStar`. -/
theorem theorem1_infinite_nonneg_optimal_centroids {inst : CVRPInstance n}
    {S : Fin K → Finset (Fin n)} {μ : Fin K → EuclideanSpace ℝ (Fin 2)}
    (hopt : IsOptimalCVRPClusters inst K S)
    (hnonneg : IsNonnegCentroidAssignmentFeasible inst.coords S μ)
    {kStar : Fin K} (hstrict : IsStrictCentroid inst.coords S μ kStar) :
    Set.Infinite {μ' : Fin K → EuclideanSpace ℝ (Fin 2) |
      YieldsOptimalCVRP inst K S μ' ∧
      IsNonnegCentroidAssignmentFeasible inst.coords S μ' ∧
      IsStrictCentroid inst.coords S μ' kStar} := by
  rw [isNonnegCentroidAssignmentFeasible_iff] at hnonneg
  obtain ⟨ρ, hρ, hsub⟩ := strictCentroid_ball_subset_region hstrict
  obtain ⟨hinj_pt, hmem_pt⟩ := posRaySeq_injective_and_mem_ball (μ kStar) hρ
  let f : ℕ → Fin K → EuclideanSpace ℝ (Fin 2) := fun m ↦
    Function.update μ kStar (μ kStar + mkPoint (ρ / (2 * ((m : ℝ) + 1))) 0)
  refine Set.infinite_of_injective_forall_mem (f := f)
    (fun a b hab ↦ hinj_pt (by simpa [f] using congrFun hab kStar)) fun m ↦ ?_
  have hreg : μ kStar + mkPoint (ρ / (2 * ((m : ℝ) + 1))) 0 ∈
      strictCentroidRegion inst.coords S μ kStar := hsub (hmem_pt m)
  have hfeas' := isCentroidAssignmentFeasible_update_of_mem_strictCentroidRegion hnonneg.1 hreg
  have hstrict' : IsStrictCentroid inst.coords S (f m) kStar := by
    rwa [strictCentroidRegion_def, Set.mem_ofPred_eq] at hreg
  refine ⟨(yieldsOptimalCVRP_iff inst K S (f m)).mpr ⟨hopt, hfeas'⟩,
    (isNonnegCentroidAssignmentFeasible_iff inst.coords S (f m)).mpr ⟨hfeas', fun k ↦ ?_⟩,
    hstrict'⟩
  by_cases hk : k = kStar
  · subst hk
    simp only [f, Function.update_self, xCoord_add, xCoord_mkPoint, yCoord_add, yCoord_mkPoint,
      add_zero]
    have hpos : 0 < ρ / (2 * ((m : ℝ) + 1)) := by positivity
    exact ⟨add_nonneg (hnonneg.2 k).1 hpos.le, (hnonneg.2 k).2⟩
  · simp only [f, Function.update_of_ne hk]; exact hnonneg.2 k

end Theorem1

/-! ### Convexity of Squared Distance and Critical Ray Parameter -/

section ProofAnalysis

private lemma sq_sub_convex_comb {c x y a b : ℝ} (hab : a + b = 1) :
    (c - (a * x + b * y)) ^ 2 =
      a * (c - x) ^ 2 + b * (c - y) ^ 2 - a * b * (x - y) ^ 2 := by
  have hb' : b = 1 - a := by linarith
  subst hb'; ring

/-- Squared Euclidean distance `y ↦ dist c y ^ 2` is convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_dist_sq (c : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 2) ↦ dist c y ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, dist_sq_eq_sq_add_sq, xCoord_add, xCoord_smul, yCoord_add, yCoord_smul]
  rw [sq_sub_convex_comb hab, sq_sub_convex_comb hab]
  have h1 : 0 ≤ a * b * (xCoord x - xCoord y) ^ 2 := by positivity
  have h2 : 0 ≤ a * b * (yCoord x - yCoord y) ^ 2 := by positivity
  linarith

/-- Convex-combination bound along the segment between `μkStar` and `μe`. -/
theorem convex_comb_step_eq32 (c μkStar μe μk : EuclideanSpace ℝ (Fin 2))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hl : (1 - α) * (dist c μe ^ 2 - dist c μkStar ^ 2) ≤
      dist c μk ^ 2 - dist c μkStar ^ 2) :
    dist c (α • μkStar + (1 - α) • μe) ^ 2 ≤ dist c μk ^ 2 := by
  have hconv := (convexOn_dist_sq c).2 (Set.mem_univ μkStar) (Set.mem_univ μe)
    hα0 (sub_nonneg.mpr hα1) (add_sub_cancel α 1)
  simp only [smul_eq_mul] at hconv
  linarith

/-- Critical convex-combination weight $\alpha_0 = 1 - \zeta / \eta$ solving
$(1 - \alpha_0) \eta - \zeta = 0$. -/
noncomputable def criticalAlpha0 (η ζ : ℝ) : ℝ := 1 - ζ / η

lemma criticalAlpha0_def (η ζ : ℝ) : criticalAlpha0 η ζ = 1 - ζ / η := by
  unfold criticalAlpha0; exact Eq.refl _

/-- Euclidean distance $\psi_{\alpha_0} = (1 - \alpha_0) d(\mu_{k^*}, \mu_e)$ from $\mu_{k^*}$ to
the boundary convex-combination point $\mu_{k^*}^{\alpha_0}$. -/
noncomputable def psiAlpha0 (η ζ : ℝ) (μkStar μe : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - criticalAlpha0 η ζ) * dist μkStar μe

lemma psiAlpha0_def (η ζ : ℝ) (μkStar μe : EuclideanSpace ℝ (Fin 2)) :
    psiAlpha0 η ζ μkStar μe = (1 - criticalAlpha0 η ζ) * dist μkStar μe := by
  unfold psiAlpha0; exact Eq.refl _

/-- Exact root, `[0, 1)` bounds, segment distance `psiAlpha0`, and squared-distance monotonicity
for `criticalAlpha0` when `0 < ζ ≤ η`. -/
theorem criticalAlpha0_properties (c μkStar μe μk : EuclideanSpace ℝ (Fin 2))
    {η ζ : ℝ} (hζ0 : 0 < ζ) (hζη : ζ ≤ η)
    (hη : η = dist c μe ^ 2 - dist c μkStar ^ 2)
    (hζ : ζ ≤ dist c μk ^ 2 - dist c μkStar ^ 2) :
    0 ≤ criticalAlpha0 η ζ ∧
    criticalAlpha0 η ζ < 1 ∧
    (1 - criticalAlpha0 η ζ) * η - ζ = 0 ∧
    dist μkStar (criticalAlpha0 η ζ • μkStar + (1 - criticalAlpha0 η ζ) • μe) =
      psiAlpha0 η ζ μkStar μe ∧
    ∀ α : ℝ, criticalAlpha0 η ζ ≤ α → α ≤ 1 →
      dist c (α • μkStar + (1 - α) • μe) ^ 2 ≤ dist c μk ^ 2 := by
  have hη0 : 0 < η := lt_of_lt_of_le hζ0 hζη
  have hdiv_pos : 0 < ζ / η := div_pos hζ0 hη0
  have hdiv_le : ζ / η ≤ 1 := (div_le_one hη0).mpr hζη
  have hα0_nonneg : 0 ≤ criticalAlpha0 η ζ := by rw [criticalAlpha0_def]; linarith
  have hα0_lt : criticalAlpha0 η ζ < 1 := by rw [criticalAlpha0_def]; linarith
  refine ⟨hα0_nonneg, hα0_lt, ?_, ?_, fun α hα_ge hα_le ↦ ?_⟩
  · rw [criticalAlpha0_def, sub_sub_cancel, div_mul_cancel₀ _ hη0.ne', sub_self]
  · have hdiff : μkStar -
        (criticalAlpha0 η ζ • μkStar + (1 - criticalAlpha0 η ζ) • μe) =
        (1 - criticalAlpha0 η ζ) • (μkStar - μe) := by
      rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
    rw [psiAlpha0_def, dist_eq_norm, hdiff, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hα0_lt.le), ← dist_eq_norm]
  · refine convex_comb_step_eq32 c μkStar μe μk (hα0_nonneg.trans hα_ge) hα_le ?_
    rw [← hη]
    have h1 : (1 - α) * η ≤ (1 - criticalAlpha0 η ζ) * η :=
      mul_le_mul_of_nonneg_right (by linarith) hη0.le
    have h2 : (1 - criticalAlpha0 η ζ) * η = ζ := by
      rw [criticalAlpha0_def, sub_sub_cancel, div_mul_cancel₀ _ hη0.ne']
    linarith

/-- Two-case segment perturbation stability (`\min(\psi_{\alpha_0}, \rho_{\mathrm{ext}})`): for any
convex combination $\mu_{k^*}^\alpha = \alpha \mu_{k^*} + (1 - \alpha) \mu_e$ ($\alpha \in [0, 1]$,
$\mu_e \ne \mu_{k^*}$) around a strict centroid $\mu_{k^*}$, if $\psi$ lower-bounds the critical
segment distances `psiAlpha0` across internal customers $i \in S_{k^*}$ and $\rho_{\mathrm{ext}}$
lower-bounds the linear external distance margins across $k \ne k^*, j \in S_k$, then
$d(\mu_{k^*}, \mu_{k^*}^\alpha) < \min(\psi, \rho_{\mathrm{ext}})$ places $\mu_{k^*}^\alpha$ inside
`strictCentroidRegion coords S μ kStar`. -/
theorem segment_mem_strictCentroidRegion_of_lt_min_psiAlpha0 {n K : ℕ}
    {coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {S : Fin K → Finset (Fin n)} {μ : Fin K → EuclideanSpace ℝ (Fin 2)} {kStar : Fin K}
    {μe : EuclideanSpace ℝ (Fin 2)} (hStrict : IsStrictCentroid coords S μ kStar)
    (hne : μe ≠ μ kStar)
    {ψ ρExt : ℝ}
    (hψ : ∀ i ∈ S kStar, ∀ k : Fin K, k ≠ kStar →
      dist (coords i.succ) (μ kStar) < dist (coords i.succ) μe →
      ψ ≤ psiAlpha0 (dist (coords i.succ) μe ^ 2 - dist (coords i.succ) (μ kStar) ^ 2)
        (dist (coords i.succ) (μ k) ^ 2 - dist (coords i.succ) (μ kStar) ^ 2) (μ kStar) μe)
    (hρ : ∀ k : Fin K, k ≠ kStar → ∀ j ∈ S k,
      ρExt ≤ dist (coords j.succ) (μ kStar) - dist (coords j.succ) (μ k))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hdist : dist (μ kStar) (α • μ kStar + (1 - α) • μe) < min ψ ρExt) :
    α • μ kStar + (1 - α) • μe ∈ strictCentroidRegion coords S μ kStar := by
  have hd_pos : 0 < dist (μ kStar) μe := dist_pos.mpr hne.symm
  have hd_seg : dist (μ kStar) (α • μ kStar + (1 - α) • μe) =
      (1 - α) * dist (μ kStar) μe := by
    have hdiff : μ kStar - (α • μ kStar + (1 - α) • μe) =
        (1 - α) • (μ kStar - μe) := by
      rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
    rw [dist_eq_norm, hdiff, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hα1), ← dist_eq_norm]
  have hlt_ψ : dist (μ kStar) (α • μ kStar + (1 - α) • μe) < ψ :=
    lt_of_lt_of_le hdist (min_le_left ψ ρExt)
  have hlt_ρ : dist (μ kStar) (α • μ kStar + (1 - α) • μe) < ρExt :=
    lt_of_lt_of_le hdist (min_le_right ψ ρExt)
  rw [isStrictCentroid_iff] at hStrict
  rw [mem_strictCentroidRegion_iff]
  refine ⟨fun i hi k hk ↦ ?_, fun k hk j hj ↦ ?_⟩
  · have hik : dist (coords i.succ) (μ kStar) < dist (coords i.succ) (μ k) :=
      hStrict.1 i hi k hk
    have hζ_pos : 0 < dist (coords i.succ) (μ k) ^ 2 - dist (coords i.succ) (μ kStar) ^ 2 := by
      nlinarith [dist_nonneg (x := coords i.succ) (y := μ kStar),
        dist_nonneg (x := coords i.succ) (y := μ k)]
    have hconv := (convexOn_dist_sq (coords i.succ)).2 (Set.mem_univ (μ kStar))
      (Set.mem_univ μe) hα0 (sub_nonneg.mpr hα1) (add_sub_cancel α 1)
    simp only [smul_eq_mul] at hconv
    by_cases hie : dist (coords i.succ) (μ kStar) < dist (coords i.succ) μe
    · have hη_pos : 0 < dist (coords i.succ) μe ^ 2 - dist (coords i.succ) (μ kStar) ^ 2 := by
        nlinarith [dist_nonneg (x := coords i.succ) (y := μ kStar),
          dist_nonneg (x := coords i.succ) (y := μe)]
      have hψ_le := hψ i hi k hk hie
      rw [psiAlpha0_def, criticalAlpha0_def, sub_sub_cancel] at hψ_le
      have hseg_lt : (1 - α) * dist (μ kStar) μe <
          ((dist (coords i.succ) (μ k) ^ 2 - dist (coords i.succ) (μ kStar) ^ 2) /
            (dist (coords i.succ) μe ^ 2 - dist (coords i.succ) (μ kStar) ^ 2)) *
            dist (μ kStar) μe := by
        linarith [hd_seg]
      have hcoef_lt : 1 - α <
          (dist (coords i.succ) (μ k) ^ 2 - dist (coords i.succ) (μ kStar) ^ 2) /
            (dist (coords i.succ) μe ^ 2 - dist (coords i.succ) (μ kStar) ^ 2) :=
        lt_of_mul_lt_mul_right hseg_lt hd_pos.le
      have hmul_lt : (1 - α) * (dist (coords i.succ) μe ^ 2 - dist (coords i.succ) (μ kStar) ^ 2) <
          dist (coords i.succ) (μ k) ^ 2 - dist (coords i.succ) (μ kStar) ^ 2 :=
        (lt_div_iff₀ hη_pos).mp hcoef_lt
      have hsq_lt : dist (coords i.succ) (α • μ kStar + (1 - α) • μe) ^ 2 <
          dist (coords i.succ) (μ k) ^ 2 := by linarith
      nlinarith [dist_nonneg (x := coords i.succ) (y := α • μ kStar + (1 - α) • μe),
        dist_nonneg (x := coords i.succ) (y := μ k)]
    · have hie' : dist (coords i.succ) μe ≤ dist (coords i.succ) (μ kStar) := not_lt.mp hie
      have hsq_le : dist (coords i.succ) μe ^ 2 ≤ dist (coords i.succ) (μ kStar) ^ 2 := by
        nlinarith [dist_nonneg (x := coords i.succ) (y := μe),
          dist_nonneg (x := coords i.succ) (y := μ kStar)]
      have hprod_le : (1 - α) * (dist (coords i.succ) μe ^ 2 - dist (coords i.succ) (μ kStar) ^ 2) ≤
          0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hα1) (by linarith)
      have hsq_lt : dist (coords i.succ) (α • μ kStar + (1 - α) • μe) ^ 2 <
          dist (coords i.succ) (μ k) ^ 2 := by linarith
      nlinarith [dist_nonneg (x := coords i.succ) (y := α • μ kStar + (1 - α) • μe),
        dist_nonneg (x := coords i.succ) (y := μ k)]
  · have htri := dist_triangle (coords j.succ) (α • μ kStar + (1 - α) • μe) (μ kStar)
    have hm := hρ k hk j hj
    rw [dist_comm (α • μ kStar + (1 - α) • μe) (μ kStar)] at htri
    linarith

end ProofAnalysis

end Papers.arxiv_2403_14013
