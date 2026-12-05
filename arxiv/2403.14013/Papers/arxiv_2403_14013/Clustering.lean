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

public import PaperLib.Statistics.Clustering.KMeans
public import «Papers».arxiv_2403_14013.Formulations

/-!
# Constrained Centroid-Based Clustering (CCBC), Linear vs. Squared Objectives, and Instance `I*`

Formalizes centroid-based clustering (Section 3.3), clustering-as-set-partitioning
(Section 4 opening), the illustrative instance $I^*$ (Section 4.1, Table 5), and constrained
centroid-based clustering ($\mathcal{CCBC}$, Section 5.2) from
*Towards a connection between the capacitated vehicle routing problem and the constrained
centroid-based clustering* (`arXiv:2403.14013v1`, 2024-03-20), reusing
`PaperLib.Statistics.Clustering.KMeans` (`ProbabilityTheory.IsClusterPartition`,
`clusterWCSS`, `partitionWCSS`, and `partitionWCSS_centroid_le`).

## Main declarations

- `Papers.arxiv_2403_14013.clusterCentroid`: arithmetic mean centroid $\mu_k$ of a cluster.
- `Papers.arxiv_2403_14013.clusteringLinearObj`: linear Euclidean distance sum objective.
- `Papers.arxiv_2403_14013.clusteringWCSS`, `clusterFamilyWithinss`: squared Euclidean
  within-cluster sum of squares (*withinss*) via `ProbabilityTheory.partitionWCSS`.
- `Papers.arxiv_2403_14013.IsClusteringFeasible`, `IsCCBCFeasible`: unconstrained and
  capacity-constrained $K$-cluster partitions.
- `Papers.arxiv_2403_14013.IsSPPClusteringFeasible`, `sppClusteringObj`,
  `exists_isSPPClusteringFeasible_of_isClusteringFeasible`,
  `exists_isClusteringFeasible_of_isSPPClusteringFeasible`: set-partitioning clustering model and
  its bidirectional equivalence with `IsClusteringFeasible`.
- `Papers.arxiv_2403_14013.minVehicleBound_le_of_isCCBCFeasible`: cluster-count lower bound
  $K_0 \le K$.
- `Papers.arxiv_2403_14013.assignmentMetric`, `assignmentMetric_pos`: customer assignment
  metric $\mathcal{AM}(c_i, S_k) = q_i / d(c_i, \mu_k)$.
- `Papers.arxiv_2403_14013.exists_collinear_geometricMedian_ne_centroid`: 3-point collinear
  separation between linear distance sum and the arithmetic centroid.
- `Papers.arxiv_2403_14013.iStarInstance`, `iStarCCBCClusters`, `iStarCVRPClusters`: benchmark
  instance $I^*$ with verified CCBC/CVRP centroids, `withinss`, and routing-cost comparison.

## Source correspondence

- `paper.tex`:
  - Section 3.3, Eqs. (12)–(14) & unnumbered centroid formula:
    `clusteringLinearObj`, `IsClusteringFeasible`, `clusterCentroid`,
    `exists_collinear_geometricMedian_ne_centroid`.
  - Section 4, Eqs. (16)–(19): `sppClusteringObj`,
    `IsSPPClusteringFeasible`, and bidirectional equivalence.
  - Section 4.1, Table 5 ($I^*$): `iStarInstance`, `iStarCCBCClusters`,
    `iStarCVRPClusters`, and cost/withinss theorems.
  - Section 5.2, unnumbered `withinss`, $K_0$, Eq. (34): `clusteringWCSS`,
    `IsCCBCFeasible`, `minVehicleBound_le_of_isCCBCFeasible`, `assignmentMetric`.
-/

public section

open Finset ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_14013

section ClusterDefinitions

variable {n : ℕ}

/-- Arithmetic centroid $\mu_k = \frac{1}{|S_k|} \sum_{i \in S_k} c_i$ of a cluster
`S : Finset (Fin n)` of customers in `EuclideanSpace ℝ (Fin 2)`, via `Finset.centroid`. -/
noncomputable def clusterCentroid (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Finset (Fin n)) : EuclideanSpace ℝ (Fin 2) :=
  S.centroid ℝ (fun i ↦ coords i.succ)

lemma clusterCentroid_def (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Finset (Fin n)) :
    clusterCentroid coords S = S.centroid ℝ (fun i ↦ coords i.succ) := by
  unfold clusterCentroid; exact Eq.refl _

/-- First coordinate of `clusterCentroid` on a nonempty cluster:
$(\sum_{i \in S} x_i) / |S|$. -/
theorem clusterCentroid_xCoord {coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    xCoord (clusterCentroid coords S) =
      (∑ i ∈ S, xCoord (coords i.succ)) / (S.card : ℝ) := by
  have h := S.centroid_vsub_eq_smul_sum_vsub ℝ hS (p := fun i ↦ coords i.succ) 0
  simp only [vsub_eq_sub, sub_zero] at h
  rw [← clusterCentroid_def] at h
  have hx := congrArg xCoord h
  simp only [xCoord_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    div_eq_inv_mul] at hx ⊢
  exact hx

/-- Second coordinate of `clusterCentroid` on a nonempty cluster:
$(\sum_{i \in S} y_i) / |S|$. -/
theorem clusterCentroid_yCoord {coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    yCoord (clusterCentroid coords S) =
      (∑ i ∈ S, yCoord (coords i.succ)) / (S.card : ℝ) := by
  have h := S.centroid_vsub_eq_smul_sum_vsub ℝ hS (p := fun i ↦ coords i.succ) 0
  simp only [vsub_eq_sub, sub_zero] at h
  rw [← clusterCentroid_def] at h
  have hy := congrArg yCoord h
  simp only [yCoord_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    div_eq_inv_mul] at hy ⊢
  exact hy

/-- Total demand $\sum_{i \in S} q_i$ of a customer cluster `S : Finset (Fin n)`. -/
def clusterDemand (inst : CVRPInstance n) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, inst.demand i.succ

lemma clusterDemand_def (inst : CVRPInstance n) (S : Finset (Fin n)) :
    clusterDemand inst S = ∑ i ∈ S, inst.demand i.succ := by
  unfold clusterDemand; exact Eq.refl _

lemma clusterDemand_nonneg {inst : CVRPInstance n} (hwp : IsWellPosed inst)
    (S : Finset (Fin n)) : 0 ≤ clusterDemand inst S := by
  rw [isWellPosed_iff] at hwp
  rw [clusterDemand_def]
  exact Finset.sum_nonneg fun i _ ↦ hwp.2.1 i.succ

/-- Linear Euclidean distance sum objective
$\sum_{k=1}^K \sum_{i \in S_k} d(c_i, \mu_k)$. -/
noncomputable def clusteringLinearObj (K : ℕ)
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin K, ∑ i ∈ S k, dist (coords i.succ) (μ k)

lemma clusteringLinearObj_def (K : ℕ)
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    clusteringLinearObj K coords S μ =
      ∑ k : Fin K, ∑ i ∈ S k, dist (coords i.succ) (μ k) := by
  unfold clusteringLinearObj; exact Eq.refl _

lemma clusteringLinearObj_nonneg (K : ℕ)
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ clusteringLinearObj K coords S μ := by
  rw [clusteringLinearObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Squared within-cluster sum of squares (*withinss*) objective
$\sum_{k=1}^K \sum_{i \in S_k} d(c_i, \mu_k)^2$, realized via
`ProbabilityTheory.partitionWCSS`. -/
noncomputable def clusteringWCSS (K : ℕ)
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  partitionWCSS (Finset.univ : Finset (Fin K)) S (fun i ↦ coords i.succ) μ

lemma clusteringWCSS_def (K : ℕ)
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    clusteringWCSS K coords S μ =
      partitionWCSS (Finset.univ : Finset (Fin K)) S (fun i ↦ coords i.succ) μ := by
  unfold clusteringWCSS; exact Eq.refl _

lemma clusteringWCSS_eq_sum (K : ℕ)
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    clusteringWCSS K coords S μ =
      ∑ k : Fin K, ∑ i ∈ S k, dist (coords i.succ) (μ k) ^ 2 := by
  rw [clusteringWCSS_def, partitionWCSS_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [clusterWCSS_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dist_eq_norm]

/-- Empirical *withinss* of a cluster family `S` evaluated at its arithmetic centroids
`clusterCentroid`. -/
noncomputable def clusterFamilyWithinss (K : ℕ)
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) : ℝ :=
  clusteringWCSS K coords S (fun k ↦ clusterCentroid coords (S k))

lemma clusterFamilyWithinss_def (K : ℕ)
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) :
    clusterFamilyWithinss K coords S =
      clusteringWCSS K coords S (fun k ↦ clusterCentroid coords (S k)) := by
  unfold clusterFamilyWithinss; exact Eq.refl _

/-- Optimality of the arithmetic centroids for the squared *withinss* objective: no alternative
center tuple `μ` achieves strictly smaller `clusteringWCSS`. -/
theorem clusterFamilyWithinss_le (K : ℕ)
    (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    clusterFamilyWithinss K coords S ≤ clusteringWCSS K coords S μ := by
  rw [clusterFamilyWithinss_def, clusteringWCSS_def, clusteringWCSS_def]
  have hfun : (fun k ↦ clusterCentroid coords (S k)) =
      (fun k ↦ (S k).centroid ℝ (fun i ↦ coords i.succ)) := by
    funext k; exact clusterCentroid_def coords (S k)
  rw [hfun]
  exact partitionWCSS_centroid_le Finset.univ S (fun i ↦ coords i.succ) μ

/-- Unconstrained `K`-cluster partition feasibility, bridged to
`ProbabilityTheory.IsClusterPartition`. -/
def IsClusteringFeasible (n K : ℕ) (S : Fin K → Finset (Fin n)) : Prop :=
  IsClusterPartition (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin K)) S

lemma isClusteringFeasible_def (n K : ℕ) (S : Fin K → Finset (Fin n)) :
    IsClusteringFeasible n K S =
      IsClusterPartition (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin K)) S := by
  unfold IsClusteringFeasible; exact Eq.refl _

@[simp, grind =]
lemma isClusteringFeasible_iff (n K : ℕ) (S : Fin K → Finset (Fin n)) :
    IsClusteringFeasible n K S ↔
      (Finset.univ : Finset (Fin K)).biUnion S = Finset.univ ∧
        (((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint S) := by
  rw [isClusteringFeasible_def]
  exact isClusterPartition_iff Finset.univ Finset.univ S

/-- Constrained Centroid-Based Clustering ($\mathcal{CCBC}$) feasibility: `S` partitions all `n`
customers into `K` pairwise disjoint clusters, each with total demand at most `inst.capacity`. -/
def IsCCBCFeasible (inst : CVRPInstance n) (K : ℕ) (S : Fin K → Finset (Fin n)) : Prop :=
  IsClusteringFeasible n K S ∧ ∀ k : Fin K, clusterDemand inst (S k) ≤ inst.capacity

lemma isCCBCFeasible_def (inst : CVRPInstance n) (K : ℕ) (S : Fin K → Finset (Fin n)) :
    IsCCBCFeasible inst K S =
      (IsClusteringFeasible n K S ∧ ∀ k : Fin K, clusterDemand inst (S k) ≤ inst.capacity) := by
  unfold IsCCBCFeasible; exact Eq.refl _

@[simp, grind =]
lemma isCCBCFeasible_iff (inst : CVRPInstance n) (K : ℕ) (S : Fin K → Finset (Fin n)) :
    IsCCBCFeasible inst K S ↔
      IsClusteringFeasible n K S ∧ ∀ k : Fin K, clusterDemand inst (S k) ≤ inst.capacity := by
  unfold IsCCBCFeasible; exact Iff.rfl

/-- Lower bound $K_0 = \lceil (\sum_{i=1}^n q_i) / Q \rceil \le K$ for any well-posed CCBC
partition `S` of `n` customers into `K` capacity-feasible clusters. -/
theorem minVehicleBound_le_of_isCCBCFeasible {inst : CVRPInstance n} (hwp : IsWellPosed inst)
    {K : ℕ} {S : Fin K → Finset (Fin n)} (hS : IsCCBCFeasible inst K S) :
    minVehicleBound inst ≤ K := by
  rw [isWellPosed_iff] at hwp
  rw [isCCBCFeasible_iff] at hS
  have hpart : IsClusterPartition Finset.univ Finset.univ S := by
    rw [← isClusteringFeasible_def]
    exact hS.1
  have htot : totalDemand inst = ∑ k : Fin K, clusterDemand inst (S k) := by
    rw [totalDemand_def, hpart.sum_biUnion (fun i ↦ inst.demand i.succ)]
    exact Finset.sum_congr rfl fun k _ ↦ (clusterDemand_def inst (S k)).symm
  have hle : totalDemand inst ≤ (K : ℝ) * inst.capacity := by
    calc totalDemand inst = ∑ k : Fin K, clusterDemand inst (S k) := htot
      _ ≤ ∑ _k : Fin K, inst.capacity := Finset.sum_le_sum fun k _ ↦ hS.2 k
      _ = (K : ℝ) * inst.capacity := by simp
  rw [minVehicleBound_def, Nat.ceil_le]
  exact (div_le_iff₀ hwp.2.2.1).mpr hle

end ClusterDefinitions

/-! ### Set-Partitioning Formulation of Clustering -/

section SPPClustering

variable {n : ℕ}

/-- Linear set-partitioning clustering objective
$\sum_{T \in C} (\sum_{i \in T} d(c_i, \mu_T)) y_T$. -/
noncomputable def sppClusteringObj (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (C : Finset (Finset (Fin n))) (μ : Finset (Fin n) → EuclideanSpace ℝ (Fin 2))
    (y : Finset (Fin n) → ℝ) : ℝ :=
  ∑ T ∈ C, (∑ i ∈ T, dist (coords i.succ) (μ T)) * y T

lemma sppClusteringObj_def (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (C : Finset (Finset (Fin n))) (μ : Finset (Fin n) → EuclideanSpace ℝ (Fin 2))
    (y : Finset (Fin n) → ℝ) :
    sppClusteringObj coords C μ y =
      ∑ T ∈ C, (∑ i ∈ T, dist (coords i.succ) (μ T)) * y T := by
  unfold sppClusteringObj; exact Eq.refl _

/-- Feasibility predicate for the set-partitioning clustering formulation: exact coverage of each
customer `i`, exactly `K` selected clusters, and binary `y T ∈ {0, 1}`. -/
def IsSPPClusteringFeasible (n K : ℕ) (C : Finset (Finset (Fin n)))
    (y : Finset (Fin n) → ℝ) : Prop :=
  (∀ i : Fin n, ∑ T ∈ C.filter (fun T ↦ i ∈ T), y T = 1) ∧
  (∑ T ∈ C, y T = (K : ℝ)) ∧
  (∀ T ∈ C, y T = 0 ∨ y T = 1)

lemma isSPPClusteringFeasible_def (n K : ℕ) (C : Finset (Finset (Fin n)))
    (y : Finset (Fin n) → ℝ) :
    IsSPPClusteringFeasible n K C y =
      ((∀ i : Fin n, ∑ T ∈ C.filter (fun T ↦ i ∈ T), y T = 1) ∧
      (∑ T ∈ C, y T = (K : ℝ)) ∧
      (∀ T ∈ C, y T = 0 ∨ y T = 1)) := by
  unfold IsSPPClusteringFeasible; exact Eq.refl _

lemma isSPPClusteringFeasible_iff (n K : ℕ) (C : Finset (Finset (Fin n)))
    (y : Finset (Fin n) → ℝ) :
    IsSPPClusteringFeasible n K C y ↔
      (∀ i : Fin n, ∑ T ∈ C.filter (fun T ↦ i ∈ T), y T = 1) ∧
      (∑ T ∈ C, y T = (K : ℝ)) ∧
      (∀ T ∈ C, y T = 0 ∨ y T = 1) := by
  unfold IsSPPClusteringFeasible; exact Iff.rfl

/-- Every `K`-cluster partition `S` with nonempty clusters and centers `μ` induces a feasible
solution `(C, μC, y)` of the set-partitioning clustering formulation with identical linear
objective value. -/
theorem exists_isSPPClusteringFeasible_of_isClusteringFeasible
    {K : ℕ} (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    {S : Fin K → Finset (Fin n)} (hS : IsClusteringFeasible n K S)
    (hS_ne : ∀ k : Fin K, (S k).Nonempty)
    (μ : Fin K → EuclideanSpace ℝ (Fin 2)) :
    ∃ (C : Finset (Finset (Fin n))) (μC : Finset (Fin n) → EuclideanSpace ℝ (Fin 2))
      (y : Finset (Fin n) → ℝ),
      IsSPPClusteringFeasible n K C y ∧
      sppClusteringObj coords C μC y = clusteringLinearObj K coords S μ := by
  classical
  have hSpart : IsClusterPartition Finset.univ Finset.univ S := by
    rwa [← isClusteringFeasible_def]
  have hSinj : Function.Injective S := by
    intro a b hab
    by_contra hne
    have hdisj := hSpart.disjoint (Finset.mem_univ a) (Finset.mem_univ b) hne
    obtain ⟨i, hi⟩ := hS_ne a
    exact Finset.disjoint_left.mp hdisj hi (hab ▸ hi)
  let C : Finset (Finset (Fin n)) := Finset.univ.image S
  let μC : Finset (Fin n) → EuclideanSpace ℝ (Fin 2) := fun T ↦
    if h : ∃ k : Fin K, S k = T then μ h.choose else 0
  let y : Finset (Fin n) → ℝ := fun T ↦ if T ∈ C then 1 else 0
  have hμC : ∀ k : Fin K, μC (S k) = μ k := fun k ↦ by
    have hex : ∃ k' : Fin K, S k' = S k := ⟨k, rfl⟩
    simp only [μC, dite_eq_left hex]
    congr 1
    exact hSinj hex.choose_spec
  refine ⟨C, μC, y, ?_, ?_⟩
  · rw [isSPPClusteringFeasible_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨k, ⟨_, hik⟩, huniq⟩ := hSpart.existsUnique_mem_of_mem (Finset.mem_univ i)
      have hfilt : C.filter (fun T ↦ i ∈ T) = {S k} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton, C]
        constructor
        · rintro ⟨⟨k', rfl⟩, hik'⟩
          exact congrArg S (huniq k' ⟨Finset.mem_univ _, hik'⟩)
        · rintro rfl
          exact ⟨⟨k, rfl⟩, hik⟩
      rw [hfilt, Finset.sum_singleton]
      simp [y, C]
    · calc ∑ T ∈ C, y T = ∑ T ∈ C, (1 : ℝ) :=
            Finset.sum_congr rfl fun T hT ↦ ite_eq_left hT
        _ = (C.card : ℝ) := by simp
        _ = (K : ℝ) := by
            rw [Finset.card_image_of_injective _ hSinj, Finset.card_fin]
    · intro T hT
      right; exact ite_eq_left hT
  · rw [sppClusteringObj_def, clusteringLinearObj_def]
    calc ∑ T ∈ C, (∑ i ∈ T, dist (coords i.succ) (μC T)) * y T
        = ∑ T ∈ Finset.univ.image S, ∑ i ∈ T, dist (coords i.succ) (μC T) := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hy1 : y T = 1 := ite_eq_left hT
          rw [hy1, mul_one]
      _ = ∑ k : Fin K, ∑ i ∈ S k, dist (coords i.succ) (μC (S k)) :=
          Finset.sum_image fun a _ b _ hab ↦ hSinj hab
      _ = ∑ k : Fin K, ∑ i ∈ S k, dist (coords i.succ) (μ k) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hμC k]

/-- Conversely, every solution `(C, y)` of the set-partitioning clustering problem induces a
partition `IsClusteringFeasible n K S` of all `n` customers with equal linear objective value. -/
theorem exists_isClusteringFeasible_of_isSPPClusteringFeasible
    {K : ℕ} (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    {C : Finset (Finset (Fin n))} (μC : Finset (Fin n) → EuclideanSpace ℝ (Fin 2))
    {y : Finset (Fin n) → ℝ} (hy : IsSPPClusteringFeasible n K C y) :
    ∃ (S : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ (Fin 2)),
      IsClusteringFeasible n K S ∧
      clusteringLinearObj K coords S μ = sppClusteringObj coords C μC y := by
  classical
  rw [isSPPClusteringFeasible_iff] at hy
  rcases hy with ⟨hcov, hcnt, hbin⟩
  let sel : Finset (Finset (Fin n)) := C.filter fun T ↦ y T = 1
  have hsel_card : sel.card = K := by
    have hsum_sel : (sel.card : ℝ) = ∑ T ∈ C, y T := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rcases hbin T hT with h0 | h1
      · simp [h0]
      · simp [h1]
    exact_mod_cast (hsum_sel.trans hcnt)
  let e : Fin K ≃ sel := (Fintype.equivFinOfCardEq (by simp [hsel_card])).symm
  let S : Fin K → Finset (Fin n) := fun k ↦ (e k).1
  let μ : Fin K → EuclideanSpace ℝ (Fin 2) := fun k ↦ μC (S k)
  have he_mem : ∀ k : Fin K, S k ∈ sel := fun k ↦ (e k).2
  have hmem_sel : ∀ T ∈ sel, ∃ k : Fin K, S k = T := fun T hT ↦
    ⟨e.symm ⟨T, hT⟩, by simp [S]⟩
  have hS_inj : Function.Injective S := fun a b hab ↦
    e.injective (Subtype.ext hab)
  have hcov_sel : ∀ i : Fin n, (sel.filter fun T ↦ i ∈ T).card = 1 := by
    intro i
    have hfilt_eq : C.filter (fun T ↦ i ∈ T ∧ y T = 1) = sel.filter (fun T ↦ i ∈ T) := by
      ext T; simp only [Finset.mem_filter, sel]; tauto
    have hsum1 : ((sel.filter fun T ↦ i ∈ T).card : ℝ) =
        ∑ T ∈ C.filter (fun T ↦ i ∈ T), y T := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← hfilt_eq]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      by_cases hiT : i ∈ T
      · rcases hbin T hT with h0 | h1
        · simp [hiT, h0]
        · simp [hiT, h1]
      · simp [hiT]
    exact_mod_cast (hsum1.trans (hcov i))
  refine ⟨S, μ, ?_, ?_⟩
  · rw [isClusteringFeasible_iff]
    refine ⟨Finset.ext fun i ↦ ?_, fun a _ b _ hab ↦ ?_⟩
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      have hcard1 := hcov_sel i
      obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < (sel.filter fun T ↦ i ∈ T).card)
      rcases Finset.mem_filter.mp hT with ⟨hTsel, hiT⟩
      obtain ⟨k, rfl⟩ := hmem_sel T hTsel
      exact ⟨k, hiT⟩
    · dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hia hib
      have hcard1 := hcov_sel i
      have htwo : {S a, S b} ⊆ sel.filter (fun T ↦ i ∈ T) := by
        intro T hT
        rcases Finset.mem_insert.mp hT with rfl | hT'
        · exact Finset.mem_filter.mpr ⟨he_mem a, hia⟩
        · rw [Finset.mem_singleton.mp hT']
          exact Finset.mem_filter.mpr ⟨he_mem b, hib⟩
      have h2le := Finset.card_le_card htwo
      rw [Finset.card_pair (hS_inj.ne hab)] at h2le
      omega
  · rw [clusteringLinearObj_def, sppClusteringObj_def]
    calc ∑ k : Fin K, ∑ i ∈ S k, dist (coords i.succ) (μ k)
        = ∑ T ∈ sel, ∑ i ∈ T, dist (coords i.succ) (μC T) := by
          refine Finset.sum_bij (fun k _ ↦ S k) (fun k _ ↦ he_mem k)
            (fun a _ b _ hab ↦ hS_inj hab)
            (fun T hT ↦ let ⟨k, hk⟩ := hmem_sel T hT; ⟨k, Finset.mem_univ k, hk⟩)
            (fun k _ ↦ rfl)
      _ = ∑ T ∈ C, (∑ i ∈ T, dist (coords i.succ) (μC T)) * y T := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          rcases hbin T hT with h0 | h1
          · simp [h0]
          · simp [h1]

end SPPClustering

/-! ### Customized Assignment Metric and Geometric-Median vs. Centroid Counterexample -/

section AssignmentAndCounterexample

/-- Customized customer assignment metric $\mathcal{AM}(c_i, S_k) = q_i / d(c_i, \mu_k)$. -/
noncomputable def assignmentMetric (q : ℝ) (c μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q / dist c μ

lemma assignmentMetric_def (q : ℝ) (c μ : EuclideanSpace ℝ (Fin 2)) :
    assignmentMetric q c μ = q / dist c μ := by
  unfold assignmentMetric; exact Eq.refl _

lemma assignmentMetric_pos {q : ℝ} {c μ : EuclideanSpace ℝ (Fin 2)}
    (hq : 0 < q) (hne : c ≠ μ) : 0 < assignmentMetric q c μ := by
  rw [assignmentMetric_def]
  exact div_pos hq (dist_pos.mpr hne)

/-- Among two equal-demand customers with positive demand and strictly positive distance to a
center, the strictly closer customer has the strictly larger `assignmentMetric`. -/
lemma assignmentMetric_lt_of_dist_lt {q : ℝ} {c₁ c₂ μ : EuclideanSpace ℝ (Fin 2)}
    (hq : 0 < q) (hc₂ : c₂ ≠ μ) (hd : dist c₂ μ < dist c₁ μ) :
    assignmentMetric q c₁ μ < assignmentMetric q c₂ μ := by
  rw [assignmentMetric_def, assignmentMetric_def]
  exact div_lt_div_of_pos_left hq (dist_pos.mpr hc₂) hd

/-- Among two equidistant customers strictly away from a center, the customer with strictly higher
demand has the strictly larger `assignmentMetric`. -/
lemma assignmentMetric_lt_of_demand_lt {q₁ q₂ : ℝ} {c₁ c₂ μ : EuclideanSpace ℝ (Fin 2)}
    (hc : c₁ ≠ μ) (hd : dist c₁ μ = dist c₂ μ) (hq : q₁ < q₂) :
    assignmentMetric q₁ c₁ μ < assignmentMetric q₂ c₂ μ := by
  rw [assignmentMetric_def, assignmentMetric_def, hd]
  exact div_lt_div_of_pos_right hq (hd ▸ dist_pos.mpr hc)

/-- Collinear 3-point separation between the linear Euclidean distance sum and the arithmetic
centroid: on $(0, 0), (1, 0), (8, 0)$, the arithmetic centroid is $(3, 0)$ with linear distance
sum `10`, whereas the geometric median $(1, 0)$ achieves `8 < 10`; conversely, the arithmetic
centroid achieves strictly smaller squared *withinss* (`38 < 50`). -/
theorem exists_collinear_geometricMedian_ne_centroid :
    ∃ (coords : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      let S : Fin 1 → Finset (Fin 3) := fun _ ↦ Finset.univ
      let μCent := fun _ : Fin 1 ↦ clusterCentroid coords Finset.univ
      let μMed := fun _ : Fin 1 ↦ coords 2
      xCoord (μCent 0) = 3 ∧ yCoord (μCent 0) = 0 ∧
      clusteringLinearObj 1 coords S μMed < clusteringLinearObj 1 coords S μCent ∧
      clusteringWCSS 1 coords S μCent < clusteringWCSS 1 coords S μMed := by
  let coords : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![mkPoint 0 0, mkPoint 0 0, mkPoint 1 0, mkPoint 8 0]
  have hcx : xCoord (clusterCentroid coords (Finset.univ : Finset (Fin 3))) = 3 := by
    rw [clusterCentroid_xCoord Finset.univ_nonempty, Fin.sum_univ_three]
    norm_num [coords, Fin.succ]
  have hcy : yCoord (clusterCentroid coords (Finset.univ : Finset (Fin 3))) = 0 := by
    rw [clusterCentroid_yCoord Finset.univ_nonempty, Fin.sum_univ_three]
    norm_num [coords, Fin.succ]
  have hc_eq : clusterCentroid coords (Finset.univ : Finset (Fin 3)) = mkPoint 3 0 := by
    rw [eq_iff_xCoord_yCoord]
    simp [hcx, hcy]
  refine ⟨coords, hcx, hcy, ?_, ?_⟩
  · rw [clusteringLinearObj_def, clusteringLinearObj_def]
    simp only [Fin.sum_univ_one, Fin.sum_univ_three, hc_eq]
    have h0 : coords 1 = mkPoint 0 0 := rfl
    have h1 : coords 2 = mkPoint 1 0 := rfl
    have h2 : coords 3 = mkPoint 8 0 := rfl
    change dist (coords 1) (coords 2) + dist (coords 2) (coords 2) +
        dist (coords 3) (coords 2) <
      dist (coords 1) (mkPoint 3 0) + dist (coords 2) (mkPoint 3 0) +
        dist (coords 3) (mkPoint 3 0)
    rw [h0, h1, h2]
    simp only [dist_mkPoint]
    norm_num [show (8 : ℝ) - 1 = 7 by norm_num, show (8 : ℝ) - 3 = 5 by norm_num,
      show (0 : ℝ) - 1 = -1 by norm_num, show (0 : ℝ) - 3 = -3 by norm_num,
      show (1 : ℝ) - 3 = -2 by norm_num]
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · simp only [clusteringWCSS_eq_sum, Fin.sum_univ_one, Fin.sum_univ_three, hc_eq]
    have h0 : coords 1 = mkPoint 0 0 := rfl
    have h1 : coords 2 = mkPoint 1 0 := rfl
    have h2 : coords 3 = mkPoint 8 0 := rfl
    change dist (coords 1) (mkPoint 3 0) ^ 2 + dist (coords 2) (mkPoint 3 0) ^ 2 +
        dist (coords 3) (mkPoint 3 0) ^ 2 <
      dist (coords 1) (coords 2) ^ 2 + dist (coords 2) (coords 2) ^ 2 +
        dist (coords 3) (coords 2) ^ 2
    rw [h0, h1, h2]
    simp only [dist_sq_eq_sq_add_sq, xCoord_mkPoint, yCoord_mkPoint]
    norm_num

end AssignmentAndCounterexample

/-! ### Illustrative Instance `I*` -/

section IStarExample

/-- Instance $I^*$ with depot $(1, 1)$ (`q₀ = 0`), four customers $(2, 3)$ (`q₁ = 6`),
$(3, 3)$ (`q₂ = 1`), $(2, 5)$ (`q₃ = 1`), $(1, 7)$ (`q₄ = 8`), capacity $Q = 10$, and fleet size
$M = 2$. -/
noncomputable def iStarInstance : CVRPInstance 4 where
  coords := ![mkPoint 1 1, mkPoint 2 3, mkPoint 3 3, mkPoint 2 5, mkPoint 1 7]
  demand := ![0, 6, 1, 1, 8]
  capacity := 10
  numVehicles := 2

lemma iStarInstance_coords_eq :
    iStarInstance.coords = ![mkPoint 1 1, mkPoint 2 3, mkPoint 3 3, mkPoint 2 5, mkPoint 1 7] := by
  unfold iStarInstance; exact Eq.refl _

lemma iStarInstance_demand_eq :
    iStarInstance.demand = ![0, 6, 1, 1, 8] := by
  unfold iStarInstance; exact Eq.refl _

lemma iStarInstance_capacity_eq : iStarInstance.capacity = 10 := by
  unfold iStarInstance; exact Eq.refl _

lemma iStarInstance_numVehicles_eq : iStarInstance.numVehicles = 2 := by
  unfold iStarInstance; exact Eq.refl _

lemma iStarInstance_isWellPosed : IsWellPosed iStarInstance := by
  rw [isWellPosed_iff, iStarInstance_demand_eq, iStarInstance_capacity_eq]
  refine ⟨by simp, fun i ↦ ?_, by norm_num, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num

/-- The CCBC partition `Sᶜ = ({c₁, c₂}, {c₃, c₄})` for instance $I^*$, with cluster demands
`7 ≤ 10` and `9 ≤ 10`. -/
def iStarCCBCClusters : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}

@[simp]
lemma iStarCCBCClusters_zero : iStarCCBCClusters 0 = ({0, 1} : Finset (Fin 4)) := by
  simp [iStarCCBCClusters]

@[simp]
lemma iStarCCBCClusters_one : iStarCCBCClusters 1 = ({2, 3} : Finset (Fin 4)) := by
  simp [iStarCCBCClusters]

/-- The CVRP-optimal partition `Sᵛ = ({c₁}, {c₂, c₃, c₄})` for instance $I^*$, with cluster
demands `6 ≤ 10` and `10 ≤ 10`. -/
def iStarCVRPClusters : Fin 2 → Finset (Fin 4)
  | 0 => {0}
  | 1 => {1, 2, 3}

@[simp]
lemma iStarCVRPClusters_zero : iStarCVRPClusters 0 = ({0} : Finset (Fin 4)) := by
  simp [iStarCVRPClusters]

@[simp]
lemma iStarCVRPClusters_one : iStarCVRPClusters 1 = ({1, 2, 3} : Finset (Fin 4)) := by
  simp [iStarCVRPClusters]

lemma iStarCCBCClusters_isCCBCFeasible : IsCCBCFeasible iStarInstance 2 iStarCCBCClusters := by
  rw [isCCBCFeasible_iff, isClusteringFeasible_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i; fin_cases i <;> decide
  · intro a _ b _ hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  · intro k
    rw [clusterDemand_def, iStarInstance_demand_eq, iStarInstance_capacity_eq]
    fin_cases k <;> simp [iStarCCBCClusters_zero, iStarCCBCClusters_one] <;> norm_num

lemma iStarCVRPClusters_isCCBCFeasible : IsCCBCFeasible iStarInstance 2 iStarCVRPClusters := by
  rw [isCCBCFeasible_iff, isClusteringFeasible_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i; fin_cases i <;> decide
  · intro a _ b _ hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  · intro k
    rw [clusterDemand_def, iStarInstance_demand_eq, iStarInstance_capacity_eq]
    fin_cases k
    · simp only [Fin.zero_eta, iStarCVRPClusters_zero, Finset.sum_singleton]; norm_num
    · simp only [Fin.mk_one, iStarCVRPClusters_one,
        Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      norm_num

/-- Arithmetic centroids of `iStarCCBCClusters`: $\mu_0^c = (5/2, 3)$ and
$\mu_1^c = (3/2, 6)$, with squared `withinss` equal to `3`. -/
theorem iStarCCBCClusters_centroids_and_withinss :
    xCoord (clusterCentroid iStarInstance.coords (iStarCCBCClusters 0)) = 5 / 2 ∧
    yCoord (clusterCentroid iStarInstance.coords (iStarCCBCClusters 0)) = 3 ∧
    xCoord (clusterCentroid iStarInstance.coords (iStarCCBCClusters 1)) = 3 / 2 ∧
    yCoord (clusterCentroid iStarInstance.coords (iStarCCBCClusters 1)) = 6 ∧
    clusterFamilyWithinss 2 iStarInstance.coords iStarCCBCClusters = 3 := by
  have hne0 : (iStarCCBCClusters 0).Nonempty := by simp
  have hne1 : (iStarCCBCClusters 1).Nonempty := by simp
  have hx0 : xCoord (clusterCentroid iStarInstance.coords (iStarCCBCClusters 0)) = 5 / 2 := by
    rw [clusterCentroid_xCoord hne0, iStarCCBCClusters_zero, iStarInstance_coords_eq,
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.card_pair (by decide : (0 : Fin 4) ≠ 1)]
    norm_num [Fin.succ]
  have hy0 : yCoord (clusterCentroid iStarInstance.coords (iStarCCBCClusters 0)) = 3 := by
    rw [clusterCentroid_yCoord hne0, iStarCCBCClusters_zero, iStarInstance_coords_eq,
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.card_pair (by decide : (0 : Fin 4) ≠ 1)]
    norm_num [Fin.succ]
  have hx1 : xCoord (clusterCentroid iStarInstance.coords (iStarCCBCClusters 1)) = 3 / 2 := by
    rw [clusterCentroid_xCoord hne1, iStarCCBCClusters_one, iStarInstance_coords_eq,
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.card_pair (by decide : (2 : Fin 4) ≠ 3)]
    norm_num [Fin.succ]
  have hy1 : yCoord (clusterCentroid iStarInstance.coords (iStarCCBCClusters 1)) = 6 := by
    rw [clusterCentroid_yCoord hne1, iStarCCBCClusters_one, iStarInstance_coords_eq,
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.card_pair (by decide : (2 : Fin 4) ≠ 3)]
    norm_num [Fin.succ]
  have h0eq : clusterCentroid iStarInstance.coords (iStarCCBCClusters 0) = mkPoint (5 / 2) 3 := by
    rw [eq_iff_xCoord_yCoord, xCoord_mkPoint, yCoord_mkPoint]; exact ⟨hx0, hy0⟩
  have h1eq : clusterCentroid iStarInstance.coords (iStarCCBCClusters 1) = mkPoint (3 / 2) 6 := by
    rw [eq_iff_xCoord_yCoord, xCoord_mkPoint, yCoord_mkPoint]; exact ⟨hx1, hy1⟩
  refine ⟨hx0, hy0, hx1, hy1, ?_⟩
  rw [clusterFamilyWithinss_def, clusteringWCSS_eq_sum, Fin.sum_univ_two, h0eq, h1eq,
    iStarCCBCClusters_zero, iStarCCBCClusters_one,
    Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), iStarInstance_coords_eq]
  simp only [dist_sq_eq_sq_add_sq, Fin.succ]
  norm_num

/-- Arithmetic centroids of `iStarCVRPClusters`: $\mu_0^v = (2, 3)$ and
$\mu_1^v = (2, 5)$, with squared `withinss` equal to `10`. -/
theorem iStarCVRPClusters_centroids_and_withinss :
    xCoord (clusterCentroid iStarInstance.coords (iStarCVRPClusters 0)) = 2 ∧
    yCoord (clusterCentroid iStarInstance.coords (iStarCVRPClusters 0)) = 3 ∧
    xCoord (clusterCentroid iStarInstance.coords (iStarCVRPClusters 1)) = 2 ∧
    yCoord (clusterCentroid iStarInstance.coords (iStarCVRPClusters 1)) = 5 ∧
    clusterFamilyWithinss 2 iStarInstance.coords iStarCVRPClusters = 10 := by
  have hne0 : (iStarCVRPClusters 0).Nonempty := by simp
  have hne1 : (iStarCVRPClusters 1).Nonempty := by simp
  have hx0 : xCoord (clusterCentroid iStarInstance.coords (iStarCVRPClusters 0)) = 2 := by
    rw [clusterCentroid_xCoord hne0, iStarCVRPClusters_zero, iStarInstance_coords_eq]
    norm_num [Fin.succ]
  have hy0 : yCoord (clusterCentroid iStarInstance.coords (iStarCVRPClusters 0)) = 3 := by
    rw [clusterCentroid_yCoord hne0, iStarCVRPClusters_zero, iStarInstance_coords_eq]
    norm_num [Fin.succ]
  have hx1 : xCoord (clusterCentroid iStarInstance.coords (iStarCVRPClusters 1)) = 2 := by
    rw [clusterCentroid_xCoord hne1, iStarCVRPClusters_one, iStarInstance_coords_eq,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
    norm_num [Fin.succ]
  have hy1 : yCoord (clusterCentroid iStarInstance.coords (iStarCVRPClusters 1)) = 5 := by
    rw [clusterCentroid_yCoord hne1, iStarCVRPClusters_one, iStarInstance_coords_eq,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
    norm_num [Fin.succ]
  have h0eq : clusterCentroid iStarInstance.coords (iStarCVRPClusters 0) = mkPoint 2 3 := by
    rw [eq_iff_xCoord_yCoord, xCoord_mkPoint, yCoord_mkPoint]; exact ⟨hx0, hy0⟩
  have h1eq : clusterCentroid iStarInstance.coords (iStarCVRPClusters 1) = mkPoint 2 5 := by
    rw [eq_iff_xCoord_yCoord, xCoord_mkPoint, yCoord_mkPoint]; exact ⟨hx1, hy1⟩
  refine ⟨hx0, hy0, hx1, hy1, ?_⟩
  rw [clusterFamilyWithinss_def, clusteringWCSS_eq_sum, Fin.sum_univ_two, h0eq, h1eq,
    iStarCVRPClusters_zero, iStarCVRPClusters_one, Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), iStarInstance_coords_eq]
  simp only [dist_sq_eq_sq_add_sq, Fin.succ]
  norm_num

/-- On instance $I^*$, the CCBC-optimal partition `([c₁, c₂], [c₃, c₄])` yields a strictly higher
total Euclidean routing cost than the CVRP-optimal partition `([c₁], [c₂, c₃, c₄])`. -/
theorem iStar_cvrp_routes_strictly_cheaper_than_ccbc_routes :
    let rC0 : Route 4 := ⟨[0, 1]⟩
    let rC1 : Route 4 := ⟨[2, 3]⟩
    let rV0 : Route 4 := ⟨[0]⟩
    let rV1 : Route 4 := ⟨[1, 2, 3]⟩
    rC0.IsValid ∧ rC1.IsValid ∧ rV0.IsValid ∧ rV1.IsValid ∧
    IsCapFeasibleRoute iStarInstance rC0 ∧ IsCapFeasibleRoute iStarInstance rC1 ∧
    IsCapFeasibleRoute iStarInstance rV0 ∧ IsCapFeasibleRoute iStarInstance rV1 ∧
    routeCost iStarInstance rV0 + routeCost iStarInstance rV1 <
      routeCost iStarInstance rC0 + routeCost iStarInstance rC1 := by
  refine ⟨(Route.isValid_iff _).mpr ⟨by decide, by decide⟩,
    (Route.isValid_iff _).mpr ⟨by decide, by decide⟩,
    (Route.isValid_iff _).mpr ⟨by decide, by decide⟩,
    (Route.isValid_iff _).mpr ⟨by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCapFeasibleRoute_iff, routeDemand_def, iStarInstance_demand_eq,
      iStarInstance_capacity_eq]
    norm_num
  · rw [isCapFeasibleRoute_iff, routeDemand_def, iStarInstance_demand_eq,
      iStarInstance_capacity_eq]
    norm_num
  · rw [isCapFeasibleRoute_iff, routeDemand_def, iStarInstance_demand_eq,
      iStarInstance_capacity_eq]
    norm_num
  · rw [isCapFeasibleRoute_iff, routeDemand_def, iStarInstance_demand_eq,
      iStarInstance_capacity_eq]
    norm_num
  · simp only [routeCost_def, Route.toFullWalk_def, iStarInstance_coords_eq, List.map,
      List.cons_append, List.nil_append, walkListCost_cons_cons, walkListCost_singleton, Fin.succ]
    norm_num [show Real.sqrt 5 * 2 = 2 * Real.sqrt 5 by ring]
    have hsqrt5_lb : (2.23 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt5_ub : Real.sqrt 5 < 2.24 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrt17_lb : (4.12 : ℝ) < Real.sqrt 17 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt37_lb : (6.08 : ℝ) < Real.sqrt 37 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt8_ub : Real.sqrt 8 < 2.83 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

end IStarExample

end Papers.arxiv_2403_14013
