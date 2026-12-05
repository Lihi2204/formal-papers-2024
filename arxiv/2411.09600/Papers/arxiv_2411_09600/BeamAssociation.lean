module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Zhang, Ye Hu, Minchae Jung,
   "Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern and
   Interference Control", arXiv:2411.09600 (v1), https://arxiv.org/abs/2411.09600v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases

/-!
# Beam-UT Association, Latency-Weighted $K$-Means Clustering, and Proportional Power Allocation

Formalization under standard Lean axioms of the beam-UT association and transmit-power
allocation framework from Qianqian Zhang, Ye Hu, and Minchae Jung, *Latency Optimization in LEO
Satellite Communications with Hybrid Beam Pattern and Interference Control* (`arXiv:2411.09600v1`).

## Main declarations

- `Papers.arxiv_2411_09600.IsSingleUtPerBeam`, `Papers.arxiv_2411_09600.servedUts`,
  `Papers.arxiv_2411_09600.assocIndicator`: binary beam-UT association predicates and served
  terminal sets.
- `Papers.arxiv_2411_09600.card_beamUtPairs_le`, `Papers.arxiv_2411_09600.card_servedUts_le`,
  `Papers.arxiv_2411_09600.card_servedUts_eq_of_injective`: cardinality bounds and exact
  served-terminal counts under single-UT-per-beam constraints and injective associations.
- `Papers.arxiv_2411_09600.weightedClusterWCSS`, `Papers.arxiv_2411_09600.weightedCentroid`,
  `Papers.arxiv_2411_09600.sum_weight_smul_sub_weightedCentroid`,
  `Papers.arxiv_2411_09600.weightedClusterWCSS_eq_centroid_add`,
  `Papers.arxiv_2411_09600.weightedClusterWCSS_centroid_le`,
  `Papers.arxiv_2411_09600.weightedClusterWCSS_eq_centroid_iff`: latency-weighted within-cluster
  sum of squared distances in $\mathbb{R}^3$, weighted centroid, Pythagorean centroid identity,
  and unique weighted centroid optimality.
- `Papers.arxiv_2411_09600.weightedPartitionWCSS`,
  `Papers.arxiv_2411_09600.weightedPartitionWCSS_voronoiCluster_le`,
  `Papers.arxiv_2411_09600.weightedPartitionWCSS_centroid_le`,
  `Papers.arxiv_2411_09600.weightedPartitionWCSS_lloydStep_le`: partition objective, Voronoi
  reassignment optimality, and one-step weighted Lloyd descent built on
  `ProbabilityTheory.IsClusterPartition` and `ProbabilityTheory.voronoiCluster`.
- `Papers.arxiv_2411_09600.selectHighestLatencyUt`,
  `Papers.arxiv_2411_09600.selectHighestLatencyUt_mem`,
  `Papers.arxiv_2411_09600.le_latency_selectHighestLatencyUt`,
  `Papers.arxiv_2411_09600.injective_selectHighestLatencyUt_of_pairwiseDisjoint`: highest-latency
  cluster representative selection and injectivity across disjoint nonempty clusters.
- `Papers.arxiv_2411_09600.proportionalBeamPower`,
  `Papers.arxiv_2411_09600.proportionalBeamPower_nonneg`,
  `Papers.arxiv_2411_09600.sum_proportionalBeamPower_le`,
  `Papers.arxiv_2411_09600.sum_proportionalBeamPower_eq`,
  `Papers.arxiv_2411_09600.proportionalBeamPower_mono_queue`: queue-proportional spot-beam power
  allocation, budget feasibility, budget saturation, and queue monotonicity.

## Source correspondence

From `LEO_satellite_multi-beam.tex` (`arXiv:2411.09600v1`):

- Binary beam-UT indicator and per-beam capacity constraint: `IsSingleUtPerBeam`,
  `card_beamUtPairs_le`, `card_servedUts_le`,
  `card_servedUts_eq_of_injective`.
- Latency-weighted $K$-means clustering over 3D Earth-Centered Inertial (ECI) UT locations:
  `weightedClusterWCSS`, `weightedCentroid`, `weightedClusterWCSS_eq_centroid_add`,
  `weightedClusterWCSS_centroid_le`, `weightedClusterWCSS_eq_centroid_iff`,
  `weightedPartitionWCSS`, `weightedPartitionWCSS_voronoiCluster_le`,
  `weightedPartitionWCSS_centroid_le`, `weightedPartitionWCSS_lloydStep_le`.
- Cluster receiver selection by maximum waiting latency: `selectHighestLatencyUt`,
  `selectHighestLatencyUt_mem`, `le_latency_selectHighestLatencyUt`,
  `injective_selectHighestLatencyUt_of_pairwiseDisjoint`.
- Queue-proportional spot-beam power allocation: `proportionalBeamPower`,
  `proportionalBeamPower_nonneg`,
  `sum_proportionalBeamPower_le`, `sum_proportionalBeamPower_eq`,
  `proportionalBeamPower_mono_queue`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_09600

open scoped RealInnerProductSpace

section BeamUtAssociation

/-- Single-UT-per-beam association constraint: each spot beam `b` is assigned to at most one
ground user terminal (UT) under the binary indicator `c`. -/
def IsSingleUtPerBeam {U B : ℕ} (c : Fin U → Fin B → Bool) : Prop :=
  ∀ b : Fin B, (Finset.univ.filter fun u ↦ c u b = true).card ≤ 1

/-- Unfolding lemma for `IsSingleUtPerBeam`. -/
lemma isSingleUtPerBeam_def {U B : ℕ} (c : Fin U → Fin B → Bool) :
    IsSingleUtPerBeam c = (∀ b : Fin B, (Finset.univ.filter fun u ↦ c u b = true).card ≤ 1) :=
  rfl

/-- Characterization of `IsSingleUtPerBeam`. -/
@[simp, grind =]
lemma isSingleUtPerBeam_iff {U B : ℕ} (c : Fin U → Fin B → Bool) :
    IsSingleUtPerBeam c ↔ ∀ b : Fin B, (Finset.univ.filter fun u ↦ c u b = true).card ≤ 1 :=
  Iff.rfl

/-- Set of ground UTs assigned to at least one spot beam under binary indicator `c`. -/
def servedUts {U B : ℕ} (c : Fin U → Fin B → Bool) : Finset (Fin U) :=
  Finset.univ.filter fun u ↦ ∃ b : Fin B, c u b = true

/-- Unfolding lemma for `servedUts`. -/
lemma servedUts_def {U B : ℕ} (c : Fin U → Fin B → Bool) :
    servedUts c = Finset.univ.filter fun u ↦ ∃ b : Fin B, c u b = true :=
  rfl

/-- Pointwise evaluation of `servedUts`. -/
@[simp, grind =]
lemma servedUts_apply {U B : ℕ} (c : Fin U → Fin B → Bool) :
    servedUts c = Finset.univ.filter fun u ↦ ∃ b : Fin B, c u b = true :=
  rfl

/-- Membership characterization for `servedUts`. -/
lemma mem_servedUts_iff {U B : ℕ} (c : Fin U → Fin B → Bool) (u : Fin U) :
    u ∈ servedUts c ↔ ∃ b : Fin B, c u b = true := by
  simp [servedUts_apply]

/-- Binary beam-UT association indicator induced by a beam-to-UT map `assoc : Fin B → Fin U`. -/
def assocIndicator {U B : ℕ} (assoc : Fin B → Fin U) (u : Fin U) (b : Fin B) : Bool :=
  decide (assoc b = u)

/-- Unfolding lemma for `assocIndicator`. -/
lemma assocIndicator_def {U B : ℕ} (assoc : Fin B → Fin U) :
    assocIndicator assoc = fun u b ↦ decide (assoc b = u) :=
  rfl

/-- Pointwise evaluation of `assocIndicator`. -/
@[simp, grind =]
lemma assocIndicator_apply {U B : ℕ} (assoc : Fin B → Fin U) (u : Fin U) (b : Fin B) :
    assocIndicator assoc u b = decide (assoc b = u) :=
  rfl

/-- Under the single-UT-per-beam constraint, the total number of active beam-UT pairs is at most
the number of spot beams `B`. -/
theorem card_beamUtPairs_le {U B : ℕ} (c : Fin U → Fin B → Bool)
    (hc : ∀ b : Fin B, (Finset.univ.filter fun u ↦ c u b = true).card ≤ 1) :
    ((Finset.univ : Finset (Fin U × Fin B)).filter fun p ↦ c p.1 p.2 = true).card ≤ B := by
  let P : Finset (Fin U × Fin B) := Finset.univ.filter fun p ↦ c p.1 p.2 = true
  have hinj : Set.InjOn Prod.snd (P : Set (Fin U × Fin B)) := by
    intro p₁ hp₁ p₂ hp₂ hsnd
    simp only [P, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp₁ hp₂
    have hp₂' : c p₂.1 p₁.2 = true := hsnd ▸ hp₂
    have hu₁ : p₁.1 ∈ Finset.univ.filter fun u ↦ c u p₁.2 = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁⟩
    have hu₂ : p₂.1 ∈ Finset.univ.filter fun u ↦ c u p₁.2 = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂'⟩
    exact Prod.ext (Finset.card_le_one.mp (hc p₁.2) p₁.1 hu₁ p₂.1 hu₂) hsnd
  exact (Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
    (Finset.card_fin B)

/-- Under the single-UT-per-beam constraint, the number of distinct served UTs is at most
`min B U`. -/
theorem card_servedUts_le {U B : ℕ} (c : Fin U → Fin B → Bool)
    (hc : ∀ b : Fin B, (Finset.univ.filter fun u ↦ c u b = true).card ≤ 1) :
    (Finset.univ.filter fun u : Fin U ↦ ∃ b : Fin B, c u b = true).card ≤ min B U := by
  classical
  by_cases hB : B = 0
  · subst hB
    simp
  · refine le_min ?_ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin U))
    let S : Finset (Fin U) := Finset.univ.filter fun u ↦ ∃ b : Fin B, c u b = true
    let P : Finset (Fin U × Fin B) := Finset.univ.filter fun p ↦ c p.1 p.2 = true
    let b₀ : Fin B := ⟨0, Nat.pos_of_ne_zero hB⟩
    let g : Fin U → Fin U × Fin B := fun u ↦
      if h : ∃ b : Fin B, c u b = true then (u, Classical.choose h) else (u, b₀)
    have hgmem : ∀ u ∈ S, g u ∈ P := by
      intro u hu
      have hex : ∃ b : Fin B, c u b = true := (Finset.mem_filter.mp hu).2
      dsimp only [g]
      simp only [hex, ↓reduceDIte, P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Classical.choose_spec hex
    have hfst : ∀ u, (g u).1 = u := fun u ↦ by
      dsimp only [g]
      split_ifs <;> rfl
    have hginj : Set.InjOn g (S : Set (Fin U)) := by
      intro u₁ _ u₂ _ hgu
      rw [← hfst u₁, ← hfst u₂, hgu]
    exact (Finset.card_le_card_of_injOn g hgmem hginj).trans (card_beamUtPairs_le c hc)

/-- Any injective beam-to-UT assignment `assoc : Fin B → Fin U` induces a valid
single-UT-per-beam binary indicator that serves `B` distinct UTs, with `B ≤ U`. -/
theorem card_servedUts_eq_of_injective {U B : ℕ} (assoc : Fin B → Fin U)
    (hinj : Function.Injective assoc) :
    (∀ b : Fin B,
      (Finset.univ.filter fun u : Fin U ↦ decide (assoc b = u) = true).card ≤ 1) ∧
      (Finset.univ.filter fun u : Fin U ↦ ∃ b : Fin B, decide (assoc b = u) = true).card = B ∧
      B ≤ U := by
  refine ⟨fun b ↦ ?_, ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun u : Fin U ↦ decide (assoc b = u) = true) = {assoc b} := by
      ext u
      simp [eq_comm]
    rw [hfilt, Finset.card_singleton]
  · have himg :
        (Finset.univ.filter fun u : Fin U ↦ ∃ b : Fin B, decide (assoc b = u) = true) =
          Finset.univ.image assoc := by
      ext u
      simp [eq_comm]
    rw [himg, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  · simpa only [Fintype.card_fin] using Fintype.card_le_of_injective assoc hinj

end BeamUtAssociation

section WeightedKMeans

/-- Latency-weighted within-cluster sum of squared Euclidean distances
$\sum_{u \in \mathrm{cluster}} w_u \|\mathbf{u} - \boldsymbol{\mu}\|^2$ in $\mathbb{R}^3$. -/
noncomputable def weightedClusterWCSS {U : ℕ} (cluster : Finset (Fin U)) (weight : Fin U → ℝ)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3)) (center : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ u ∈ cluster, weight u * ‖loc u - center‖ ^ 2

/-- Unfolding lemma for `weightedClusterWCSS`. -/
lemma weightedClusterWCSS_def {U : ℕ} (cluster : Finset (Fin U)) (weight : Fin U → ℝ)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3)) :
    weightedClusterWCSS cluster weight loc =
      fun center ↦ ∑ u ∈ cluster, weight u * ‖loc u - center‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `weightedClusterWCSS`. -/
@[simp, grind =]
lemma weightedClusterWCSS_apply {U : ℕ} (cluster : Finset (Fin U)) (weight : Fin U → ℝ)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3)) (center : EuclideanSpace ℝ (Fin 3)) :
    weightedClusterWCSS cluster weight loc center =
      ∑ u ∈ cluster, weight u * ‖loc u - center‖ ^ 2 :=
  rfl

/-- On an empty cluster, `weightedClusterWCSS` vanishes. -/
lemma weightedClusterWCSS_empty {U : ℕ} (weight : Fin U → ℝ)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3)) (center : EuclideanSpace ℝ (Fin 3)) :
    weightedClusterWCSS (∅ : Finset (Fin U)) weight loc center = 0 := by
  simp

/-- Nonnegativity of `weightedClusterWCSS` under nonnegative cluster weights. -/
lemma weightedClusterWCSS_nonneg {U : ℕ} (cluster : Finset (Fin U)) (weight : Fin U → ℝ)
    (hw : ∀ u ∈ cluster, 0 ≤ weight u) (loc : Fin U → EuclideanSpace ℝ (Fin 3))
    (center : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ weightedClusterWCSS cluster weight loc center :=
  Finset.sum_nonneg fun u hu ↦ mul_nonneg (hw u hu) (sq_nonneg _)

/-- Latency-weighted empirical centroid
$\left(\sum_{u \in \mathrm{cluster}} w_u\right)^{-1} \sum_{u \in \mathrm{cluster}} w_u \mathbf{u}$
in $\mathbb{R}^3$, returning $0$ when the total weight vanishes by totalized division. -/
noncomputable def weightedCentroid {U : ℕ} (cluster : Finset (Fin U)) (weight : Fin U → ℝ)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (∑ u ∈ cluster, weight u)⁻¹ • ∑ u ∈ cluster, weight u • loc u

/-- Unfolding lemma for `weightedCentroid`. -/
lemma weightedCentroid_def {U : ℕ} (cluster : Finset (Fin U)) (weight : Fin U → ℝ) :
    weightedCentroid cluster weight =
      fun loc ↦ (∑ u ∈ cluster, weight u)⁻¹ • ∑ u ∈ cluster, weight u • loc u :=
  rfl

/-- Pointwise evaluation of `weightedCentroid`. -/
@[simp, grind =]
lemma weightedCentroid_apply {U : ℕ} (cluster : Finset (Fin U)) (weight : Fin U → ℝ)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3)) :
    weightedCentroid cluster weight loc =
      (∑ u ∈ cluster, weight u)⁻¹ • ∑ u ∈ cluster, weight u • loc u :=
  rfl

/-- On an empty cluster, `weightedCentroid` equals `0`. -/
lemma weightedCentroid_empty {U : ℕ} (weight : Fin U → ℝ)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3)) :
    weightedCentroid (∅ : Finset (Fin U)) weight loc = 0 := by
  simp

/-- Zero weighted-displacement identity around `weightedCentroid` whenever the total cluster
weight is nonzero. -/
theorem sum_weight_smul_sub_weightedCentroid {U : ℕ} (cluster : Finset (Fin U))
    (weight : Fin U → ℝ) (hw : ∑ u ∈ cluster, weight u ≠ 0)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3)) :
    ∑ u ∈ cluster, weight u • (loc u - weightedCentroid cluster weight loc) = 0 := by
  let W : ℝ := ∑ u ∈ cluster, weight u
  let c : EuclideanSpace ℝ (Fin 3) := weightedCentroid cluster weight loc
  have hsub : ∑ u ∈ cluster, weight u • (loc u - c) =
      (∑ u ∈ cluster, weight u • loc u) - W • c := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, W]
  rw [hsub]
  have hWc : W • c = ∑ u ∈ cluster, weight u • loc u := by
    simp only [c, weightedCentroid_apply, smul_smul, mul_inv_cancel₀ hw, one_smul, W]
  rw [hWc, sub_self]

/-- **Weighted Pythagorean centroid identity**: whenever the total cluster weight is nonzero, the
weighted WCSS around `center` splits orthogonally into the weighted WCSS around `weightedCentroid`
plus `(∑ u ∈ cluster, weight u) * ‖weightedCentroid cluster weight loc - center‖ ^ 2`. -/
theorem weightedClusterWCSS_eq_centroid_add {U : ℕ} (cluster : Finset (Fin U))
    (weight : Fin U → ℝ) (hw : ∑ u ∈ cluster, weight u ≠ 0)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3)) (center : EuclideanSpace ℝ (Fin 3)) :
    weightedClusterWCSS cluster weight loc center =
      weightedClusterWCSS cluster weight loc (weightedCentroid cluster weight loc) +
        (∑ u ∈ cluster, weight u) * ‖weightedCentroid cluster weight loc - center‖ ^ 2 := by
  let c : EuclideanSpace ℝ (Fin 3) := weightedCentroid cluster weight loc
  have hexp : ∀ u ∈ cluster, weight u * ‖loc u - center‖ ^ 2 =
      weight u * ‖loc u - c‖ ^ 2 +
        2 * ⟪weight u • (loc u - c), c - center⟫ +
        weight u * ‖c - center‖ ^ 2 := fun u _ ↦ by
    have hnsq : ‖loc u - center‖ ^ 2 =
        ‖loc u - c‖ ^ 2 + 2 * ⟪loc u - c, c - center⟫ + ‖c - center‖ ^ 2 := by
      rw [show loc u - center = (loc u - c) + (c - center) by abel]
      exact norm_add_sq_real (loc u - c) (c - center)
    rw [hnsq, real_inner_smul_left]
    ring
  have hcross : ∑ u ∈ cluster, ⟪weight u • (loc u - c), c - center⟫ = 0 := by
    rw [← sum_inner, sum_weight_smul_sub_weightedCentroid cluster weight hw loc, inner_zero_left]
  simp only [weightedClusterWCSS_apply]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hcross, mul_zero, add_zero, ← Finset.sum_mul]

/-- **Weighted centroid optimality**: for any cluster with nonnegative weights, `weightedCentroid`
minimizes `weightedClusterWCSS` over all centers in $\mathbb{R}^3$. -/
theorem weightedClusterWCSS_centroid_le {U : ℕ} (cluster : Finset (Fin U))
    (weight : Fin U → ℝ) (hw : ∀ u ∈ cluster, 0 ≤ weight u)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3)) (center : EuclideanSpace ℝ (Fin 3)) :
    weightedClusterWCSS cluster weight loc (weightedCentroid cluster weight loc) ≤
      weightedClusterWCSS cluster weight loc center := by
  by_cases hwsum : ∑ u ∈ cluster, weight u = 0
  · have hzero : ∀ u ∈ cluster, weight u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hw).mp hwsum
    have hleft : weightedClusterWCSS cluster weight loc (weightedCentroid cluster weight loc) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by rw [hzero u hu, zero_mul]
    have hright : weightedClusterWCSS cluster weight loc center = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by rw [hzero u hu, zero_mul]
    rw [hleft, hright]
  · rw [weightedClusterWCSS_eq_centroid_add cluster weight hwsum loc center]
    have hnn : 0 ≤ (∑ u ∈ cluster, weight u) *
        ‖weightedCentroid cluster weight loc - center‖ ^ 2 :=
      mul_nonneg (Finset.sum_nonneg hw) (sq_nonneg _)
    linarith

/-- **Unique weighted centroid optimality**: whenever a cluster has strictly positive total weight,
`center` achieves the centroid weighted WCSS if and only if `center = weightedCentroid`. -/
theorem weightedClusterWCSS_eq_centroid_iff {U : ℕ} (cluster : Finset (Fin U))
    (weight : Fin U → ℝ) (hwsum : 0 < ∑ u ∈ cluster, weight u)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3)) (center : EuclideanSpace ℝ (Fin 3)) :
    weightedClusterWCSS cluster weight loc center =
      weightedClusterWCSS cluster weight loc (weightedCentroid cluster weight loc) ↔
      center = weightedCentroid cluster weight loc := by
  have hwne : ∑ u ∈ cluster, weight u ≠ 0 := ne_of_gt hwsum
  rw [weightedClusterWCSS_eq_centroid_add cluster weight hwne loc center, add_eq_left, mul_eq_zero]
  constructor
  · rintro (h0 | hnorm)
    · exact absurd h0 hwne
    · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm
  · intro hcenter
    right
    rw [hcenter, sub_self, norm_zero, zero_pow two_ne_zero]

/-- Total latency-weighted partition within-cluster sum of squares across active spot beams. -/
noncomputable def weightedPartitionWCSS {U B : ℕ} (clusters : Finset (Fin B))
    (K : Fin B → Finset (Fin U)) (weight : Fin U → ℝ)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3))
    (center : Fin B → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ b ∈ clusters, weightedClusterWCSS (K b) weight loc (center b)

/-- Unfolding lemma for `weightedPartitionWCSS`. -/
lemma weightedPartitionWCSS_def {U B : ℕ} (clusters : Finset (Fin B))
    (K : Fin B → Finset (Fin U)) (weight : Fin U → ℝ)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3)) :
    weightedPartitionWCSS clusters K weight loc =
      fun center ↦ ∑ b ∈ clusters, weightedClusterWCSS (K b) weight loc (center b) :=
  rfl

/-- Pointwise evaluation of `weightedPartitionWCSS`. -/
@[simp, grind =]
lemma weightedPartitionWCSS_apply {U B : ℕ} (clusters : Finset (Fin B))
    (K : Fin B → Finset (Fin U)) (weight : Fin U → ℝ)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3))
    (center : Fin B → EuclideanSpace ℝ (Fin 3)) :
    weightedPartitionWCSS clusters K weight loc center =
      ∑ b ∈ clusters, weightedClusterWCSS (K b) weight loc (center b) :=
  rfl

/-- Nonnegativity of `weightedPartitionWCSS` under nonnegative weights. -/
lemma weightedPartitionWCSS_nonneg {U B : ℕ} (clusters : Finset (Fin B))
    (K : Fin B → Finset (Fin U)) (weight : Fin U → ℝ)
    (hw : ∀ b ∈ clusters, ∀ u ∈ K b, 0 ≤ weight u)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3))
    (center : Fin B → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ weightedPartitionWCSS clusters K weight loc center :=
  Finset.sum_nonneg fun b hb ↦ weightedClusterWCSS_nonneg (K b) weight (hw b hb) loc (center b)

/-- **Weighted Voronoi reassignment optimality**: assigning every UT in `uts` to a nearest beam
center in `clusters` never increases `weightedPartitionWCSS` relative to any cluster partition `K`
of `uts`. -/
theorem weightedPartitionWCSS_voronoiCluster_le {U B : ℕ} {uts : Finset (Fin U)}
    {clusters : Finset (Fin B)} {K : Fin B → Finset (Fin U)}
    (hK : ProbabilityTheory.IsClusterPartition uts clusters K)
    {assign : Fin U → Fin B} (hassign : ∀ u ∈ uts, assign u ∈ clusters)
    (weight : Fin U → ℝ) (hw : ∀ u ∈ uts, 0 ≤ weight u)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3))
    (center : Fin B → EuclideanSpace ℝ (Fin 3))
    (hvor : ∀ u ∈ uts, ∀ b ∈ clusters, ‖loc u - center (assign u)‖ ≤ ‖loc u - center b‖) :
    weightedPartitionWCSS clusters (ProbabilityTheory.voronoiCluster uts assign)
      weight loc center ≤
      weightedPartitionWCSS clusters K weight loc center := by
  have hV := ProbabilityTheory.isClusterPartition_voronoiCluster hassign
  have hlhs :
      weightedPartitionWCSS clusters (ProbabilityTheory.voronoiCluster uts assign)
        weight loc center =
        ∑ u ∈ uts, weight u * ‖loc u - center (assign u)‖ ^ 2 := by
    calc
      weightedPartitionWCSS clusters (ProbabilityTheory.voronoiCluster uts assign)
          weight loc center =
        ∑ b ∈ clusters, ∑ u ∈ ProbabilityTheory.voronoiCluster uts assign b,
          weight u * ‖loc u - center b‖ ^ 2 := by
        simp only [weightedPartitionWCSS_apply, weightedClusterWCSS_apply]
      _ = ∑ b ∈ clusters, ∑ u ∈ ProbabilityTheory.voronoiCluster uts assign b,
            weight u * ‖loc u - center (assign u)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
        rw [(ProbabilityTheory.mem_voronoiCluster_iff uts assign b u).mp hu |>.2]
      _ = ∑ u ∈ uts, weight u * ‖loc u - center (assign u)‖ ^ 2 := (hV.sum_biUnion _).symm
  rw [hlhs, hK.sum_biUnion (fun u ↦ weight u * ‖loc u - center (assign u)‖ ^ 2),
    weightedPartitionWCSS_apply]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  rw [weightedClusterWCSS_apply]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have huUts : u ∈ uts := hK.subset hb hu
  refine mul_le_mul_of_nonneg_left ?_ (hw u huUts)
  exact sq_le_sq'
    (by linarith [norm_nonneg (loc u - center (assign u)), norm_nonneg (loc u - center b)])
    (hvor u huUts b hb)

/-- **Weighted centroid update optimality**: replacing each beam center with its latency-weighted
empirical centroid never increases `weightedPartitionWCSS` for any fixed cluster family `K'`. -/
theorem weightedPartitionWCSS_centroid_le {U B : ℕ} (clusters : Finset (Fin B))
    (K' : Fin B → Finset (Fin U)) (weight : Fin U → ℝ)
    (hw : ∀ b ∈ clusters, ∀ u ∈ K' b, 0 ≤ weight u)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3))
    (center : Fin B → EuclideanSpace ℝ (Fin 3)) :
    weightedPartitionWCSS clusters K' weight loc
      (fun b ↦ weightedCentroid (K' b) weight loc) ≤
      weightedPartitionWCSS clusters K' weight loc center := by
  simp only [weightedPartitionWCSS_apply]
  exact Finset.sum_le_sum fun b hb ↦
    weightedClusterWCSS_centroid_le (K' b) weight (hw b hb) loc (center b)

/-- **Weighted Lloyd one-step WCSS descent**: alternating nearest-center Voronoi reassignment with
latency-weighted centroid updates never increases `weightedPartitionWCSS`. -/
theorem weightedPartitionWCSS_lloydStep_le {U B : ℕ} {uts : Finset (Fin U)}
    {clusters : Finset (Fin B)} {K : Fin B → Finset (Fin U)}
    (hK : ProbabilityTheory.IsClusterPartition uts clusters K)
    {assign : Fin U → Fin B} (hassign : ∀ u ∈ uts, assign u ∈ clusters)
    (weight : Fin U → ℝ) (hw : ∀ u ∈ uts, 0 ≤ weight u)
    (loc : Fin U → EuclideanSpace ℝ (Fin 3))
    (center : Fin B → EuclideanSpace ℝ (Fin 3))
    (hvor : ∀ u ∈ uts, ∀ b ∈ clusters, ‖loc u - center (assign u)‖ ≤ ‖loc u - center b‖) :
    weightedPartitionWCSS clusters (ProbabilityTheory.voronoiCluster uts assign)
      weight loc
      (fun b ↦ weightedCentroid (ProbabilityTheory.voronoiCluster uts assign b) weight loc) ≤
      weightedPartitionWCSS clusters K weight loc center := by
  have hwV : ∀ b ∈ clusters, ∀ u ∈ ProbabilityTheory.voronoiCluster uts assign b,
      0 ≤ weight u := fun b _ u hu ↦
    hw u ((ProbabilityTheory.mem_voronoiCluster_iff uts assign b u).mp hu).1
  exact (weightedPartitionWCSS_centroid_le clusters
    (ProbabilityTheory.voronoiCluster uts assign) weight hwV loc center).trans
    (weightedPartitionWCSS_voronoiCluster_le hK hassign weight hw loc center hvor)

end WeightedKMeans

section RepresentativeAndPowerAllocation

/-- Selects a UT in a nonempty cluster achieving the maximum waiting latency. -/
noncomputable def selectHighestLatencyUt {U : ℕ} (cluster : Finset (Fin U))
    (hne : cluster.Nonempty) (latency : Fin U → ℝ) : Fin U :=
  Classical.choose (Finset.exists_max_image cluster latency hne)

/-- The selected highest-latency UT belongs to the cluster. -/
theorem selectHighestLatencyUt_mem {U : ℕ} (cluster : Finset (Fin U))
    (hne : cluster.Nonempty) (latency : Fin U → ℝ) :
    selectHighestLatencyUt cluster hne latency ∈ cluster :=
  (Classical.choose_spec (Finset.exists_max_image cluster latency hne)).1

/-- Every UT in the cluster has waiting latency at most that of `selectHighestLatencyUt`. -/
theorem le_latency_selectHighestLatencyUt {U : ℕ} (cluster : Finset (Fin U))
    (hne : cluster.Nonempty) (latency : Fin U → ℝ) :
    ∀ u ∈ cluster, latency u ≤ latency (selectHighestLatencyUt cluster hne latency) :=
  (Classical.choose_spec (Finset.exists_max_image cluster latency hne)).2

/-- If a UT `u₀` in `cluster` strictly dominates the latency of all other UTs in `cluster`, then
`selectHighestLatencyUt` selects `u₀`. -/
theorem selectHighestLatencyUt_eq_of_strict_max {U : ℕ} (cluster : Finset (Fin U))
    (hne : cluster.Nonempty) (latency : Fin U → ℝ) {u₀ : Fin U} (hu₀ : u₀ ∈ cluster)
    (hmax : ∀ u ∈ cluster, u ≠ u₀ → latency u < latency u₀) :
    selectHighestLatencyUt cluster hne latency = u₀ := by
  by_contra hne'
  have hmem := selectHighestLatencyUt_mem cluster hne latency
  have hlt := hmax _ hmem hne'
  have hle := le_latency_selectHighestLatencyUt cluster hne latency u₀ hu₀
  linarith

/-- Selecting one highest-latency representative from each of `B` pairwise-disjoint nonempty
clusters yields an injective beam-to-UT assignment `Fin B → Fin U`. -/
theorem injective_selectHighestLatencyUt_of_pairwiseDisjoint {U B : ℕ}
    (K : Fin B → Finset (Fin U))
    (hdisj : ((Finset.univ : Finset (Fin B)) : Set (Fin B)).PairwiseDisjoint K)
    (hne : ∀ b : Fin B, (K b).Nonempty) (latency : Fin U → ℝ) :
    Function.Injective (fun b ↦ selectHighestLatencyUt (K b) (hne b) latency) := by
  intro b₁ b₂ heq
  by_contra hne_b
  have hmem₁ := selectHighestLatencyUt_mem (K b₁) (hne b₁) latency
  have hmem₂ : selectHighestLatencyUt (K b₁) (hne b₁) latency ∈ K b₂ := by
    dsimp only at heq
    rw [heq]
    exact selectHighestLatencyUt_mem (K b₂) (hne b₂) latency
  exact Finset.disjoint_left.mp
    (hdisj (Finset.mem_univ b₁) (Finset.mem_univ b₂) hne_b) hmem₁ hmem₂

/-- Queue-proportional spot-beam transmit power allocation
$P_{s,b} = P_s \cdot Q_b / \sum_{b'} Q_{b'}$, returning $0$ when the total queue vanishes. -/
noncomputable def proportionalBeamPower {B : ℕ} (totalPower : ℝ) (queue : Fin B → ℝ)
    (b : Fin B) : ℝ :=
  if ∑ b', queue b' = 0 then 0 else totalPower * (queue b / ∑ b', queue b')

/-- Unfolding lemma for `proportionalBeamPower`. -/
lemma proportionalBeamPower_def {B : ℕ} (totalPower : ℝ) (queue : Fin B → ℝ) :
    proportionalBeamPower totalPower queue =
      fun b ↦ if ∑ b', queue b' = 0 then 0 else totalPower * (queue b / ∑ b', queue b') :=
  rfl

/-- Pointwise evaluation of `proportionalBeamPower`. -/
@[simp, grind =]
lemma proportionalBeamPower_apply {B : ℕ} (totalPower : ℝ) (queue : Fin B → ℝ) (b : Fin B) :
    proportionalBeamPower totalPower queue b =
      if ∑ b', queue b' = 0 then 0 else totalPower * (queue b / ∑ b', queue b') :=
  rfl

/-- Nonnegativity of `proportionalBeamPower` when total power and queues are nonnegative. -/
theorem proportionalBeamPower_nonneg {B : ℕ} (totalPower : ℝ) (queue : Fin B → ℝ)
    (hP : 0 ≤ totalPower) (hq : ∀ b, 0 ≤ queue b) (b : Fin B) :
    0 ≤ proportionalBeamPower totalPower queue b := by
  rw [proportionalBeamPower_apply]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hP (div_nonneg (hq b) (Finset.sum_nonneg fun b' _ ↦ hq b'))

/-- Exact budget saturation: when queues are nonnegative and at least one queue is strictly
positive, the allocated beam powers sum to `totalPower`. -/
theorem sum_proportionalBeamPower_eq {B : ℕ} (totalPower : ℝ) (queue : Fin B → ℝ)
    (hq : ∀ b, 0 ≤ queue b) (hpos : 0 < ∑ b, queue b) :
    ∑ b, proportionalBeamPower totalPower queue b = totalPower := by
  obtain ⟨b₀, _, hb₀⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos : ∑ b : Fin B, (0 : ℝ) < _)
  have hpos' : 0 < ∑ b', queue b' :=
    Finset.sum_pos' (fun b' _ ↦ hq b') ⟨b₀, Finset.mem_univ b₀, hb₀⟩
  have hne : ∑ b', queue b' ≠ 0 := ne_of_gt hpos'
  have hsum_one : ∑ b, queue b / ∑ b', queue b' = 1 := by
    rw [← Finset.sum_div, div_self hne]
  simp only [proportionalBeamPower_apply, hne, ↓reduceIte, ← Finset.mul_sum, hsum_one, mul_one]

/-- Total power budget constraint: the sum of queue-proportional beam powers never exceeds
`totalPower` when `0 ≤ totalPower` and queues are nonnegative. -/
theorem sum_proportionalBeamPower_le {B : ℕ} (totalPower : ℝ) (queue : Fin B → ℝ)
    (hP : 0 ≤ totalPower) (hq : ∀ b, 0 ≤ queue b) :
    ∑ b, proportionalBeamPower totalPower queue b ≤ totalPower := by
  by_cases hsum : ∑ b', queue b' = 0
  · simp [proportionalBeamPower_apply, hsum, hP]
  · have hpos : 0 < ∑ b', queue b' :=
      lt_of_le_of_ne (Finset.sum_nonneg fun b' _ ↦ hq b') (Ne.symm hsum)
    rw [sum_proportionalBeamPower_eq totalPower queue hq hpos]

/-- Monotonicity of `proportionalBeamPower` with respect to remaining queue size when
`0 ≤ totalPower` and all queues are nonnegative. -/
theorem proportionalBeamPower_mono_queue {B : ℕ} (totalPower : ℝ) (queue : Fin B → ℝ)
    (hP : 0 ≤ totalPower) (hq : ∀ b', 0 ≤ queue b') {b₁ b₂ : Fin B}
    (hle : queue b₁ ≤ queue b₂) :
    proportionalBeamPower totalPower queue b₁ ≤ proportionalBeamPower totalPower queue b₂ := by
  rw [proportionalBeamPower_apply, proportionalBeamPower_apply]
  split_ifs with hsum
  · exact le_rfl
  · have hpos : 0 < ∑ b', queue b' :=
      lt_of_le_of_ne (Finset.sum_nonneg fun b' _ ↦ hq b') (Ne.symm hsum)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hpos.le) hP

end RepresentativeAndPowerAllocation

section BenchmarkWitnesses

/-- Non-vacuity witness on `Fin 3` UTs and `Fin 2` spot beams in $\mathbb{R}^3$ showing that
disjoint nonempty cluster representative selection yields a valid injective beam-UT association
serving both beams. -/
theorem exists_nontrivial_beamUtAssociation :
    ∃ (K : Fin 2 → Finset (Fin 3)) (hne : ∀ b : Fin 2, (K b).Nonempty) (latency : Fin 3 → ℝ),
      ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K ∧
        Function.Injective (fun b : Fin 2 ↦ selectHighestLatencyUt (K b) (hne b) latency) := by
  let K : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]
  have hdisj : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint K := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    fin_cases b₁ <;> fin_cases b₂ <;> simp_all [K]
  have hne : ∀ b : Fin 2, (K b).Nonempty := fun b ↦ by fin_cases b <;> decide
  refine ⟨K, hne, ![1, 4, 2], ⟨?_, hdisj⟩, ?_⟩
  · ext u
    fin_cases u <;> simp [K]
  · exact injective_selectHighestLatencyUt_of_pairwiseDisjoint K hdisj hne ![1, 4, 2]

/-- Non-vacuity witness showing that the latency-weighted centroid strictly reduces
`weightedClusterWCSS` relative to a non-optimal center in $\mathbb{R}^3$. -/
theorem exists_nontrivial_weightedClusterWCSS_strict_centroid :
    ∃ (cluster : Finset (Fin 2)) (weight : Fin 2 → ℝ)
      (loc : Fin 2 → EuclideanSpace ℝ (Fin 3)) (center : EuclideanSpace ℝ (Fin 3)),
      (∀ u ∈ cluster, 0 ≤ weight u) ∧ 0 < ∑ u ∈ cluster, weight u ∧
        weightedClusterWCSS cluster weight loc (weightedCentroid cluster weight loc) <
          weightedClusterWCSS cluster weight loc center := by
  let loc : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    if i = 0 then !₂[0, 0, 0] else !₂[4, 0, 0]
  refine ⟨Finset.univ, ![1, 3], loc, 0, fun u _ ↦ by fin_cases u <;> norm_num, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
    norm_num
  · have hwsum : ∑ u ∈ (Finset.univ : Finset (Fin 2)), (![1, 3] : Fin 2 → ℝ) u ≠ 0 := by
      simp [Fin.sum_univ_two]
      norm_num
    have hpyth := weightedClusterWCSS_eq_centroid_add (Finset.univ : Finset (Fin 2))
      ![1, 3] hwsum loc 0
    have hcent : weightedCentroid (Finset.univ : Finset (Fin 2)) ![1, 3] loc = !₂[3, 0, 0] := by
      ext i
      fin_cases i <;>
        simp [weightedCentroid_apply, Fin.sum_univ_two, loc, PiLp.smul_apply, PiLp.add_apply]
      · norm_num
    have hpos : 0 < (∑ u ∈ (Finset.univ : Finset (Fin 2)), (![1, 3] : Fin 2 → ℝ) u) *
        ‖weightedCentroid (Finset.univ : Finset (Fin 2)) ![1, 3] loc - 0‖ ^ 2 := by
      rw [hcent, sub_zero]
      have hnorm : ‖(!₂[(3 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 9 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three]
        norm_num
      rw [hnorm]
      simp [Fin.sum_univ_two]
      norm_num
    linarith

/-- Non-vacuity witness showing queue-proportional beam power allocation strictly favors the
larger queue while saturating the total power budget. -/
theorem exists_nontrivial_proportionalBeamPower :
    ∃ (totalPower : ℝ) (queue : Fin 2 → ℝ),
      0 ≤ totalPower ∧ (∀ b, 0 ≤ queue b) ∧
        proportionalBeamPower totalPower queue 0 < proportionalBeamPower totalPower queue 1 ∧
        ∑ b, proportionalBeamPower totalPower queue b = totalPower := by
  refine ⟨10, ![1, 4], by norm_num, fun b ↦ by fin_cases b <;> norm_num, ?_, ?_⟩
  · have hsum : ∑ b : Fin 2, (![1, 4] : Fin 2 → ℝ) b = 5 := by
      simp [Fin.sum_univ_two]
      norm_num
    simp [proportionalBeamPower_apply, hsum]
    norm_num
  · exact sum_proportionalBeamPower_eq 10 ![1, 4]
      (fun b ↦ by fin_cases b <;> norm_num)
      (by simp [Fin.sum_univ_two]; norm_num)

end BenchmarkWitnesses

end Papers.arxiv_2411_09600
