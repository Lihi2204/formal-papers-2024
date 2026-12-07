module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Bart De Schutter,
   "Scenario Reduction with Guarantees for Stochastic Optimal Control of Linear Systems",
   arXiv:2404.07746v1, https://arxiv.org/abs/2404.07746. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07746.ProblemSetup
public import PaperLib.Optimization.StochasticProgramming.Basic
public import PaperLib.Optimization.StochasticProgramming.ScenarioGrouping
public import PaperLib.Statistics.Clustering.KMeans

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clustering-Based Scenario Reduction (`arXiv:2404.07746v1`, Section III)

Formalizes the clustering-based scenario reduction objective, partition cost decomposition,
reduced probability weights, weighted $\ell_2$ mean and coordinate-wise weighted $\ell_1$ median
updates, and finite monotone convergence of the Lloyd-style reduction algorithm from Section III
of Cordiano and De Schutter (`arXiv:2404.07746v1`, `root.tex:238-303`).

## Main declarations

- `Papers.arxiv_2404_07746.lpPowDist`: powered coordinate-wise $\ell_l$ distance
  $\|x - y\|_l^l = \sum_i |x_i - y_i|^l$.
- `Papers.arxiv_2404_07746.clusteringLoss` and
  `Papers.arxiv_2404_07746.partitionClusteringLoss`: expected nearest-center clustering loss
  $\mathscr{L}(\tilde{\mathcal{S}})$ and partition loss (Eq. (18), `root.tex:252`), with
  `clusteringLoss_le_partitionClusteringLoss` and
  `clusteringLoss_eq_partitionClusteringLoss_of_nearest`.
- `Papers.arxiv_2404_07746.reducedWeights`: reduced scenario probabilities
  $\tilde{p}^{(j)} = \sum_{h \in \mathcal{C}^{(j)}} p^{(h)}$, with `isProbWeights_reducedWeights`
  and `isClusterPartition_of_isScenarioPartition`.
- `Papers.arxiv_2404_07746.weightedClusterMean`: weighted $\ell_2$ centroid minimizing
  $\mu \mapsto \sum_{h \in S} p^{(h)} \|\eta^{(h)} - \mu\|_2^2$
  (`weightedClusterMean_sq_decomp`, `weightedClusterMean_minimizes_l2`,
  `weightedClusterMean_uniform`).
- `Papers.arxiv_2404_07746.IsWeightedMedian1D` and
  `Papers.arxiv_2404_07746.weightedClusterMedian`: weighted median characterization, existence
  (`exists_isWeightedMedian1D`), $\ell_1$ optimality (`isWeightedMedian1D_minimizes_abs`,
  `weightedClusterMedian_minimizes_l1`), and uniform-weight characterization
  (`isWeightedMedian1D_uniform_iff`).
- `Papers.arxiv_2404_07746.nearestCenterAssign`,
  `Papers.arxiv_2404_07746.updateClusterCenters`, and
  `Papers.arxiv_2404_07746.scenarioReductionStep`: one iteration of the clustering-based
  scenario reduction algorithm (Algorithm 1, `root.tex:263-286`), with monotone loss descent
  (`clusteringLoss_scenarioReductionStep_le`), uniform-weight center updates
  (`updateClusterCenters_uniform_l2`, `updateClusterCenters_uniform_l1`), and finite termination
  within at most $\tilde{M}^M$ steps (`exists_stationary_iterate_le_card`).

## Source correspondence

- Section III (`Scenario reduction`, `root.tex:238-303`): clustering loss
  $\mathscr{L}(\tilde{\mathcal{S}})$ and Eq. (18) (`root.tex:252`), optimization problem Eq. (19)
  (`root.tex:256`), Algorithm 1 (`root.tex:263-286`), finite convergence and uniform-weight
  $k$-means / $k$-medians specialization (Lemma 1, `root.tex:289-295`), and weighted average /
  element-wise weighted median remark (Remark 2, `root.tex:299-301`).

## Formalization Notes

- In the uniform-weight specialization (`p^{(h)} = 1/M`), Lemma 1(a) (`root.tex:292`) writes the
  $l = 2$ center update as $\sum_{h \in \mathcal{C}^{(j)}} p^{(h)} \eta^{(h)} / |\mathcal{C}^{(j)}|$
  (and refers to "step 3)" instead of step 2), which includes an extraneous factor of
  $p^{(h)} = 1/M$; the true $k$-means centroid is
  $\frac{\sum_{h \in \mathcal{C}^{(j)}} p^{(h)} \eta^{(h)}}{\sum_{h \in \mathcal{C}^{(j)}} p^{(h)}}
  = \frac{1}{|\mathcal{C}^{(j)}|} \sum_{h \in \mathcal{C}^{(j)}} \eta^{(h)}$.
-/

public section

namespace Papers.arxiv_2404_07746

/-! ### 1. Powered $\ell_l$ distance and clustering loss -/

section ClusteringObjective

/-- Powered coordinate-wise $\ell_l$ distance $\|x - y\|_l^l = \sum_{i \in \iota} |x_i - y_i|^l$
between vectors `x y : ι → ℝ` (Eq. (18), `root.tex:252`). -/
def lpPowDist {ι : Type*} [Fintype ι] (l : ℕ) (x y : ι → ℝ) : ℝ :=
  ∑ i : ι, |x i - y i| ^ l

/-- Definitional unfolding for `lpPowDist`. -/
theorem lpPowDist_def {ι : Type*} [Fintype ι] (l : ℕ) (x y : ι → ℝ) :
    lpPowDist l x y = ∑ i : ι, |x i - y i| ^ l := by rfl

lemma lpPowDist_nonneg {ι : Type*} [Fintype ι] (l : ℕ) (x y : ι → ℝ) :
    0 ≤ lpPowDist l x y :=
  Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _

lemma lpPowDist_comm {ι : Type*} [Fintype ι] (l : ℕ) (x y : ι → ℝ) :
    lpPowDist l x y = lpPowDist l y x := by
  simp only [lpPowDist, abs_sub_comm]

lemma lpPowDist_one_eq_l1Norm_sub {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    lpPowDist 1 x y = l1Norm (x - y) := by
  simp [lpPowDist, l1Norm_def]

lemma lpPowDist_two {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    lpPowDist 2 x y = ∑ i : ι, (x i - y i) ^ 2 := by
  simp [lpPowDist, sq_abs]

/-- Expected nearest-center clustering loss
$\mathscr{L}(\tilde{\mathcal{S}}) = \sum_{h=1}^M p^{(h)} \min_j \|\eta^{(h)} -
\tilde{\eta}^{(j)}\|_l^l$. -/
def clusteringLoss {ι : Type*} [Fintype ι] {M M_tilde : ℕ} [NeZero M_tilde]
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) : ℝ :=
  ∑ h : Fin M, p h *
    Finset.univ.inf' Finset.univ_nonempty (fun j : Fin M_tilde ↦ lpPowDist l (η h) (centers j))

/-- Definitional unfolding for `clusteringLoss`. -/
theorem clusteringLoss_def {ι : Type*} [Fintype ι] {M M_tilde : ℕ} [NeZero M_tilde]
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) :
    clusteringLoss p η centers l =
      ∑ h : Fin M, p h *
        Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin M_tilde ↦ lpPowDist l (η h) (centers j)) := by rfl

/-- Partition-based clustering objective (Eq. (18), `root.tex:252`):
$\sum_{j=1}^{\tilde{M}} \sum_{h \in \mathcal{C}^{(j)}} p^{(h)} \|\eta^{(h)} -
\tilde{\eta}^{(j)}\|_l^l$. -/
def partitionClusteringLoss {ι : Type*} [Fintype ι] {M M_tilde : ℕ}
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (C : Fin M_tilde → Finset (Fin M))
    (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) : ℝ :=
  ∑ j : Fin M_tilde, ∑ h ∈ C j, p h * lpPowDist l (η h) (centers j)

/-- Definitional unfolding for `partitionClusteringLoss`. -/
theorem partitionClusteringLoss_def {ι : Type*} [Fintype ι] {M M_tilde : ℕ}
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (C : Fin M_tilde → Finset (Fin M))
    (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) :
    partitionClusteringLoss p η C centers l =
      ∑ j : Fin M_tilde, ∑ h ∈ C j, p h * lpPowDist l (η h) (centers j) := by rfl

lemma partitionClusteringLoss_voronoiCluster_eq {ι : Type*} [Fintype ι] {M M_tilde : ℕ}
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (assign : Fin M → Fin M_tilde)
    (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) :
    partitionClusteringLoss p η (ProbabilityTheory.voronoiCluster Finset.univ assign) centers l =
      ∑ h : Fin M, p h * lpPowDist l (η h) (centers (assign h)) := by
  have hpart := ProbabilityTheory.isClusterPartition_voronoiCluster
    (S := (Finset.univ : Finset (Fin M))) (C := (Finset.univ : Finset (Fin M_tilde)))
    (assign := assign) (fun _ _ ↦ Finset.mem_univ _)
  rw [partitionClusteringLoss,
    hpart.sum_biUnion (fun h ↦ p h * lpPowDist l (η h) (centers (assign h)))]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun h hh ↦ ?_
  rw [(ProbabilityTheory.mem_voronoiCluster_iff Finset.univ assign j h).mp hh |>.2]

/-- The nearest-center clustering loss $\mathscr{L}(\tilde{\mathcal{S}})$ is bounded above by the
partition loss induced by any cluster assignment `assign : Fin M → Fin M_tilde`. -/
theorem clusteringLoss_le_partitionClusteringLoss {ι : Type*} [Fintype ι] {M M_tilde : ℕ}
    [NeZero M_tilde] {p : Fin M → ℝ} (hp : ∀ h, 0 ≤ p h) (η : Fin M → (ι → ℝ))
    (assign : Fin M → Fin M_tilde) (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) :
    clusteringLoss p η centers l ≤
      partitionClusteringLoss p η
        (ProbabilityTheory.voronoiCluster Finset.univ assign) centers l := by
  rw [clusteringLoss, partitionClusteringLoss_voronoiCluster_eq]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hp h)
  exact Finset.inf'_le (fun j : Fin M_tilde ↦ lpPowDist l (η h) (centers j))
    (Finset.mem_univ (assign h))

/-- When `assign` maps every scenario $h$ to a nearest center in `centers`, the nearest-center
clustering loss equals the partition clustering loss (Eq. (18), `root.tex:252`). -/
theorem clusteringLoss_eq_partitionClusteringLoss_of_nearest {ι : Type*} [Fintype ι]
    {M M_tilde : ℕ} [NeZero M_tilde] (p : Fin M → ℝ) (η : Fin M → (ι → ℝ))
    {assign : Fin M → Fin M_tilde} (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ)
    (hnear : ∀ h j, lpPowDist l (η h) (centers (assign h)) ≤ lpPowDist l (η h) (centers j)) :
    clusteringLoss p η centers l =
      partitionClusteringLoss p η
        (ProbabilityTheory.voronoiCluster Finset.univ assign) centers l := by
  rw [clusteringLoss, partitionClusteringLoss_voronoiCluster_eq]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  congr 1
  refine le_antisymm ?_ ?_
  · exact Finset.inf'_le (fun j : Fin M_tilde ↦ lpPowDist l (η h) (centers j))
      (Finset.mem_univ (assign h))
  · exact Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ hnear h j

end ClusteringObjective

/-! ### 2. Reduced probability weights and partition bridge -/

section ReducedDistribution

/-- Reduced scenario probabilities $\tilde{p}^{(j)} = \sum_{h \in \mathcal{C}^{(j)}} p^{(h)}$
assigned to cluster representatives. -/
def reducedWeights {M M_tilde : ℕ} (p : Fin M → ℝ) (C : Fin M_tilde → Finset (Fin M)) :
    Fin M_tilde → ℝ :=
  fun j ↦ Optimization.groupWeight p (C j)

/-- Definitional unfolding for `reducedWeights`. -/
theorem reducedWeights_def {M M_tilde : ℕ} (p : Fin M → ℝ)
    (C : Fin M_tilde → Finset (Fin M)) :
    reducedWeights p C = fun j ↦ Optimization.groupWeight p (C j) := by rfl

@[simp]
lemma reducedWeights_apply {M M_tilde : ℕ} (p : Fin M → ℝ)
    (C : Fin M_tilde → Finset (Fin M)) (j : Fin M_tilde) :
    reducedWeights p C j = Optimization.groupWeight p (C j) := by rfl

/-- Reduced weights induced by a scenario partition of probability weights form probability
weights on `Fin M_tilde`. -/
theorem isProbWeights_reducedWeights {M M_tilde : ℕ} {p : Fin M → ℝ}
    {C : Fin M_tilde → Finset (Fin M)}
    (hp : Optimization.IsProbWeights p) (hC : Optimization.IsScenarioPartition C) :
    Optimization.IsProbWeights (reducedWeights p C) := by
  rw [Optimization.isProbWeights_iff]
  exact ⟨fun j ↦ Optimization.groupWeight_nonneg fun h _ ↦ hp.nonneg h,
    Optimization.sum_groupWeight_eq_one hp hC⟩

/-- Bridge converting an `Optimization.IsScenarioPartition` into a
`ProbabilityTheory.IsClusterPartition` of `Finset.univ`. -/
theorem isClusterPartition_of_isScenarioPartition {Ω Γ : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype Γ] {C : Γ → Finset Ω} (hC : Optimization.IsScenarioPartition C) :
    ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ C := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  exact ⟨hC.biUnion_eq_univ, fun g₁ _ g₂ _ hne ↦ hC.disjoint hne⟩

end ReducedDistribution

/-! ### 3. Probability-weighted cluster mean ($l = 2$) -/

section WeightedMean

/-- Probability-weighted cluster centroid
$\frac{\sum_{h \in S} p^{(h)} \eta^{(h)}}{\sum_{h \in S} p^{(h)}}$ in coordinate space
`ι → ℝ`, minimizing the weighted $\ell_2$ cluster dispersion. -/
noncomputable def weightedClusterMean {ι : Type*} {M : ℕ}
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (S : Finset (Fin M)) : ι → ℝ :=
  fun i ↦ (∑ h ∈ S, p h * η h i) / (∑ h ∈ S, p h)

/-- Definitional unfolding for `weightedClusterMean`. -/
theorem weightedClusterMean_def {ι : Type*} {M : ℕ}
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (S : Finset (Fin M)) :
    weightedClusterMean p η S = fun i ↦ (∑ h ∈ S, p h * η h i) / (∑ h ∈ S, p h) := by rfl

@[simp]
lemma weightedClusterMean_apply {ι : Type*} {M : ℕ}
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (S : Finset (Fin M)) (i : ι) :
    weightedClusterMean p η S i = (∑ h ∈ S, p h * η h i) / (∑ h ∈ S, p h) := by rfl

/-- Parallel-axis (variance) decomposition for the weighted $\ell_2$ cluster dispersion around
`weightedClusterMean p η S` whenever the total cluster weight is nonzero. -/
theorem weightedClusterMean_sq_decomp {ι : Type*} [Fintype ι] {M : ℕ}
    {p : Fin M → ℝ} {S : Finset (Fin M)} (hW : ∑ h ∈ S, p h ≠ 0)
    (η : Fin M → (ι → ℝ)) (μ : ι → ℝ) :
    ∑ h ∈ S, p h * lpPowDist 2 (η h) μ =
      (∑ h ∈ S, p h * lpPowDist 2 (η h) (weightedClusterMean p η S)) +
        (∑ h ∈ S, p h) * lpPowDist 2 (weightedClusterMean p η S) μ := by
  let c := weightedClusterMean p η S
  have hcoord : ∀ i : ι,
      ∑ h ∈ S, p h * (η h i - μ i) ^ 2 =
        (∑ h ∈ S, p h * (η h i - c i) ^ 2) + (∑ h ∈ S, p h) * (c i - μ i) ^ 2 := by
    intro i
    have hcross : ∑ h ∈ S, p h * (η h i - c i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, c, weightedClusterMean_apply]
      rw [mul_div_cancel₀ _ hW, sub_self]
    have hexp : ∀ h ∈ S, p h * (η h i - μ i) ^ 2 =
        p h * (η h i - c i) ^ 2 + 2 * (c i - μ i) * (p h * (η h i - c i)) +
          p h * (c i - μ i) ^ 2 := by
      intro h _
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcross, mul_zero, add_zero, ← Finset.sum_mul]
  simp only [lpPowDist_two, Finset.mul_sum]
  rw [Finset.sum_comm (s := S), Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcoord i]

/-- For any cluster `S` with positive total weight `0 < ∑ h ∈ S, p h`, `weightedClusterMean p η S`
minimizes the weighted $\ell_2$ dispersion $\mu \mapsto \sum_{h \in S} p^{(h)} \|\eta^{(h)} -
\mu\|_2^2$. -/
theorem weightedClusterMean_minimizes_l2 {ι : Type*} [Fintype ι] {M : ℕ}
    {p : Fin M → ℝ} {S : Finset (Fin M)} (hW : 0 < ∑ h ∈ S, p h)
    (η : Fin M → (ι → ℝ)) (μ : ι → ℝ) :
    ∑ h ∈ S, p h * lpPowDist 2 (η h) (weightedClusterMean p η S) ≤
      ∑ h ∈ S, p h * lpPowDist 2 (η h) μ := by
  rw [weightedClusterMean_sq_decomp hW.ne' η μ]
  have hnonneg : 0 ≤ (∑ h ∈ S, p h) * lpPowDist 2 (weightedClusterMean p η S) μ :=
    mul_nonneg hW.le (lpPowDist_nonneg 2 _ _)
  linarith

private lemma weightedClusterMean_minimizes_l2_of_nonneg {ι : Type*} [Fintype ι] {M : ℕ}
    {p : Fin M → ℝ} {S : Finset (Fin M)} (hp : ∀ h ∈ S, 0 ≤ p h)
    (η : Fin M → (ι → ℝ)) (μ : ι → ℝ) :
    ∑ h ∈ S, p h * lpPowDist 2 (η h) (weightedClusterMean p η S) ≤
      ∑ h ∈ S, p h * lpPowDist 2 (η h) μ := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg hp) with h0 | hpos
  · have hzero : ∀ h ∈ S, p h = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp h0.symm
    have hsum0 : ∀ y : ι → ℝ, ∑ h ∈ S, p h * lpPowDist 2 (η h) y = 0 := fun y ↦
      Finset.sum_eq_zero fun h hh ↦ by rw [hzero h hh, zero_mul]
    rw [hsum0, hsum0]
  · exact weightedClusterMean_minimizes_l2 hpos η μ

/-- Under uniform scenario weights `Optimization.uniformWeights (Fin M)`, on any nonempty cluster
`S` the weighted mean reduces to the unweighted arithmetic centroid
$\frac{1}{|S|} \sum_{h \in S} \eta^{(h)}$. -/
theorem weightedClusterMean_uniform {ι : Type*} {M : ℕ}
    (η : Fin M → (ι → ℝ)) {S : Finset (Fin M)} (hS : S.Nonempty) (i : ι) :
    weightedClusterMean (Optimization.uniformWeights (Fin M)) η S i =
      (∑ h ∈ S, η h i) / (S.card : ℝ) := by
  have hM : (M : ℝ) ≠ 0 := by
    obtain ⟨h, _⟩ := hS
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Fin.pos h))
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  simp only [weightedClusterMean_apply, Optimization.uniformWeights_apply, Fintype.card_fin,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  field_simp [hM, hcard]

end WeightedMean

/-! ### 4. Weighted median ($l = 1$) -/

section WeightedMedian

/-- One-dimensional weighted median predicate: `m : ℝ` is a weighted median of `x : Fin M → ℝ`
over `S : Finset (Fin M)` with weights `w : Fin M → ℝ` when both strict tails carry at most half
the total cluster weight. -/
def IsWeightedMedian1D {M : ℕ} (w x : Fin M → ℝ) (S : Finset (Fin M)) (m : ℝ) : Prop :=
  2 * (∑ h ∈ S.filter (fun h ↦ x h < m), w h) ≤ ∑ h ∈ S, w h ∧
    2 * (∑ h ∈ S.filter (fun h ↦ m < x h), w h) ≤ ∑ h ∈ S, w h

/-- Definitional unfolding for `IsWeightedMedian1D`. -/
theorem isWeightedMedian1D_def {M : ℕ} (w x : Fin M → ℝ) (S : Finset (Fin M)) (m : ℝ) :
    IsWeightedMedian1D w x S m =
      (2 * (∑ h ∈ S.filter (fun h ↦ x h < m), w h) ≤ ∑ h ∈ S, w h ∧
        2 * (∑ h ∈ S.filter (fun h ↦ m < x h), w h) ≤ ∑ h ∈ S, w h) := by rfl

@[simp]
lemma isWeightedMedian1D_iff {M : ℕ} {w x : Fin M → ℝ} {S : Finset (Fin M)} {m : ℝ} :
    IsWeightedMedian1D w x S m ↔
      2 * (∑ h ∈ S.filter (fun h ↦ x h < m), w h) ≤ ∑ h ∈ S, w h ∧
        2 * (∑ h ∈ S.filter (fun h ↦ m < x h), w h) ≤ ∑ h ∈ S, w h := Iff.rfl

/-- Existence of a one-dimensional weighted median for any finite family with nonnegative
weights. -/
theorem exists_isWeightedMedian1D {M : ℕ} {w : Fin M → ℝ} {S : Finset (Fin M)}
    (hw : ∀ h ∈ S, 0 ≤ w h) (x : Fin M → ℝ) :
    ∃ m : ℝ, IsWeightedMedian1D w x S m := by
  by_cases hS : S.Nonempty
  · let V : Finset ℝ := S.image x
    let U : Finset ℝ := V.filter fun v ↦
      ∑ h ∈ S, w h ≤ 2 * ∑ h ∈ S.filter (fun h ↦ x h ≤ v), w h
    have hU : U.Nonempty := by
      let vmax : ℝ := V.max' (hS.image x)
      refine ⟨vmax, Finset.mem_filter.mpr ⟨Finset.max'_mem V (hS.image x), ?_⟩⟩
      have hfilt : S.filter (fun h ↦ x h ≤ vmax) = S := by
        refine Finset.filter_true_of_mem fun h hh ↦ ?_
        exact Finset.le_max' V (x h) (Finset.mem_image_of_mem x hh)
      rw [hfilt]
      have hW : 0 ≤ ∑ h ∈ S, w h := Finset.sum_nonneg hw
      linarith
    let m : ℝ := U.min' hU
    have hmU : m ∈ U := Finset.min'_mem U hU
    have hm_ge : ∑ h ∈ S, w h ≤ 2 * ∑ h ∈ S.filter (fun h ↦ x h ≤ m), w h :=
      (Finset.mem_filter.mp hmU).2
    refine ⟨m, ?_, ?_⟩
    · by_cases hlt : (S.filter (fun h ↦ x h < m)).Nonempty
      · let v' : ℝ := ((S.filter (fun h ↦ x h < m)).image x).max' (hlt.image x)
        have hv'_lt : v' < m := by
          obtain ⟨h₀, hh₀, hx₀⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hlt.image x))
          dsimp only [v']
          rw [← hx₀]
          exact (Finset.mem_filter.mp hh₀).2
        have hv'_memV : v' ∈ V := by
          obtain ⟨h₀, hh₀, hx₀⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hlt.image x))
          exact Finset.mem_image.mpr ⟨h₀, (Finset.mem_filter.mp hh₀).1, hx₀⟩
        have hv'_notU : v' ∉ U := fun hmem ↦
          not_lt_of_ge (Finset.min'_le U v' hmem) hv'_lt
        have hfilt_eq : S.filter (fun h ↦ x h ≤ v') = S.filter (fun h ↦ x h < m) := by
          ext h
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨hh, hle⟩ ↦ ⟨hh, lt_of_le_of_lt hle hv'_lt⟩, fun ⟨hh, hlt_m⟩ ↦ ⟨hh, ?_⟩⟩
          exact Finset.le_max' _ (x h)
            (Finset.mem_image_of_mem x (Finset.mem_filter.mpr ⟨hh, hlt_m⟩))
        have hlt_strict :
            2 * ∑ h ∈ S.filter (fun h ↦ x h ≤ v'), w h < ∑ h ∈ S, w h := by
          by_contra hge
          push Not at hge
          exact hv'_notU (Finset.mem_filter.mpr ⟨hv'_memV, hge⟩)
        rw [hfilt_eq] at hlt_strict
        exact le_of_lt hlt_strict
      · rw [Finset.not_nonempty_iff_eq_empty.mp hlt, Finset.sum_empty, mul_zero]
        exact Finset.sum_nonneg hw
    · have hsplit :
          (∑ h ∈ S.filter (fun h ↦ x h ≤ m), w h) +
            (∑ h ∈ S.filter (fun h ↦ m < x h), w h) = ∑ h ∈ S, w h := by
        simpa only [not_le] using Finset.sum_filter_add_sum_filter_not S (fun h ↦ x h ≤ m) w
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    exact ⟨0, by simp [IsWeightedMedian1D]⟩

/-- Any one-dimensional weighted median `m` minimizes the weighted $\ell_1$ objective
$y \mapsto \sum_{h \in S} w_h |x_h - y|$ over `ℝ`. -/
theorem isWeightedMedian1D_minimizes_abs {M : ℕ} {w x : Fin M → ℝ} {S : Finset (Fin M)}
    (hw : ∀ h ∈ S, 0 ≤ w h) {m : ℝ} (hm : IsWeightedMedian1D w x S m) (y : ℝ) :
    ∑ h ∈ S, w h * |x h - m| ≤ ∑ h ∈ S, w h * |x h - y| := by
  rcases le_or_gt m y with hmy | hym
  · have hsplit_obj : ∀ f : Fin M → ℝ,
        ∑ h ∈ S, f h =
          (∑ h ∈ S.filter (fun h ↦ x h ≤ m), f h) +
            (∑ h ∈ S.filter (fun h ↦ m < x h), f h) := fun f ↦ by
      simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not S (fun h ↦ x h ≤ m) f).symm
    have hsplit_w :
        (∑ h ∈ S.filter (fun h ↦ x h ≤ m), w h) +
          (∑ h ∈ S.filter (fun h ↦ m < x h), w h) = ∑ h ∈ S, w h := by
      simpa only [not_le] using Finset.sum_filter_add_sum_filter_not S (fun h ↦ x h ≤ m) w
    have hle_sum :
        (∑ h ∈ S.filter (fun h ↦ x h ≤ m), w h * |x h - m|) +
          (y - m) * (∑ h ∈ S.filter (fun h ↦ x h ≤ m), w h) ≤
        ∑ h ∈ S.filter (fun h ↦ x h ≤ m), w h * |x h - y| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun h hh ↦ ?_
      have hxm : x h ≤ m := (Finset.mem_filter.mp hh).2
      have hxy : x h ≤ y := le_trans hxm hmy
      rw [abs_of_nonpos (sub_nonpos.mpr hxm), abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring_nf
      exact le_rfl
    have hgt_sum :
        (∑ h ∈ S.filter (fun h ↦ m < x h), w h * |x h - m|) -
          (y - m) * (∑ h ∈ S.filter (fun h ↦ m < x h), w h) ≤
        ∑ h ∈ S.filter (fun h ↦ m < x h), w h * |x h - y| := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun h hh ↦ ?_
      have hmx : m < x h := (Finset.mem_filter.mp hh).2
      rw [abs_of_pos (sub_pos.mpr hmx)]
      have habs : x h - y ≤ |x h - y| := le_abs_self _
      have hwh : 0 ≤ w h := hw h (Finset.mem_filter.mp hh).1
      nlinarith
    have hw_diff :
        0 ≤ (y - m) * ((∑ h ∈ S.filter (fun h ↦ x h ≤ m), w h) -
          (∑ h ∈ S.filter (fun h ↦ m < x h), w h)) := by
      refine mul_nonneg (sub_nonneg.mpr hmy) ?_
      have h2 := hm.2
      linarith
    rw [hsplit_obj (fun h ↦ w h * |x h - m|), hsplit_obj (fun h ↦ w h * |x h - y|)]
    linarith
  · have hsplit_obj : ∀ f : Fin M → ℝ,
        ∑ h ∈ S, f h =
          (∑ h ∈ S.filter (fun h ↦ x h < m), f h) +
            (∑ h ∈ S.filter (fun h ↦ m ≤ x h), f h) := fun f ↦ by
      simpa only [not_lt] using (Finset.sum_filter_add_sum_filter_not S (fun h ↦ x h < m) f).symm
    have hsplit_w :
        (∑ h ∈ S.filter (fun h ↦ x h < m), w h) +
          (∑ h ∈ S.filter (fun h ↦ m ≤ x h), w h) = ∑ h ∈ S, w h := by
      simpa only [not_lt] using Finset.sum_filter_add_sum_filter_not S (fun h ↦ x h < m) w
    have hge_sum :
        (∑ h ∈ S.filter (fun h ↦ m ≤ x h), w h * |x h - m|) +
          (m - y) * (∑ h ∈ S.filter (fun h ↦ m ≤ x h), w h) ≤
        ∑ h ∈ S.filter (fun h ↦ m ≤ x h), w h * |x h - y| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun h hh ↦ ?_
      have hmx : m ≤ x h := (Finset.mem_filter.mp hh).2
      have hyx : y ≤ x h := le_of_lt (lt_of_lt_of_le hym hmx)
      rw [abs_of_nonneg (sub_nonneg.mpr hmx), abs_of_nonneg (sub_nonneg.mpr hyx)]
      ring_nf
      exact le_rfl
    have hlt_sum :
        (∑ h ∈ S.filter (fun h ↦ x h < m), w h * |x h - m|) -
          (m - y) * (∑ h ∈ S.filter (fun h ↦ x h < m), w h) ≤
        ∑ h ∈ S.filter (fun h ↦ x h < m), w h * |x h - y| := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun h hh ↦ ?_
      have hxm : x h < m := (Finset.mem_filter.mp hh).2
      rw [abs_of_neg (sub_neg.mpr hxm)]
      have habs : y - x h ≤ |x h - y| := by
        simpa [abs_sub_comm] using le_abs_self (y - x h)
      have hwh : 0 ≤ w h := hw h (Finset.mem_filter.mp hh).1
      nlinarith
    have hw_diff :
        0 ≤ (m - y) * ((∑ h ∈ S.filter (fun h ↦ m ≤ x h), w h) -
          (∑ h ∈ S.filter (fun h ↦ x h < m), w h)) := by
      refine mul_nonneg (sub_nonneg.mpr (le_of_lt hym)) ?_
      have h1 := hm.1
      linarith
    rw [hsplit_obj (fun h ↦ w h * |x h - m|), hsplit_obj (fun h ↦ w h * |x h - y|)]
    linarith

/-- Chosen one-dimensional weighted median of `x` on `S` with weights `w` (defaulting to `0` if
weights are not nonnegative on `S`). -/
noncomputable def weightedMedian1D {M : ℕ} (w x : Fin M → ℝ) (S : Finset (Fin M)) : ℝ :=
  if hw : ∀ h ∈ S, 0 ≤ w h then Classical.choose (exists_isWeightedMedian1D hw x) else 0

/-- Definitional unfolding for `weightedMedian1D`. -/
theorem weightedMedian1D_def {M : ℕ} (w x : Fin M → ℝ) (S : Finset (Fin M)) :
    weightedMedian1D w x S =
      if hw : ∀ h ∈ S, 0 ≤ w h then Classical.choose (exists_isWeightedMedian1D hw x) else 0 := by
  rfl

lemma isWeightedMedian1D_weightedMedian1D {M : ℕ} {w : Fin M → ℝ} {S : Finset (Fin M)}
    (hw : ∀ h ∈ S, 0 ≤ w h) (x : Fin M → ℝ) :
    IsWeightedMedian1D w x S (weightedMedian1D w x S) := by
  rw [weightedMedian1D_def]
  split_ifs
  exact Classical.choose_spec (exists_isWeightedMedian1D hw x)

/-- Coordinate-wise probability-weighted median vector in `ι → ℝ`, minimizing the weighted
$\ell_1$ cluster dispersion. -/
noncomputable def weightedClusterMedian {ι : Type*} {M : ℕ}
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (S : Finset (Fin M)) : ι → ℝ :=
  fun i ↦ weightedMedian1D p (fun h ↦ η h i) S

/-- Definitional unfolding for `weightedClusterMedian`. -/
theorem weightedClusterMedian_def {ι : Type*} {M : ℕ}
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (S : Finset (Fin M)) :
    weightedClusterMedian p η S = fun i ↦ weightedMedian1D p (fun h ↦ η h i) S := by rfl

@[simp]
lemma weightedClusterMedian_apply {ι : Type*} {M : ℕ}
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (S : Finset (Fin M)) (i : ι) :
    weightedClusterMedian p η S i = weightedMedian1D p (fun h ↦ η h i) S := by rfl

/-- For any cluster `S` with nonnegative weights `∀ h ∈ S, 0 ≤ p h`, `weightedClusterMedian p η S`
minimizes the weighted $\ell_1$ dispersion $\mu \mapsto \sum_{h \in S} p^{(h)} \|\eta^{(h)} -
\mu\|_1$. -/
theorem weightedClusterMedian_minimizes_l1 {ι : Type*} [Fintype ι] {M : ℕ}
    {p : Fin M → ℝ} {S : Finset (Fin M)} (hp : ∀ h ∈ S, 0 ≤ p h)
    (η : Fin M → (ι → ℝ)) (μ : ι → ℝ) :
    ∑ h ∈ S, p h * lpPowDist 1 (η h) (weightedClusterMedian p η S) ≤
      ∑ h ∈ S, p h * lpPowDist 1 (η h) μ := by
  simp only [lpPowDist_def, pow_one, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := S)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact isWeightedMedian1D_minimizes_abs hp (isWeightedMedian1D_weightedMedian1D hp _) (μ i)

/-- Under uniform scenario weights `Optimization.uniformWeights (Fin M)`, `IsWeightedMedian1D`
reduces to the unweighted median cardinality inequalities. -/
theorem isWeightedMedian1D_uniform_iff {M : ℕ} (x : Fin M → ℝ) (S : Finset (Fin M)) (m : ℝ) :
    IsWeightedMedian1D (Optimization.uniformWeights (Fin M)) x S m ↔
      2 * (S.filter (fun h ↦ x h < m)).card ≤ S.card ∧
        2 * (S.filter (fun h ↦ m < x h)).card ≤ S.card := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun h _ ↦ Fin.elim0 h
    subst hS
    simp [IsWeightedMedian1D]
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hinv : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr hMpos
    simp only [IsWeightedMedian1D, Optimization.uniformWeights_apply, Fintype.card_fin,
      Finset.sum_const, nsmul_eq_mul]
    have h1 :
        2 * (((S.filter (fun h ↦ x h < m)).card : ℝ) * (M : ℝ)⁻¹) ≤
          (S.card : ℝ) * (M : ℝ)⁻¹ ↔
          2 * (S.filter (fun h ↦ x h < m)).card ≤ S.card := by
      rw [← mul_assoc, mul_le_mul_iff_left₀ hinv]
      exact_mod_cast Iff.rfl
    have h2 :
        2 * (((S.filter (fun h ↦ m < x h)).card : ℝ) * (M : ℝ)⁻¹) ≤
          (S.card : ℝ) * (M : ℝ)⁻¹ ↔
          2 * (S.filter (fun h ↦ m < x h)).card ≤ S.card := by
      rw [← mul_assoc, mul_le_mul_iff_left₀ hinv]
      exact_mod_cast Iff.rfl
    exact and_congr h1 h2

end WeightedMedian

/-! ### 5. Iterative clustering algorithm and finite monotone convergence -/

section ReductionAlgorithm

/-- Deterministic nearest-center index assignment mapping each scenario $h$ to a representative
$j \in \{0, \dots, \tilde{M} - 1\}$ minimizing $\|\eta^{(h)} - \tilde{\eta}^{(j)}\|_l^l$. -/
noncomputable def nearestCenterAssign {ι : Type*} [Fintype ι] {M M_tilde : ℕ} [NeZero M_tilde]
    (η : Fin M → (ι → ℝ)) (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) : Fin M → Fin M_tilde :=
  fun h ↦ Classical.choose
    (Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin M_tilde ↦ lpPowDist l (η h) (centers j)))

/-- Definitional unfolding for `nearestCenterAssign`. -/
theorem nearestCenterAssign_def {ι : Type*} [Fintype ι] {M M_tilde : ℕ} [NeZero M_tilde]
    (η : Fin M → (ι → ℝ)) (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) :
    nearestCenterAssign η centers l =
      fun h ↦ Classical.choose
        (Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun j : Fin M_tilde ↦ lpPowDist l (η h) (centers j))) := by rfl

lemma lpPowDist_nearestCenterAssign_le {ι : Type*} [Fintype ι] {M M_tilde : ℕ} [NeZero M_tilde]
    (η : Fin M → (ι → ℝ)) (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ)
    (h : Fin M) (j : Fin M_tilde) :
    lpPowDist l (η h) (centers (nearestCenterAssign η centers l h)) ≤
      lpPowDist l (η h) (centers j) := by
  have hspec := Classical.choose_spec
    (Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j' : Fin M_tilde ↦ lpPowDist l (η h) (centers j')))
  rw [nearestCenterAssign, ← hspec.2]
  exact Finset.inf'_le (fun j' : Fin M_tilde ↦ lpPowDist l (η h) (centers j')) (Finset.mem_univ j)

/-- Cluster representative update step: updates nonempty clusters via
`weightedClusterMean` ($l = 2$) or `weightedClusterMedian` ($l = 1$), keeping empty-cluster
centers unchanged. -/
noncomputable def updateClusterCenters {ι : Type*} {M M_tilde : ℕ}
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (C : Fin M_tilde → Finset (Fin M))
    (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) : Fin M_tilde → (ι → ℝ) :=
  fun j ↦
    if (C j).Nonempty then
      if l = 2 then weightedClusterMean p η (C j)
      else if l = 1 then weightedClusterMedian p η (C j)
      else centers j
    else centers j

/-- Definitional unfolding for `updateClusterCenters`. -/
theorem updateClusterCenters_def {ι : Type*} {M M_tilde : ℕ}
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (C : Fin M_tilde → Finset (Fin M))
    (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) :
    updateClusterCenters p η C centers l =
      fun j ↦
        if (C j).Nonempty then
          if l = 2 then weightedClusterMean p η (C j)
          else if l = 1 then weightedClusterMedian p η (C j)
          else centers j
        else centers j := by rfl

@[simp]
lemma updateClusterCenters_apply {ι : Type*} {M M_tilde : ℕ}
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (C : Fin M_tilde → Finset (Fin M))
    (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) (j : Fin M_tilde) :
    updateClusterCenters p η C centers l j =
      if (C j).Nonempty then
        if l = 2 then weightedClusterMean p η (C j)
        else if l = 1 then weightedClusterMedian p η (C j)
        else centers j
      else centers j := by rfl

lemma partitionClusteringLoss_updateClusterCenters_le {ι : Type*} [Fintype ι] {M M_tilde : ℕ}
    {p : Fin M → ℝ} (hp : ∀ h, 0 ≤ p h) (η : Fin M → (ι → ℝ))
    (C : Fin M_tilde → Finset (Fin M)) (centers₁ centers₂ : Fin M_tilde → (ι → ℝ))
    {l : ℕ} (hl : l = 1 ∨ l = 2) :
    partitionClusteringLoss p η C (updateClusterCenters p η C centers₁ l) l ≤
      partitionClusteringLoss p η C centers₂ l := by
  simp only [partitionClusteringLoss_def, updateClusterCenters_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hne : (C j).Nonempty
  · simp only [hne, ↓reduceIte]
    rcases hl with rfl | rfl
    · simp only [↓reduceIte]
      exact weightedClusterMedian_minimizes_l1 (fun h _ ↦ hp h) η (centers₂ j)
    · simp only [↓reduceIte]
      exact weightedClusterMean_minimizes_l2_of_nonneg (fun h _ ↦ hp h) η (centers₂ j)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.sum_empty, le_rfl]

/-- One full iteration of the clustering-based scenario reduction algorithm:
assigns each scenario to its nearest center, forms Voronoi clusters, and updates centers. -/
noncomputable def scenarioReductionStep {ι : Type*} [Fintype ι] {M M_tilde : ℕ} [NeZero M_tilde]
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) :
    Fin M_tilde → (ι → ℝ) :=
  let assign := nearestCenterAssign η centers l
  let C := ProbabilityTheory.voronoiCluster Finset.univ assign
  updateClusterCenters p η C centers l

/-- Definitional unfolding for `scenarioReductionStep`. -/
theorem scenarioReductionStep_def {ι : Type*} [Fintype ι] {M M_tilde : ℕ} [NeZero M_tilde]
    (p : Fin M → ℝ) (η : Fin M → (ι → ℝ)) (centers : Fin M_tilde → (ι → ℝ)) (l : ℕ) :
    scenarioReductionStep p η centers l =
      updateClusterCenters p η
        (ProbabilityTheory.voronoiCluster Finset.univ (nearestCenterAssign η centers l))
        centers l := by rfl

/-- Under uniform scenario weights $p^{(h)} = 1/M$ and $l = 2$, the cluster center update
on any nonempty cluster $\mathcal{C}^{(j)}$ reduces to the unweighted arithmetic centroid
$\frac{1}{|\mathcal{C}^{(j)}|} \sum_{h \in \mathcal{C}^{(j)}} \eta^{(h)}$ (Lemma 1(a),
`root.tex:292`). -/
theorem updateClusterCenters_uniform_l2 {ι : Type*} {M M_tilde : ℕ}
    (η : Fin M → (ι → ℝ)) (C : Fin M_tilde → Finset (Fin M))
    (centers : Fin M_tilde → (ι → ℝ)) {j : Fin M_tilde} (hj : (C j).Nonempty) (i : ι) :
    updateClusterCenters (Optimization.uniformWeights (Fin M)) η C centers 2 j i =
      (∑ h ∈ C j, η h i) / ((C j).card : ℝ) := by
  simp only [updateClusterCenters_apply, hj, ↓reduceIte]
  exact weightedClusterMean_uniform η hj i

/-- Under uniform scenario weights $p^{(h)} = 1/M$ and $l = 1$, each coordinate $i$ of the
updated center on any nonempty cluster $\mathcal{C}^{(j)}$ is an unweighted median of
$\{\eta^{(h)}_i : h \in \mathcal{C}^{(j)}\}$ (Lemma 1(b), `root.tex:293`). -/
theorem updateClusterCenters_uniform_l1 {ι : Type*} {M M_tilde : ℕ}
    (η : Fin M → (ι → ℝ)) (C : Fin M_tilde → Finset (Fin M))
    (centers : Fin M_tilde → (ι → ℝ)) {j : Fin M_tilde} (hj : (C j).Nonempty) (i : ι) :
    let m := updateClusterCenters (Optimization.uniformWeights (Fin M)) η C centers 1 j i
    2 * ((C j).filter (fun h ↦ η h i < m)).card ≤ (C j).card ∧
      2 * ((C j).filter (fun h ↦ m < η h i)).card ≤ (C j).card := by
  dsimp only
  simp only [updateClusterCenters_apply, hj, ↓reduceIte, OfNat.one_ne_ofNat,
    weightedClusterMedian_apply]
  rw [← isWeightedMedian1D_uniform_iff]
  exact isWeightedMedian1D_weightedMedian1D
    (fun h _ ↦ by simp [Optimization.uniformWeights_apply]) (fun h ↦ η h i)

/-- Monotone descent of the clustering objective under one iteration of `scenarioReductionStep`
for $l \in \{1, 2\}$ and nonnegative scenario weights. -/
theorem clusteringLoss_scenarioReductionStep_le {ι : Type*} [Fintype ι] {M M_tilde : ℕ}
    [NeZero M_tilde] {p : Fin M → ℝ} (hp : ∀ h, 0 ≤ p h) (η : Fin M → (ι → ℝ))
    (centers : Fin M_tilde → (ι → ℝ)) {l : ℕ} (hl : l = 1 ∨ l = 2) :
    clusteringLoss p η (scenarioReductionStep p η centers l) l ≤
      clusteringLoss p η centers l := by
  let assign := nearestCenterAssign η centers l
  calc
    clusteringLoss p η (scenarioReductionStep p η centers l) l
      ≤ partitionClusteringLoss p η
          (ProbabilityTheory.voronoiCluster Finset.univ assign)
          (scenarioReductionStep p η centers l) l :=
        clusteringLoss_le_partitionClusteringLoss hp η assign _ l
    _ ≤ partitionClusteringLoss p η
          (ProbabilityTheory.voronoiCluster Finset.univ assign) centers l :=
        partitionClusteringLoss_updateClusterCenters_le hp η _ centers centers hl
    _ = clusteringLoss p η centers l :=
        (clusteringLoss_eq_partitionClusteringLoss_of_nearest p η centers l
          (lpPowDist_nearestCenterAssign_le η centers l)).symm

private lemma clusteringLoss_iterate_antitone {ι : Type*} [Fintype ι] {M M_tilde : ℕ}
    [NeZero M_tilde] {p : Fin M → ℝ} (hp : ∀ h, 0 ≤ p h) (η : Fin M → (ι → ℝ))
    (centers₀ : Fin M_tilde → (ι → ℝ)) {l : ℕ} (hl : l = 1 ∨ l = 2)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    clusteringLoss p η ((scenarioReductionStep p η · l)^[t₂] centers₀) l ≤
      clusteringLoss p η ((scenarioReductionStep p η · l)^[t₁] centers₀) l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact (clusteringLoss_scenarioReductionStep_le hp η _ hl).trans
      (ih (Nat.le_add_right t₁ d))

/-- Unconditional finite convergence of the clustering-based scenario reduction algorithm: for any
nonnegative weights and $l \in \{1, 2\}$, the clustering loss stabilizes within at most
$(2^M)^{\tilde{M}}$ iterations. -/
theorem exists_stationary_iterate {ι : Type*} [Fintype ι] {M M_tilde : ℕ}
    [NeZero M_tilde] {p : Fin M → ℝ} (hp : ∀ h, 0 ≤ p h) (η : Fin M → (ι → ℝ))
    (centers₀ : Fin M_tilde → (ι → ℝ)) {l : ℕ} (hl : l = 1 ∨ l = 2) :
    ∃ k ≤ (2 ^ M) ^ M_tilde,
      clusteringLoss p η ((scenarioReductionStep p η · l)^[k + 1] centers₀) l =
        clusteringLoss p η ((scenarioReductionStep p η · l)^[k] centers₀) l := by
  classical
  set step : (Fin M_tilde → (ι → ℝ)) → (Fin M_tilde → (ι → ℝ)) :=
    fun c ↦ scenarioReductionStep p η c l
  set N : ℕ := (2 ^ M) ^ M_tilde
  by_contra hno
  push Not at hno
  have hstrict : ∀ t ≤ N,
      clusteringLoss p η (step^[t + 1] centers₀) l <
        clusteringLoss p η (step^[t] centers₀) l := by
    intro t ht
    have hle : clusteringLoss p η (step^[t + 1] centers₀) l ≤
        clusteringLoss p η (step^[t] centers₀) l := by
      rw [Function.iterate_succ_apply']
      exact clusteringLoss_scenarioReductionStep_le hp η _ hl
    exact lt_of_le_of_ne hle (hno t ht)
  let lastCluster : ℕ → Fin M_tilde → Finset (Fin M) :=
    Nat.rec (motive := fun _ ↦ Fin M_tilde → Finset (Fin M))
      (fun j ↦
        ProbabilityTheory.voronoiCluster Finset.univ (nearestCenterAssign η centers₀ l) j)
      (fun t prev j ↦
        let C := ProbabilityTheory.voronoiCluster Finset.univ
          (nearestCenterAssign η (step^[t + 1] centers₀) l) j
        if C.Nonempty then C else prev j)
  have hcenter : ∀ (t : ℕ) (j : Fin M_tilde),
      (step^[t + 1] centers₀) j =
        @ite _ (lastCluster t j).Nonempty Finset.decidableNonempty
          (if l = 2 then weightedClusterMean p η (lastCluster t j)
           else if l = 1 then weightedClusterMedian p η (lastCluster t j)
           else centers₀ j)
          (centers₀ j) := by
    intro t
    induction t with
    | zero =>
      intro j
      dsimp only [step, lastCluster]
      rw [Function.iterate_one, scenarioReductionStep_def, updateClusterCenters_apply]
      rfl
    | succ t ih =>
      intro j
      rw [Function.iterate_succ_apply']
      dsimp only [step, lastCluster]
      rw [scenarioReductionStep_def, updateClusterCenters_apply]
      by_cases hne :
          (ProbabilityTheory.voronoiCluster Finset.univ
            (nearestCenterAssign η (step^[t + 1] centers₀) l) j).Nonempty
      · split_ifs <;> first | rfl | omega
      · dsimp only [step] at hne
        simp only [hne, ↓reduceIte]
        exact ih j
  let stateSeq : Fin (N + 1) → (Fin M_tilde → Finset (Fin M)) :=
    fun t ↦ lastCluster t.val
  have hinj : Function.Injective stateSeq := by
    intro t₁ t₂ heq
    by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hc_eq : step^[t₁.val + 1] centers₀ = step^[t₂.val + 1] centers₀ := by
      ext j i
      rw [hcenter t₁.val j, hcenter t₂.val j]
      have hj : lastCluster t₁.val j = lastCluster t₂.val j := congr_fun heq j
      rw [hj]
    have h1 :
        clusteringLoss p η (step^[t₂.val] centers₀) l ≤
          clusteringLoss p η (step^[t₁.val + 1] centers₀) l :=
      clusteringLoss_iterate_antitone hp η centers₀ hl hlt
    have h2 := hstrict t₂.val (Nat.lt_succ_iff.mp t₂.isLt)
    rw [← hc_eq] at h2
    exact not_le_of_gt (lt_of_lt_of_le h2 h1) le_rfl
  have hcard := Fintype.card_le_of_injective stateSeq hinj
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_finset, N] at hcard
  omega

/-- Finite convergence within at most $\tilde{M}^M$ iterations when every
cluster remains nonempty along the trajectory, proved via injectivity of the cluster assignment
maps `Fin (k + 1) → (Fin M → Fin M_tilde)`. -/
theorem exists_stationary_iterate_le_card {ι : Type*} [Fintype ι] {M M_tilde : ℕ}
    [NeZero M_tilde] {p : Fin M → ℝ} (hp : ∀ h, 0 ≤ p h) (η : Fin M → (ι → ℝ))
    (centers₀ : Fin M_tilde → (ι → ℝ)) {l : ℕ} (hl : l = 1 ∨ l = 2)
    (hnonempty : ∀ t ≤ M_tilde ^ M, ∀ j : Fin M_tilde,
      (ProbabilityTheory.voronoiCluster Finset.univ
        (nearestCenterAssign η ((scenarioReductionStep p η · l)^[t] centers₀) l) j).Nonempty) :
    ∃ k ≤ M_tilde ^ M,
      clusteringLoss p η ((scenarioReductionStep p η · l)^[k + 1] centers₀) l =
        clusteringLoss p η ((scenarioReductionStep p η · l)^[k] centers₀) l := by
  set step : (Fin M_tilde → (ι → ℝ)) → (Fin M_tilde → (ι → ℝ)) :=
    fun c ↦ scenarioReductionStep p η c l
  set N : ℕ := M_tilde ^ M
  by_contra hno
  push Not at hno
  have hstrict : ∀ t ≤ N,
      clusteringLoss p η (step^[t + 1] centers₀) l <
        clusteringLoss p η (step^[t] centers₀) l := by
    intro t ht
    have hle : clusteringLoss p η (step^[t + 1] centers₀) l ≤
        clusteringLoss p η (step^[t] centers₀) l := by
      rw [Function.iterate_succ_apply']
      exact clusteringLoss_scenarioReductionStep_le hp η _ hl
    exact lt_of_le_of_ne hle (hno t ht)
  let assignSeq : Fin (N + 1) → (Fin M → Fin M_tilde) :=
    fun t ↦ nearestCenterAssign η (step^[t.val] centers₀) l
  have hinj : Function.Injective assignSeq := by
    intro t₁ t₂ heq
    by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have ht₂_le : t₂.val ≤ N := Nat.lt_succ_iff.mp t₂.isLt
    have hc_eq : step^[t₁.val + 1] centers₀ = step^[t₂.val + 1] centers₀ := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      ext j i
      dsimp only [step]
      rw [scenarioReductionStep_def, scenarioReductionStep_def,
        updateClusterCenters_apply, updateClusterCenters_apply]
      have hj :
          ProbabilityTheory.voronoiCluster Finset.univ (assignSeq t₁) j =
            ProbabilityTheory.voronoiCluster Finset.univ (assignSeq t₂) j :=
        congrArg (fun a ↦ ProbabilityTheory.voronoiCluster Finset.univ a j) heq
      have hne₂ :
          (ProbabilityTheory.voronoiCluster Finset.univ (assignSeq t₂) j).Nonempty :=
        hnonempty t₂.val ht₂_le j
      have hne₁ :
          (ProbabilityTheory.voronoiCluster Finset.univ (assignSeq t₁) j).Nonempty :=
        hj ▸ hne₂
      change (if (ProbabilityTheory.voronoiCluster Finset.univ (assignSeq t₁) j).Nonempty then
          if l = 2 then weightedClusterMean p η
            (ProbabilityTheory.voronoiCluster Finset.univ (assignSeq t₁) j)
          else if l = 1 then weightedClusterMedian p η
            (ProbabilityTheory.voronoiCluster Finset.univ (assignSeq t₁) j)
          else step^[t₁.val] centers₀ j
        else step^[t₁.val] centers₀ j) i =
        (if (ProbabilityTheory.voronoiCluster Finset.univ (assignSeq t₂) j).Nonempty then
          if l = 2 then weightedClusterMean p η
            (ProbabilityTheory.voronoiCluster Finset.univ (assignSeq t₂) j)
          else if l = 1 then weightedClusterMedian p η
            (ProbabilityTheory.voronoiCluster Finset.univ (assignSeq t₂) j)
          else step^[t₂.val] centers₀ j
        else step^[t₂.val] centers₀ j) i
      split_ifs
      all_goals first | rw [hj] | omega
    have h1 :
        clusteringLoss p η (step^[t₂.val] centers₀) l ≤
          clusteringLoss p η (step^[t₁.val + 1] centers₀) l :=
      clusteringLoss_iterate_antitone hp η centers₀ hl hlt
    have h2 := hstrict t₂.val ht₂_le
    rw [← hc_eq] at h2
    exact not_le_of_gt (lt_of_lt_of_le h2 h1) le_rfl
  have hcard := Fintype.card_le_of_injective assignSeq hinj
  simp only [Fintype.card_fin, Fintype.card_fun, N] at hcard
  omega

end ReductionAlgorithm

end Papers.arxiv_2404_07746

end
