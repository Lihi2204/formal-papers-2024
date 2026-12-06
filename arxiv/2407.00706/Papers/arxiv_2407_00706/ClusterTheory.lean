module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Waqas Bin Hamed, Hans De
   Sterck, "Sum-of-norms regularized Nonnegative Matrix Factorization", arXiv:2407.00706 (v1),
   https://arxiv.org/abs/2407.00706v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00706.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cluster Decomposition and Extremal $\mathrm{SON}_{2,0}$ Theory

Formalization of Section 2.1 of Ang, Bin Hamed, and De Sterck on cluster
decompositions of the sum-of-norms regularizers $\mathrm{SON}_{2,1}$ and $\mathrm{SON}_{2,0}$, the
cluster-size / centroid-diameter upper bound on $\mathrm{SON}_{2,1}$, and the extremal
characterization showing that $\mathrm{SON}_{2,0}$ attains its minimum $(K - 1)(2n - K)$ at
maximal cluster imbalance $(n - K + 1, 1, \dots, 1)$.

## Main declarations

- `IsClusterAssignment`, `clusterCard`, `HasClusterCentroids`: surjective cluster assignments
  into $K$ nonempty clusters, cluster cardinalities $|C_k|$, and centroid representations.
- `son21_eq_sum_clusterCard`, `son21Graph_five_col_three_cluster_example`: exact cluster-size
  decomposition of $\mathrm{SON}_{2,1}(\mathbf{X})$ and the 5-column, 3-cluster example.
- `son20_eq_sum_clusterCard`, `son20_eq_sq_sub_sum_sq`: exact cluster-size decomposition
  $\mathrm{SON}_{2,0}(\mathbf{X}) = \sum_{k_1 \ne k_2} |C_{k_1}| |C_{k_2}| = n^2 - \sum_k |C_k|^2$
  for distinct cluster centroids.
- `son21_le_max_card_mul_max_dist_mul`, `son21Graph_le_max_card_mul_max_dist_mul`,
  `son21_cluster_upper_bound_counterexample`: repaired cluster upper bound incorporating the
  factor $K - 1$ together with a $4 \times 4$ equidistant-simplex counterexample to the missing
  $(K - 1)$ factor in the source display.
- `maximalImbalanceSizes`, `sum_sq_le_maximal_imbalance`, `sum_ne_mul_ge_maximal_imbalance`,
  `son20_ge_maximal_imbalance`, `exists_matrix_son20_eq_maximal_imbalance`: Lemma 1, proving
  that maximal cluster imbalance $(n - K + 1, 1, \dots, 1)$
  uniquely minimizes $\mathrm{SON}_{2,0}(\mathbf{X})$ at $(K - 1)(2n - K)$.

## Source correspondence

- `main.tex` (`arXiv:2407.00706v1`), Section 2.1:
  - Lines 393–398: 5-column, 3-cluster identity (`son21Graph_five_col_three_cluster_example`).
  - Lines 423–440: cluster decomposition of $\mathrm{SON}_{2,1}$ (`son21_eq_sum_clusterCard`) and
    repaired upper bound (`son21_le_max_card_mul_max_dist_mul`,
    `son21_cluster_upper_bound_counterexample`).
  - Lines 445–454, Lemma 1: cluster decomposition and maximal-imbalance
    minimum of $\mathrm{SON}_{2,0}$ (`son20_eq_sum_clusterCard`, `son20_ge_maximal_imbalance`,
    `exists_matrix_son20_eq_maximal_imbalance`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2407_00706

/-! ### Cluster Assignments and Centroid Representations -/

/-- Surjective cluster assignment partitioning $n$ columns into $K$ nonempty clusters
$C_k = \{i \in \mathrm{Fin}\ n : \mathrm{assign}(i) = k\}$. -/
@[expose, nolint defsWithUnderscore]
def IsClusterAssignment {n K : ℕ} (assign : Fin n → Fin K) : Prop :=
  ∀ k : Fin K, ∃ i : Fin n, assign i = k

theorem isClusterAssignment_def {n K : ℕ} (assign : Fin n → Fin K) :
    IsClusterAssignment assign = ∀ k : Fin K, ∃ i : Fin n, assign i = k := rfl

@[grind =]
theorem isClusterAssignment_iff {n K : ℕ} {assign : Fin n → Fin K} :
    IsClusterAssignment assign ↔ ∀ k : Fin K, ∃ i : Fin n, assign i = k := Iff.rfl

/-- Cardinality $|C_k|$ of cluster $k$ under assignment `assign`. -/
@[expose, nolint defsWithUnderscore]
def clusterCard {n K : ℕ} (assign : Fin n → Fin K) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ assign i = k).card

theorem clusterCard_def {n K : ℕ} (assign : Fin n → Fin K) (k : Fin K) :
    clusterCard assign k = (Finset.univ.filter fun i : Fin n ↦ assign i = k).card := rfl

@[simp, grind =]
theorem clusterCard_apply {n K : ℕ} (assign : Fin n → Fin K) (k : Fin K) :
    clusterCard assign k = (Finset.univ.filter fun i : Fin n ↦ assign i = k).card := rfl

/-- Centroid representation asserting that every column $\mathbf{x}_i$ of $\mathbf{X}$ equals
the centroid $\mathbf{c}_{\mathrm{assign}(i)}$ of its assigned cluster. -/
@[expose, nolint defsWithUnderscore]
def HasClusterCentroids {m n K : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (assign : Fin n → Fin K) (c : Fin K → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ i : Fin n, colVec X i = c (assign i)

theorem hasClusterCentroids_def {m n K : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (assign : Fin n → Fin K) (c : Fin K → EuclideanSpace ℝ (Fin m)) :
    HasClusterCentroids X assign c = ∀ i : Fin n, colVec X i = c (assign i) := rfl

@[grind =]
theorem hasClusterCentroids_iff {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {assign : Fin n → Fin K} {c : Fin K → EuclideanSpace ℝ (Fin m)} :
    HasClusterCentroids X assign c ↔ ∀ i : Fin n, colVec X i = c (assign i) := Iff.rfl

/-- The cluster sizes $|C_1|, \dots, |C_K|$ partition the $n$ columns: $\sum_k |C_k| = n$. -/
theorem sum_clusterCard_eq {n K : ℕ} (assign : Fin n → Fin K) :
    ∑ k : Fin K, clusterCard assign k = n := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin K)))
    (f := assign) (fun _ _ ↦ Finset.mem_univ _)
  simpa [clusterCard_def] using hpart.symm

/-- Every cluster in a surjective cluster assignment is nonempty: $1 \le |C_k|$. -/
theorem one_le_clusterCard {n K : ℕ} {assign : Fin n → Fin K}
    (hassign : IsClusterAssignment assign) (k : Fin K) :
    1 ≤ clusterCard assign k := by
  obtain ⟨i, hi⟩ := hassign k
  rw [clusterCard_def]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- A surjective assignment of $n$ columns into $K$ clusters implies $K \le n$. -/
theorem le_of_isClusterAssignment {n K : ℕ} {assign : Fin n → Fin K}
    (hassign : IsClusterAssignment assign) :
    K ≤ n := by
  calc K = ∑ _k : Fin K, 1 := by simp
    _ ≤ ∑ k : Fin K, clusterCard assign k :=
      Finset.sum_le_sum fun k _ ↦ one_le_clusterCard hassign k
    _ = n := sum_clusterCard_eq assign

/-! ### Cluster Decomposition of $\mathrm{SON}_{2,1}$ and $\mathrm{SON}_{2,0}$ -/

/-- Cluster decomposition of $\mathrm{SON}_{2,1}(\mathbf{X})$ (Section 2.1, Eq. at line 430):
$\mathrm{SON}_{2,1}(\mathbf{X}) =
\sum_{k_1, k_2} |C_{k_1}| |C_{k_2}| \|\mathbf{c}_{k_1} - \mathbf{c}_{k_2}\|_2$. -/
theorem son21_eq_sum_clusterCard {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {assign : Fin n → Fin K} {c : Fin K → EuclideanSpace ℝ (Fin m)}
    (hc : HasClusterCentroids X assign c) :
    son21 X = ∑ k₁ : Fin K, ∑ k₂ : Fin K,
      (clusterCard assign k₁ : ℝ) * (clusterCard assign k₂ : ℝ) * ‖c k₁ - c k₂‖ := by
  rw [son21_def]
  have hcol : (∑ i : Fin n, ∑ j : Fin n, ‖colVec X i - colVec X j‖) =
      ∑ i : Fin n, ∑ j : Fin n, ‖c (assign i) - c (assign j)‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc i, hc j]
  rw [hcol]
  have hinner (i : Fin n) : (∑ j : Fin n, ‖c (assign i) - c (assign j)‖) =
      ∑ k₂ : Fin K, (clusterCard assign k₂ : ℝ) * ‖c (assign i) - c k₂‖ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := assign) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hconst : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ assign j = k₂),
        ‖c (assign i) - c (assign j)‖) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ assign j = k₂),
          ‖c (assign i) - c k₂‖ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, clusterCard_def]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := assign) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  have houter : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ assign i = k₁),
      ∑ k₂ : Fin K, (clusterCard assign k₂ : ℝ) * ‖c (assign i) - c k₂‖) =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ assign i = k₁),
        ∑ k₂ : Fin K, (clusterCard assign k₂ : ℝ) * ‖c k₁ - c k₂‖ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [houter, Finset.sum_const, nsmul_eq_mul, clusterCard_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ by ring

/-- Off-diagonal cluster decomposition of $\mathrm{SON}_{2,1}(\mathbf{X})$ summing over distinct
clusters $k_1 \ne k_2$. -/
theorem son21_eq_sum_ne_clusterCard {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {assign : Fin n → Fin K} {c : Fin K → EuclideanSpace ℝ (Fin m)}
    (hc : HasClusterCentroids X assign c) :
    son21 X = ∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁,
      (clusterCard assign k₁ : ℝ) * (clusterCard assign k₂ : ℝ) * ‖c k₁ - c k₂‖ := by
  rw [son21_eq_sum_clusterCard hc]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁), sub_self, norm_zero, mul_zero, zero_add]

/-- Five-column, three-cluster example from Section 2.1 (lines 393–398): for
$\mathbf{X} = [\mathbf{c}_1 \mid \mathbf{c}_2 \mid \mathbf{c}_3 \ \mathbf{c}_3 \ \mathbf{c}_3]$,
$\mathrm{SON}_{2,1}^{\mathrm{graph}}(\mathbf{X}) = \|\mathbf{c}_1 - \mathbf{c}_2\|_2
+ 3\|\mathbf{c}_1 - \mathbf{c}_3\|_2 + 3\|\mathbf{c}_2 - \mathbf{c}_3\|_2$. -/
theorem son21Graph_five_col_three_cluster_example {m : ℕ}
    (c₁ c₂ c₃ : EuclideanSpace ℝ (Fin m)) :
    let c : Fin 3 → EuclideanSpace ℝ (Fin m) :=
      fun k ↦ if k = 0 then c₁ else if k = 1 then c₂ else c₃
    let assign : Fin 5 → Fin 3 :=
      fun j ↦ if j.val = 0 then 0 else if j.val = 1 then 1 else 2
    let X : Matrix (Fin m) (Fin 5) ℝ := Matrix.of fun i j ↦ c (assign j) i
    son21Graph X = ‖c₁ - c₂‖ + 3 * ‖c₁ - c₃‖ + 3 * ‖c₂ - c₃‖ := by
  intro c assign X
  have hc : HasClusterCentroids X assign c := by
    intro j
    ext i
    rfl
  have h21 := son21_eq_sum_clusterCard hc
  have hgraph := son21_eq_two_mul_son21Graph X
  have hcard0 : clusterCard assign 0 = 1 := by decide
  have hcard1 : clusterCard assign 1 = 1 := by decide
  have hcard2 : clusterCard assign 2 = 3 := by decide
  rw [Fin.sum_univ_three] at h21
  simp only [Fin.sum_univ_three, hcard0, hcard1, hcard2, Nat.cast_one, Nat.cast_ofNat, c,
    ↓reduceIte, Fin.isValue, Fin.reduceEq, one_ne_zero, sub_self, norm_zero,
    mul_zero, zero_add, add_zero, one_mul] at h21
  have hsym12 : ‖c₂ - c₁‖ = ‖c₁ - c₂‖ := norm_sub_rev c₂ c₁
  have hsym13 : ‖c₃ - c₁‖ = ‖c₁ - c₃‖ := norm_sub_rev c₃ c₁
  have hsym23 : ‖c₃ - c₂‖ = ‖c₂ - c₃‖ := norm_sub_rev c₃ c₂
  linarith

/-- Cluster decomposition of $\mathrm{SON}_{2,0}(\mathbf{X})$ for distinct cluster centroids
(Lemma 1):
$\mathrm{SON}_{2,0}(\mathbf{X}) = \sum_{k_1 \ne k_2} |C_{k_1}| |C_{k_2}|$. -/
theorem son20_eq_sum_clusterCard {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {assign : Fin n → Fin K} {c : Fin K → EuclideanSpace ℝ (Fin m)}
    (hc : HasClusterCentroids X assign c) (hinj : Function.Injective c) :
    son20 X = ∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁,
      clusterCard assign k₁ * clusterCard assign k₂ := by
  classical
  rw [son20_def]
  have hfilter : @Finset.filter (Fin n × Fin n)
      (fun p ↦ colVec X p.1 ≠ colVec X p.2) (Classical.decPred _)
      (Finset.univ ×ˢ Finset.univ) =
      (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ assign p.1 ≠ assign p.2 := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, hc i, hc j]
    exact ⟨fun h hassign ↦ h (congrArg c hassign), fun h hc_eq ↦ h (hinj hc_eq)⟩
  rw [hfilter, Finset.card_filter, Finset.univ_product_univ, Fintype.sum_prod_type]
  have hinner (i : Fin n) : (∑ j : Fin n, if assign i ≠ assign j then 1 else 0) =
      ∑ k₂ : Fin K, clusterCard assign k₂ * (if assign i ≠ k₂ then 1 else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := assign) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hconst : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ assign j = k₂),
        if assign i ≠ assign j then 1 else 0) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ assign j = k₂),
          if assign i ≠ k₂ then 1 else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, clusterCard_def]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := assign) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  have houter : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ assign i = k₁),
      ∑ k₂ : Fin K, clusterCard assign k₂ * (if assign i ≠ k₂ then 1 else 0)) =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ assign i = k₁),
        ∑ k₂ : Fin K, clusterCard assign k₂ * (if k₁ ≠ k₂ then 1 else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [houter, Finset.sum_const, smul_eq_mul, clusterCard_def, Finset.mul_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
  have hne : k₁ ≠ k₂ := (Finset.ne_of_mem_erase hk₂).symm
  simp [hne]

/-- Decomposition of the squared sum $(\sum_k s_k)^2$ into diagonal squares and off-diagonal
products $\sum_{k_1 \ne k_2} s_{k_1} s_{k_2}$. -/
theorem sum_ne_mul_add_sum_sq {K : ℕ} (sz : Fin K → ℕ) :
    (∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁, sz k₁ * sz k₂) + ∑ k : Fin K, sz k ^ 2 =
      (∑ k : Fin K, sz k) ^ 2 := by
  rw [sq, Finset.sum_mul]
  have hrow (k₁ : Fin K) :
      (∑ k₂ ∈ Finset.univ.erase k₁, sz k₁ * sz k₂) + sz k₁ ^ 2 =
        sz k₁ * ∑ k₂ : Fin K, sz k₂ := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₁), sq, add_comm]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k₁ _ ↦ hrow k₁

/-- Complementary-squares formula for $\mathrm{SON}_{2,0}(\mathbf{X})$:
$\mathrm{SON}_{2,0}(\mathbf{X}) = n^2 - \sum_{k=1}^K |C_k|^2$. -/
theorem son20_eq_sq_sub_sum_sq {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {assign : Fin n → Fin K} {c : Fin K → EuclideanSpace ℝ (Fin m)}
    (hc : HasClusterCentroids X assign c) (hinj : Function.Injective c) :
    son20 X = n ^ 2 - ∑ k : Fin K, clusterCard assign k ^ 2 := by
  rw [son20_eq_sum_clusterCard hc hinj]
  refine Nat.eq_sub_of_add_eq ?_
  rw [sum_ne_mul_add_sum_sq, sum_clusterCard_eq]

/-! ### Repaired Cluster Upper Bound on $\mathrm{SON}_{2,1}$ and Counterexample -/

/-- Repaired upper bound on $\mathrm{SON}_{2,1}(\mathbf{X})$ in terms of maximum cluster size,
maximum centroid distance, column count $n$, and $K - 1$:
$\mathrm{SON}_{2,1}(\mathbf{X}) \le
(\max_k |C_k|)(\max_{k_1,k_2} \|\mathbf{c}_{k_1} - \mathbf{c}_{k_2}\|_2)\, n (K - 1)$. -/
theorem son21_le_max_card_mul_max_dist_mul {m n K Cmax : ℕ} {Dmax : ℝ}
    {X : Matrix (Fin m) (Fin n) ℝ} {assign : Fin n → Fin K}
    {c : Fin K → EuclideanSpace ℝ (Fin m)}
    (hc : HasClusterCentroids X assign c)
    (hC : ∀ k : Fin K, clusterCard assign k ≤ Cmax)
    (hD : ∀ k₁ k₂ : Fin K, ‖c k₁ - c k₂‖ ≤ Dmax) :
    son21 X ≤ (Cmax : ℝ) * Dmax * (n : ℝ) * ((K - 1 : ℕ) : ℝ) := by
  rw [son21_eq_sum_ne_clusterCard hc]
  have hterm : (∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁,
      (clusterCard assign k₁ : ℝ) * (clusterCard assign k₂ : ℝ) * ‖c k₁ - c k₂‖) ≤
      ∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁,
        (Cmax : ℝ) * Dmax * (clusterCard assign k₂ : ℝ) := by
    refine Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦ ?_
    have hC1 : (clusterCard assign k₁ : ℝ) ≤ (Cmax : ℝ) := Nat.cast_le.mpr (hC k₁)
    have hD12 : ‖c k₁ - c k₂‖ ≤ Dmax := hD k₁ k₂
    have h12 : (clusterCard assign k₁ : ℝ) * ‖c k₁ - c k₂‖ ≤ (Cmax : ℝ) * Dmax :=
      mul_le_mul hC1 hD12 (norm_nonneg _) (Nat.cast_nonneg _)
    calc (clusterCard assign k₁ : ℝ) * (clusterCard assign k₂ : ℝ) * ‖c k₁ - c k₂‖
        = ((clusterCard assign k₁ : ℝ) * ‖c k₁ - c k₂‖) * (clusterCard assign k₂ : ℝ) := by ring
      _ ≤ ((Cmax : ℝ) * Dmax) * (clusterCard assign k₂ : ℝ) :=
          mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg _)
      _ = (Cmax : ℝ) * Dmax * (clusterCard assign k₂ : ℝ) := by ring
  have hswap : (∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁,
      (Cmax : ℝ) * Dmax * (clusterCard assign k₂ : ℝ)) =
      (Cmax : ℝ) * Dmax * (n : ℝ) * ((K - 1 : ℕ) : ℝ) := by
    have herase (k₁ : Fin K) : (∑ k₂ ∈ Finset.univ.erase k₁,
        (Cmax : ℝ) * Dmax * (clusterCard assign k₂ : ℝ)) =
        ∑ k₂ : Fin K, if k₂ ≠ k₁ then (Cmax : ℝ) * Dmax * (clusterCard assign k₂ : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_ne']
    simp_rw [herase]
    rw [Finset.sum_comm]
    have hinner (k₂ : Fin K) : (∑ k₁ : Fin K,
        if k₂ ≠ k₁ then (Cmax : ℝ) * Dmax * (clusterCard assign k₂ : ℝ) else 0) =
        ((K - 1 : ℕ) : ℝ) * ((Cmax : ℝ) * Dmax * (clusterCard assign k₂ : ℝ)) := by
      have hne_comm : (∑ k₁ : Fin K,
          if k₂ ≠ k₁ then (Cmax : ℝ) * Dmax * (clusterCard assign k₂ : ℝ) else 0) =
          ∑ k₁ : Fin K,
            if k₁ ≠ k₂ then (Cmax : ℝ) * Dmax * (clusterCard assign k₂ : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        by_cases hk : k₁ = k₂
        · subst hk; simp
        · have hk' : k₂ ≠ k₁ := Ne.symm hk
          simp [hk, hk']
      rw [hne_comm, ← Finset.sum_filter, Finset.filter_ne', Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ k₂), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hinner]
    have hsum_cast : (∑ k₂ : Fin K, (clusterCard assign k₂ : ℝ)) = (n : ℝ) := by
      exact_mod_cast sum_clusterCard_eq assign
    calc ∑ k₂ : Fin K, ((K - 1 : ℕ) : ℝ) * ((Cmax : ℝ) * Dmax * (clusterCard assign k₂ : ℝ))
        = ((K - 1 : ℕ) : ℝ) * ∑ k₂ : Fin K, ((Cmax : ℝ) * Dmax * (clusterCard assign k₂ : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = ((K - 1 : ℕ) : ℝ) * ((Cmax : ℝ) * Dmax * ∑ k₂ : Fin K, (clusterCard assign k₂ : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = ((K - 1 : ℕ) : ℝ) * ((Cmax : ℝ) * Dmax * (n : ℝ)) := by rw [hsum_cast]
      _ = (Cmax : ℝ) * Dmax * (n : ℝ) * ((K - 1 : ℕ) : ℝ) := by ring
  linarith

/-- Repaired upper bound on the unordered complete-graph regularizer
$\mathrm{SON}_{2,1}^{\mathrm{graph}}(\mathbf{X})$:
$\mathrm{SON}_{2,1}^{\mathrm{graph}}(\mathbf{X}) \le \frac{1}{2} C_{\max} D_{\max} n (K - 1)$. -/
theorem son21Graph_le_max_card_mul_max_dist_mul {m n K Cmax : ℕ} {Dmax : ℝ}
    {X : Matrix (Fin m) (Fin n) ℝ} {assign : Fin n → Fin K}
    {c : Fin K → EuclideanSpace ℝ (Fin m)}
    (hc : HasClusterCentroids X assign c)
    (hC : ∀ k : Fin K, clusterCard assign k ≤ Cmax)
    (hD : ∀ k₁ k₂ : Fin K, ‖c k₁ - c k₂‖ ≤ Dmax) :
    son21Graph X ≤ (Cmax : ℝ) * Dmax * (n : ℝ) * ((K - 1 : ℕ) : ℝ) / 2 := by
  have h21 := son21_le_max_card_mul_max_dist_mul hc hC hD
  have hgraph := son21_eq_two_mul_son21Graph X
  linarith

/-- Counterexample to the missing $(K - 1)$ factor in Section 2.1 (line 439): taking $n = K = 4$
columns given by $(1/\sqrt{2})\mathbf{e}_k \in \mathbb{R}^4$ yields $4$ singleton clusters
($\max_k |C_k| = 1$) at pairwise Euclidean distance $1$, for which
$\mathrm{SON}_{2,1}^{\mathrm{graph}}(\mathbf{X}) = 6 > 4 = 1 \cdot 1 \cdot 4$. -/
theorem son21_cluster_upper_bound_counterexample :
    ∃ (X : Matrix (Fin 4) (Fin 4) ℝ) (assign : Fin 4 → Fin 4)
      (c : Fin 4 → EuclideanSpace ℝ (Fin 4)),
      IsClusterAssignment assign ∧
      HasClusterCentroids X assign c ∧
      (∀ k : Fin 4, clusterCard assign k = 1) ∧
      (∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → ‖c k₁ - c k₂‖ = 1) ∧
      son21Graph X = 6 ∧
      (1 : ℝ) * 1 * 4 < son21Graph X := by
  let c : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
    fun k ↦ WithLp.toLp 2 (fun i : Fin 4 ↦ if i = k then 1 / Real.sqrt 2 else 0)
  let assign : Fin 4 → Fin 4 := id
  let X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ c j i
  have hassign : IsClusterAssignment assign := fun k ↦ ⟨k, rfl⟩
  have hc : HasClusterCentroids X assign c := by
    intro j
    ext i
    rfl
  have hcard : ∀ k : Fin 4, clusterCard assign k = 1 := by
    intro k
    have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ assign i = k) = {k} := by
      ext i
      simp [assign]
    rw [clusterCard_def, hfilt, Finset.card_singleton]
  have hdist : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → ‖c k₁ - c k₂‖ = 1 := by
    intro k₁ k₂ hne
    have hsq : ‖c k₁ - c k₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, c]
      rw [Fin.sum_univ_four]
      have h0 : 0 ≤ (2 : ℝ) := by norm_num
      have hsqrt : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [one_div, inv_pow, Real.sq_sqrt h0]
        norm_num
      fin_cases k₁ <;> fin_cases k₂ <;> simp_all <;> norm_num
    have hnonneg : 0 ≤ ‖c k₁ - c k₂‖ := norm_nonneg _
    nlinarith
  have h21 : son21 X = 12 := by
    rw [son21_eq_sum_ne_clusterCard hc]
    have hrow (k₁ : Fin 4) : (∑ k₂ ∈ Finset.univ.erase k₁,
        (clusterCard assign k₁ : ℝ) * (clusterCard assign k₂ : ℝ) * ‖c k₁ - c k₂‖) = 3 := by
      have hterm : (∑ k₂ ∈ Finset.univ.erase k₁,
          (clusterCard assign k₁ : ℝ) * (clusterCard assign k₂ : ℝ) * ‖c k₁ - c k₂‖) =
          ∑ _k₂ ∈ Finset.univ.erase k₁, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
        have hne : k₁ ≠ k₂ := (Finset.ne_of_mem_erase hk₂).symm
        rw [hcard k₁, hcard k₂, hdist k₁ k₂ hne]
        norm_num
      rw [hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₁),
        Finset.card_univ, Fintype.card_fin]
      norm_num
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hgraph : son21Graph X = 6 := by
    have h2 := son21_eq_two_mul_son21Graph X
    linarith
  refine ⟨X, assign, c, hassign, hc, hcard, hdist, hgraph, ?_⟩
  linarith

/-! ### Lemma 1 (`lem:SON20min`): Maximal Cluster Imbalance Minimizes $\mathrm{SON}_{2,0}$ -/

/-- Extremal cluster-size configuration $(n - K + 1, 1, \dots, 1)$ achieving maximal cluster
imbalance for $n$ columns partitioned into $K$ nonempty clusters. -/
@[expose, nolint defsWithUnderscore]
def maximalImbalanceSizes (n K : ℕ) (k : Fin K) : ℕ :=
  if k.val = 0 then n - K + 1 else 1

theorem maximalImbalanceSizes_def (n K : ℕ) (k : Fin K) :
    maximalImbalanceSizes n K k = if k.val = 0 then n - K + 1 else 1 := rfl

@[simp, grind =]
theorem maximalImbalanceSizes_apply (n K : ℕ) (k : Fin K) :
    maximalImbalanceSizes n K k = if k.val = 0 then n - K + 1 else 1 := rfl

/-- Every cluster in `maximalImbalanceSizes` has size at least $1$. -/
theorem one_le_maximalImbalanceSizes (n K : ℕ) (k : Fin K) :
    1 ≤ maximalImbalanceSizes n K k := by
  rw [maximalImbalanceSizes_def]
  split_ifs <;> omega

/-- The sizes in `maximalImbalanceSizes n K` sum to $n$ whenever $1 \le K \le n$. -/
theorem sum_maximalImbalanceSizes {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) :
    ∑ k : Fin K, maximalImbalanceSizes n K k = n := by
  let k₀ : Fin K := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  have hk₀ : maximalImbalanceSizes n K k₀ = n - K + 1 := by
    simp [k₀]
  have hrest : (∑ k ∈ Finset.univ.erase k₀, maximalImbalanceSizes n K k) = K - 1 := by
    have hconst : (∑ k ∈ Finset.univ.erase k₀, maximalImbalanceSizes n K k) =
        ∑ _k ∈ Finset.univ.erase k₀, 1 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k.val ≠ 0 := by
        intro h0
        apply Finset.ne_of_mem_erase hk
        exact Fin.ext h0
      simp [hne]
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Sum of squares of `maximalImbalanceSizes n K` equals $(n - K + 1)^2 + (K - 1)$. -/
theorem sum_sq_maximalImbalanceSizes {n K : ℕ} (hK : 1 ≤ K) :
    ∑ k : Fin K, maximalImbalanceSizes n K k ^ 2 = (n - K + 1) ^ 2 + (K - 1) := by
  let k₀ : Fin K := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  have hk₀ : maximalImbalanceSizes n K k₀ ^ 2 = (n - K + 1) ^ 2 := by
    simp [k₀]
  have hrest : (∑ k ∈ Finset.univ.erase k₀, maximalImbalanceSizes n K k ^ 2) = K - 1 := by
    have hconst : (∑ k ∈ Finset.univ.erase k₀, maximalImbalanceSizes n K k ^ 2) =
        ∑ _k ∈ Finset.univ.erase k₀, 1 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k.val ≠ 0 := by
        intro h0
        apply Finset.ne_of_mem_erase hk
        exact Fin.ext h0
      simp [hne]
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hk₀, hrest]

/-- Off-diagonal pairwise product sum of `maximalImbalanceSizes n K` equals $(K - 1)(2n - K)$. -/
theorem sum_ne_mul_maximalImbalanceSizes {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) :
    (∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁,
      maximalImbalanceSizes n K k₁ * maximalImbalanceSizes n K k₂) =
      (K - 1) * (2 * n - K) := by
  have htot := sum_ne_mul_add_sum_sq (maximalImbalanceSizes n K)
  rw [sum_maximalImbalanceSizes hK hKn, sum_sq_maximalImbalanceSizes hK] at htot
  have hid : (K - 1) * (2 * n - K) + ((n - K + 1) ^ 2 + (K - 1)) = n ^ 2 := by
    zify [hK, hKn, show K ≤ 2 * n by omega]
    ring
  omega

/-- Maximal cluster imbalance maximizes the sum of squared cluster sizes among all positive
$K$-part compositions of $n$: $\sum_{k=1}^K s_k^2 \le (n - K + 1)^2 + (K - 1)$. -/
theorem sum_sq_le_maximal_imbalance {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n)
    {sz : Fin K → ℕ} (hpos : ∀ k : Fin K, 1 ≤ sz k) (hsum : ∑ k : Fin K, sz k = n) :
    ∑ k : Fin K, sz k ^ 2 ≤ (n - K + 1) ^ 2 + (K - 1) := by
  let d : Fin K → ℕ := fun k ↦ sz k - 1
  have hsz (k : Fin K) : sz k = d k + 1 := by
    have := hpos k
    dsimp [d]
    omega
  have hd_sum : ∑ k : Fin K, d k = n - K := by
    have h1 : ∑ k : Fin K, (d k + 1) = n := by
      simp_rw [← hsz]
      exact hsum
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1
    omega
  have hd_sq_le : ∑ k : Fin K, d k ^ 2 ≤ (∑ k : Fin K, d k) ^ 2 := by
    have hsplit := sum_ne_mul_add_sum_sq d
    omega
  rw [hd_sum] at hd_sq_le
  have hsq_expand : ∑ k : Fin K, sz k ^ 2 =
      (∑ k : Fin K, d k ^ 2) + 2 * (∑ k : Fin K, d k) + K := by
    have hterm (k : Fin K) : sz k ^ 2 = d k ^ 2 + 2 * d k + 1 := by
      rw [hsz k]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hsq_expand, hd_sum]
  have hid : (n - K) ^ 2 + 2 * (n - K) + K = (n - K + 1) ^ 2 + (K - 1) := by
    zify [hK, hKn]
    ring
  omega

/-- Maximal cluster imbalance minimizes the off-diagonal pairwise product sum among all
positive $K$-part compositions of $n$: $(K - 1)(2n - K) \le \sum_{k_1 \ne k_2} s_{k_1} s_{k_2}$. -/
theorem sum_ne_mul_ge_maximal_imbalance {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n)
    {sz : Fin K → ℕ} (hpos : ∀ k : Fin K, 1 ≤ sz k) (hsum : ∑ k : Fin K, sz k = n) :
    (K - 1) * (2 * n - K) ≤
      ∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁, sz k₁ * sz k₂ := by
  have htot := sum_ne_mul_add_sum_sq sz
  rw [hsum] at htot
  have hsq := sum_sq_le_maximal_imbalance hK hKn hpos hsum
  have hid : (K - 1) * (2 * n - K) + ((n - K + 1) ^ 2 + (K - 1)) = n ^ 2 := by
    zify [hK, hKn, show K ≤ 2 * n by omega]
    ring
  omega

/-- Lemma 1: for any $n$-column matrix $\mathbf{X}$ partitioned into $K$
nonempty clusters with distinct centroids,
$\mathrm{SON}_{2,0}(\mathbf{X}) \ge (K - 1)(2n - K)$. -/
theorem son20_ge_maximal_imbalance {m n K : ℕ} (hK : 1 ≤ K)
    {X : Matrix (Fin m) (Fin n) ℝ} {assign : Fin n → Fin K}
    {c : Fin K → EuclideanSpace ℝ (Fin m)}
    (hassign : IsClusterAssignment assign)
    (hc : HasClusterCentroids X assign c)
    (hinj : Function.Injective c) :
    (K - 1) * (2 * n - K) ≤ son20 X := by
  rw [son20_eq_sum_clusterCard hc hinj]
  exact sum_ne_mul_ge_maximal_imbalance hK (le_of_isClusterAssignment hassign)
    (one_le_clusterCard hassign) (sum_clusterCard_eq assign)

/-- Attainment of the Lemma 1 lower bound: whenever $1 \le K \le n$ and
$1 \le m$, there exists an $m \times n$ matrix $\mathbf{X}$ with $K$ distinct clusters of sizes
$(n - K + 1, 1, \dots, 1)$ achieving $\mathrm{SON}_{2,0}(\mathbf{X}) = (K - 1)(2n - K)$. -/
theorem exists_matrix_son20_eq_maximal_imbalance {m n K : ℕ}
    (hK : 1 ≤ K) (hKn : K ≤ n) (hm : 1 ≤ m) :
    ∃ (X : Matrix (Fin m) (Fin n) ℝ) (assign : Fin n → Fin K)
      (c : Fin K → EuclideanSpace ℝ (Fin m)),
      IsClusterAssignment assign ∧
      HasClusterCentroids X assign c ∧
      Function.Injective c ∧
      (∀ k : Fin K, clusterCard assign k = maximalImbalanceSizes n K k) ∧
      son20 X = (K - 1) * (2 * n - K) := by
  let assign : Fin n → Fin K := fun i ↦
    if h : i.val < K - 1 then ⟨i.val + 1, by omega⟩ else ⟨0, by omega⟩
  let c : Fin K → EuclideanSpace ℝ (Fin m) := fun k ↦
    WithLp.toLp 2 (fun i : Fin m ↦ if i.val = 0 then (k.val : ℝ) else 0)
  let X : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ c (assign j) i
  have hcard : ∀ k : Fin K, clusterCard assign k = maximalImbalanceSizes n K k := by
    intro k
    have hk_lt := k.isLt
    by_cases hk0 : k.val = 0
    · have hfilt : (Finset.univ.filter fun i : Fin n ↦ assign i = k) =
          Finset.univ.map ⟨fun j : Fin (n - K + 1) ↦ (⟨j.val + (K - 1), by omega⟩ : Fin n),
            fun j₁ j₂ h ↦ Fin.ext (by
              have hval : j₁.val + (K - 1) = j₂.val + (K - 1) := congrArg Fin.val h
              omega)⟩ := by
        ext i
        have hi_lt := i.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, assign]
        split_ifs with hi
        · constructor
          · intro heq
            have hval : i.val + 1 = k.val := congrArg Fin.val heq
            omega
          · rintro ⟨j, hj⟩
            have hval : j.val + (K - 1) = i.val := congrArg Fin.val hj
            omega
        · constructor
          · intro _
            refine ⟨⟨i.val - (K - 1), by omega⟩, Fin.ext (Nat.sub_add_cancel (by omega))⟩
          · rintro ⟨_, _⟩
            exact Fin.ext hk0.symm
      rw [clusterCard_def, hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        maximalImbalanceSizes_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk0))]
    · let idx : Fin n := ⟨k.val - 1, by omega⟩
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ assign i = k) = {idx} := by
        ext i
        have hi_lt := i.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, assign, idx]
        split_ifs with hi
        · constructor
          · intro heq
            have hval : i.val + 1 = k.val := congrArg Fin.val heq
            exact Fin.ext (by dsimp; omega)
          · intro heq
            have hval : i.val = k.val - 1 := congrArg Fin.val heq
            exact Fin.ext (by dsimp; omega)
        · constructor
          · intro heq
            have hval : 0 = k.val := congrArg Fin.val heq
            omega
          · intro heq
            have hval : i.val = k.val - 1 := congrArg Fin.val heq
            omega
      rw [clusterCard_def, hfilt, Finset.card_singleton, maximalImbalanceSizes_def,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hk0 h))]
  have hassign : IsClusterAssignment assign := by
    intro k
    have hpos : 0 < clusterCard assign k := by
      rw [hcard k]
      exact one_le_maximalImbalanceSizes n K k
    rw [clusterCard_def] at hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hc : HasClusterCentroids X assign c := by
    intro j
    ext i
    rfl
  have hinj : Function.Injective c := by
    intro k₁ k₂ heq
    have hval := congrFun (congrArg WithLp.ofLp heq) ⟨0, hm⟩
    simp only [c, ↓reduceIte] at hval
    exact Fin.ext (Nat.cast_injective hval)
  refine ⟨X, assign, c, hassign, hc, hinj, hcard, ?_⟩
  rw [son20_eq_sum_clusterCard hc hinj]
  simp_rw [hcard]
  exact sum_ne_mul_maximalImbalanceSizes hK hKn

end Papers.arxiv_2407_00706
