module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid El Maouaki, Nouhaila Innan, Alberto
   Marchisio, Taoufik Said, Mohamed Bennai, Muhammad Shafique, "Quantum Clustering for
   Cybersecurity", arXiv:2408.02314, https://arxiv.org/abs/2408.02314, DOI:
   https://doi.org/10.1109/QCE60285.2024.10243. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Clustering Framework and Evaluation Metrics (`arXiv:2408.02314`, §§II-A, II-B, III-A)

Formalizes the classical clustering foundations from Sections II-A, II-B, and III-A of
El Maouaki et al., *"Quantum Clustering for Cybersecurity"* (`arXiv:2408.02314`):

## Main definitions

* `Papers.arxiv_2408_02314.gaussianAffinity`, `weightedLaplacian`: Gaussian similarity matrix
  and unnormalized graph Laplacian for spectral clustering (Section II-A, `main.tex:124–128`).
* `Papers.arxiv_2408_02314.euclideanDist`: Equation (1) Euclidean distance on
  `EuclideanSpace ℝ (Fin N)` (`main.tex:131–133`).
* `Papers.arxiv_2408_02314.wsse`, `partitionWSSE`, `clusterMean`, `nearestAssignment`,
  `updateCentroids`, `lloydStep`: Equation (2) within-cluster sum of squared errors (WSSE / WCSS)
  and the iterative classical K-means (Lloyd) algorithm (Section II-B, `main.tex:129–140`).
* `Papers.arxiv_2408_02314.pointSilhouette`, `meanSilhouette`, `daviesBouldin`, `tss`, `bcss`,
  `calinskiHarabasz`: the three internal clustering evaluation indices (Section III-A,
  `main.tex:190–210`).

## Main results

* `weightedLaplacian_quadForm_eq`, `weightedLaplacian_posSemidef`,
  `gaussianLaplacian_posSemidef`, `gaussianLaplacian_quadForm_eq_zero_iff`: positive
  semidefiniteness and constant-vector kernel of the spectral-clustering graph Laplacian.
* `euclideanDist_eq_dist`, `wsse_eq_sum_points`: exact agreement of Equations (1)–(2) with
  Mathlib's `EuclideanSpace` metric and per-point squared error sum.
* `wsse_le_of_isNearestAssignment`, `sum_norm_sub_sq_eq_mean_add`, `wsse_updateCentroids_le`:
  optimality of the nearest-centroid assignment and cluster-mean update steps.
* `lloydObjective_step_le`, `exists_lloydStep_fixedPoint`: monotone decrease of WSSE and exact
  finite-step convergence of classical K-means in at most `K ^ M + 1` iterations.
* `exists_wsse_eq_of_le`, `exists_wsse_eq_zero_of_le`: monotonicity of optimal WCSS in `K`
  (elbow curve property) and zero WCSS when `M ≤ K`.
* `pointSilhouette_mem_Icc`, `meanSilhouette_mem_Icc`, `daviesBouldin_nonneg`,
  `tss_eq_bcss_add_partitionWSSE`, `calinskiHarabasz_le_iff_partitionWSSE_ge`: range bounds and
  exact equivalence between minimizing WCSS and maximizing the Calinski–Harabasz index.
-/

public section

namespace Papers.arxiv_2408_02314

open Finset Matrix
open scoped RealInnerProductSpace

/-! ### Section II-A: Spectral Clustering Graph Laplacian -/

section SpectralClustering

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gaussian similarity (affinity) matrix with bandwidth parameter `σ` for data points
`x : Fin M → EuclideanSpace ℝ (Fin N)` (Section II-A, `main.tex:125`). -/
noncomputable def gaussianAffinity {M N : ℕ} (σ : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-dist (x i) (x j) ^ 2 / (2 * σ ^ 2))

/-- The Gaussian affinity matrix is symmetric. -/
theorem gaussianAffinity_symm {M N : ℕ} (σ : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) : gaussianAffinity σ x i j = gaussianAffinity σ x j i := by
  simp [gaussianAffinity, dist_comm]

/-- Every entry of the Gaussian affinity matrix is strictly positive. -/
theorem gaussianAffinity_pos {M N : ℕ} (σ : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) : 0 < gaussianAffinity σ x i j := by
  exact Real.exp_pos _

/-- Every entry of the Gaussian affinity matrix is at most `1`. -/
theorem gaussianAffinity_le_one {M N : ℕ} (σ : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin M) : gaussianAffinity σ x i j ≤ 1 := by
  simp only [gaussianAffinity, Matrix.of_apply, Real.exp_le_one_iff]
  have hnum : 0 ≤ dist (x i) (x j) ^ 2 := sq_nonneg _
  have hden : 0 ≤ 2 * σ ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden

/-- Diagonal entries of the Gaussian affinity matrix equal `1`. -/
@[simp] theorem gaussianAffinity_diag {M N : ℕ} (σ : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (i : Fin M) : gaussianAffinity σ x i i = 1 := by
  simp [gaussianAffinity]

/-- Weighted vertex degree `d_i = ∑ j, W i j` for an affinity matrix `W`. -/
def weightedDegree (W : Matrix ι ι ℝ) (i : ι) : ℝ :=
  ∑ j : ι, W i j

/-- Unnormalized combinatorial graph Laplacian `L = D - W` of a weighted similarity graph
(Section II-A, `main.tex:126`). -/
def weightedLaplacian (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (weightedDegree W) - W

/-- The weighted Laplacian of a symmetric affinity matrix is Hermitian (symmetric). -/
theorem weightedLaplacian_isHermitian {W : Matrix ι ι ℝ} (hW : ∀ i j, W i j = W j i) :
    (weightedLaplacian W).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [weightedLaplacian]
  · simp [weightedLaplacian, hij, Ne.symm hij, hW j i]

/-- Constant vectors lie in the kernel of the weighted graph Laplacian (`L *ᵥ 1 = 0`). -/
theorem weightedLaplacian_mulVec_const (W : Matrix ι ι ℝ) (c : ℝ) :
    weightedLaplacian W *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  rw [weightedLaplacian, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, weightedDegree, Finset.sum_mul, sub_self]

/-- Dirichlet-energy quadratic form identity for the weighted graph Laplacian:
`v ⬝ᵥ (L *ᵥ v) = (1 / 2) * ∑ i, ∑ j, W i j * (v i - v j) ^ 2`. -/
theorem weightedLaplacian_quadForm_eq {W : Matrix ι ι ℝ} (hW : ∀ i j, W i j = W j i) (v : ι → ℝ) :
    v ⬝ᵥ (weightedLaplacian W *ᵥ v) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, W i j * (v i - v j) ^ 2 := by
  have hL : v ⬝ᵥ (weightedLaplacian W *ᵥ v) =
      (∑ i : ι, ∑ j : ι, W i j * v i ^ 2) - ∑ i : ι, ∑ j : ι, W i j * (v i * v j) := by
    rw [weightedLaplacian, Matrix.sub_mulVec, dotProduct_sub]
    simp only [dotProduct]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_diagonal, weightedDegree, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  have hswap : (∑ i : ι, ∑ j : ι, W i j * v j ^ 2) = ∑ i : ι, ∑ j : ι, W i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hW j i]
  have hexp : ∑ i : ι, ∑ j : ι, W i j * (v i - v j) ^ 2 =
      (∑ i : ι, ∑ j : ι, W i j * v i ^ 2) + (∑ i : ι, ∑ j : ι, W i j * v j ^ 2) -
        2 * ∑ i : ι, ∑ j : ι, W i j * (v i * v j) := by
    have hpt : ∀ i j : ι, W i j * (v i - v j) ^ 2 =
        W i j * v i ^ 2 + W i j * v j ^ 2 - 2 * (W i j * (v i * v j)) := fun i j ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hswap, hL]
  ring

/-- The weighted graph Laplacian of any symmetric nonnegative affinity matrix is positive
semidefinite. -/
theorem weightedLaplacian_posSemidef {W : Matrix ι ι ℝ}
    (hW : ∀ i j, W i j = W j i) (hnonneg : ∀ i j, 0 ≤ W i j) :
    (weightedLaplacian W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨weightedLaplacian_isHermitian hW, fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [weightedLaplacian_quadForm_eq hW]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (hnonneg i j) (sq_nonneg _)

/-- The quadratic form `vᵀ L v` vanishes iff `v` is constant across all positive-weight edges. -/
theorem weightedLaplacian_quadForm_eq_zero_iff {W : Matrix ι ι ℝ}
    (hW : ∀ i j, W i j = W j i) (hnonneg : ∀ i j, 0 ≤ W i j) (v : ι → ℝ) :
    v ⬝ᵥ (weightedLaplacian W *ᵥ v) = 0 ↔ ∀ i j, 0 < W i j → v i = v j := by
  rw [weightedLaplacian_quadForm_eq hW]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [mul_eq_zero, or_iff_right hhalf]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnonneg i j) (sq_nonneg _)]
  constructor
  · intro h i j hpos
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (hnonneg i j') (sq_nonneg _)] at hi
    have hij := hi j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hij with hzero | hsq
    · linarith
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h i _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases lt_or_eq_of_le (hnonneg i j) with hpos | hzero
    · rw [h i j hpos, sub_self, zero_pow two_ne_zero, mul_zero]
    · rw [← hzero, zero_mul]

/-- The Gaussian-affinity spectral clustering Laplacian is positive semidefinite
(Section II-A, `main.tex:125–126`). -/
theorem gaussianLaplacian_posSemidef {M N : ℕ} (σ : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (weightedLaplacian (gaussianAffinity σ x)).PosSemidef :=
  weightedLaplacian_posSemidef (gaussianAffinity_symm σ x)
    (fun i j ↦ (gaussianAffinity_pos σ x i j).le)

/-- For the complete Gaussian similarity graph, `vᵀ L v = 0` iff `v` is constant. -/
theorem gaussianLaplacian_quadForm_eq_zero_iff {M N : ℕ} (σ : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (v : Fin M → ℝ) :
    v ⬝ᵥ (weightedLaplacian (gaussianAffinity σ x) *ᵥ v) = 0 ↔ ∀ i j, v i = v j := by
  rw [weightedLaplacian_quadForm_eq_zero_iff (gaussianAffinity_symm σ x)
    (fun i j ↦ (gaussianAffinity_pos σ x i j).le)]
  exact ⟨fun h i j ↦ h i j (gaussianAffinity_pos σ x i j), fun h i j _ ↦ h i j⟩

end SpectralClustering

/-! ### Section II-B: Classical K-Means (Equations (1)–(2) and Lloyd Iteration) -/

section ClassicalKMeans

variable {M N K : ℕ}

/-- Equation (1) (`main.tex:131–133`): Euclidean distance between `N`-dimensional vectors
`D(a, b) = √(∑ i, (a i - b i)^2)`. -/
noncomputable def euclideanDist (a b : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sqrt (∑ i : Fin N, (a i - b i) ^ 2)

/-- Equation (1) coincides with the canonical `EuclideanSpace` metric `dist a b`. -/
theorem euclideanDist_eq_dist (a b : EuclideanSpace ℝ (Fin N)) :
    euclideanDist a b = dist a b := by
  rw [euclideanDist, EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- Equation (1) coincides with `‖a - b‖`. -/
theorem euclideanDist_eq_norm_sub (a b : EuclideanSpace ℝ (Fin N)) :
    euclideanDist a b = ‖a - b‖ := by
  rw [euclideanDist_eq_dist, dist_eq_norm]

/-- Squared Euclidean distance equals the sum of squared coordinate differences. -/
theorem euclideanDist_sq_eq (a b : EuclideanSpace ℝ (Fin N)) :
    euclideanDist a b ^ 2 = ∑ i : Fin N, (a i - b i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The cluster `C_k = {m | a m = k}` induced by a cluster assignment `a : Fin M → Fin K`. -/
def clusterFinset (a : Fin M → Fin K) (k : Fin K) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ a m = k

/-- Membership characterization for `clusterFinset`. -/
theorem mem_clusterFinset_iff (a : Fin M → Fin K) (k : Fin K) (m : Fin M) :
    m ∈ clusterFinset a k ↔ a m = k := by
  simp [clusterFinset]

/-- The sum of cluster cardinalities equals the total number of data points `M`. -/
theorem sum_card_clusterFinset (a : Fin M → Fin K) :
    ∑ k : Fin K, (clusterFinset a k).card = M := by
  have h := Finset.card_eq_sum_card_fiberwise (f := a) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  simpa [clusterFinset] using h.symm

/-- Arithmetic mean (centroid) `(1 / |S|) ∑_{m ∈ S} x_m` of a subset `S` of data points. -/
noncomputable def clusterMean (x : Fin M → EuclideanSpace ℝ (Fin N)) (S : Finset (Fin M)) :
    EuclideanSpace ℝ (Fin N) :=
  ((S.card : ℝ)⁻¹) • ∑ m ∈ S, x m

/-- Coordinate formula for `clusterMean`. -/
theorem clusterMean_apply (x : Fin M → EuclideanSpace ℝ (Fin N)) (S : Finset (Fin M))
    (i : Fin N) :
    (clusterMean x S).ofLp i = (S.card : ℝ)⁻¹ * ∑ m ∈ S, (x m).ofLp i := by
  simp [clusterMean, Finset.sum_apply]

/-- Equation (2) (`main.tex:136–138`): within-cluster sum of squared errors (WSSE / WCSS),
`E = ∑ k, ∑ m ∈ C_k, ‖x_m - c_k‖^2`. -/
noncomputable def wsse (x : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K)
    (c : Fin K → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ k : Fin K, ∑ m ∈ clusterFinset a k, ‖x m - c k‖ ^ 2

/-- The double-sum WSSE equals the per-point sum `∑ m, ‖x_m - c_{a(m)}‖^2`. -/
theorem wsse_eq_sum_points (x : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K)
    (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    wsse x a c = ∑ m : Fin M, ‖x m - c (a m)‖ ^ 2 := by
  rw [wsse]
  have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := a) (f := fun m ↦ ‖x m - c (a m)‖ ^ 2) (fun _ _ ↦ Finset.mem_univ _)
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  rw [(mem_clusterFinset_iff a k m).mp hm]

/-- WSSE is always nonnegative. -/
theorem wsse_nonneg (x : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K)
    (c : Fin K → EuclideanSpace ℝ (Fin N)) : 0 ≤ wsse x a c := by
  rw [wsse_eq_sum_points]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Purely partition-dependent WCSS obtained by centering every cluster at its own mean. -/
noncomputable def partitionWSSE (x : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K) : ℝ :=
  ∑ k : Fin K, ∑ m ∈ clusterFinset a k, ‖x m - clusterMean x (clusterFinset a k)‖ ^ 2

/-- `partitionWSSE` is always nonnegative. -/
theorem partitionWSSE_nonneg (x : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K) :
    0 ≤ partitionWSSE x a :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- If two distinct data points share a cluster, then `partitionWSSE` is strictly positive. -/
theorem partitionWSSE_pos_of_ne {x : Fin M → EuclideanSpace ℝ (Fin N)} {a : Fin M → Fin K}
    {m₁ m₂ : Fin M} (hclus : a m₁ = a m₂) (hne : x m₁ ≠ x m₂) :
    0 < partitionWSSE x a := by
  by_contra hle
  push Not at hle
  have h0 : partitionWSSE x a = 0 := le_antisymm hle (partitionWSSE_nonneg x a)
  rw [partitionWSSE] at h0
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0 (a m₁) (Finset.mem_univ _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hk m₁
    ((mem_clusterFinset_iff a (a m₁) m₁).mpr rfl)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hk m₂
    ((mem_clusterFinset_iff a (a m₁) m₂).mpr hclus.symm)
  have heq1 : x m₁ = clusterMean x (clusterFinset a (a m₁)) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
  have heq2 : x m₂ = clusterMean x (clusterFinset a (a m₁)) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
  exact hne (heq1.trans heq2.symm)

/-- Deterministic smallest-index minimizer of a real-valued function on `Fin K` (`0 < K`). -/
noncomputable def argminFin (hK : 0 < K) (f : Fin K → ℝ) : Fin K :=
  let rec go : ∀ n : ℕ, n < K → Fin K
    | 0, h0 => ⟨0, h0⟩
    | n + 1, hn =>
      let prev := go n (Nat.lt_of_succ_lt hn)
      let cur : Fin K := ⟨n + 1, hn⟩
      if f cur < f prev then cur else prev
  go (K - 1) (Nat.sub_lt hK Nat.zero_lt_one)

private theorem argminFin_go_le {K : ℕ} (f : Fin K → ℝ) :
    ∀ (n : ℕ) (hn : n < K) (j : Fin K), j.val ≤ n →
      f (argminFin.go f n hn) ≤ f j
  | 0, h0, j, hj => by
    have hj0 : j = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst hj0
    exact le_rfl
  | n + 1, hn, j, hj => by
    unfold argminFin.go
    by_cases hlt : f ⟨n + 1, hn⟩ < f (argminFin.go f n (Nat.lt_of_succ_lt hn))
    · rw [ite_eq_left hlt]
      rcases Nat.lt_or_eq_of_le hj with hltj | heqj
      · exact hlt.le.trans (argminFin_go_le f n (Nat.lt_of_succ_lt hn) j (Nat.lt_succ_iff.mp hltj))
      · have hj' : j = ⟨n + 1, hn⟩ := Fin.ext heqj
        subst hj'
        exact le_rfl
    · rw [ite_eq_right hlt]
      rcases Nat.lt_or_eq_of_le hj with hltj | heqj
      · exact argminFin_go_le f n (Nat.lt_of_succ_lt hn) j (Nat.lt_succ_iff.mp hltj)
      · have hj' : j = ⟨n + 1, hn⟩ := Fin.ext heqj
        subst hj'
        exact not_lt.mp hlt

/-- `argminFin hK f` attains the minimum of `f` over `Fin K`. -/
theorem argminFin_le (hK : 0 < K) (f : Fin K → ℝ) (j : Fin K) :
    f (argminFin hK f) ≤ f j :=
  argminFin_go_le f (K - 1) (Nat.sub_lt hK Nat.zero_lt_one) j (Nat.le_sub_one_of_lt j.isLt)

private theorem argminFin_go_congr_order {K : ℕ} (f₁ f₂ : Fin K → ℝ)
    (hord : ∀ i j, f₁ i < f₁ j ↔ f₂ i < f₂ j) :
    ∀ (n : ℕ) (hn : n < K), argminFin.go f₁ n hn = argminFin.go f₂ n hn
  | 0, _ => rfl
  | n + 1, hn => by
    unfold argminFin.go
    rw [argminFin_go_congr_order f₁ f₂ hord n (Nat.lt_of_succ_lt hn)]
    have hiff := hord ⟨n + 1, hn⟩ (argminFin.go f₂ n (Nat.lt_of_succ_lt hn))
    by_cases h : f₂ ⟨n + 1, hn⟩ < f₂ (argminFin.go f₂ n (Nat.lt_of_succ_lt hn))
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Two objective functions with the same strict order yield the exact same `argminFin`. -/
theorem argminFin_congr_order (hK : 0 < K) (f₁ f₂ : Fin K → ℝ)
    (hord : ∀ i j, f₁ i < f₁ j ↔ f₂ i < f₂ j) :
    argminFin hK f₁ = argminFin hK f₂ :=
  argminFin_go_congr_order f₁ f₂ hord (K - 1) (Nat.sub_lt hK Nat.zero_lt_one)

/-- An assignment `a` is nearest-centroid for `c` if every point is assigned to a centroid
minimizing Euclidean distance (Section II-B, `main.tex:130`). -/
def IsNearestAssignment (x : Fin M → EuclideanSpace ℝ (Fin N))
    (c : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K) : Prop :=
  ∀ m k, euclideanDist (x m) (c (a m)) ≤ euclideanDist (x m) (c k)

/-- Deterministic nearest-centroid assignment picking the smallest index minimizing Euclidean
distance (Section II-B, `main.tex:130`). -/
noncomputable def nearestAssignment (hK : 0 < K) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (c : Fin K → EuclideanSpace ℝ (Fin N)) : Fin M → Fin K :=
  fun m ↦ argminFin hK fun k ↦ euclideanDist (x m) (c k)

/-- `nearestAssignment` satisfies `IsNearestAssignment`. -/
theorem nearestAssignment_isNearest (hK : 0 < K) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    IsNearestAssignment x c (nearestAssignment hK x c) :=
  fun m k ↦ argminFin_le hK (fun j ↦ euclideanDist (x m) (c j)) k

/-- Optimality of the cluster-assignment step: any nearest-centroid assignment minimizes WSSE
among all assignments for fixed centroids `c`. -/
theorem wsse_le_of_isNearestAssignment {x : Fin M → EuclideanSpace ℝ (Fin N)}
    {c : Fin K → EuclideanSpace ℝ (Fin N)} {a : Fin M → Fin K}
    (ha : IsNearestAssignment x c a) (a' : Fin M → Fin K) :
    wsse x a c ≤ wsse x a' c := by
  rw [wsse_eq_sum_points, wsse_eq_sum_points]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hle : ‖x m - c (a m)‖ ≤ ‖x m - c (a' m)‖ := by
    simpa only [euclideanDist_eq_norm_sub] using ha m (a' m)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Parallel-axis (Huygens–Steiner) variance decomposition in `EuclideanSpace ℝ (Fin N)`:
the sum of squared distances to any point `c` equals the sum of squared distances to the cluster
mean plus `|S| · ‖μ - c‖^2`. -/
theorem sum_norm_sub_sq_eq_mean_add (x : Fin M → EuclideanSpace ℝ (Fin N))
    {S : Finset (Fin M)} (hS : S.Nonempty) (c : EuclideanSpace ℝ (Fin N)) :
    ∑ m ∈ S, ‖x m - c‖ ^ 2 =
      (∑ m ∈ S, ‖x m - clusterMean x S‖ ^ 2) + (S.card : ℝ) * ‖clusterMean x S - c‖ ^ 2 := by
  set μ := clusterMean x S
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hsum_zero : ∑ m ∈ S, (x m - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [μ, clusterMean, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]
  have hpt : ∀ m ∈ S, ‖x m - c‖ ^ 2 =
      ‖x m - μ‖ ^ 2 + 2 * ⟪x m - μ, μ - c⟫ + ‖μ - c‖ ^ 2 := fun m _ ↦ by
    have hsplit : x m - c = (x m - μ) + (μ - c) := by abel
    rw [hsplit, norm_add_sq_real]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcross : ∑ m ∈ S, 2 * ⟪x m - μ, μ - c⟫ = 0 := by
    rw [← Finset.mul_sum, ← sum_inner, hsum_zero, inner_zero_left, mul_zero]
  rw [hcross, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- Centroid update step (Section II-B, `main.tex:134`): replace each nonempty cluster's centroid
by its cluster mean, leaving empty clusters' centroids unchanged. -/
noncomputable def updateCentroids (x : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K)
    (c : Fin K → EuclideanSpace ℝ (Fin N)) : Fin K → EuclideanSpace ℝ (Fin N) :=
  fun k ↦ if (clusterFinset a k).Nonempty then clusterMean x (clusterFinset a k) else c k

/-- After updating centroids, the WSSE equals the purely partition-dependent `partitionWSSE`. -/
theorem wsse_updateCentroids_eq_partitionWSSE (x : Fin M → EuclideanSpace ℝ (Fin N))
    (a : Fin M → Fin K) (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    wsse x a (updateCentroids x a c) = partitionWSSE x a := by
  rw [wsse, partitionWSSE]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hne : (clusterFinset a k).Nonempty
  · simp [updateCentroids, hne]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Exact WSSE drop achieved by the centroid-update step. -/
theorem wsse_sub_wsse_updateCentroids (x : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K)
    (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    wsse x a c - wsse x a (updateCentroids x a c) =
      ∑ k : Fin K, ((clusterFinset a k).card : ℝ) * ‖updateCentroids x a c k - c k‖ ^ 2 := by
  rw [wsse_updateCentroids_eq_partitionWSSE, wsse, partitionWSSE, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hne : (clusterFinset a k).Nonempty
  · rw [sum_norm_sub_sq_eq_mean_add x hne (c k)]
    simp [updateCentroids, hne]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Optimality of the centroid-update step: `wsse x a (updateCentroids x a c) ≤ wsse x a c`. -/
theorem wsse_updateCentroids_le (x : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K)
    (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    wsse x a (updateCentroids x a c) ≤ wsse x a c := by
  have hdiff := wsse_sub_wsse_updateCentroids x a c
  have hnonneg :
      0 ≤ ∑ k : Fin K, ((clusterFinset a k).card : ℝ) * ‖updateCentroids x a c k - c k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-- Strict WSSE decrease when any nonempty cluster's centroid moves under `updateCentroids`. -/
theorem wsse_updateCentroids_lt_of_ne (x : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K)
    (c : Fin K → EuclideanSpace ℝ (Fin N)) {k₀ : Fin K}
    (hne : (clusterFinset a k₀).Nonempty) (hneq : clusterMean x (clusterFinset a k₀) ≠ c k₀) :
    wsse x a (updateCentroids x a c) < wsse x a c := by
  have hdiff := wsse_sub_wsse_updateCentroids x a c
  have hterm : 0 < ((clusterFinset a k₀).card : ℝ) * ‖updateCentroids x a c k₀ - c k₀‖ ^ 2 := by
    have hcpos : (0 : ℝ) < (clusterFinset a k₀).card := Nat.cast_pos.mpr hne.card_pos
    have hnpos : 0 < ‖updateCentroids x a c k₀ - c k₀‖ := by
      simp only [updateCentroids, hne, ite_true, norm_pos_iff, sub_ne_zero]
      exact hneq
    exact mul_pos hcpos (sq_pos_of_pos hnpos)
  have hsum :
      ((clusterFinset a k₀).card : ℝ) * ‖updateCentroids x a c k₀ - c k₀‖ ^ 2 ≤
        ∑ k : Fin K, ((clusterFinset a k).card : ℝ) * ‖updateCentroids x a c k - c k‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun k : Fin K ↦ ((clusterFinset a k).card : ℝ) * ‖updateCentroids x a c k - c k‖ ^ 2)
      (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (Finset.mem_univ k₀)
  linarith

/-- One full iteration of Lloyd's K-means algorithm: assign to nearest centroids, then update
centroids to cluster means (Section II-B, `main.tex:130–134`). -/
noncomputable def lloydStep (hK : 0 < K) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (c : Fin K → EuclideanSpace ℝ (Fin N)) : Fin K → EuclideanSpace ℝ (Fin N) :=
  updateCentroids x (nearestAssignment hK x c) c

/-- The WSSE achieved by centroids `c` under their nearest-centroid assignment. -/
noncomputable def lloydObjective (hK : 0 < K) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (c : Fin K → EuclideanSpace ℝ (Fin N)) : ℝ :=
  wsse x (nearestAssignment hK x c) c

/-- Monotone decrease of the K-means objective under each Lloyd iteration. -/
theorem lloydObjective_step_le (hK : 0 < K) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    lloydObjective hK x (lloydStep hK x c) ≤ lloydObjective hK x c := by
  calc
    lloydObjective hK x (lloydStep hK x c)
        = wsse x (nearestAssignment hK x (lloydStep hK x c)) (lloydStep hK x c) := rfl
    _ ≤ wsse x (nearestAssignment hK x c) (lloydStep hK x c) :=
        wsse_le_of_isNearestAssignment (nearestAssignment_isNearest hK x (lloydStep hK x c)) _
    _ ≤ wsse x (nearestAssignment hK x c) c :=
        wsse_updateCentroids_le x (nearestAssignment hK x c) c

/-- Monotone decrease of `partitionWSSE` across successive Lloyd iterations. -/
theorem partitionWSSE_lloydStep_le (hK : 0 < K) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (c : Fin K → EuclideanSpace ℝ (Fin N)) :
    partitionWSSE x (nearestAssignment hK x (lloydStep hK x c)) ≤
      partitionWSSE x (nearestAssignment hK x c) := by
  calc
    partitionWSSE x (nearestAssignment hK x (lloydStep hK x c))
        = wsse x (nearestAssignment hK x (lloydStep hK x c))
            (lloydStep hK x (lloydStep hK x c)) :=
          (wsse_updateCentroids_eq_partitionWSSE x _ _).symm
    _ ≤ wsse x (nearestAssignment hK x (lloydStep hK x c)) (lloydStep hK x c) :=
          wsse_updateCentroids_le x _ _
    _ ≤ wsse x (nearestAssignment hK x c) (lloydStep hK x c) :=
          wsse_le_of_isNearestAssignment (nearestAssignment_isNearest hK x _) _
    _ = partitionWSSE x (nearestAssignment hK x c) :=
          wsse_updateCentroids_eq_partitionWSSE x _ _

/-- If `partitionWSSE` stops decreasing at step `c`, then `lloydStep hK x c` is an exact fixed
point of Lloyd's K-means iteration. -/
theorem lloydStep_fixed_of_partitionWSSE_eq (hK : 0 < K) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (c : Fin K → EuclideanSpace ℝ (Fin N))
    (heq : partitionWSSE x (nearestAssignment hK x (lloydStep hK x c)) =
      partitionWSSE x (nearestAssignment hK x c)) :
    lloydStep hK x (lloydStep hK x c) = lloydStep hK x c := by
  set c₁ := lloydStep hK x c
  set a₁ := nearestAssignment hK x c₁
  have h1 : wsse x a₁ (updateCentroids x a₁ c₁) ≤ wsse x a₁ c₁ :=
    wsse_updateCentroids_le x a₁ c₁
  have h2 : wsse x a₁ c₁ ≤ wsse x (nearestAssignment hK x c) c₁ :=
    wsse_le_of_isNearestAssignment (nearestAssignment_isNearest hK x c₁) _
  have h3 : wsse x (nearestAssignment hK x c) c₁ = partitionWSSE x (nearestAssignment hK x c) :=
    wsse_updateCentroids_eq_partitionWSSE x _ _
  have h4 : wsse x a₁ (updateCentroids x a₁ c₁) = partitionWSSE x a₁ :=
    wsse_updateCentroids_eq_partitionWSSE x _ _
  have hdiff0 : wsse x a₁ c₁ - wsse x a₁ (updateCentroids x a₁ c₁) = 0 := by linarith
  rw [wsse_sub_wsse_updateCentroids] at hdiff0
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).mp hdiff0
  funext k
  change updateCentroids x a₁ c₁ k = c₁ k
  by_cases hne : (clusterFinset a₁ k).Nonempty
  · have hk := hzero k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk with hcard | hnorm
    · exact absurd (Nat.cast_eq_zero.mp hcard) hne.card_pos.ne'
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · simp [updateCentroids, hne]

private theorem exists_fixedPoint_of_antitone_measure {α β : Type*} [Fintype β]
    (step : α → α) (assign : α → β) (cost : β → ℝ)
    (hanti : ∀ c, cost (assign (step c)) ≤ cost (assign c))
    (hfix : ∀ c, cost (assign (step c)) = cost (assign c) → step (step c) = step c)
    (c₀ : α) :
    ∃ t ≤ Fintype.card β, step (step^[t + 1] c₀) = step^[t + 1] c₀ := by
  let g : Fin (Fintype.card β + 1) → β := fun t ↦ assign (step^[t.val] c₀)
  let f : ℕ → ℝ := fun t ↦ cost (assign (step^[t] c₀))
  have hf_anti : Antitone f := antitone_nat_of_succ_le fun t ↦ by
    change cost (assign (step^[t + 1] c₀)) ≤ cost (assign (step^[t] c₀))
    rw [Function.iterate_succ_apply']
    exact hanti (step^[t] c₀)
  have hcard : Fintype.card β < Fintype.card (Fin (Fintype.card β + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i, j, hij, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hval_ne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  have hex : ∃ (a b : Fin (Fintype.card β + 1)), a.val < b.val ∧ g a = g b := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact ⟨i, j, hlt, hgeq⟩
    · exact ⟨j, i, hgt, hgeq.symm⟩
  obtain ⟨a, b, hab, hgab⟩ := hex
  have hfa : f a.val = f b.val := congrArg cost hgab
  have h1 : f (a.val + 1) ≤ f a.val := hf_anti (Nat.le_succ a.val)
  have h2 : f b.val ≤ f (a.val + 1) := hf_anti hab
  have heq : f (a.val + 1) = f a.val := le_antisymm h1 (hfa ▸ h2)
  have heq' : cost (assign (step (step^[a.val] c₀))) = cost (assign (step^[a.val] c₀)) := by
    simpa only [f, Function.iterate_succ_apply'] using heq
  refine ⟨a.val, Nat.le_of_lt_succ a.isLt, ?_⟩
  rw [Function.iterate_succ_apply']
  exact hfix (step^[a.val] c₀) heq'

/-- Exact finite-step convergence of Lloyd's classical K-means algorithm (Section II-B,
`main.tex:130`): from any initial centroids `c₀`, there exists `t ≤ K ^ M` such that the
`(t + 1)`-th iterate is a fixed point of `lloydStep`. -/
theorem exists_lloydStep_fixedPoint (hK : 0 < K) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (c₀ : Fin K → EuclideanSpace ℝ (Fin N)) :
    ∃ t ≤ K ^ M, lloydStep hK x ((lloydStep hK x)^[t + 1] c₀) = (lloydStep hK x)^[t + 1] c₀ := by
  have hcard : Fintype.card (Fin M → Fin K) = K ^ M := by simp
  rw [← hcard]
  exact exists_fixedPoint_of_antitone_measure (lloydStep hK x) (nearestAssignment hK x)
    (partitionWSSE x) (partitionWSSE_lloydStep_le hK x)
    (lloydStep_fixed_of_partitionWSSE_eq hK x) c₀

/-- Elbow-curve monotonicity in the cluster count `K` (Section II-B, `main.tex:139`):
any `K₁`-clustering can be embedded into `K₂ ≥ K₁` clusters with identical WSSE. -/
theorem exists_wsse_eq_of_le {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (a₁ : Fin M → Fin K₁) (c₁ : Fin K₁ → EuclideanSpace ℝ (Fin N)) :
    ∃ (a₂ : Fin M → Fin K₂) (c₂ : Fin K₂ → EuclideanSpace ℝ (Fin N)),
      wsse x a₂ c₂ = wsse x a₁ c₁ := by
  refine ⟨fun m ↦ Fin.castLE hK (a₁ m),
    fun k ↦ if h : k.val < K₁ then c₁ ⟨k.val, h⟩ else 0, ?_⟩
  rw [wsse_eq_sum_points, wsse_eq_sum_points]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [(a₁ m).isLt]

/-- When `M ≤ K`, assigning each data point to its own centroid achieves zero WSSE. -/
theorem exists_wsse_eq_zero_of_le (hMK : M ≤ K) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    ∃ (a : Fin M → Fin K) (c : Fin K → EuclideanSpace ℝ (Fin N)), wsse x a c = 0 := by
  refine ⟨fun m ↦ Fin.castLE hMK m,
    fun k ↦ if h : k.val < M then x ⟨k.val, h⟩ else 0, ?_⟩
  rw [wsse_eq_sum_points]
  exact Finset.sum_eq_zero fun m _ ↦ by simp [m.isLt]

end ClassicalKMeans

/-! ### Section III-A: Internal Clustering Evaluation Metrics -/

section EvaluationMetrics

variable {M N K : ℕ}

/-- Pointwise Silhouette score `s(i) = (b(i) - a(i)) / max(a(i), b(i))`, with `0` when
`a(i) = b(i) = 0` (Section III-A, `main.tex:190`). -/
noncomputable def pointSilhouette (a b : ℝ) : ℝ :=
  if max a b = 0 then 0 else (b - a) / max a b

/-- Every pointwise Silhouette score lies in `[-1, 1]` for nonnegative intra- and inter-cluster
dissimilarities `a, b ≥ 0`. -/
theorem pointSilhouette_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -1 ≤ pointSilhouette a b ∧ pointSilhouette a b ≤ 1 := by
  unfold pointSilhouette
  split_ifs with h0
  · constructor <;> norm_num
  · have hm_nonneg : 0 ≤ max a b := le_trans ha (le_max_left a b)
    have hm_pos : 0 < max a b := lt_of_le_of_ne hm_nonneg (Ne.symm h0)
    rw [le_div_iff₀ hm_pos, div_le_iff₀ hm_pos]
    constructor
    · have : a ≤ max a b := le_max_left a b
      linarith
    · have : b ≤ max a b := le_max_right a b
      linarith

/-- A perfectly compact separated point (`a = 0 < b`) attains the maximum Silhouette score `1`. -/
theorem pointSilhouette_eq_one {a b : ℝ} (ha : a = 0) (hb : 0 < b) :
    pointSilhouette a b = 1 := by
  subst ha
  have hm : max (0 : ℝ) b = b := max_eq_right hb.le
  simp [pointSilhouette, hm, hb.ne']

/-- Dataset-level mean Silhouette score (Section III-A, Table I, `main.tex:190–210`). -/
noncomputable def meanSilhouette (aVals bVals : Fin M → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, pointSilhouette (aVals m) (bVals m)

/-- The mean Silhouette score lies in `[-1, 1]` for any nonempty dataset with nonnegative
intra- and inter-cluster dissimilarities. -/
theorem meanSilhouette_mem_Icc (hM : 0 < M) {aVals bVals : Fin M → ℝ}
    (ha : ∀ m, 0 ≤ aVals m) (hb : ∀ m, 0 ≤ bVals m) :
    -1 ≤ meanSilhouette aVals bVals ∧ meanSilhouette aVals bVals ≤ 1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hlo : -(M : ℝ) ≤ ∑ m : Fin M, pointSilhouette (aVals m) (bVals m) := by
    calc
      -(M : ℝ) = ∑ _m : Fin M, (-1 : ℝ) := by simp
      _ ≤ ∑ m : Fin M, pointSilhouette (aVals m) (bVals m) :=
        Finset.sum_le_sum fun m _ ↦ (pointSilhouette_mem_Icc (ha m) (hb m)).1
  have hhi : ∑ m : Fin M, pointSilhouette (aVals m) (bVals m) ≤ (M : ℝ) := by
    calc
      ∑ m : Fin M, pointSilhouette (aVals m) (bVals m)
          ≤ ∑ _m : Fin M, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ (pointSilhouette_mem_Icc (ha m) (hb m)).2
      _ = M := by simp
  constructor
  · rw [meanSilhouette]
    have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hMpos.le)
    rwa [mul_neg, inv_mul_cancel₀ hMne] at this
  · rw [meanSilhouette]
    have := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hMpos.le)
    rwa [inv_mul_cancel₀ hMne] at this

private theorem offDiagFinset_nonempty (hK : 2 ≤ K) (i : Fin K) :
    (Finset.univ.erase i).Nonempty := by
  by_cases hi : i.val = 0
  · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h
    have hval : (1 : ℕ) = i.val := congrArg Fin.val h
    omega
  · refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h
    have hval : (0 : ℕ) = i.val := congrArg Fin.val h
    omega

/-- Davies–Bouldin index `(1 / K) ∑_i max_{j ≠ i} (S_i + S_j) / M_{ij}` for `K ≥ 2` clusters
with intra-cluster dispersions `S` and inter-centroid distances `Mdist`
(Section III-A, Table I, `main.tex:190–210`). -/
noncomputable def daviesBouldin (hK : 2 ≤ K) (S : Fin K → ℝ) (Mdist : Fin K → Fin K → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ i : Fin K,
    (Finset.univ.erase i).sup' (offDiagFinset_nonempty hK i) fun j ↦ (S i + S j) / Mdist i j

/-- The Davies–Bouldin index is nonnegative whenever dispersions are nonnegative and distinct
centroids are strictly separated. -/
theorem daviesBouldin_nonneg (hK : 2 ≤ K) {S : Fin K → ℝ} {Mdist : Fin K → Fin K → ℝ}
    (hS : ∀ i, 0 ≤ S i) (hM : ∀ i j, i ≠ j → 0 < Mdist i j) :
    0 ≤ daviesBouldin hK S Mdist := by
  unfold daviesBouldin
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun i _ ↦ ?_)
  obtain ⟨j, hj⟩ := offDiagFinset_nonempty hK i
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hterm : 0 ≤ (S i + S j) / Mdist i j :=
    div_nonneg (add_nonneg (hS i) (hS j)) (hM i j hij).le
  exact hterm.trans (Finset.le_sup' (fun j' ↦ (S i + S j') / Mdist i j') hj)

/-- Zero intra-cluster dispersion yields a Davies–Bouldin index of `0` (optimal lower bound). -/
theorem daviesBouldin_eq_zero (hK : 2 ≤ K) {S : Fin K → ℝ} (Mdist : Fin K → Fin K → ℝ)
    (hS : ∀ i, S i = 0) :
    daviesBouldin hK S Mdist = 0 := by
  have hsup : ∀ i : Fin K,
      ((Finset.univ.erase i).sup' (offDiagFinset_nonempty hK i) fun j ↦
        (S i + S j) / Mdist i j) = 0 := fun i ↦ by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun j _ ↦ by simp [hS i, hS j]
    · obtain ⟨j, hj⟩ := offDiagFinset_nonempty hK i
      have h0 : (S i + S j) / Mdist i j = 0 := by simp [hS i, hS j]
      exact h0 ▸ Finset.le_sup' (fun j' ↦ (S i + S j') / Mdist i j') hj
  simp [daviesBouldin, hsup]

/-- Global dataset mean `(1 / M) ∑_m x_m`. -/
noncomputable def globalMean (x : Fin M → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  clusterMean x Finset.univ

/-- Coordinate formula for `globalMean`. -/
theorem globalMean_apply (x : Fin M → EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (globalMean x).ofLp i = (M : ℝ)⁻¹ * ∑ m : Fin M, (x m).ofLp i := by
  simpa [globalMean] using clusterMean_apply x Finset.univ i

/-- Total sum of squared deviations from the global mean, `TSS = ∑_m ‖x_m - x̄‖^2`. -/
noncomputable def tss (x : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ m : Fin M, ‖x m - globalMean x‖ ^ 2

/-- Between-cluster sum of squares, `BCSS = ∑_k |C_k| · ‖μ_k - x̄‖^2`. -/
noncomputable def bcss (x : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K) : ℝ :=
  ∑ k : Fin K,
    ((clusterFinset a k).card : ℝ) * ‖clusterMean x (clusterFinset a k) - globalMean x‖ ^ 2

/-- `BCSS` is always nonnegative. -/
theorem bcss_nonneg (x : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K) :
    0 ≤ bcss x a :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- If some nonempty cluster has mean distinct from the global mean, then `BCSS` is strictly
positive. -/
theorem bcss_pos_of_mean_ne {x : Fin M → EuclideanSpace ℝ (Fin N)} {a : Fin M → Fin K} {k₀ : Fin K}
    (hne : (clusterFinset a k₀).Nonempty)
    (hmean : clusterMean x (clusterFinset a k₀) ≠ globalMean x) :
    0 < bcss x a := by
  have hterm_pos :
      0 < ((clusterFinset a k₀).card : ℝ) *
        ‖clusterMean x (clusterFinset a k₀) - globalMean x‖ ^ 2 := by
    have hc : (0 : ℝ) < (clusterFinset a k₀).card := Nat.cast_pos.mpr hne.card_pos
    have hn : 0 < ‖clusterMean x (clusterFinset a k₀) - globalMean x‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hmean)
    exact mul_pos hc (sq_pos_of_pos hn)
  have hle :
      ((clusterFinset a k₀).card : ℝ) *
        ‖clusterMean x (clusterFinset a k₀) - globalMean x‖ ^ 2 ≤ bcss x a :=
    Finset.single_le_sum
      (f := fun k : Fin K ↦
        ((clusterFinset a k).card : ℝ) * ‖clusterMean x (clusterFinset a k) - globalMean x‖ ^ 2)
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ k₀)
  linarith

/-- Exact ANOVA variance decomposition: `TSS = BCSS + WCSS` (`partitionWSSE`) for every
partition `a : Fin M → Fin K`. -/
theorem tss_eq_bcss_add_partitionWSSE (x : Fin M → EuclideanSpace ℝ (Fin N))
    (a : Fin M → Fin K) :
    tss x = bcss x a + partitionWSSE x a := by
  have hfiber : tss x = ∑ k : Fin K, ∑ m ∈ clusterFinset a k, ‖x m - globalMean x‖ ^ 2 := by
    rw [tss]
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := a) (f := fun m ↦ ‖x m - globalMean x‖ ^ 2) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hfiber, bcss, partitionWSSE, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hne : (clusterFinset a k).Nonempty
  · rw [sum_norm_sub_sq_eq_mean_add x hne (globalMean x), add_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Calinski–Harabasz variance-ratio index `(BCSS / (K - 1)) / (WCSS / (M - K))`
(Section III-A, Table I, `main.tex:190–210`). -/
noncomputable def calinskiHarabasz (x : Fin M → EuclideanSpace ℝ (Fin N))
    (a : Fin M → Fin K) : ℝ :=
  (bcss x a / ((K : ℝ) - 1)) / (partitionWSSE x a / ((M : ℝ) - (K : ℝ)))

/-- The Calinski–Harabasz index is nonnegative for `1 < K < M`. -/
theorem calinskiHarabasz_nonneg (hK : 1 < K) (hKM : K < M)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (a : Fin M → Fin K) :
    0 ≤ calinskiHarabasz x a := by
  unfold calinskiHarabasz
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hMK : (0 : ℝ) < (M : ℝ) - (K : ℝ) := by
    have : (K : ℝ) < M := by exact_mod_cast hKM
    linarith
  exact div_nonneg (div_nonneg (bcss_nonneg x a) hK1.le)
    (div_nonneg (partitionWSSE_nonneg x a) hMK.le)

/-- For a fixed dataset `x` and cluster count `1 < K < M`, among partitions with positive WCSS,
maximizing the Calinski–Harabasz index is strictly equivalent to minimizing WCSS. -/
theorem calinskiHarabasz_le_iff_partitionWSSE_ge (hK : 1 < K) (hKM : K < M)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) {a₁ a₂ : Fin M → Fin K}
    (hw₁ : 0 < partitionWSSE x a₁) (hw₂ : 0 < partitionWSSE x a₂) :
    calinskiHarabasz x a₁ ≤ calinskiHarabasz x a₂ ↔
      partitionWSSE x a₂ ≤ partitionWSSE x a₁ := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hMK : (0 : ℝ) < (M : ℝ) - (K : ℝ) := by
    have : (K : ℝ) < M := by exact_mod_cast hKM
    linarith
  have hc : (0 : ℝ) < ((M : ℝ) - (K : ℝ)) / ((K : ℝ) - 1) := div_pos hMK hK1
  have hform : ∀ a : Fin M → Fin K, 0 < partitionWSSE x a →
      calinskiHarabasz x a =
        (((M : ℝ) - (K : ℝ)) / ((K : ℝ) - 1)) * (tss x / partitionWSSE x a - 1) := fun a hw ↦ by
    have htss := tss_eq_bcss_add_partitionWSSE x a
    have hb : bcss x a = tss x - partitionWSSE x a := by linarith
    unfold calinskiHarabasz
    rw [hb]
    field_simp [hK1.ne', hMK.ne', hw.ne']
  rw [hform a₁ hw₁, hform a₂ hw₂, mul_le_mul_iff_right₀ hc, sub_le_sub_iff_right]
  have htss_pos : 0 < tss x := by
    have := tss_eq_bcss_add_partitionWSSE x a₁
    have := bcss_nonneg x a₁
    linarith
  rw [div_le_div_iff₀ hw₁ hw₂]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

end EvaluationMetrics

end Papers.arxiv_2408_02314
