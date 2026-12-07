module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexi Cai, Wenbo Fei, Doudou Zhou, "MATES:
   Multi-view Aggregated Two-Sample Test", arXiv:2412.16684 (v1),
   https://arxiv.org/abs/2412.16684v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TwoSampleTest.GraphDecomposition
public import PaperLib.Optimization.Combinatorial.SpanningTree

import Mathlib.Data.Fin.Tuple.Sort

/-!
# MATES Section 2: Multi-View Similarity Measures, Graphs, Edge Weights, and Test Statistic

Formalization of Section 2 of *MATES: Multi-view Aggregated Two-Sample
Test* by Zexi Cai, Wenbo Fei, and Doudou Zhou (`arXiv:2412.16684v1`) under standard Lean axioms:
1. **Pooled sample and dissimilarity matrices**: `pooledSample`, `momentManhattanDissimilarity`,
   and `lpDissimilarity` with symmetry, hollowness, nonnegativity, and triangle inequalities.
2. **Edge-weighting schemes**: `maxDissimilarity` (`maxDissimilarity_eq_sup'`),
   `rawSimilarityWeights`, `similarityWeights`, `rawKernelWeights`, `kernelWeights`
   (`kernelWeights_le_one`), `rawRankWeights`, and `rankWeights`.
3. **Explicit $k$-NNG and neighbor ranks**: `neighborRank`, `neighborRank_injOn_erase`,
   `image_neighborRank_erase`, `kNNGAdjacency`, `graphRowSum_kNNGAdjacency`, and
   `graphWeightSum2_rankWeights_kNNGAdjacency_ge`.
4. **Explicit $k$-MST construction**: `symmetricEdgeCost`, `kMSTEdgeFinset`, `kMSTRemainingGraph`,
   `kMSTLayer`, `kMSTAdjacency`, `isSpanningForest_kMSTLayer`, `kMSTLayer_min_cost`,
   `isSpanningTree_kMSTLayer_zero`, `graphWeightSum2_kMSTAdjacency_ge`, and `kMSTRank`.
5. **Within-sample sums and test statistics**: symmetrization invariance, `matesTestStat`, and
   `singleViewTestStat`.

## Source correspondence

Corresponds to `arXiv:2412.16684v1`, Section 2, Remark 1,
Section 4 symmetrization note (p. 15), and Section 5 single-view statistic $T'_s$ (p. 22).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set WithLp
open scoped BigOperators ENNReal Finset MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2412_16684

/-! ### 1. Pooled Sample Construction -/

section PooledSample
variable {α : Type*} {m n N d : ℕ}

/-- Pooled sample $\mathbf{Z} = (\mathbf{Z}_1, \dots, \mathbf{Z}_N)$ of size $N = m + n$ formed by
concatenating $\mathbf{X}$ and $\mathbf{Y}$. -/
def pooledSample (hmn : m + n = N) (X : Fin m → α) (Y : Fin n → α) (i : Fin N) : α :=
  if h : i.val < m then X ⟨i.val, h⟩ else Y ⟨i.val - m, by omega⟩
/-- Definitional unfolding of `pooledSample`. -/
theorem pooledSample_def (hmn : m + n = N) (X : Fin m → α) (Y : Fin n → α) (i : Fin N) :
    pooledSample hmn X Y i =
      if h : i.val < m then X ⟨i.val, h⟩ else Y ⟨i.val - m, by omega⟩ := by rfl

@[simp, grind =]
theorem pooledSample_of_lt (hmn : m + n = N) (X : Fin m → α) (Y : Fin n → α)
    {i : Fin N} (hi : i.val < m) :
    pooledSample hmn X Y i = X ⟨i.val, hi⟩ := by simp [pooledSample, hi]

@[simp, grind =]
theorem pooledSample_of_ge (hmn : m + n = N) (X : Fin m → α) (Y : Fin n → α)
    {i : Fin N} (hi : m ≤ i.val) :
    pooledSample hmn X Y i = Y ⟨i.val - m, by omega⟩ := by simp [pooledSample, not_lt.mpr hi]

/-- Evaluation of `pooledSample` at `Fin.castLE` on the first sample `X`. -/
@[grind =]
theorem pooledSample_castLE (hmn : m + n = N) (X : Fin m → α) (Y : Fin n → α) (i : Fin m) :
    pooledSample hmn X Y (Fin.castLE (by omega) i) = X i := by simp [pooledSample, i.isLt]

/-- Evaluation of `pooledSample` at shifted index `m + j` on the second sample `Y`. -/
@[grind =]
theorem pooledSample_add_nat (hmn : m + n = N) (X : Fin m → α) (Y : Fin n → α) (j : Fin n) :
    pooledSample hmn X Y ⟨m + j.val, by omega⟩ = Y j := by
  rw [pooledSample_of_ge hmn X Y (Nat.le_add_right m j.val)]; congr 1; ext; simp

end PooledSample

/-! ### 2. Multi-View Dissimilarity Matrices -/

section DissimilarityMatrices
variable {N d : ℕ}

/-- Moment-based Manhattan dissimilarity matrix
$D_{ij}^{(s)} = \sum_{r=1}^d |Z_{ir}^s - Z_{jr}^s|$. -/
def momentManhattanDissimilarity (s : ℕ) (Z : Fin N → Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ ∑ r : Fin d, |(Z i r) ^ s - (Z j r) ^ s|
/-- Definitional unfolding of `momentManhattanDissimilarity`. -/
theorem momentManhattanDissimilarity_def (s : ℕ) (Z : Fin N → Fin d → ℝ) :
    momentManhattanDissimilarity s Z =
      Matrix.of fun i j : Fin N ↦ ∑ r : Fin d, |(Z i r) ^ s - (Z j r) ^ s| := by rfl
@[simp, grind =]
theorem momentManhattanDissimilarity_apply (s : ℕ) (Z : Fin N → Fin d → ℝ) (i j : Fin N) :
    momentManhattanDissimilarity s Z i j = ∑ r : Fin d, |(Z i r) ^ s - (Z j r) ^ s| := by rfl

@[simp] theorem isSymm_momentManhattanDissimilarity (s : ℕ) (Z : Fin N → Fin d → ℝ) :
    (momentManhattanDissimilarity s Z).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, momentManhattanDissimilarity_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- `momentManhattanDissimilarity s Z` is hollow ($D_{ii}^{(s)} = 0$). -/
theorem isHollowMatrix_momentManhattanDissimilarity (s : ℕ) (Z : Fin N → Fin d → ℝ) :
    IsHollowMatrix (momentManhattanDissimilarity s Z) := fun i ↦ by
  simp [momentManhattanDissimilarity_apply]

/-- Every entry of `momentManhattanDissimilarity s Z` is nonnegative. -/
theorem momentManhattanDissimilarity_nonneg (s : ℕ) (Z : Fin N → Fin d → ℝ) (i j : Fin N) :
    0 ≤ momentManhattanDissimilarity s Z i j := by
  rw [momentManhattanDissimilarity_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for `momentManhattanDissimilarity s Z`. -/
theorem momentManhattanDissimilarity_le_add (s : ℕ) (Z : Fin N → Fin d → ℝ) (i j k : Fin N) :
    momentManhattanDissimilarity s Z i k ≤
      momentManhattanDissimilarity s Z i j + momentManhattanDissimilarity s Z j k := by
  simp only [momentManhattanDissimilarity_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_sub_le _ _ _

/-- $\ell_p$ dissimilarity matrix $D_{ij}^{(p)} = (\sum_{r=1}^d |Z_{ir} - Z_{jr}|^p)^{1 / p}$. -/
def lpDissimilarity (p : ℝ) (Z : Fin N → Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ (∑ r : Fin d, |Z i r - Z j r| ^ p) ^ (1 / p)
/-- Definitional unfolding of `lpDissimilarity`. -/
theorem lpDissimilarity_def (p : ℝ) (Z : Fin N → Fin d → ℝ) :
    lpDissimilarity p Z =
      Matrix.of fun i j : Fin N ↦ (∑ r : Fin d, |Z i r - Z j r| ^ p) ^ (1 / p) := by rfl
@[simp, grind =]
theorem lpDissimilarity_apply (p : ℝ) (Z : Fin N → Fin d → ℝ) (i j : Fin N) :
    lpDissimilarity p Z i j = (∑ r : Fin d, |Z i r - Z j r| ^ p) ^ (1 / p) := by rfl

@[simp] theorem isSymm_lpDissimilarity (p : ℝ) (Z : Fin N → Fin d → ℝ) :
    (lpDissimilarity p Z).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, lpDissimilarity_apply]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [abs_sub_comm]

/-- For $0 < p$, `lpDissimilarity p Z` is hollow ($D_{ii}^{(p)} = 0$). -/
theorem isHollowMatrix_lpDissimilarity {p : ℝ} (hp : 0 < p) (Z : Fin N → Fin d → ℝ) :
    IsHollowMatrix (lpDissimilarity p Z) := fun i ↦ by
  simp [lpDissimilarity_apply, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Every entry of `lpDissimilarity p Z` is nonnegative. -/
theorem lpDissimilarity_nonneg (p : ℝ) (Z : Fin N → Fin d → ℝ) (i j : Fin N) :
    0 ≤ lpDissimilarity p Z i j :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- At $p = 1$, `lpDissimilarity 1 Z` coincides with `momentManhattanDissimilarity 1 Z`. -/
theorem lpDissimilarity_one_eq_momentManhattanDissimilarity_one (Z : Fin N → Fin d → ℝ) :
    lpDissimilarity 1 Z = momentManhattanDissimilarity 1 Z := by
  ext i j; simp [lpDissimilarity_apply, momentManhattanDissimilarity_apply]

end DissimilarityMatrices

/-! ### 3. Similarity Graphs and Edge-Weighting Schemes -/

section EdgeWeights
variable {N : ℕ}

/-- Maximum entry $M^{(s)} = \max_{1 \le i, j \le N} |D_{ij}^{(s)}|$ of `D` ($0$ when $N = 0$). -/
def maxDissimilarity (D : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ((Finset.univ.sup fun p : Fin N × Fin N ↦ ‖D p.1 p.2‖₊ : ℝ≥0) : ℝ)
/-- Definitional unfolding of `maxDissimilarity`. -/
theorem maxDissimilarity_def (D : Matrix (Fin N) (Fin N) ℝ) :
    maxDissimilarity D =
      ((Finset.univ.sup fun p : Fin N × Fin N ↦ ‖D p.1 p.2‖₊ : ℝ≥0) : ℝ) := by rfl

/-- `maxDissimilarity D` is always nonnegative. -/
theorem maxDissimilarity_nonneg (D : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ maxDissimilarity D := NNReal.coe_nonneg _

/-- Every entry of `D` satisfies $|D_{ij}| \le \mathrm{maxDissimilarity}(D)$. -/
theorem abs_apply_le_maxDissimilarity (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    |D i j| ≤ maxDissimilarity D := by
  have h : ‖D i j‖₊ ≤ Finset.univ.sup fun p : Fin N × Fin N ↦ ‖D p.1 p.2‖₊ :=
    Finset.le_sup (f := fun p : Fin N × Fin N ↦ ‖D p.1 p.2‖₊) (Finset.mem_univ (i, j))
  simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, maxDissimilarity_def] using h

/-- Every entry of `D` is bounded above by `maxDissimilarity D`. -/
theorem apply_le_maxDissimilarity (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    D i j ≤ maxDissimilarity D :=
  (le_abs_self (D i j)).trans (abs_apply_le_maxDissimilarity D i j)

/-- When $1 \le N$ and every entry of `D` is nonnegative, `maxDissimilarity D` equals the exact
maximum $\max_{i, j} D_{ij}$ over `Fin N × Fin N`. -/
theorem maxDissimilarity_eq_sup' (hN : 1 ≤ N) {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ i j : Fin N, 0 ≤ D i j) :
    maxDissimilarity D =
      Finset.univ.sup'
        (by have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩; exact Finset.univ_nonempty)
        (fun p : Fin N × Fin N ↦ D p.1 p.2) := by
  have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty := by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩; exact Finset.univ_nonempty
  set M : ℝ := Finset.univ.sup' hne (fun p : Fin N × Fin N ↦ D p.1 p.2)
  have hM0 : 0 ≤ M := (hD ⟨0, by omega⟩ ⟨0, by omega⟩).trans
    (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ D p.1 p.2)
      (Finset.mem_univ (⟨0, by omega⟩, ⟨0, by omega⟩)))
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun p _ ↦ apply_le_maxDissimilarity D p.1 p.2)
  rw [maxDissimilarity_def, ← NNReal.coe_mk M hM0, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro p _
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (hD p.1 p.2),
    NNReal.coe_mk]
  exact Finset.le_sup' (f := fun q : Fin N × Fin N ↦ D q.1 q.2) (Finset.mem_univ p)

/-- Raw similarity edge-weight matrix
$W_{\mathrm{raw},ij}^{(s)} = (M^{(s)} - D_{ij}^{(s)})\,\mathbb{I}(G_{ij}^{(s)} \neq 0)$. -/
def rawSimilarityWeights (D G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ if G i j ≠ 0 then maxDissimilarity D - D i j else 0
/-- Definitional unfolding of `rawSimilarityWeights`. -/
theorem rawSimilarityWeights_def (D G : Matrix (Fin N) (Fin N) ℝ) :
    rawSimilarityWeights D G =
      Matrix.of fun i j : Fin N ↦ if G i j ≠ 0 then maxDissimilarity D - D i j else 0 := by rfl
@[simp, grind =]
theorem rawSimilarityWeights_apply (D G : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    rawSimilarityWeights D G i j = if G i j ≠ 0 then maxDissimilarity D - D i j else 0 := by rfl

/-- Symmetrized similarity edge-weight matrix. -/
def similarityWeights (D G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  graphSymmetrize (rawSimilarityWeights D G)
/-- Definitional unfolding of `similarityWeights`. -/
theorem similarityWeights_def (D G : Matrix (Fin N) (Fin N) ℝ) :
    similarityWeights D G = graphSymmetrize (rawSimilarityWeights D G) := by rfl

@[simp] theorem isSymm_similarityWeights (D G : Matrix (Fin N) (Fin N) ℝ) :
    (similarityWeights D G).IsSymm := isSymm_graphSymmetrize _

/-- If the similarity graph `G` is hollow, then `similarityWeights D G` is hollow. -/
theorem isHollowMatrix_similarityWeights (D : Matrix (Fin N) (Fin N) ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsHollowMatrix G) :
    IsHollowMatrix (similarityWeights D G) :=
  isHollowMatrix_graphSymmetrize fun i ↦ by simp [rawSimilarityWeights_apply, hG i]

/-- Every entry of `similarityWeights D G` is nonnegative. -/
theorem similarityWeights_nonneg (D G : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    0 ≤ similarityWeights D G i j := by
  have hraw (u v : Fin N) : 0 ≤ rawSimilarityWeights D G u v := by
    rw [rawSimilarityWeights_apply]; split_ifs
    · linarith [apply_le_maxDissimilarity D u v]
    · exact le_refl 0
  rw [similarityWeights_def, graphSymmetrize_apply]; linarith [hraw i j, hraw j i]

/-- Raw dissimilarity-induced kernel edge-weight matrix
$W_{\mathrm{raw},ij}^{(s)} = \exp(-D_{ij}^{(s)} / \sigma^{(s)})\,
\mathbb{I}(G_{ij}^{(s)} \neq 0)$. -/
def rawKernelWeights (σ_bw : ℝ) (D G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ if G i j ≠ 0 then Real.exp (-D i j / σ_bw) else 0
/-- Definitional unfolding of `rawKernelWeights`. -/
theorem rawKernelWeights_def (σ_bw : ℝ) (D G : Matrix (Fin N) (Fin N) ℝ) :
    rawKernelWeights σ_bw D G =
      Matrix.of fun i j : Fin N ↦ if G i j ≠ 0 then Real.exp (-D i j / σ_bw) else 0 := by rfl
@[simp, grind =]
theorem rawKernelWeights_apply (σ_bw : ℝ) (D G : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    rawKernelWeights σ_bw D G i j = if G i j ≠ 0 then Real.exp (-D i j / σ_bw) else 0 := by rfl

/-- Symmetrized dissimilarity-induced kernel edge-weight matrix. -/
def kernelWeights (σ_bw : ℝ) (D G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  graphSymmetrize (rawKernelWeights σ_bw D G)
/-- Definitional unfolding of `kernelWeights`. -/
theorem kernelWeights_def (σ_bw : ℝ) (D G : Matrix (Fin N) (Fin N) ℝ) :
    kernelWeights σ_bw D G = graphSymmetrize (rawKernelWeights σ_bw D G) := by rfl

@[simp] theorem isSymm_kernelWeights (σ_bw : ℝ) (D G : Matrix (Fin N) (Fin N) ℝ) :
    (kernelWeights σ_bw D G).IsSymm := isSymm_graphSymmetrize _

/-- If the similarity graph `G` is hollow, then `kernelWeights σ_bw D G` is hollow. -/
theorem isHollowMatrix_kernelWeights (σ_bw : ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsHollowMatrix G) :
    IsHollowMatrix (kernelWeights σ_bw D G) :=
  isHollowMatrix_graphSymmetrize fun i ↦ by simp [rawKernelWeights_apply, hG i]

/-- Every entry of `kernelWeights σ_bw D G` is nonnegative. -/
theorem kernelWeights_nonneg (σ_bw : ℝ) (D G : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    0 ≤ kernelWeights σ_bw D G i j := by
  have hraw (u v : Fin N) : 0 ≤ rawKernelWeights σ_bw D G u v := by
    rw [rawKernelWeights_apply]; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_refl 0
  rw [kernelWeights_def, graphSymmetrize_apply]; linarith [hraw i j, hraw j i]

/-- For positive bandwidth `0 < σ_bw` and nonnegative dissimilarities `D`, every entry of
`kernelWeights σ_bw D G` is bounded above by $1$. -/
theorem kernelWeights_le_one {σ_bw : ℝ} (hσ : 0 < σ_bw) {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ i j : Fin N, 0 ≤ D i j) (G : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    kernelWeights σ_bw D G i j ≤ 1 := by
  have hraw (u v : Fin N) : rawKernelWeights σ_bw D G u v ≤ 1 := by
    rw [rawKernelWeights_apply]; split_ifs
    · exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hD u v)) hσ.le)
    · exact zero_le_one
  rw [kernelWeights_def, graphSymmetrize_apply]; linarith [hraw i j, hraw j i]

/-- Raw graph-induced rank edge-weight matrix
$W_{\mathrm{raw},ij}^{(s)} = (k - l_{ij} + 1)\,\mathbb{I}(G_{ij}^{(s)} \neq 0 \wedge
1 \le l_{ij} \le k)$. -/
def rawRankWeights (k : ℕ) (l : Fin N → Fin N → ℕ) (G : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    if G i j ≠ 0 ∧ 1 ≤ l i j ∧ l i j ≤ k then (k : ℝ) - (l i j : ℝ) + 1 else 0
/-- Definitional unfolding of `rawRankWeights`. -/
theorem rawRankWeights_def (k : ℕ) (l : Fin N → Fin N → ℕ) (G : Matrix (Fin N) (Fin N) ℝ) :
    rawRankWeights k l G =
      Matrix.of fun i j : Fin N ↦
        if G i j ≠ 0 ∧ 1 ≤ l i j ∧ l i j ≤ k then (k : ℝ) - (l i j : ℝ) + 1 else 0 := by rfl
@[simp, grind =]
theorem rawRankWeights_apply (k : ℕ) (l : Fin N → Fin N → ℕ) (G : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    rawRankWeights k l G i j =
      if G i j ≠ 0 ∧ 1 ≤ l i j ∧ l i j ≤ k then (k : ℝ) - (l i j : ℝ) + 1 else 0 := by rfl

/-- Symmetrized graph-induced rank edge-weight matrix. -/
def rankWeights (k : ℕ) (l : Fin N → Fin N → ℕ) (G : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  graphSymmetrize (rawRankWeights k l G)
/-- Definitional unfolding of `rankWeights`. -/
theorem rankWeights_def (k : ℕ) (l : Fin N → Fin N → ℕ) (G : Matrix (Fin N) (Fin N) ℝ) :
    rankWeights k l G = graphSymmetrize (rawRankWeights k l G) := by rfl

@[simp] theorem isSymm_rankWeights (k : ℕ) (l : Fin N → Fin N → ℕ)
    (G : Matrix (Fin N) (Fin N) ℝ) :
    (rankWeights k l G).IsSymm := isSymm_graphSymmetrize _

/-- If the similarity graph `G` is hollow, then `rankWeights k l G` is hollow. -/
theorem isHollowMatrix_rankWeights (k : ℕ) (l : Fin N → Fin N → ℕ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsHollowMatrix G) :
    IsHollowMatrix (rankWeights k l G) :=
  isHollowMatrix_graphSymmetrize fun i ↦ by simp [rawRankWeights_apply, hG i]

/-- Every entry of `rankWeights k l G` satisfies $0 \le W_{ij}^{(s)} \le k$. -/
theorem rankWeights_bounds (k : ℕ) (l : Fin N → Fin N → ℕ) (G : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    0 ≤ rankWeights k l G i j ∧ rankWeights k l G i j ≤ (k : ℝ) := by
  have hraw (u v : Fin N) :
      0 ≤ rawRankWeights k l G u v ∧ rawRankWeights k l G u v ≤ (k : ℝ) := by
    rw [rawRankWeights_apply]; split_ifs with h
    · have h1 : (1 : ℝ) ≤ (l u v : ℝ) := by exact_mod_cast h.2.1
      have hk : (l u v : ℝ) ≤ (k : ℝ) := by exact_mod_cast h.2.2
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_refl 0, Nat.cast_nonneg k⟩
  rw [rankWeights_def, graphSymmetrize_apply]
  exact ⟨by linarith [(hraw i j).1, (hraw j i).1], by linarith [(hraw i j).2, (hraw j i).2]⟩

end EdgeWeights

/-! ### 4. $k$-Nearest Neighbor Graph ($k$-NNG) and Neighbor Ranks -/

section KNNG
variable {N : ℕ}

/-- Deterministic nearest-neighbor rank $l_{ij}$ of observation $j$ from observation $i$ under
dissimilarity matrix `D`, with ties broken lexicographically by index order on `Fin N`. -/
def neighborRank (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ℕ :=
  if i = j then 0
  else 1 + #{r ∈ Finset.univ.erase i | D i r < D i j ∨ (D i r = D i j ∧ r < j)}
/-- Definitional unfolding of `neighborRank`. -/
theorem neighborRank_def (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    neighborRank D i j =
      if i = j then 0
      else 1 + #{r ∈ Finset.univ.erase i | D i r < D i j ∨ (D i r = D i j ∧ r < j)} := by rfl

@[simp] theorem neighborRank_self (D : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    neighborRank D i i = 0 := by simp [neighborRank]

/-- For $i \neq j$, `1 ≤ neighborRank D i j`. -/
theorem one_le_neighborRank_of_ne (D : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N} (hij : i ≠ j) :
    1 ≤ neighborRank D i j := by simp [neighborRank, hij]

/-- For $i \neq j$, `neighborRank D i j ≤ N - 1`. -/
theorem neighborRank_le_pred_of_ne (D : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N} (hij : i ≠ j) :
    neighborRank D i j ≤ N - 1 := by
  rw [neighborRank_def, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  have hlt : #{r ∈ Finset.univ.erase i | D i r < D i j ∨ (D i r = D i j ∧ r < j)} <
      #(Finset.univ.erase i) := by
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
    have hj := hsub (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩); simp at hj
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hlt
  omega

private lemma neighborRank_lt_of_lex (D : Matrix (Fin N) (Fin N) ℝ) {i j₁ j₂ : Fin N}
    (hj₁ : j₁ ∈ Finset.univ.erase i) (hj₂ : j₂ ∈ Finset.univ.erase i)
    (hlex : D i j₁ < D i j₂ ∨ (D i j₁ = D i j₂ ∧ j₁ < j₂)) :
    neighborRank D i j₁ < neighborRank D i j₂ := by
  have hij₁ : i ≠ j₁ := (Finset.mem_erase.mp hj₁).1.symm
  have hij₂ : i ≠ j₂ := (Finset.mem_erase.mp hj₂).1.symm
  rw [neighborRank_def, neighborRank_def, ite_eq_right_iff.mpr fun h ↦ (hij₁ h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hij₂ h).elim]
  refine Nat.add_lt_add_left (Finset.card_lt_card ⟨fun r hr ↦ ?_, fun hsub ↦ ?_⟩) 1
  · simp only [Finset.mem_filter] at hr ⊢
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with hlt₁ | ⟨heq₁, hlt_idx₁⟩ <;> rcases hlex with hlt₂ | ⟨heq₂, hlt_idx₂⟩
    · exact Or.inl (hlt₁.trans hlt₂)
    · exact Or.inl (heq₂ ▸ hlt₁)
    · exact Or.inl (heq₁.symm ▸ hlt₂)
    · exact Or.inr ⟨heq₁.trans heq₂, hlt_idx₁.trans hlt_idx₂⟩
  · have hmem := hsub (Finset.mem_filter.mpr ⟨hj₁, hlex⟩); simp at hmem

/-- `neighborRank D i` is injective on `Finset.univ.erase i`. -/
theorem neighborRank_injOn_erase (D : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∀ j₁ ∈ Finset.univ.erase i, ∀ j₂ ∈ Finset.univ.erase i,
      neighborRank D i j₁ = neighborRank D i j₂ → j₁ = j₂ := by
  intro j₁ hj₁ j₂ hj₂ heq; by_contra hne
  rcases lt_trichotomy (D i j₁) (D i j₂) with hlt | hD | hgt
  · exact (neighborRank_lt_of_lex D hj₁ hj₂ (Or.inl hlt)).ne heq
  · rcases lt_or_gt_of_ne hne with hidx | hidx
    · exact (neighborRank_lt_of_lex D hj₁ hj₂ (Or.inr ⟨hD, hidx⟩)).ne heq
    · exact (neighborRank_lt_of_lex D hj₂ hj₁ (Or.inr ⟨hD.symm, hidx⟩)).ne heq.symm
  · exact (neighborRank_lt_of_lex D hj₂ hj₁ (Or.inl hgt)).ne heq.symm

/-- `neighborRank D i` maps `Finset.univ.erase i` bijectively onto `Finset.Icc 1 (N - 1)`. -/
theorem image_neighborRank_erase (D : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    (Finset.univ.erase i).image (neighborRank D i) = Finset.Icc 1 (N - 1) := by
  refine Finset.eq_of_subset_of_card_le (fun l hl ↦ ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact Finset.mem_Icc.mpr ⟨one_le_neighborRank_of_ne D hij, neighborRank_le_pred_of_ne D hij⟩
  · rw [Finset.card_image_of_injOn (neighborRank_injOn_erase D i),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.card_Icc]
    omega

/-- Directed $k$-nearest neighbor graph ($k$-NNG) adjacency matrix on `D`. -/
def kNNGAdjacency (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ if i ≠ j ∧ neighborRank D i j ≤ k then 1 else 0
/-- Definitional unfolding of `kNNGAdjacency`. -/
theorem kNNGAdjacency_def (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) :
    kNNGAdjacency k D =
      Matrix.of fun i j : Fin N ↦ if i ≠ j ∧ neighborRank D i j ≤ k then 1 else 0 := by rfl
@[simp, grind =]
theorem kNNGAdjacency_apply (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    kNNGAdjacency k D i j = if i ≠ j ∧ neighborRank D i j ≤ k then 1 else 0 := by rfl

/-- `kNNGAdjacency k D` is hollow ($G_{ii} = 0$). -/
theorem isHollowMatrix_kNNGAdjacency (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) :
    IsHollowMatrix (kNNGAdjacency k D) := fun i ↦ by simp [kNNGAdjacency_apply]

/-- Every entry of `kNNGAdjacency k D` is nonnegative. -/
theorem kNNGAdjacency_nonneg (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    0 ≤ kNNGAdjacency k D i j := by rw [kNNGAdjacency_apply]; split_ifs <;> norm_num

/-- Every entry of `kNNGAdjacency k D` is bounded above by $1$. -/
theorem kNNGAdjacency_le_one (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    kNNGAdjacency k D i j ≤ 1 := by rw [kNNGAdjacency_apply]; split_ifs <;> norm_num

/-- Every vertex $i$ in `kNNGAdjacency k D` has exact out-degree $\min(k, N - 1)$. -/
theorem graphRowSum_kNNGAdjacency (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    graphRowSum (kNNGAdjacency k D) i = (min k (N - 1) : ℝ) := by
  have hN : 1 ≤ N := Nat.one_le_of_lt i.isLt
  rw [graphRowSum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    isHollowMatrix_kNNGAdjacency k D i, zero_add]
  have hsum : (∑ j ∈ Finset.univ.erase i, kNNGAdjacency k D i j) =
      ∑ j ∈ Finset.univ.erase i, if neighborRank D i j ≤ k then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [kNNGAdjacency_apply, (Finset.mem_erase.mp hj).1.symm]
  rw [hsum, Finset.sum_boole]; norm_cast
  have himg : ({j ∈ Finset.univ.erase i | neighborRank D i j ≤ k}).image (neighborRank D i) =
      Finset.Icc 1 (min k (N - 1)) := by
    ext l; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, ⟨hj, hle⟩, rfl⟩
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact ⟨one_le_neighborRank_of_ne D hij, hle, neighborRank_le_pred_of_ne D hij⟩
    · rintro ⟨hl1, hlk, hlN⟩
      have hl_mem : l ∈ (Finset.univ.erase i).image (neighborRank D i) := by
        rw [image_neighborRank_erase]; exact Finset.mem_Icc.mpr ⟨hl1, hlN⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl_mem; exact ⟨j, ⟨hj, hlk⟩, rfl⟩
  have hinj : Set.InjOn (neighborRank D i) ↑{j ∈ Finset.univ.erase i | neighborRank D i j ≤ k} :=
    fun j₁ hj₁ j₂ hj₂ h ↦ neighborRank_injOn_erase D i j₁ (Finset.mem_filter.mp hj₁).1
      j₂ (Finset.mem_filter.mp hj₂).1 h
  rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Icc]; omega

/-- When $k \le N - 1$, for every vertex $i$ and rank $l \in \{1, \dots, k\}$ there is a unique
off-diagonal neighbor $j \neq i$ with `neighborRank D i j = l`, and its raw $k$-NNG rank weight
equals $k - l + 1$. -/
theorem existsUnique_neighborRank_kNNGAdjacency {k : ℕ} (hkN : k ≤ N - 1)
    (D : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) {l : ℕ} (hl : l ∈ Finset.Icc 1 k) :
    ∃! j : Fin N, i ≠ j ∧ neighborRank D i j = l ∧
      rawRankWeights k (neighborRank D) (kNNGAdjacency k D) i j = (k : ℝ) - (l : ℝ) + 1 := by
  obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
  have hl_img : l ∈ (Finset.univ.erase i).image (neighborRank D i) := by
    rw [image_neighborRank_erase]; exact Finset.mem_Icc.mpr ⟨hl1, hlk.trans hkN⟩
  obtain ⟨j, hj, hjl⟩ := Finset.mem_image.mp hl_img
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  refine ⟨j, ⟨hij, hjl, by simp [rawRankWeights_apply, kNNGAdjacency_apply, hij, hjl, hl1, hlk]⟩,
    fun j' ⟨hij', hj'l, _⟩ ↦ neighborRank_injOn_erase D i j'
      (Finset.mem_erase.mpr ⟨hij'.symm, Finset.mem_univ j'⟩) j hj (hj'l.trans hjl.symm)⟩

private lemma sum_Icc_sq_nat_cast (k : ℕ) :
    (∑ m ∈ Finset.Icc 1 k, (m : ℝ) ^ 2) =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]; push_cast; ring

/-- When $k \le N - 1$, each row of `rawRankWeights k (neighborRank D) (kNNGAdjacency k D)` has
squared $\ell_2$ norm $k(k + 1)(2k + 1) / 6$. -/
theorem sum_sq_rawRankWeights_kNNGAdjacency {k : ℕ} (hkN : k ≤ N - 1)
    (D : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    (∑ j : Fin N, (rawRankWeights k (neighborRank D) (kNNGAdjacency k D) i j) ^ 2) =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hself : rawRankWeights k (neighborRank D) (kNNGAdjacency k D) i i = 0 := by
    simp [rawRankWeights_apply, kNNGAdjacency_apply]
  rw [hself, sq, mul_zero, zero_add]
  let g : ℕ → ℝ := fun l ↦ if l ≤ k then ((k : ℝ) - (l : ℝ) + 1) ^ 2 else 0
  have hterm : (∑ j ∈ Finset.univ.erase i,
        (rawRankWeights k (neighborRank D) (kNNGAdjacency k D) i j) ^ 2) =
      ∑ j ∈ Finset.univ.erase i, g (neighborRank D i j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have h1 : 1 ≤ neighborRank D i j := one_le_neighborRank_of_ne D hij
    by_cases hle : neighborRank D i j ≤ k <;>
      simp [g, rawRankWeights_apply, kNNGAdjacency_apply, hij, h1, hle]
  rw [hterm, ← Finset.sum_image (f := g) (neighborRank_injOn_erase D i),
    image_neighborRank_erase]
  have hsub : (∑ l ∈ Finset.Icc 1 (N - 1), g l) = ∑ l ∈ Finset.Icc 1 k, g l := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hkN) fun l hl hnot ↦ ?_).symm
    simp only [Finset.mem_Icc] at hl hnot
    have hlk : ¬l ≤ k := fun hle ↦ hnot ⟨hl.1, hle⟩
    simp [g, hlk]
  rw [hsub, ← sum_Icc_sq_nat_cast k]
  refine Finset.sum_nbij (fun l ↦ k + 1 - l)
    (fun l hl ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun l₁ hl₁ l₂ hl₂ h ↦ by
      dsimp only at h
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₁
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₂
      omega)
    (fun m hm ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hm
      exact ⟨k + 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
    fun l hl ↦ ?_
  obtain ⟨_, hlk⟩ := Finset.mem_Icc.mp hl
  have hcast : ((k + 1 - l : ℕ) : ℝ) = (k : ℝ) - (l : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : l ≤ k + 1), Nat.cast_add, Nat.cast_one]; ring
  simp [g, hlk, hcast]

/-- Exact Frobenius norm-square lower bound for symmetrized $k$-NNG rank weights: whenever
$k \le N - 1$, $W_2^{(s,s)} = \sum_{i,j} W_{ij}^2 \ge N k^3 / 12$. -/
theorem graphWeightSum2_rankWeights_kNNGAdjacency_ge {k : ℕ} (hkN : k ≤ N - 1)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    (N : ℝ) * (k : ℝ) ^ 3 / 12 ≤
      graphWeightSum2 (rankWeights k (neighborRank D) (kNNGAdjacency k D))
        (rankWeights k (neighborRank D) (kNNGAdjacency k D)) := by
  let R := rawRankWeights k (neighborRank D) (kNNGAdjacency k D)
  let W := rankWeights k (neighborRank D) (kNNGAdjacency k D)
  have hR0 (i j : Fin N) : 0 ≤ R i j := by
    simp only [R, rawRankWeights_apply]; split_ifs with h
    · have hk : (neighborRank D i j : ℝ) ≤ (k : ℝ) := by exact_mod_cast h.2.2
      linarith
    · exact le_refl 0
  have hW_ge (i j : Fin N) : (1 / 4 : ℝ) * (R i j) ^ 2 ≤ W i j * W i j := by
    have hle : (1 / 2 : ℝ) * R i j ≤ W i j := by
      simp only [W, R, rankWeights_def, graphSymmetrize_apply]; linarith [hR0 j i]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * R i j := by linarith [hR0 i j]
    nlinarith [sq_nonneg (W i j - (1 / 2 : ℝ) * R i j)]
  have hrow (i : Fin N) : (k : ℝ) ^ 3 / 12 ≤ ∑ j : Fin N, W i j * W i j := by
    have hsum : (1 / 4 : ℝ) * ∑ j : Fin N, (R i j) ^ 2 ≤ ∑ j : Fin N, W i j * W i j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hW_ge i j
    rw [sum_sq_rawRankWeights_kNNGAdjacency hkN D i] at hsum
    nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
  rw [graphWeightSum2_def]
  have htot : (∑ _i : Fin N, (k : ℝ) ^ 3 / 12) ≤ ∑ i : Fin N, ∑ j : Fin N, W i j * W i j :=
    Finset.sum_le_sum fun i _ ↦ hrow i
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_assoc] using htot

/-- When $k \le N - 1$, $W_2(\mathrm{kNNGAdjacency}(k, D), \mathrm{kNNGAdjacency}(k, D)) = N k$. -/
theorem graphWeightSum2_kNNGAdjacency_eq {k : ℕ} (hkN : k ≤ N - 1)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum2 (kNNGAdjacency k D) (kNNGAdjacency k D) = (N : ℝ) * (k : ℝ) := by
  rw [graphWeightSum2_def]
  have hrow (i : Fin N) :
      (∑ j : Fin N, kNNGAdjacency k D i j * kNNGAdjacency k D i j) = (k : ℝ) := by
    have hsq (j : Fin N) :
        kNNGAdjacency k D i j * kNNGAdjacency k D i j = kNNGAdjacency k D i j := by
      rw [kNNGAdjacency_apply]; split_ifs <;> norm_num
    simp_rw [hsq]
    rw [← graphRowSum_apply, graphRowSum_kNNGAdjacency k D i]
    have hN : 1 ≤ N := Nat.one_le_of_lt i.isLt
    have hle : (k : ℝ) ≤ (N : ℝ) - 1 := by
      have : k + 1 ≤ N := by omega
      have h' : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      push_cast at h'; linarith
    exact min_eq_left hle
  simp_rw [hrow]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end KNNG

/-! ### 4b. $k$-Minimum Spanning Tree ($k$-MST) -/

section KMST
variable {N : ℕ}

/-- Symmetric pairwise edge cost $(D_{ij} + D_{ji}) / 2$ on unordered pairs `Sym2 (Fin N)`
(equal to $D_{ij}$ whenever `D` is symmetric). -/
def symmetricEdgeCost (D : Matrix (Fin N) (Fin N) ℝ) (e : Sym2 (Fin N)) : ℝ :=
  e.lift ⟨fun i j ↦ (D i j + D j i) / 2, fun i j ↦ by simp [add_comm]⟩

/-- Definitional unfolding of `symmetricEdgeCost`. -/
theorem symmetricEdgeCost_def (D : Matrix (Fin N) (Fin N) ℝ) (e : Sym2 (Fin N)) :
    symmetricEdgeCost D e =
      e.lift ⟨fun i j ↦ (D i j + D j i) / 2, fun i j ↦ by simp [add_comm]⟩ := by rfl

@[simp, grind =]
theorem symmetricEdgeCost_mk (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    symmetricEdgeCost D s(i, j) = (D i j + D j i) / 2 := by rfl

/-- When `D` is symmetric, `symmetricEdgeCost D s(i, j) = D i j`. -/
theorem symmetricEdgeCost_mk_of_isSymm {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsSymm)
    (i j : Fin N) :
    symmetricEdgeCost D s(i, j) = D i j := by
  rw [symmetricEdgeCost_mk, hD.apply j i]; ring

private lemma exists_monotone_edge_equiv (G : SimpleGraph (Fin N)) [Fintype G.edgeSet]
    (c : Sym2 (Fin N) → ℝ) :
    ∃ τ : Fin G.edgeFinset.card ≃ ↥G.edgeFinset, Monotone (fun i ↦ c (τ i)) := by
  let e : ↥G.edgeFinset ≃ Fin G.edgeFinset.card :=
    (Fintype.equivFin ↥G.edgeFinset).trans
      (Fin.castOrderIso (Fintype.card_coe G.edgeFinset)).toEquiv
  let f : Fin G.edgeFinset.card → ℝ := fun i ↦ c (e.symm i)
  refine ⟨(Tuple.sort f : Fin G.edgeFinset.card ≃ Fin G.edgeFinset.card).trans e.symm, ?_⟩
  exact Tuple.monotone_sort f

private def minCostEdgeEquiv (G : SimpleGraph (Fin N)) [Fintype G.edgeSet]
    (c : Sym2 (Fin N) → ℝ) : Fin G.edgeFinset.card ≃ ↥G.edgeFinset :=
  Classical.choose (exists_monotone_edge_equiv G c)

private lemma monotone_minCostEdgeEquiv (G : SimpleGraph (Fin N)) [Fintype G.edgeSet]
    (c : Sym2 (Fin N) → ℝ) :
    Monotone (fun i ↦ c (minCostEdgeEquiv G c i)) :=
  Classical.choose_spec (exists_monotone_edge_equiv G c)

private def kMSTStep (D : Matrix (Fin N) (Fin N) ℝ)
    (prev : Finset (Sym2 (Fin N))) : Finset (Sym2 (Fin N)) := by
  classical
  let G : SimpleGraph (Fin N) :=
    SimpleGraph.fromEdgeSet ((⊤ : SimpleGraph (Fin N)).edgeSet \ (prev : Set (Sym2 (Fin N))))
  exact G.kruskalFinset (minCostEdgeEquiv G (symmetricEdgeCost D))

/-- Cumulative edge set $\bigcup_{j < r} E(F_j)$ of the first `r` edge-disjoint minimum spanning
forest/tree layers on `Fin N` under `symmetricEdgeCost D`. -/
def kMSTEdgeFinset (D : Matrix (Fin N) (Fin N) ℝ) : ℕ → Finset (Sym2 (Fin N))
  | 0 => ∅
  | r + 1 => kMSTEdgeFinset D r ∪ kMSTStep D (kMSTEdgeFinset D r)

/-- Definitional base case `kMSTEdgeFinset D 0 = ∅`. -/
@[simp] theorem kMSTEdgeFinset_zero (D : Matrix (Fin N) (Fin N) ℝ) :
    kMSTEdgeFinset D 0 = ∅ := by rfl

/-- Remaining complete-graph edges on `Fin N` after removing the first `r` MST layers. -/
def kMSTRemainingGraph (D : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) : SimpleGraph (Fin N) :=
  SimpleGraph.fromEdgeSet
    ((⊤ : SimpleGraph (Fin N)).edgeSet \ (kMSTEdgeFinset D r : Set (Sym2 (Fin N))))

/-- Definitional unfolding of `kMSTRemainingGraph`. -/
theorem kMSTRemainingGraph_def (D : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) :
    kMSTRemainingGraph D r = SimpleGraph.fromEdgeSet
      ((⊤ : SimpleGraph (Fin N)).edgeSet \ (kMSTEdgeFinset D r : Set (Sym2 (Fin N)))) := by rfl

/-- The `(r + 1)`-th minimum spanning forest/tree layer $F_r$ selected by Kruskal's algorithm on
`kMSTRemainingGraph D r`. -/
def kMSTLayer (D : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) : Finset (Sym2 (Fin N)) :=
  kMSTStep D (kMSTEdgeFinset D r)

/-- Definitional step identity `kMSTEdgeFinset D (r + 1) = kMSTEdgeFinset D r ∪ kMSTLayer D r`. -/
theorem kMSTEdgeFinset_succ (D : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) :
    kMSTEdgeFinset D (r + 1) = kMSTEdgeFinset D r ∪ kMSTLayer D r := by rfl

/-- Every layer `kMSTLayer D r` is a maximal spanning forest of `kMSTRemainingGraph D r`. -/
theorem isSpanningForest_kMSTLayer (D : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) :
    (kMSTRemainingGraph D r).IsSpanningForest (kMSTLayer D r) := by
  classical
  dsimp only [kMSTLayer, kMSTStep, kMSTRemainingGraph]
  exact SimpleGraph.isSpanningForest_kruskalFinset _ _

/-- **Kruskal layer optimality**: `kMSTLayer D r` minimizes total `symmetricEdgeCost D` among all
maximal spanning forests of `kMSTRemainingGraph D r`. -/
theorem kMSTLayer_min_cost (D : Matrix (Fin N) (Fin N) ℝ) (r : ℕ)
    {F' : Finset (Sym2 (Fin N))} (hF' : (kMSTRemainingGraph D r).IsSpanningForest F') :
    ∑ e ∈ kMSTLayer D r, symmetricEdgeCost D e ≤ ∑ e ∈ F', symmetricEdgeCost D e := by
  classical
  dsimp only [kMSTLayer, kMSTStep, kMSTRemainingGraph] at hF' ⊢
  exact SimpleGraph.sum_kruskalFinset_le_sum_of_isSpanningForest _
    (monotone_minCostEdgeEquiv _ (symmetricEdgeCost D)) hF'

/-- For `1 ≤ N`, the first layer `kMSTLayer D 0` is a minimum spanning tree of the complete graph
`⊤ : SimpleGraph (Fin N)` of size `N - 1`. -/
theorem isSpanningTree_kMSTLayer_zero (hN : 1 ≤ N) (D : Matrix (Fin N) (Fin N) ℝ) :
    (⊤ : SimpleGraph (Fin N)).IsSpanningTree (kMSTLayer D 0) ∧
      (kMSTLayer D 0).card = N - 1 ∧
      ∀ T' : Finset (Sym2 (Fin N)), (⊤ : SimpleGraph (Fin N)).IsSpanningTree T' →
        ∑ e ∈ kMSTLayer D 0, symmetricEdgeCost D e ≤ ∑ e ∈ T', symmetricEdgeCost D e := by
  have hNonempty : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hTop : (⊤ : SimpleGraph (Fin N)).Connected := SimpleGraph.connected_top
  have hRem : kMSTRemainingGraph D 0 = ⊤ := by
    rw [kMSTRemainingGraph_def, kMSTEdgeFinset_zero]
    simp
  have hForest := hRem ▸ isSpanningForest_kMSTLayer D 0
  have hTree : (⊤ : SimpleGraph (Fin N)).IsSpanningTree (kMSTLayer D 0) :=
    hTop.isSpanningForest_iff_isSpanningTree.mp hForest
  refine ⟨hTree, by simpa using hTree.card_eq, fun T' hT' ↦ ?_⟩
  exact kMSTLayer_min_cost D 0 (hRem ▸ hT'.isSpanningForest)

private lemma kMSTRemainingGraph_edgeSet_subset_top (D : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) :
    (kMSTRemainingGraph D r).edgeSet ⊆ (⊤ : SimpleGraph (Fin N)).edgeSet := by
  intro e he
  rw [kMSTRemainingGraph_def, SimpleGraph.edgeSet_fromEdgeSet] at he
  exact he.1.1

private lemma kMSTLayer_subset_edgeSet_remaining (D : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) :
    (kMSTLayer D r : Set (Sym2 (Fin N))) ⊆ (kMSTRemainingGraph D r).edgeSet :=
  (isSpanningForest_kMSTLayer D r).1

/-- `kMSTLayer D r` is the exact difference between cumulative edge sets `r + 1` and `r`. -/
theorem kMSTLayer_eq_sdiff (D : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) :
    kMSTLayer D r = kMSTEdgeFinset D (r + 1) \ kMSTEdgeFinset D r := by
  have hdisj : Disjoint (kMSTEdgeFinset D r) (kMSTLayer D r) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have hrem := kMSTLayer_subset_edgeSet_remaining D r he₂
    rw [kMSTRemainingGraph_def, SimpleGraph.edgeSet_fromEdgeSet] at hrem
    exact hrem.1.2 he₁
  rw [kMSTEdgeFinset_succ, Finset.union_sdiff_cancel_left hdisj]

private lemma kMSTLayer_subset_edgeFinset (D : Matrix (Fin N) (Fin N) ℝ) {r k : ℕ}
    (hr : r < k) : kMSTLayer D r ⊆ kMSTEdgeFinset D k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [kMSTEdgeFinset_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact (ih hlt).trans Finset.subset_union_left
    · exact Finset.subset_union_right

/-- Distinct $k$-MST layers `kMSTLayer D r₁` and `kMSTLayer D r₂` ($r_1 \neq r_2$) are
edge-disjoint. -/
theorem disjoint_kMSTLayer (D : Matrix (Fin N) (Fin N) ℝ) {r₁ r₂ : ℕ} (h : r₁ ≠ r₂) :
    Disjoint (kMSTLayer D r₁) (kMSTLayer D r₂) := by
  wlog hlt : r₁ < r₂
  · exact (this D h.symm (lt_of_le_of_ne (not_lt.mp hlt) h.symm)).symm
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hsub₁ := kMSTLayer_subset_edgeFinset D hlt he₁
  have hrem := kMSTLayer_subset_edgeSet_remaining D r₂ he₂
  rw [kMSTRemainingGraph_def, SimpleGraph.edgeSet_fromEdgeSet] at hrem
  exact hrem.1.2 hsub₁

private lemma kMSTEdgeFinset_eq_biUnion (D : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    kMSTEdgeFinset D k = (Finset.range k).biUnion (kMSTLayer D) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [kMSTEdgeFinset_succ, ih, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

/-- Every edge in `kMSTEdgeFinset D k` is off-diagonal (`¬ e.IsDiag`). -/
theorem not_isDiag_of_mem_kMSTEdgeFinset (D : Matrix (Fin N) (Fin N) ℝ) {k : ℕ}
    {e : Sym2 (Fin N)} (he : e ∈ kMSTEdgeFinset D k) : ¬ e.IsDiag := by
  rw [kMSTEdgeFinset_eq_biUnion, Finset.mem_biUnion] at he
  obtain ⟨r, _, hr⟩ := he
  rcases Quot.exists_rep e with ⟨⟨a, b⟩, rfl⟩
  have hmem := kMSTRemainingGraph_edgeSet_subset_top D r (kMSTLayer_subset_edgeSet_remaining D r hr)
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hmem
  simpa [Sym2.mk_isDiag_iff] using hmem

/-- Symmetrized $k$-minimum spanning tree ($k$-MST) adjacency matrix on `D`:
$G_{ij} = 1$ if $\{i, j\}$ belongs to the union of the first $k$ edge-disjoint minimum spanning
forests/trees, and $0$ otherwise. -/
def kMSTAdjacency (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ if s(i, j) ∈ kMSTEdgeFinset D k then 1 else 0

/-- Definitional unfolding of `kMSTAdjacency`. -/
theorem kMSTAdjacency_def (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) :
    kMSTAdjacency k D =
      Matrix.of fun i j : Fin N ↦ if s(i, j) ∈ kMSTEdgeFinset D k then 1 else 0 := by rfl

@[simp, grind =]
theorem kMSTAdjacency_apply (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    kMSTAdjacency k D i j = if s(i, j) ∈ kMSTEdgeFinset D k then 1 else 0 := by rfl

/-- `kMSTAdjacency k D` is symmetric. -/
@[simp] theorem isSymm_kMSTAdjacency (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) :
    (kMSTAdjacency k D).IsSymm := by
  ext i j; simp [kMSTAdjacency_apply, Sym2.eq_swap]

/-- `kMSTAdjacency k D` is hollow ($G_{ii} = 0$). -/
theorem isHollowMatrix_kMSTAdjacency (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) :
    IsHollowMatrix (kMSTAdjacency k D) := fun i ↦ by
  rw [kMSTAdjacency_apply, ite_eq_right_iff]
  intro h
  exact False.elim (not_isDiag_of_mem_kMSTEdgeFinset D h (Sym2.mk_isDiag_iff.mpr rfl))

/-- Every entry of `kMSTAdjacency k D` is nonnegative. -/
theorem kMSTAdjacency_nonneg (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    0 ≤ kMSTAdjacency k D i j := by rw [kMSTAdjacency_apply]; split_ifs <;> norm_num

/-- Every entry of `kMSTAdjacency k D` is bounded above by $1$. -/
theorem kMSTAdjacency_le_one (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    kMSTAdjacency k D i j ≤ 1 := by rw [kMSTAdjacency_apply]; split_ifs <;> norm_num

/-- Exact edge count of `kMSTEdgeFinset D k` as the sum of layer cardinalities. -/
theorem card_kMSTEdgeFinset_eq_sum (D : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    (kMSTEdgeFinset D k).card = ∑ r ∈ Finset.range k, (kMSTLayer D r).card := by
  rw [kMSTEdgeFinset_eq_biUnion]
  exact Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ disjoint_kMSTLayer D hne

private lemma card_kMSTLayer_le (hN : 1 ≤ N) (D : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) :
    (kMSTLayer D r).card ≤ N - 1 := by
  classical
  have hBase : (kMSTRemainingGraph D r).graphicMatroid.IsBase (kMSTLayer D r) :=
    (SimpleGraph.graphicMatroid_isBase_iff_isSpanningForest _).mpr (isSpanningForest_kMSTLayer D r)
  have hId := SimpleGraph.card_add_card_connectedComponent_of_graphicMatroid_isBase hBase
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hId
  have hNonempty : Nonempty (kMSTRemainingGraph D r).ConnectedComponent :=
    ⟨(kMSTRemainingGraph D r).connectedComponentMk ⟨0, hN⟩⟩
  have hPos : 1 ≤ Fintype.card (kMSTRemainingGraph D r).ConnectedComponent := Fintype.card_pos
  omega

private lemma card_kMSTEdgeFinset_le (hN : 1 ≤ N) (D : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) :
    (kMSTEdgeFinset D r).card ≤ r * (N - 1) := by
  rw [card_kMSTEdgeFinset_eq_sum]
  calc
    ∑ j ∈ Finset.range r, (kMSTLayer D j).card ≤ ∑ _j ∈ Finset.range r, (N - 1) :=
      Finset.sum_le_sum fun j _ ↦ card_kMSTLayer_le hN D j
    _ = r * (N - 1) := by simp

private lemma not_reachable_imp_mem_kMSTEdgeFinset (D : Matrix (Fin N) (Fin N) ℝ) {r : ℕ}
    {u v : Fin N} (hnr : ¬ (kMSTRemainingGraph D r).Reachable u v) :
    u ≠ v ∧ s(u, v) ∈ kMSTEdgeFinset D r := by
  have huv : u ≠ v := fun h ↦ hnr (h ▸ SimpleGraph.Reachable.refl u)
  refine ⟨huv, ?_⟩
  by_contra hnot
  have hadj : (kMSTRemainingGraph D r).Adj u v := by
    rw [kMSTRemainingGraph_def, SimpleGraph.fromEdgeSet_adj]
    refine ⟨⟨?_, ?_⟩, huv⟩
    · simp [huv]
    · exact hnot
  exact hnr hadj.reachable

private lemma card_connectedComponent_kMSTRemainingGraph_le (D : Matrix (Fin N) (Fin N) ℝ)
    {r : ℕ} (hr : 1 ≤ r) (h4r : 4 * r ≤ N) :
    Nat.card (kMSTRemainingGraph D r).ConnectedComponent ≤ 2 * r := by
  classical
  set G := kMSTRemainingGraph D r
  have hN1 : 1 ≤ N := by omega
  have hcard_le : (kMSTEdgeFinset D r).card ≤ r * (N - 1) := card_kMSTEdgeFinset_le hN1 D r
  by_contra! hgt
  have hcomp_ge : 2 * r + 1 ≤ Nat.card G.ConnectedComponent := hgt
  by_cases hhalf : ∀ u : Fin N, 2 * #{v : Fin N | G.Reachable u v} ≤ N
  · let P : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ ¬ G.Reachable p.1 p.2
    have hP_card : N * N ≤ 2 * P.card := by
      have hrow (u : Fin N) :
          N ≤ 2 * #{v : Fin N | ¬ G.Reachable u v} := by
        have hpart : #{v : Fin N | G.Reachable u v} + #{v : Fin N | ¬ G.Reachable u v} = N := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h h' ↦ h' h)]
          have hu : (Finset.univ.filter fun v : Fin N ↦ G.Reachable u v) ∪
              (Finset.univ.filter fun v : Fin N ↦ ¬ G.Reachable u v) = Finset.univ := by
            ext v; simp [em]
          rw [hu, Finset.card_univ, Fintype.card_fin]
        have hu := hhalf u
        omega
      have hsum : ∑ u : Fin N, N ≤ ∑ u : Fin N, 2 * #{v : Fin N | ¬ G.Reachable u v} :=
        Finset.sum_le_sum fun u _ ↦ hrow u
      have hP_eq : P.card = ∑ u : Fin N, #{v : Fin N | ¬ G.Reachable u v} := by
        simp only [P]
        rw [← Finset.card_sigma]
        refine Finset.card_nbij (fun p ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
          (fun ⟨u, v⟩ huv ↦ ?_)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hp]
        · cases p₁; cases p₂
          simp only [Sigma.mk.inj_iff] at h
          exact Prod.ext h.1 (by simpa using h.2)
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and] at huv
          exact ⟨(u, v), by simp [huv], rfl⟩
      rw [hP_eq]
      have hsum' : N * N ≤ ∑ u : Fin N, 2 * #{v : Fin N | ¬ G.Reachable u v} := by
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
      have hmul : ∑ u : Fin N, 2 * #{v : Fin N | ¬ G.Reachable u v} =
          2 * ∑ u : Fin N, #{v : Fin N | ¬ G.Reachable u v} := by
        rw [Finset.mul_sum]
      omega
    have hP_le : P.card ≤ 2 * (kMSTEdgeFinset D r).card := by
      have hmaps : ∀ p ∈ P, (fun q : Fin N × Fin N ↦ s(q.1, q.2)) p ∈ kMSTEdgeFinset D r := by
        intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact (not_reachable_imp_mem_kMSTEdgeFinset D hp).2
      have hfiber (e : Sym2 (Fin N)) (_ : e ∈ kMSTEdgeFinset D r) :
          (P.filter fun p ↦ s(p.1, p.2) = e).card ≤ 2 := by
        rcases Quot.exists_rep e with ⟨⟨a, b⟩, rfl⟩
        have hsub : P.filter (fun p ↦ s(p.1, p.2) = s(a, b)) ⊆ {(a, b), (b, a)} := by
          intro p hp
          simp only [Finset.mem_filter, Sym2.eq_iff, Finset.mem_insert,
            Finset.mem_singleton] at hp ⊢
          rcases hp.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> rfl
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      calc
        P.card ≤ ∑ _e ∈ kMSTEdgeFinset D r, 2 := by
          have h := Finset.card_le_mul_card_image_of_maps_to (s := P) (t := kMSTEdgeFinset D r)
            (f := fun p : Fin N × Fin N ↦ s(p.1, p.2)) hmaps (n := 2) (fun e he ↦ hfiber e he)
          simpa [nsmul_eq_mul, mul_comm] using h
        _ = 2 * (kMSTEdgeFinset D r).card := by simp [mul_comm]
    have hlt_mul : r * (N - 1) < r * N := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hN1 zero_lt_one) hr
    nlinarith
  · push Not at hhalf
    obtain ⟨u₀, hu₀⟩ := hhalf
    let A : Finset (Fin N) := Finset.univ.filter fun v ↦ G.Reachable u₀ v
    let B : Finset (Fin N) := Finset.univ.filter fun v ↦ ¬ G.Reachable u₀ v
    have hAB : A.card + B.card = N := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h h' ↦ h' h)]
      have hu : A ∪ B = Finset.univ := by ext v; simp [A, B, em]
      rw [hu, Finset.card_univ, Fintype.card_fin]
    have hB_ge : 2 * r ≤ B.card := by
      let C_other := Finset.univ.erase (G.connectedComponentMk u₀)
      have hC_card : 2 * r ≤ C_other.card := by
        have hfin : Nat.card G.ConnectedComponent = Fintype.card G.ConnectedComponent :=
          Nat.card_eq_fintype_card
        have he : C_other.card + 1 = Fintype.card G.ConnectedComponent := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
        omega
      refine hC_card.trans ?_
      let rep : G.ConnectedComponent → Fin N := fun c ↦ c.exists_rep.choose
      have hrep : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c :=
        fun c ↦ c.exists_rep.choose_spec
      refine Finset.card_le_card_of_injOn rep (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_)
      · simp only [C_other, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ,
          and_true] at hc
        simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hreach
        apply hc
        rw [← hrep c, SimpleGraph.ConnectedComponent.eq]
        exact hreach.symm
      · rw [← hrep c₁, ← hrep c₂, h]
    have hAB_le : A.card * B.card ≤ (kMSTEdgeFinset D r).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun p : Fin N × Fin N ↦ s(p.1, p.2))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        have hnr : ¬ G.Reachable p.1 p.2 := fun hr ↦ hp.2 (hp.1.trans hr)
        exact (not_reachable_imp_mem_kMSTEdgeFinset D hnr).2
      · simp only [Finset.mem_coe, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp₁ hp₂
        simp only [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; exact hp₂.2 (h1 ▸ hp₁.1)
    have hle_mul : r * (N - 1) ≤ r * N := Nat.mul_le_mul_left r (Nat.sub_le N 1)
    nlinarith

private lemma card_kMSTLayer_ge (hN : 2 ≤ N) (D : Matrix (Fin N) (Fin N) ℝ) {k r : ℕ}
    (hk : 4 * k ≤ N) (hr : r < k) :
    N ≤ 2 * (kMSTLayer D r).card := by
  classical
  have hBase : (kMSTRemainingGraph D r).graphicMatroid.IsBase (kMSTLayer D r) :=
    (SimpleGraph.graphicMatroid_isBase_iff_isSpanningForest _).mpr (isSpanningForest_kMSTLayer D r)
  have hId := SimpleGraph.card_add_card_connectedComponent_of_graphicMatroid_isBase hBase
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hId
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hcomp : Fintype.card (kMSTRemainingGraph D 0).ConnectedComponent = 1 := by
      have hRem : kMSTRemainingGraph D 0 = ⊤ := by
        rw [kMSTRemainingGraph_def, kMSTEdgeFinset_zero]
        simp
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      rw [hRem, Fintype.card_eq_one_iff]
      refine ⟨(⊤ : SimpleGraph (Fin N)).connectedComponentMk ⟨0, by omega⟩, fun c ↦ ?_⟩
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        exact SimpleGraph.ConnectedComponent.eq.mpr ((SimpleGraph.connected_top) v ⟨0, by omega⟩)
    omega
  · have hcomp := card_connectedComponent_kMSTRemainingGraph_le D hr_pos (by omega)
    rw [Nat.card_eq_fintype_card] at hcomp
    omega

/-- Edge-count lower bound for `kMSTEdgeFinset D k`: when `2 ≤ N` and `4 * k ≤ N`,
$k N \le 2\,|\mathrm{kMSTEdgeFinset}(D, k)|$. -/
theorem card_kMSTEdgeFinset_ge (hN : 2 ≤ N) {k : ℕ} (hk : 4 * k ≤ N)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    k * N ≤ 2 * (kMSTEdgeFinset D k).card := by
  rw [card_kMSTEdgeFinset_eq_sum, Finset.mul_sum]
  calc
    k * N = ∑ _r ∈ Finset.range k, N := by simp
    _ ≤ ∑ r ∈ Finset.range k, 2 * (kMSTLayer D r).card :=
      Finset.sum_le_sum fun r hr ↦ card_kMSTLayer_ge hN D hk (Finset.mem_range.mp hr)

/-- Frobenius norm-square lower bound for `kMSTAdjacency k D`: whenever `2 ≤ N` and `4 * k ≤ N`,
$N k \le W_2(\mathrm{kMSTAdjacency}(k, D), \mathrm{kMSTAdjacency}(k, D))$. -/
theorem graphWeightSum2_kMSTAdjacency_ge (hN : 2 ≤ N) {k : ℕ} (hk : 4 * k ≤ N)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    (N : ℝ) * (k : ℝ) ≤ graphWeightSum2 (kMSTAdjacency k D) (kMSTAdjacency k D) := by
  classical
  let E := kMSTEdgeFinset D k
  let P := Finset.univ.filter fun p : Fin N × Fin N ↦ s(p.1, p.2) ∈ E
  have hP_card : P.card = 2 * E.card := by
    have hfiber : ∀ e ∈ E, (P.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he
      rcases Quot.exists_rep e with ⟨⟨a, b⟩, rfl⟩
      have hne : a ≠ b :=
        (Sym2.mk_isDiag_iff.not.mp (not_isDiag_of_mem_kMSTEdgeFinset D he))
      have hsub : P.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [left; right] <;> rfl
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨by simpa [Sym2.eq_swap] using he, Or.inr ⟨rfl, rfl⟩⟩
      rw [hsub, Finset.card_pair (by intro h; exact hne (congrArg Prod.fst h))]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin N × Fin N ↦ s(p.1, p.2))
      (s := P) (t := E) fun p hp ↦ (Finset.mem_filter.mp hp).2
    rw [hsum, Finset.sum_congr rfl fun e he ↦ hfiber e he]
    simp [mul_comm]
  have hW2_eq : graphWeightSum2 (kMSTAdjacency k D) (kMSTAdjacency k D) = (P.card : ℝ) := by
    rw [graphWeightSum2_def, ← Fintype.sum_prod_type', Finset.card_eq_sum_ones, Nat.cast_sum]
    have hzero : ∀ p : Fin N × Fin N, p ∉ P →
        kMSTAdjacency k D p.1 p.2 * kMSTAdjacency k D p.1 p.2 = 0 := by
      intro p hp
      have hn : s(p.1, p.2) ∉ E := fun h ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [kMSTAdjacency_apply, E, hn]
    rw [← Finset.sum_subset (Finset.subset_univ P) (fun p _ hp ↦ hzero p hp)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hm : s(p.1, p.2) ∈ E := (Finset.mem_filter.mp hp).2
    simp [kMSTAdjacency_apply, E, hm]
  rw [hW2_eq, hP_card]
  have hnat : k * N ≤ 2 * E.card := card_kMSTEdgeFinset_ge hN hk D
  have hreal : ((k * N : ℕ) : ℝ) ≤ ((2 * E.card : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal ⊢
  linarith

/-- Layer rank `l_{ij} ∈ {1, ..., k}` of edge `{i, j}` in the $k$-MST (equal to $r + 1$ for the
unique layer `kMSTLayer D r` containing `s(i, j)` with `r < k`, and `0` otherwise). -/
def kMSTRank (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ℕ := by
  classical
  exact if h : ∃ r < k, s(i, j) ∈ kMSTLayer D r then Nat.find h + 1 else 0

/-- Definitional unfolding of `kMSTRank`. -/
theorem kMSTRank_def (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    kMSTRank k D i j = by
      classical
      exact if h : ∃ r < k, s(i, j) ∈ kMSTLayer D r then Nat.find h + 1 else 0 := by rfl

/-- `kMSTRank` is symmetric in `i` and `j`. -/
theorem kMSTRank_symm (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    kMSTRank k D i j = kMSTRank k D j i := by
  classical
  simp only [kMSTRank_def, Sym2.eq_swap]

/-- `kMSTRank` takes values in `{0, 1, ..., k}`. -/
theorem kMSTRank_le (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    kMSTRank k D i j ≤ k := by
  classical
  rw [kMSTRank_def]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Nat.zero_le k

/-- `1 ≤ kMSTRank k D i j` if and only if `{i, j}` belongs to `kMSTEdgeFinset D k`. -/
theorem one_le_kMSTRank_iff (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    1 ≤ kMSTRank k D i j ↔ s(i, j) ∈ kMSTEdgeFinset D k := by
  classical
  rw [kMSTRank_def, kMSTEdgeFinset_eq_biUnion, Finset.mem_biUnion]
  split_ifs with h
  · refine ⟨fun _ ↦ ?_, fun _ ↦ Nat.succ_pos _⟩
    obtain ⟨r, hr, hmem⟩ := h
    exact ⟨r, Finset.mem_range.mpr hr, hmem⟩
  · refine ⟨fun hle ↦ (Nat.not_succ_le_zero 0 hle).elim, fun hex ↦ ?_⟩
    obtain ⟨r, hr, hmem⟩ := hex
    exact (h ⟨r, Finset.mem_range.mp hr, hmem⟩).elim

/-- On the diagonal, `kMSTRank k D i i = 0`. -/
theorem kMSTRank_diag (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    kMSTRank k D i i = 0 := by
  by_contra hne
  have h1 : 1 ≤ kMSTRank k D i i := Nat.one_le_iff_ne_zero.mpr hne
  exact not_isDiag_of_mem_kMSTEdgeFinset D ((one_le_kMSTRank_iff k D i i).mp h1)
    (Sym2.mk_isDiag_iff.mpr rfl)

/-- When $r < k$ and $s(i, j) \in \mathrm{kMSTLayer}(D, r)$, the $k$-MST layer rank equals
$r + 1$. -/
theorem kMSTRank_eq_of_mem_layer (D : Matrix (Fin N) (Fin N) ℝ) {k r : ℕ} (hr : r < k)
    {i j : Fin N} (hij : s(i, j) ∈ kMSTLayer D r) :
    kMSTRank k D i j = r + 1 := by
  classical
  have hex : ∃ r' < k, s(i, j) ∈ kMSTLayer D r' := ⟨r, hr, hij⟩
  rw [kMSTRank_def]
  split
  next h' =>
    have hspec := Nat.find_spec h'
    have heq : Nat.find h' = r := by
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_kMSTLayer D hne) hspec.2 hij
    omega
  next h' => exact (h' hex).elim

/-- Exact Frobenius norm-square lower bound for layer-rank weighted $k$-MST: whenever $2 \le N$ and
$4 k \le N$, $W_2^{(s,s)} = \sum_{i,j} W_{ij}^2 \ge N k^3 / 3$. -/
theorem graphWeightSum2_rankWeights_kMSTAdjacency_ge (hN : 2 ≤ N) {k : ℕ} (hk : 4 * k ≤ N)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    (N : ℝ) * (k : ℝ) ^ 3 / 3 ≤
      graphWeightSum2 (rankWeights k (kMSTRank k D) (kMSTAdjacency k D))
        (rankWeights k (kMSTRank k D) (kMSTAdjacency k D)) := by
  classical
  let W := rankWeights k (kMSTRank k D) (kMSTAdjacency k D)
  let P : ℕ → Finset (Fin N × Fin N) := fun r ↦
    Finset.univ.filter fun p ↦ s(p.1, p.2) ∈ kMSTLayer D r
  have hW_layer : ∀ {r : ℕ} (_ : r < k) {p : Fin N × Fin N} (_ : p ∈ P r),
      W p.1 p.2 = (k : ℝ) - (r : ℝ) := by
    intro r hr p hp
    have hmem : s(p.1, p.2) ∈ kMSTLayer D r := (Finset.mem_filter.mp hp).2
    have hmem_k : s(p.1, p.2) ∈ kMSTEdgeFinset D k := kMSTLayer_subset_edgeFinset D hr hmem
    have hrk₁ : kMSTRank k D p.1 p.2 = r + 1 := kMSTRank_eq_of_mem_layer D hr hmem
    have hrk₂ : kMSTRank k D p.2 p.1 = r + 1 := by
      rw [kMSTRank_symm]; exact hrk₁
    have hraw₁ : rawRankWeights k (kMSTRank k D) (kMSTAdjacency k D) p.1 p.2 =
        (k : ℝ) - (r : ℝ) := by
      simp [rawRankWeights_apply, kMSTAdjacency_apply, hmem_k, hrk₁, hr]
      ring
    have hraw₂ : rawRankWeights k (kMSTRank k D) (kMSTAdjacency k D) p.2 p.1 =
        (k : ℝ) - (r : ℝ) := by
      simp [rawRankWeights_apply, kMSTAdjacency_apply, Sym2.eq_swap, hmem_k, hrk₂, hr]
      ring
    dsimp only [W]
    rw [rankWeights_def, graphSymmetrize_apply, hraw₁, hraw₂]
    ring
  have hP_card : ∀ r < k, N ≤ (P r).card := by
    intro r hr
    have hfiber : ∀ e ∈ kMSTLayer D r,
        ((P r).filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he
      rcases Quot.exists_rep e with ⟨⟨a, b⟩, rfl⟩
      have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp
        (not_isDiag_of_mem_kMSTEdgeFinset D (kMSTLayer_subset_edgeFinset D hr he))
      have hsub : (P r).filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [left; right] <;> rfl
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨by simpa [Sym2.eq_swap] using he, Or.inr ⟨rfl, rfl⟩⟩
      rw [hsub, Finset.card_pair (by intro h; exact hne (congrArg Prod.fst h))]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin N × Fin N ↦ s(p.1, p.2))
      (s := P r) (t := kMSTLayer D r) fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hcard_eq : (P r).card = 2 * (kMSTLayer D r).card := by
      rw [hsum, Finset.sum_congr rfl fun e he ↦ hfiber e he]
      simp [mul_comm]
    exact (card_kMSTLayer_ge hN D hk hr).trans hcard_eq.symm.le
  have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) P := by
    intro r₁ _ r₂ _ hne
    change Disjoint (P r₁) (P r₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact Finset.disjoint_left.mp (disjoint_kMSTLayer D hne)
      (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
  have hsub : (Finset.range k).biUnion P ⊆ Finset.univ := Finset.subset_univ _
  have hsum_ge : (∑ r ∈ Finset.range k, (N : ℝ) * ((k : ℝ) - (r : ℝ)) ^ 2) ≤
      graphWeightSum2 W W := by
    rw [graphWeightSum2_def, ← Fintype.sum_prod_type']
    calc
      ∑ r ∈ Finset.range k, (N : ℝ) * ((k : ℝ) - (r : ℝ)) ^ 2
          ≤ ∑ r ∈ Finset.range k, ((P r).card : ℝ) * ((k : ℝ) - (r : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast hP_card r (Finset.mem_range.mp hr)
      _ = ∑ r ∈ Finset.range k, ∑ p ∈ P r, W p.1 p.2 * W p.1 p.2 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [hW_layer (Finset.mem_range.mp hr) hp, sq]
      _ = ∑ p ∈ (Finset.range k).biUnion P, W p.1 p.2 * W p.1 p.2 :=
        (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ p : Fin N × Fin N, W p.1 p.2 * W p.1 p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ mul_self_nonneg _
  have hreidx : (∑ r ∈ Finset.range k, ((k : ℝ) - (r : ℝ)) ^ 2) =
      ∑ m ∈ Finset.Icc 1 k, (m : ℝ) ^ 2 := by
    refine Finset.sum_nbij (fun r ↦ k - r)
      (fun r hr ↦ by
        simp only [Finset.mem_range] at hr
        simp only [Finset.mem_Icc]; omega)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
        dsimp only at h; omega)
      (fun m hm ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨k - m, by simp only [Finset.mem_coe, Finset.mem_range]; omega,
          by dsimp only; omega⟩)
      fun r hr ↦ by
        rw [Finset.mem_range] at hr
        rw [Nat.cast_sub hr.le]
  have hpoly : (k : ℝ) ^ 3 / 3 ≤ ∑ m ∈ Finset.Icc 1 k, (m : ℝ) ^ 2 := by
    rw [sum_Icc_sq_nat_cast]
    nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
  calc
    (N : ℝ) * (k : ℝ) ^ 3 / 3 = (N : ℝ) * ((k : ℝ) ^ 3 / 3) := by ring
    _ ≤ (N : ℝ) * ∑ m ∈ Finset.Icc 1 k, (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg N)
    _ = ∑ r ∈ Finset.range k, (N : ℝ) * ((k : ℝ) - (r : ℝ)) ^ 2 := by
      rw [← hreidx, Finset.mul_sum]
    _ ≤ graphWeightSum2 W W := hsum_ge

end KMST

/-! ### 5. Symmetrization Invariance and the MATES Test Statistic -/

section TestStatistic
variable {N S : ℕ}

/-- Symmetrizing $\mathbf{W}_{\mathrm{raw}}^{(s)}$ leaves the first within-sample sum $U_x^{(s)}$
unchanged at every permutation $\sigma \in \mathfrak{S}_N$. -/
@[grind =]
theorem graphStatX_graphSymmetrize (m : ℕ) (W_raw : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    graphStatX m (graphSymmetrize W_raw) σ = graphStatX m W_raw σ :=
  ProbabilityTheory.graphStatX_graphSymmetrize m W_raw σ

/-- Symmetrizing $\mathbf{W}_{\mathrm{raw}}^{(s)}$ leaves the second within-sample sum $U_y^{(s)}$
unchanged at every permutation $\sigma \in \mathfrak{S}_N$. -/
@[grind =]
theorem graphStatY_graphSymmetrize (m : ℕ) (W_raw : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    graphStatY m (graphSymmetrize W_raw) σ = graphStatY m W_raw σ :=
  ProbabilityTheory.graphStatY_graphSymmetrize m W_raw σ

/-- The **MATES multi-view aggregated two-sample test statistic**
$T_S = \mathbf{v}_S^{\mathsf{T}} \boldsymbol{\Sigma}_S^{-1} \mathbf{v}_S$ across $S$ views. -/
def matesTestStat (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : ℝ :=
  multiViewTestStat N m n W σ
/-- Definitional unfolding of `matesTestStat`. -/
theorem matesTestStat_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    matesTestStat N m n W σ = multiViewTestStat N m n W σ := by rfl

/-- The **single-view Mahalanobis test statistic**
$T'_s = \mathbf{u}_s^{\mathsf{T}} \boldsymbol{\Sigma}_{\mathbf{u}}^{-1} \mathbf{u}_s$ for an
individual view weight matrix `W_s : Matrix (Fin N) (Fin N) ℝ`. -/
def singleViewTestStat (N m n : ℕ) (W_s : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : ℝ :=
  multiViewTestStat N m n (fun _ : Fin 1 ↦ W_s) σ
/-- Definitional unfolding of `singleViewTestStat`. -/
theorem singleViewTestStat_def (N m n : ℕ) (W_s : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    singleViewTestStat N m n W_s σ = multiViewTestStat N m n (fun _ : Fin 1 ↦ W_s) σ := by rfl

end TestStatistic

end Papers.arxiv_2412_16684

end
