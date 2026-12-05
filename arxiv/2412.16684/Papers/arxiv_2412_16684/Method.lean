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
4. **Within-sample sums and test statistics**: symmetrization invariance, `matesTestStat`, and
   `singleViewTestStat`.

## Source correspondence

Corresponds to `arXiv:2412.16684v1`, Section 2, Remark 1,
Section 4 symmetrization note (p. 15), and Section 5 single-view statistic $T'_s$ (p. 22).

## Formalization Notes

None.
-/

@[expose] public section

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
      if h : i.val < m then X ⟨i.val, h⟩ else Y ⟨i.val - m, by omega⟩ := rfl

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
      Matrix.of fun i j : Fin N ↦ ∑ r : Fin d, |(Z i r) ^ s - (Z j r) ^ s| := rfl
@[simp, grind =]
theorem momentManhattanDissimilarity_apply (s : ℕ) (Z : Fin N → Fin d → ℝ) (i j : Fin N) :
    momentManhattanDissimilarity s Z i j = ∑ r : Fin d, |(Z i r) ^ s - (Z j r) ^ s| := rfl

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
      Matrix.of fun i j : Fin N ↦ (∑ r : Fin d, |Z i r - Z j r| ^ p) ^ (1 / p) := rfl
@[simp, grind =]
theorem lpDissimilarity_apply (p : ℝ) (Z : Fin N → Fin d → ℝ) (i j : Fin N) :
    lpDissimilarity p Z i j = (∑ r : Fin d, |Z i r - Z j r| ^ p) ^ (1 / p) := rfl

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
      ((Finset.univ.sup fun p : Fin N × Fin N ↦ ‖D p.1 p.2‖₊ : ℝ≥0) : ℝ) := rfl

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
      Matrix.of fun i j : Fin N ↦ if G i j ≠ 0 then maxDissimilarity D - D i j else 0 := rfl
@[simp, grind =]
theorem rawSimilarityWeights_apply (D G : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    rawSimilarityWeights D G i j = if G i j ≠ 0 then maxDissimilarity D - D i j else 0 := rfl

/-- Symmetrized similarity edge-weight matrix. -/
def similarityWeights (D G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  graphSymmetrize (rawSimilarityWeights D G)
/-- Definitional unfolding of `similarityWeights`. -/
theorem similarityWeights_def (D G : Matrix (Fin N) (Fin N) ℝ) :
    similarityWeights D G = graphSymmetrize (rawSimilarityWeights D G) := rfl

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
      Matrix.of fun i j : Fin N ↦ if G i j ≠ 0 then Real.exp (-D i j / σ_bw) else 0 := rfl
@[simp, grind =]
theorem rawKernelWeights_apply (σ_bw : ℝ) (D G : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    rawKernelWeights σ_bw D G i j = if G i j ≠ 0 then Real.exp (-D i j / σ_bw) else 0 := rfl

/-- Symmetrized dissimilarity-induced kernel edge-weight matrix. -/
def kernelWeights (σ_bw : ℝ) (D G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  graphSymmetrize (rawKernelWeights σ_bw D G)
/-- Definitional unfolding of `kernelWeights`. -/
theorem kernelWeights_def (σ_bw : ℝ) (D G : Matrix (Fin N) (Fin N) ℝ) :
    kernelWeights σ_bw D G = graphSymmetrize (rawKernelWeights σ_bw D G) := rfl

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
        if G i j ≠ 0 ∧ 1 ≤ l i j ∧ l i j ≤ k then (k : ℝ) - (l i j : ℝ) + 1 else 0 := rfl
@[simp, grind =]
theorem rawRankWeights_apply (k : ℕ) (l : Fin N → Fin N → ℕ) (G : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    rawRankWeights k l G i j =
      if G i j ≠ 0 ∧ 1 ≤ l i j ∧ l i j ≤ k then (k : ℝ) - (l i j : ℝ) + 1 else 0 := rfl

/-- Symmetrized graph-induced rank edge-weight matrix. -/
def rankWeights (k : ℕ) (l : Fin N → Fin N → ℕ) (G : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  graphSymmetrize (rawRankWeights k l G)
/-- Definitional unfolding of `rankWeights`. -/
theorem rankWeights_def (k : ℕ) (l : Fin N → Fin N → ℕ) (G : Matrix (Fin N) (Fin N) ℝ) :
    rankWeights k l G = graphSymmetrize (rawRankWeights k l G) := rfl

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
      else 1 + #{r ∈ Finset.univ.erase i | D i r < D i j ∨ (D i r = D i j ∧ r < j)} := rfl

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
      Matrix.of fun i j : Fin N ↦ if i ≠ j ∧ neighborRank D i j ≤ k then 1 else 0 := rfl
@[simp, grind =]
theorem kNNGAdjacency_apply (k : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    kNNGAdjacency k D i j = if i ≠ j ∧ neighborRank D i j ≤ k then 1 else 0 := rfl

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

end KNNG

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
    matesTestStat N m n W σ = multiViewTestStat N m n W σ := rfl

/-- The **single-view Mahalanobis test statistic**
$T'_s = \mathbf{u}_s^{\mathsf{T}} \boldsymbol{\Sigma}_{\mathbf{u}}^{-1} \mathbf{u}_s$ for an
individual view weight matrix `W_s : Matrix (Fin N) (Fin N) ℝ`. -/
def singleViewTestStat (N m n : ℕ) (W_s : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : ℝ :=
  multiViewTestStat N m n (fun _ : Fin 1 ↦ W_s) σ
/-- Definitional unfolding of `singleViewTestStat`. -/
theorem singleViewTestStat_def (N m n : ℕ) (W_s : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    singleViewTestStat N m n W_s σ = multiViewTestStat N m n (fun _ : Fin 1 ↦ W_s) σ := rfl

end TestStatistic

end Papers.arxiv_2412_16684

end
