module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Decentralized Neural
   Networks for Robust and Scalable Eigenvalue Computation", arXiv:2409.06746 (v2),
   https://arxiv.org/abs/2409.06746. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06746.BernoulliFailures

/-!
# Expected Weight Matrices, Cesàro Averaging & Adaptive Reliability Weights (`arXiv:2409.06746v2`)

This module formalizes finite-distribution expected consensus matrices, Cesàro time-averaged
weight matrices (`lines 360–365`), uniform link-failure expected Laplacian contractions, and
Remark 1's adaptive reliability-weighted consensus matrices (`lines 371–373`) from Section 4.4 of
Ronald Katende, *"Decentralized Neural Networks for Robust and Scalable Eigenvalue Computation"*
(`arXiv:2409.06746v2`).

## Main declarations

- **Finite expected matrices and Cesàro averages (`lines 360–365`)**:
  - `expectedWeightMatrix`, `expectedWeightMatrix_mem_doublyStochastic`,
    `expected_matrixConsensusStep_eq`.
  - `cesaroWeightMatrix`, `cesaroWeightMatrix_mem_doublyStochastic`: double stochasticity and
    all-ones `1`-eigenvector preservation for
    $\frac{1}{K} \sum_{k=0}^{K-1} \overline{\mathbf{W}}_k$.
  - `expectedLaplacianWeightMatrix_under_failures`: strict spectral contraction of expected
    Laplacian weight matrices under uniform link failure probability $p_{\mathrm{fail}} < 1$.
- **Remark 1 adaptive reliability weights (`lines 371–373`)**:
  - `reliabilityWeightedLaplacian`, `isSymm_reliabilityWeightedLaplacian`,
    `expectedStepWeightMatrix_randomLaplacianWeightMatrix`,
    `reliabilityWeightedLaplacian_mem_doublyStochastic`,
    `isMeanZeroContraction_reliabilityWeightedLaplacian`: exact identification of the expected
    Bernoulli random Laplacian weight matrix with reliability weights $r_{ij} = 1 - p_{ij}$ and
    strict mean-zero spectral contraction theorem under positive reliability bounds.

## Source correspondence

Corresponds to `Distributed_NN_Eigen_Paper.tex`
(`arXiv:2409.06746v2`):
- §4.4 (`lines 360–365`): `expectedWeightMatrix`, `cesaroWeightMatrix`.
- §4.4 Remark 1 (`lines 371–373`): `reliabilityWeightedLaplacian`,
  `expectedStepWeightMatrix_randomLaplacianWeightMatrix`,
  `isMeanZeroContraction_reliabilityWeightedLaplacian`.
-/

public section

namespace Papers.arxiv_2409_06746

open Matrix SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology InnerProductSpace Papers.arxiv_2409_06746

/-! ### 1. Expected Matrices, Cesàro Averaging & Remark 1 Reliability Weights (`lines 360–373`) -/

section ExpectedMatricesAndRemark1

variable {V : Type*}

/-- Finite-distribution expected weight matrix
$\overline{\mathbf{W}} = \sum_{\omega \in \Omega} p(\omega)\mathbf{W}(\omega)$ (`line 362`). -/
def expectedWeightMatrix {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (W : Ω → Matrix V V ℝ) :
    Matrix V V ℝ :=
  ∑ ω : Ω, p ω • W ω

/-- Definitional expansion of `expectedWeightMatrix`. -/
theorem expectedWeightMatrix_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (W : Ω → Matrix V V ℝ) :
    expectedWeightMatrix p W = ∑ ω : Ω, p ω • W ω := by
  rfl

/-- Convex combinations of doubly stochastic matrices remain doubly stochastic (`line 362`). -/
theorem expectedWeightMatrix_mem_doublyStochastic [Fintype V] [DecidableEq V]
    {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp_nn : ∀ ω : Ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    {W : Ω → Matrix V V ℝ} (hW : ∀ ω : Ω, W ω ∈ doublyStochastic ℝ V) :
    expectedWeightMatrix p W ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [expectedWeightMatrix_def, Matrix.sum_apply]
    refine Finset.sum_nonneg fun ω _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (hp_nn ω) (nonneg_of_mem_doublyStochastic (hW ω))
  · simp_rw [expectedWeightMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    calc ∑ ω : Ω, ∑ j : V, p ω * W ω i j
        = ∑ ω : Ω, p ω * ∑ j : V, W ω i j :=
          Finset.sum_congr rfl fun ω _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ ω : Ω, p ω * 1 :=
          Finset.sum_congr rfl fun ω _ ↦ by rw [sum_row_of_mem_doublyStochastic (hW ω) i]
      _ = 1 := by simpa using hp_sum
  · simp_rw [expectedWeightMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    calc ∑ ω : Ω, ∑ i : V, p ω * W ω i j
        = ∑ ω : Ω, p ω * ∑ i : V, W ω i j :=
          Finset.sum_congr rfl fun ω _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ ω : Ω, p ω * 1 :=
          Finset.sum_congr rfl fun ω _ ↦ by rw [sum_col_of_mem_doublyStochastic (hW ω) j]
      _ = 1 := by simpa using hp_sum

/-- Finite-distribution linearity of `matrixConsensusStep` (`eq. 361`). -/
theorem expected_matrixConsensusStep_eq [Fintype V] {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp_sum : ∑ ω : Ω, p ω = 1)
    (W : Ω → Matrix V V ℝ) (f lam : V → ℝ) :
    (∑ ω : Ω, p ω • matrixConsensusStep (W ω) f lam) =
      matrixConsensusStep (expectedWeightMatrix p W) f lam := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, matrixConsensusStep_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul, expectedWeightMatrix_def,
    Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply]
  congr 1
  calc ∑ ω : Ω, p ω * ∑ j : V, W ω i j * lam j
      = ∑ ω : Ω, ∑ j : V, p ω * (W ω i j * lam j) :=
        Finset.sum_congr rfl fun ω _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j : V, ∑ ω : Ω, (p ω * W ω i j) * lam j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
    _ = ∑ j : V, (∑ ω : Ω, p ω * W ω i j) * lam j :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm

/-- **Cesàro Time-Averaged Expected Weight Matrix (`§4.4 line 365`)**:
$$\overline{\mathbf{W}}^{(K)} = \frac{1}{K} \sum_{k=0}^{K-1} \overline{\mathbf{W}}_k.$$ -/
noncomputable def cesaroWeightMatrix (W : ℕ → Matrix V V ℝ) (K : ℕ) : Matrix V V ℝ :=
  (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, W k

/-- Definitional expansion of `cesaroWeightMatrix`. -/
theorem cesaroWeightMatrix_def (W : ℕ → Matrix V V ℝ) (K : ℕ) :
    cesaroWeightMatrix W K = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, W k := by
  rfl

/-- For every horizon $K \ge 1$, the Cesàro average $\overline{\mathbf{W}}^{(K)}$ of doubly
stochastic matrices is doubly stochastic and fixes $\mathbf{1}$ with eigenvalue $1$
(`line 365`). -/
theorem cesaroWeightMatrix_mem_doublyStochastic [Fintype V] [DecidableEq V]
    {W : ℕ → Matrix V V ℝ} {K : ℕ} (hK : 0 < K)
    (hW : ∀ k < K, W k ∈ doublyStochastic ℝ V) :
    cesaroWeightMatrix W K ∈ doublyStochastic ℝ V ∧
    cesaroWeightMatrix W K *ᵥ (1 : V → ℝ) = 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hmem : cesaroWeightMatrix W K ∈ doublyStochastic ℝ V := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [cesaroWeightMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hK_pos.le) (Finset.sum_nonneg fun k hk ↦
        nonneg_of_mem_doublyStochastic (hW k (Finset.mem_range.mp hk)))
    · simp_rw [cesaroWeightMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hrow : ∑ k ∈ Finset.range K, ∑ j : V, W k i j = (K : ℝ) := by
        calc ∑ k ∈ Finset.range K, ∑ j : V, W k i j
            = ∑ _k ∈ Finset.range K, (1 : ℝ) :=
              Finset.sum_congr rfl fun k hk ↦
                sum_row_of_mem_doublyStochastic (hW k (Finset.mem_range.mp hk)) i
          _ = (K : ℝ) := by simp
      rw [hrow, inv_mul_cancel₀ hK_pos.ne']
    · simp_rw [cesaroWeightMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hcol : ∑ k ∈ Finset.range K, ∑ i : V, W k i j = (K : ℝ) := by
        calc ∑ k ∈ Finset.range K, ∑ i : V, W k i j
            = ∑ _k ∈ Finset.range K, (1 : ℝ) :=
              Finset.sum_congr rfl fun k hk ↦
                sum_col_of_mem_doublyStochastic (hW k (Finset.mem_range.mp hk)) j
          _ = (K : ℝ) := by simp
      rw [hcol, inv_mul_cancel₀ hK_pos.ne']
  exact ⟨hmem, mulVec_one_of_mem_doublyStochastic hmem⟩

/-- Expected Laplacian weight matrix under uniform failure probability $p_{\mathrm{fail}} \le
p_{\max} < 1$ retains strict mean-zero spectral contraction (`lines 348–353`). -/
theorem expectedLaplacianWeightMatrix_under_failures [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {α p_fail p_max : ℝ} (hα_pos : 0 < α)
    (hα_deg : ∀ i : V, α * (G.degree i : ℝ) ≤ 1)
    (hα_max : α * G.maxLapEigenvalue < 1)
    (hp_nn : 0 ≤ p_fail) (hp_le : p_fail ≤ p_max) (hp_max : p_max < 1) :
    (1 - p_fail) • laplacianWeightMatrix G α + p_fail • (1 : Matrix V V ℝ) =
      laplacianWeightMatrix G (α * (1 - p_fail)) ∧
    laplacianWeightMatrix G (α * (1 - p_fail)) ∈ doublyStochastic ℝ V ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      IsMeanZeroContraction (laplacianWeightMatrix G (α * (1 - p_fail))) (1 - δ) := by
  have h1_sub_p : 0 < 1 - p_fail := by linarith
  have h1_sub_p_le : 1 - p_fail ≤ 1 := by linarith
  have heq :
      (1 - p_fail) • laplacianWeightMatrix G α + p_fail • (1 : Matrix V V ℝ) =
        laplacianWeightMatrix G (α * (1 - p_fail)) := by
    ext i j
    simp only [laplacianWeightMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul]
    ring
  have hα_eff_pos : 0 < α * (1 - p_fail) := mul_pos hα_pos h1_sub_p
  have hα_eff_deg : ∀ i : V, (α * (1 - p_fail)) * (G.degree i : ℝ) ≤ 1 := fun i ↦ by
    calc (α * (1 - p_fail)) * (G.degree i : ℝ)
        = (1 - p_fail) * (α * (G.degree i : ℝ)) := by ring
      _ ≤ 1 * 1 := mul_le_mul h1_sub_p_le (hα_deg i)
          (mul_nonneg hα_pos.le (Nat.cast_nonneg _)) zero_le_one
      _ = 1 := one_mul 1
  have hα_eff_max : (α * (1 - p_fail)) * G.maxLapEigenvalue < 1 := by
    calc (α * (1 - p_fail)) * G.maxLapEigenvalue
        = (1 - p_fail) * (α * G.maxLapEigenvalue) := by ring
      _ ≤ 1 * (α * G.maxLapEigenvalue) :=
          mul_le_mul_of_nonneg_right h1_sub_p_le
            (mul_nonneg hα_pos.le (SimpleGraph.maxLapEigenvalue_nonneg G))
      _ < 1 := by linarith
  refine ⟨heq, laplacianWeightMatrix_mem_doublyStochastic G hα_eff_pos.le hα_eff_deg, ?_⟩
  obtain ⟨hδ_pos, hδ_lt, hcontr⟩ :=
    isMeanZeroContraction_laplacianWeightMatrix hG hα_eff_pos hα_eff_max
  exact ⟨1 - Real.sqrt (1 - α * (1 - p_fail) * G.algebraicConnectivity), hδ_pos, hδ_lt, hcontr⟩

/-- **Remark 1 Adaptive Reliability-Weighted Consensus Matrix (`lines 371–373`)**:
Given undirected link reliability factors $r_{ij} = r_{ji} \ge 0$ (for example survival
probabilities $r_{ij} = 1 - p_{ij}$) and base step size $\alpha > 0$, sets off-diagonal edge
weights $w_{ij} = \alpha\, r_{ij}$ on $(i, j) \in \mathcal{E}$ and diagonal self-weight
$1 - \sum_{l \in \mathcal{N}_i} \alpha\, r_{il}$. -/
def reliabilityWeightedLaplacian [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → V → ℝ) (α : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - ∑ l : V, (if G.Adj i l then α * r i l else 0)
    else if G.Adj i j then α * r i j else 0

/-- Entrywise evaluation of `reliabilityWeightedLaplacian`. -/
@[simp, grind =]
theorem reliabilityWeightedLaplacian_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → V → ℝ) (α : ℝ) (i j : V) :
    reliabilityWeightedLaplacian G r α i j =
      if i = j then 1 - ∑ l : V, (if G.Adj i l then α * r i l else 0)
      else if G.Adj i j then α * r i j else 0 := by
  rfl

/-- Symmetry of `reliabilityWeightedLaplacian` when `r i j = r j i`. -/
theorem isSymm_reliabilityWeightedLaplacian [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : V → V → ℝ}
    (hr_symm : ∀ i j : V, r i j = r j i) (α : ℝ) :
    (reliabilityWeightedLaplacian G r α).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, reliabilityWeightedLaplacian_apply,
    reliabilityWeightedLaplacian_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp only [hij, hji, ↓reduceIte]
    have hadj : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
    simp_rw [hadj, hr_symm j i]

/-- Under `linkFailureMeasure q`, the expected random Laplacian weight matrix equals
`reliabilityWeightedLaplacian (G k) (fun i j ↦ (q k s(i, j) : ℝ)) α`. -/
theorem expectedStepWeightMatrix_randomLaplacianWeightMatrix [Fintype V] [DecidableEq V]
    (G : TimeVaryingGraph V) [∀ t, DecidableRel (G t).Adj]
    (q : ℕ → Sym2 V → unitInterval) (α : ℝ) (k : ℕ) :
    expectedStepWeightMatrix (linkFailureMeasure q) (randomLaplacianWeightMatrix G α) k =
      reliabilityWeightedLaplacian (G k) (fun i j ↦ (q k s(i, j) : ℝ)) α := by
  let μ := linkFailureMeasure q
  ext i j
  rw [expectedStepWeightMatrix_apply, reliabilityWeightedLaplacian_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hrew : (fun ω : EdgeFailureSpace V ↦ randomLaplacianWeightMatrix G α k ω i i) =
        fun ω ↦ 1 - ∑ l : V,
          (if ω (k, s(i, l)) = true then (if (G k).Adj i l then α else 0) else 0) := by
      ext ω
      rw [randomLaplacianWeightMatrix_apply]
      simp only [↓reduceIte, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hadj : (G k).Adj i l <;> by_cases hω : ω (k, s(i, l)) = true <;> simp [hadj, hω]
    have hint_term : ∀ l : V,
        Integrable (fun ω : EdgeFailureSpace V ↦
          if ω (k, s(i, l)) = true then (if (G k).Adj i l then α else 0) else 0) μ := fun l ↦ by
      have hm : Measurable (fun ω : EdgeFailureSpace V ↦
          if ω (k, s(i, l)) = true then (if (G k).Adj i l then α else 0) else 0) :=
        Measurable.ite
          ((measurableSet_singleton true).preimage (measurable_pi_apply (k, s(i, l))))
          measurable_const measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable |α| (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      split_ifs <;> simp [abs_nonneg]
    have hsum_int :
        Integrable (fun ω : EdgeFailureSpace V ↦
          ∑ l : V, if ω (k, s(i, l)) = true then (if (G k).Adj i l then α else 0) else 0) μ :=
      integrable_finsetSum _ fun l _ ↦ hint_term l
    rw [hrew, integral_sub (integrable_const 1) hsum_int, integral_const,
      probReal_univ, smul_eq_mul, mul_one,
      integral_finsetSum _ fun l _ ↦ hint_term l]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_ite_eval_linkFailureMeasure q k (s(i, l)) (if (G k).Adj i l then α else 0)]
    by_cases hadj : (G k).Adj i l
    · simp only [hadj, ↓reduceIte]
      ring
    · simp [hadj]
  · simp only [hij, ↓reduceIte]
    have hrew : (fun ω : EdgeFailureSpace V ↦ randomLaplacianWeightMatrix G α k ω i j) =
        fun ω ↦ if ω (k, s(i, j)) = true then (if (G k).Adj i j then α else 0) else 0 := by
      ext ω
      rw [randomLaplacianWeightMatrix_apply]
      simp only [hij, ↓reduceIte]
      by_cases hadj : (G k).Adj i j <;> by_cases hω : ω (k, s(i, j)) = true <;> simp [hadj, hω]
    rw [hrew, integral_ite_eval_linkFailureMeasure q k (s(i, j)) (if (G k).Adj i j then α else 0)]
    by_cases hadj : (G k).Adj i j
    · simp only [hadj, ↓reduceIte]
      ring
    · simp [hadj]

/-- `reliabilityWeightedLaplacian G r α` is doubly stochastic whenever `r` is symmetric and
nonnegative, `0 ≤ α`, and every vertex's incident weight sum is at most `1`. -/
theorem reliabilityWeightedLaplacian_mem_doublyStochastic [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : V → V → ℝ}
    (hr_symm : ∀ i j : V, r i j = r j i) (hr_nn : ∀ i j : V, 0 ≤ r i j)
    {α : ℝ} (hα_nn : 0 ≤ α)
    (hdeg : ∀ i : V, ∑ l : V, (if G.Adj i l then α * r i l else 0) ≤ 1) :
    reliabilityWeightedLaplacian G r α ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic_iff_sum]
  have hrow : ∀ i : V, ∑ j : V, reliabilityWeightedLaplacian G r α i j = 1 := fun i ↦ by
    have hsplit :
        ∑ j : V, reliabilityWeightedLaplacian G r α i j =
          reliabilityWeightedLaplacian G r α i i +
            ∑ j ∈ Finset.univ.erase i, reliabilityWeightedLaplacian G r α i j :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
    have hoff :
        ∑ j ∈ Finset.univ.erase i, reliabilityWeightedLaplacian G r α i j =
          ∑ l : V, (if G.Adj i l then α * r i l else 0) := by
      have hsub :
          ∑ j ∈ Finset.univ.erase i, reliabilityWeightedLaplacian G r α i j =
            ∑ j ∈ Finset.univ.erase i, (if G.Adj i j then α * r i j else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [reliabilityWeightedLaplacian_apply, hji]
      rw [hsub]
      have hadd := Finset.add_sum_erase Finset.univ (fun l ↦ if G.Adj i l then α * r i l else 0)
        (Finset.mem_univ i)
      have hi0 : (if G.Adj i i then α * r i i else 0) = 0 := by simp
      linarith
    rw [hsplit, hoff, reliabilityWeightedLaplacian_apply]
    simp only [↓reduceIte]
    ring
  refine ⟨fun i j ↦ ?_, hrow, fun j ↦ ?_⟩
  · rw [reliabilityWeightedLaplacian_apply]
    split_ifs with h
    · linarith [hdeg i]
    · exact mul_nonneg hα_nn (hr_nn i j)
    · exact le_rfl
  · have hsymm := isSymm_reliabilityWeightedLaplacian G hr_symm α
    calc ∑ i : V, reliabilityWeightedLaplacian G r α i j
        = ∑ i : V, reliabilityWeightedLaplacian G r α j i :=
          Finset.sum_congr rfl fun i _ ↦ (hsymm.apply i j).symm
      _ = 1 := hrow j

/-- Exact quadratic-form identity for weighted graph Laplacian `L_w := 1 - W`:
$$x^\top (\mathbf{I} - \mathbf{W}) x =
  \frac{1}{2} \sum_{i, j : \mathcal{G}.\mathrm{Adj}\ i\ j} \alpha r_{ij} (x_i - x_j)^2.$$ -/
private lemma dotProduct_one_sub_reliabilityWeightedLaplacian [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : V → V → ℝ}
    (hr_symm : ∀ i j : V, r i j = r j i) (α : ℝ) (x : V → ℝ) :
    x ⬝ᵥ ((1 - reliabilityWeightedLaplacian G r α) *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, if G.Adj i j then α * r i j * (x i - x j) ^ 2 else 0 := by
  let W := reliabilityWeightedLaplacian G r α
  have hrow_sum : ∀ i : V, ((1 - W) *ᵥ x) i =
      ∑ j : V, if G.Adj i j then α * r i j * (x i - x j) else 0 := fun i ↦ by
    rw [Matrix.sub_mulVec, one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
    have hsplit : ∑ j : V, W i j * x j =
        W i i * x i + ∑ j ∈ Finset.univ.erase i, W i j * x j :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
    have hdiag : (1 - W i i) * x i =
        ∑ j : V, if G.Adj i j then α * r i j * x i else 0 := by
      dsimp only [W]
      rw [reliabilityWeightedLaplacian_apply]
      simp only [↓reduceIte]
      simp_rw [show (1 - (1 - ∑ l : V, if G.Adj i l then α * r i l else 0)) * x i =
          (∑ l : V, if G.Adj i l then α * r i l else 0) * x i by ring, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs <;> ring
    have hoff : ∑ j ∈ Finset.univ.erase i, W i j * x j =
        ∑ j : V, if G.Adj i j then α * r i j * x j else 0 := by
      have hsub : ∑ j ∈ Finset.univ.erase i, W i j * x j =
          ∑ j ∈ Finset.univ.erase i, (if G.Adj i j then α * r i j * x j else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp only [W, reliabilityWeightedLaplacian_apply, hji, ↓reduceIte]
        split_ifs <;> ring
      rw [hsub]
      have hadd := Finset.add_sum_erase Finset.univ
        (fun j ↦ if G.Adj i j then α * r i j * x j else 0) (Finset.mem_univ i)
      have hi0 : (if G.Adj i i then α * r i i * x i else 0) = 0 := by simp
      linarith
    have hsub_tot : x i - (W i i * x i + ∑ j ∈ Finset.univ.erase i, W i j * x j) =
        (1 - W i i) * x i - ∑ j ∈ Finset.univ.erase i, W i j * x j := by ring
    rw [hsplit, hsub_tot, hdiag, hoff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  change x ⬝ᵥ ((1 - W) *ᵥ x) = _
  rw [dotProduct]
  simp_rw [hrow_sum]
  have h1 :
      ∑ i : V, x i * ∑ j : V, (if G.Adj i j then α * r i j * (x i - x j) else 0) =
        ∑ i : V, ∑ j : V, if G.Adj i j then α * r i j * (x i * (x i - x j)) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have h2 :
      ∑ i : V, ∑ j : V, (if G.Adj i j then α * r i j * (x i * (x i - x j)) else 0) =
        ∑ i : V, ∑ j : V, if G.Adj i j then α * r i j * (x j * (x j - x i)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [if_congr (G.adj_comm j i) rfl rfl]
    split_ifs <;> simp [hr_symm j i]
  have hdouble :
      (∑ i : V, ∑ j : V, if G.Adj i j then α * r i j * (x i - x j) ^ 2 else 0) =
        2 * ∑ i : V, x i * ∑ j : V, (if G.Adj i j then α * r i j * (x i - x j) else 0) := by
    have hsum_add :
        (∑ i : V, ∑ j : V, if G.Adj i j then α * r i j * (x i * (x i - x j)) else 0) +
          (∑ i : V, ∑ j : V, if G.Adj i j then α * r i j * (x j * (x j - x i)) else 0) =
          ∑ i : V, ∑ j : V, if G.Adj i j then α * r i j * (x i - x j) ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    linarith
  linarith

/-- **Remark 1 Contraction Theorem under Positive Link Reliabilities (`lines 371–373`)**:
If communication graph $G$ is connected (`[Nontrivial V]`), link reliability weights satisfy
$r_{ij} = r_{ji} \in [r_{\min}, r_{\max}]$ on active edges with $r_{\min} > 0$, and step size
$\alpha > 0$ satisfies $\alpha\, r_{\max}\, \lambda_{\max}(G) < 1$, then
`reliabilityWeightedLaplacian G r α` satisfies strict mean-zero spectral contraction with rate
$\rho = \sqrt{1 - \alpha\, r_{\min}\, a(G)} = 1 - \delta < 1$. -/
theorem isMeanZeroContraction_reliabilityWeightedLaplacian [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {r : V → V → ℝ} (hr_symm : ∀ i j : V, r i j = r j i) {r_min r_max α : ℝ}
    (hr_min_pos : 0 < r_min) (hr_bounds : ∀ i j : V, G.Adj i j → r_min ≤ r i j ∧ r i j ≤ r_max)
    (hα_pos : 0 < α) (hα_max : α * r_max * G.maxLapEigenvalue < 1) :
    let δ : ℝ := 1 - Real.sqrt (1 - α * r_min * G.algebraicConnectivity)
    0 < δ ∧ δ < 1 ∧ IsMeanZeroContraction (reliabilityWeightedLaplacian G r α) (1 - δ) := by
  intro δ
  let W := reliabilityWeightedLaplacian G r α
  let L_w : Matrix V V ℝ := 1 - W
  have hsymm_W : W.IsSymm := isSymm_reliabilityWeightedLaplacian G hr_symm α
  have hsymm_Lw : L_w.IsSymm := isSymm_one.sub hsymm_W
  have hH_Lw : L_w.IsHermitian := hsymm_Lw
  have hex_edge : ∃ u v : V, G.Adj u v := by
    obtain ⟨u, w, hne⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hG u w
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ b _ h _ => exact ⟨u, b, h⟩
  have hr_min_le_max : r_min ≤ r_max := by
    obtain ⟨u, v, huv⟩ := hex_edge
    exact (hr_bounds u v huv).1.trans (hr_bounds u v huv).2
  have hr_max_pos : 0 < r_max := hr_min_pos.trans_le hr_min_le_max
  have hLw_sandwich : ∀ x : V → ℝ,
      α * r_min * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) ≤ x ⬝ᵥ (L_w *ᵥ x) ∧
      x ⬝ᵥ (L_w *ᵥ x) ≤ α * r_max * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) := by
    intro x
    have hLw_eq := dotProduct_one_sub_reliabilityWeightedLaplacian G hr_symm α x
    dsimp only [L_w, W] at *
    have hLG_eq :
        x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
          (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 := by
      rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ x]
      ring
    have hlow :
        α * r_min * ∑ i : V, ∑ j : V, (if G.Adj i j then (x i - x j) ^ 2 else 0) ≤
          ∑ i : V, ∑ j : V, (if G.Adj i j then α * r i j * (x i - x j) ^ 2 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hadj
      · have hle := (hr_bounds i j hadj).1
        have hfac : α * r_min ≤ α * r i j := mul_le_mul_of_nonneg_left hle hα_pos.le
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hfac (sq_nonneg (x i - x j))
      · simp
    have hhi :
        ∑ i : V, ∑ j : V, (if G.Adj i j then α * r i j * (x i - x j) ^ 2 else 0) ≤
          α * r_max * ∑ i : V, ∑ j : V, (if G.Adj i j then (x i - x j) ^ 2 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hadj
      · have hle := (hr_bounds i j hadj).2
        have hfac : α * r i j ≤ α * r_max := mul_le_mul_of_nonneg_left hle hα_pos.le
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hfac (sq_nonneg (x i - x j))
      · simp
    refine ⟨?_, ?_⟩
    · rw [hLw_eq, hLG_eq]
      calc α * r_min * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            (if G.Adj i j then (x i - x j) ^ 2 else 0))
          = (1 / 2 : ℝ) * (α * r_min * ∑ i : V, ∑ j : V,
            (if G.Adj i j then (x i - x j) ^ 2 else 0)) := by ring
        _ ≤ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            (if G.Adj i j then α * r i j * (x i - x j) ^ 2 else 0) :=
            mul_le_mul_of_nonneg_left hlow (by norm_num)
    · rw [hLw_eq, hLG_eq]
      calc (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            (if G.Adj i j then α * r i j * (x i - x j) ^ 2 else 0)
          ≤ (1 / 2 : ℝ) * (α * r_max * ∑ i : V, ∑ j : V,
            (if G.Adj i j then (x i - x j) ^ 2 else 0)) :=
            mul_le_mul_of_nonneg_left hhi (by norm_num)
        _ = α * r_max * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            (if G.Adj i j then (x i - x j) ^ 2 else 0)) := by ring
  have heig_bounds : ∀ i : V, 0 ≤ hH_Lw.eigenvalues i ∧ hH_Lw.eigenvalues i ≤ 1 := by
    intro i
    let u : V → ℝ := ⇑(hH_Lw.eigenvectorBasis i)
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖hH_Lw.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hH_Lw.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    have hueig : L_w *ᵥ u = hH_Lw.eigenvalues i • u := hH_Lw.mulVec_eigenvectorBasis i
    have hquad : u ⬝ᵥ (L_w *ᵥ u) = hH_Lw.eigenvalues i := by
      rw [hueig, dotProduct_smul, smul_eq_mul, hu1, mul_one]
    have hG_nn : 0 ≤ u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
      simpa only [RCLike.re_to_real, star_trivial] using
        (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg u
    have hG_le : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) ≤ G.maxLapEigenvalue := by
      simpa [hu1] using SimpleGraph.dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue G u
    have hs := hLw_sandwich u
    have hnn_low : 0 ≤ α * r_min * (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)) :=
      mul_nonneg (mul_nonneg hα_pos.le hr_min_pos.le) hG_nn
    have hhi_max : α * r_max * (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)) ≤ 1 := by
      calc α * r_max * (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u))
          ≤ α * r_max * G.maxLapEigenvalue :=
            mul_le_mul_of_nonneg_left hG_le (mul_nonneg hα_pos.le hr_max_pos.le)
        _ ≤ 1 := hα_max.le
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hLw_sq : ∀ y : V → ℝ, ∑ v : V, (L_w *ᵥ y) v ^ 2 ≤ y ⬝ᵥ (L_w *ᵥ y) := by
    intro y
    let q := hH_Lw.eigenvectorBasis
    let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
    have hrepr : ∀ i : V, q.repr (WithLp.toLp 2 (L_w *ᵥ y)) i = hH_Lw.eigenvalues i * q.repr x i :=
      fun i ↦ by
        rw [q.repr_apply_apply, q.repr_apply_apply]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
        rw [dotProduct_comm, ← hsymm_Lw.dotProduct_mulVec_comm, hH_Lw.mulVec_eigenvectorBasis,
          dotProduct_smul, smul_eq_mul]
    have hlhs :
        ∑ v : V, (L_w *ᵥ y) v ^ 2 = ∑ i : V, hH_Lw.eigenvalues i ^ 2 * (q.repr x i) ^ 2 := by
      have hnorm : ∑ v : V, (L_w *ᵥ y) v ^ 2 = ‖WithLp.toLp 2 (L_w *ᵥ y)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm, ← LinearIsometryEquiv.norm_map q.repr, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, hrepr]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hrhs : y ⬝ᵥ (L_w *ᵥ y) = ∑ i : V, hH_Lw.eigenvalues i * (q.repr x i) ^ 2 := by
      calc y ⬝ᵥ (L_w *ᵥ y) = ⟪x, WithLp.toLp 2 (L_w *ᵥ y)⟫_ℝ := by
              rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
        _ = ⟪q.repr x, q.repr (WithLp.toLp 2 (L_w *ᵥ y))⟫_ℝ := (q.repr.inner_map_map _ _).symm
        _ = ∑ i : V, hH_Lw.eigenvalues i * (q.repr x i) ^ 2 := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
              simp only [dotProduct, hrepr]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have ⟨h0, h1⟩ := heig_bounds i
    have hsq : hH_Lw.eigenvalues i ^ 2 ≤ hH_Lw.eigenvalues i := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hLw_one : L_w *ᵥ (1 : V → ℝ) = 0 := by
    ext i
    rw [Matrix.sub_mulVec, one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
    simp only [Pi.one_apply, mul_one, Pi.zero_apply, sub_eq_zero]
    have hr_sum_one : ∑ j : V, W i j = 1 := by
      have hsplit : ∑ j : V, W i j = W i i + ∑ j ∈ Finset.univ.erase i, W i j :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
      have hoff : ∑ j ∈ Finset.univ.erase i, W i j =
          ∑ l : V, (if G.Adj i l then α * r i l else 0) := by
        have hsub : ∑ j ∈ Finset.univ.erase i, W i j =
            ∑ j ∈ Finset.univ.erase i, (if G.Adj i j then α * r i j else 0) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp [W, reliabilityWeightedLaplacian_apply, hji]
        rw [hsub]
        have hadd := Finset.add_sum_erase Finset.univ
          (fun l ↦ if G.Adj i l then α * r i l else 0) (Finset.mem_univ i)
        have hi0 : (if G.Adj i i then α * r i i else 0) = 0 := by simp
        linarith
      rw [hsplit, hoff, show W i i = 1 - ∑ l : V, if G.Adj i l then α * r i l else 0 from by
        simp [W, reliabilityWeightedLaplacian_apply]]
      ring
    exact hr_sum_one.symm
  have hcomm_Lw : ∀ x : V → ℝ,
      Matrix.centeringProj V *ᵥ (L_w *ᵥ x) = L_w *ᵥ (Matrix.centeringProj V *ᵥ x) := by
    intro x
    have hmean_Lw : agentMean (L_w *ᵥ x) = 0 := by
      rw [agentMean_def]
      have hsum : ∑ i : V, (L_w *ᵥ x) i = 0 := by
        calc ∑ i : V, (L_w *ᵥ x) i
            = (1 : V → ℝ) ⬝ᵥ (L_w *ᵥ x) := by simp [dotProduct]
          _ = (L_w *ᵥ (1 : V → ℝ)) ⬝ᵥ x := by
              rw [← hsymm_Lw.dotProduct_mulVec_comm]
              simp [dotProduct_comm]
          _ = 0 := by rw [hLw_one, zero_dotProduct]
      rw [hsum, mul_zero]
    have hM_Lw : Matrix.centeringProj V *ᵥ (L_w *ᵥ x) = L_w *ᵥ x := by
      ext i
      rw [centeringProj_mulVec_eq_sub_agentMean, hmean_Lw, sub_zero]
    have hM_x : Matrix.centeringProj V *ᵥ x = x - (agentMean x) • (1 : V → ℝ) := by
      ext i
      rw [centeringProj_mulVec_eq_sub_agentMean, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one]
    rw [hM_Lw, hM_x, mulVec_sub, mulVec_smul, hLw_one, smul_zero, sub_zero]
  have ha_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  have ha_le_max : G.algebraicConnectivity ≤ G.maxLapEigenvalue :=
    SimpleGraph.algebraicConnectivity_le_maxLapEigenvalue G
  have hαr_min_lt : α * r_min * G.algebraicConnectivity < 1 := by
    calc α * r_min * G.algebraicConnectivity
        ≤ α * r_max * G.algebraicConnectivity := by gcongr
      _ ≤ α * r_max * G.maxLapEigenvalue := by gcongr
      _ < 1 := hα_max
  have h1_sub_pos : 0 < 1 - α * r_min * G.algebraicConnectivity := by linarith
  have h1_sub_lt : 1 - α * r_min * G.algebraicConnectivity < 1 := by
    have hpos : 0 < α * r_min * G.algebraicConnectivity :=
      mul_pos (mul_pos hα_pos hr_min_pos) ha_pos
    linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - α * r_min * G.algebraicConnectivity) :=
    Real.sqrt_pos.mpr h1_sub_pos
  have hsqrt_lt : Real.sqrt (1 - α * r_min * G.algebraicConnectivity) < 1 := by
    calc Real.sqrt (1 - α * r_min * G.algebraicConnectivity)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt h1_sub_pos.le h1_sub_lt
      _ = 1 := Real.sqrt_one
  have hδ_pos : 0 < δ := sub_pos.mpr hsqrt_lt
  have hδ_lt : δ < 1 := by dsimp [δ]; linarith
  have h1_sub_δ : 1 - δ = Real.sqrt (1 - α * r_min * G.algebraicConnectivity) := by
    dsimp [δ]; ring
  have hcontr : IsMeanZeroContraction (reliabilityWeightedLaplacian G r α) (1 - δ) := by
    rw [isMeanZeroContraction_iff]
    refine ⟨h1_sub_δ ▸ hsqrt_pos.le, fun x ↦ ?_⟩
    let z : V → ℝ := Matrix.centeringProj V *ᵥ x
    have hW_x : Matrix.centeringProj V *ᵥ (W *ᵥ x) = z - L_w *ᵥ z := by
      have hW_eq : W = 1 - L_w := (sub_sub_cancel (1 : Matrix V V ℝ) W).symm
      rw [hW_eq, sub_mulVec, one_mulVec, mulVec_sub, hcomm_Lw x]
    have hsq : l2ConsensusError (W *ᵥ x) ^ 2 ≤
        ((1 - δ) * l2ConsensusError x) ^ 2 := by
      rw [mul_pow, l2ConsensusError_sq, l2ConsensusError_sq, hW_x, h1_sub_δ,
        Real.sq_sqrt h1_sub_pos.le]
      change ∑ v : V, (z - L_w *ᵥ z) v ^ 2 ≤
        (1 - α * r_min * G.algebraicConnectivity) * ∑ v : V, z v ^ 2
      have hexpand : ∑ v : V, (z - L_w *ᵥ z) v ^ 2 =
          (∑ v : V, z v ^ 2) - 2 * (z ⬝ᵥ (L_w *ᵥ z)) + ∑ v : V, (L_w *ᵥ z) v ^ 2 := by
        simp only [Pi.sub_apply, dotProduct]
        calc ∑ v : V, (z v - (L_w *ᵥ z) v) ^ 2
            = ∑ v : V, (z v ^ 2 - 2 * (z v * (L_w *ᵥ z) v) + (L_w *ᵥ z) v ^ 2) :=
              Finset.sum_congr rfl fun v _ ↦ by ring
          _ = (∑ v : V, z v ^ 2) - 2 * (∑ v : V, z v * (L_w *ᵥ z) v) +
                ∑ v : V, (L_w *ᵥ z) v ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hz_sum : ∑ v : V, z v = 0 := Matrix.sum_centeringProj_mulVec V x
      have hray := (SimpleGraph.lapMatrix_rayleigh_sandwich G hz_sum).1
      have hzz : z ⬝ᵥ z = ∑ v : V, z v ^ 2 := by simp [dotProduct, sq]
      rw [hzz] at hray
      have hLw_lower :
          α * r_min * G.algebraicConnectivity * ∑ v : V, z v ^ 2 ≤ z ⬝ᵥ (L_w *ᵥ z) := by
        calc α * r_min * G.algebraicConnectivity * ∑ v : V, z v ^ 2
            = α * r_min * (G.algebraicConnectivity * ∑ v : V, z v ^ 2) := by ring
          _ ≤ α * r_min * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z)) :=
              mul_le_mul_of_nonneg_left hray (mul_nonneg hα_pos.le hr_min_pos.le)
          _ ≤ z ⬝ᵥ (L_w *ᵥ z) := (hLw_sandwich z).1
      have hLw_upper := hLw_sq z
      rw [hexpand, sub_mul, one_mul]
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (h1_sub_δ ▸ hsqrt_pos.le) (l2ConsensusError_nonneg x))
      (by simpa only [sq] using hsq)
  exact ⟨hδ_pos, hδ_lt, hcontr⟩

end ExpectedMatricesAndRemark1

end Papers.arxiv_2409_06746
