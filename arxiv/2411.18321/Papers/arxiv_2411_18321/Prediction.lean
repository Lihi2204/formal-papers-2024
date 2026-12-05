module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Scavuzzo, Karen Aardal, Neil
   Yorke-Smith, "Learning optimal objective values for MILP", arXiv:2411.18321,
   https://arxiv.org/abs/2411.18321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18321.Defs

/-!
# Objective Value Prediction and Phase-Transition Classification for MILP

Complete, `sorry`-free proofs under standard Lean axioms for the machine-learning objective
prediction and phase-transition classification results of Scavuzzo, Aardal, and Yorke-Smith:

1. **Bipartite MILP graphs and two-half-convolution GNNs**: exact sparsity equivalence of
   `MilpInstance.bipartiteAdjacency`, neighborhood restriction of `firstHalfConv` and
   `secondHalfConv`, layerwise equivariance under relabelings, and permutation invariance of
   `BipartiteGnnParams.gnnEval` and `gnnGraphClassifier`.
2. **Regression targets and error propagation**: exact correspondence between objective-space error
   and shift/ratio target error for $\Theta_1, \Theta_2, \Theta_3$, zero-error characterization of
   `meanPctRelError`, and nonzero scaling invariance.
3. **Static GNN phase-transition classifier $C^{\text{GNN}}_\epsilon$**: monotonicity in $\epsilon$,
   antitonicity in incumbent $\bar{z}$, boundary behavior at $\epsilon \in \{-1, 0, 1\}$, exact
   optimality separation for $\epsilon > 0$, and the false-positive vs. false-negative tradeoff.
4. **Dynamic solver metrics and logistic regression $C^D$**: Kraft--McMillan dyadic identity and
   $[0, 1]$ termination characterizations for `BbTree.treeWeight`, $[0, 1]$ bounds and
   monotonicity of `scipGap`, bracketing of `BbTree.openNodeMedian`, affine and monotone trend
   recovery for `openNodeTrend`, and log-odds linearity and coordinatewise monotonicity of `C^D`.
5. **Evaluation decomposition, majority baseline, and concrete end-to-end witness**: exact
   partition $\text{Correct} + \text{FP} + \text{FN} = 1$, accuracy $\ge 1 / 2$ and zero-error-side
   dichotomy for `majorityClassifier`, and an explicit non-degenerate MILP with sparse bipartite
   graph, hidden-layer ReLU GNN, sound B&B snapshot, and active dynamic logistic classifier.

## Main declarations

- `bipartiteAdjacency_eq_one_iff`, `bipartiteAdjacency_eq_zero_iff`,
  `firstHalfConv_toBipartiteGraph_eq_sum_neighbors`,
  `secondHalfConv_toBipartiteGraph_eq_sum_neighbors`, `gnnEval_submatrix`,
  `gnnGraphClassifier_submatrix`, `gnnEval_milp_submatrix`
- `abs_sub_reconstructShift`, `relError_reconstructRatio`, `meanPctRelError_reconstructRatio`,
  `meanPctRelError_eq_zero_iff`, `meanPctRelError_const_mul`
- `gnnClassifier_mono_eps`, `gnnClassifier_anti_zBar`, `gnnClassifier_zero_eq_one_iff`,
  `gnnClassifier_opt_and_subopt_separation`, `gnnClassifier_neg_one_eq_one_iff`,
  `falsePositiveFraction_gnnClassifier_mono_eps`, `falseNegativeFraction_gnnClassifier_anti_eps`
- `BbTree.treeWeight_add_openNodes_sum_eq_one`, `BbTree.treeWeight_mem_Icc`,
  `BbTree.treeWeight_eq_zero_iff`, `BbTree.treeWeight_eq_one_iff`, `BbTree.treeWeight_lt_one_iff`
- `scipGap_le_one`, `scipGap_mem_Icc`, `scipGap_eq_zero_iff`, `scipGap_mono_zBar_of_nonneg`
- `BbTree.openLowerBound_le_openNodeMedian`, `BbTree.openNodeMedian_le_sup'`,
  `medianGap_eq_one_of_ne`, `medianGap_eq_zero_iff`
- `openNodeTrend_const`, `openNodeTrend_linear`, `openNodeTrend_nonneg_of_monotone`,
  `openNodeTrend_pos_of_strictMono`, `openNodeTrend_neg_of_strictAnti`
- `log_odds_dynamicLogisticProb`, `dynamicLogisticProb_mono_coord`,
  `dynamicClassifier_mono_coord`, `dynamicClassifier_anti_coord`
- `correctFraction_add_falsePositiveFraction_add_falseNegativeFraction`,
  `half_le_correctFraction_majorityClassifier`,
  `falsePositiveFraction_or_falseNegativeFraction_majorityClassifier_eq_zero`,
  `exists_concrete_milp_gnn_dynamic_witness`

## Source correspondence

From `arXiv:2411.18321`:

- `methodology.tex`, `\label{sec:methodology_objpred}`: `bipartiteAdjacency_eq_one_iff`,
  `firstHalfConv_toBipartiteGraph_eq_sum_neighbors`,
  `secondHalfConv_toBipartiteGraph_eq_sum_neighbors`, `gnnEval_submatrix`,
  `abs_sub_reconstructShift`, `relError_reconstructRatio`.
- `methodology.tex`, `\label{sec:methodology_phase}`, `\label{eq:gnn_classifier}`:
  `gnnClassifier_mono_eps`, `gnnClassifier_anti_zBar`, `gnnClassifier_zero_eq_one_iff`,
  `gnnClassifier_opt_and_subopt_separation`, `gnnClassifier_neg_one_eq_one_iff`,
  `falsePositiveFraction_gnnClassifier_mono_eps`, `falseNegativeFraction_gnnClassifier_anti_eps`.
- `methodology.tex`, `\label{eq:gap}`, `\label{eq:tree_weight}`, `\label{eq:median_gap}`:
  `scipGap_le_one`, `scipGap_eq_zero_iff`, `BbTree.treeWeight_add_openNodes_sum_eq_one`,
  `BbTree.treeWeight_eq_one_iff`, `BbTree.openLowerBound_le_openNodeMedian`,
  `medianGap_eq_one_of_ne`, `openNodeTrend_linear`, `log_odds_dynamicLogisticProb`,
  `dynamicClassifier_mono_coord`.
- `results.tex`, `\label{eq:error}`, `\label{tab:results}`, `\label{fig:results}`:
  `meanPctRelError_eq_zero_iff`, `meanPctRelError_const_mul`,
  `correctFraction_add_falsePositiveFraction_add_falseNegativeFraction`,
  `half_le_correctFraction_majorityClassifier`,
  `falsePositiveFraction_or_falseNegativeFraction_majorityClassifier_eq_zero`,
  `exists_concrete_milp_gnn_dynamic_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2411_18321

open scoped Matrix

/-! ### 1. Bipartite MILP Graph Sparsity, Neighborhood Sums, and GNN Permutation Invariance -/

section BipartiteGnnProperties

/-- A constraint and variable node are adjacent in `P.bipartiteAdjacency` iff
`P.constraintMatrix i j ≠ 0`. -/
theorem bipartiteAdjacency_eq_one_iff {m n : Type*} (P : MilpInstance m n) (i : m) (j : n) :
    P.bipartiteAdjacency i j = 1 ↔ P.constraintMatrix i j ≠ 0 := by
  rw [MilpInstance.bipartiteAdjacency_apply]; split_ifs with h <;> simp [h]

/-- `P.bipartiteAdjacency i j = 0` holds iff `P.constraintMatrix i j = 0`. -/
theorem bipartiteAdjacency_eq_zero_iff {m n : Type*} (P : MilpInstance m n) (i : m) (j : n) :
    P.bipartiteAdjacency i j = 0 ↔ P.constraintMatrix i j = 0 := by
  rw [MilpInstance.bipartiteAdjacency_apply]; split_ifs with h <;> [simp [h]; simp [not_not.mp h]]

/-- Nonzero support equivalence for `MilpInstance.bipartiteAdjacency`. -/
theorem bipartiteAdjacency_ne_zero_iff {m n : Type*} (P : MilpInstance m n) (i : m) (j : n) :
    P.bipartiteAdjacency i j ≠ 0 ↔ P.constraintMatrix i j ≠ 0 := by
  rw [ne_eq, bipartiteAdjacency_eq_zero_iff]

/-- Nonzero support equivalence for `MilpInstance.bipartiteWeightedAdjacency`. -/
theorem bipartiteWeightedAdjacency_ne_zero_iff {m n : Type*} (P : MilpInstance m n)
    (i : m) (j : n) :
    P.bipartiteWeightedAdjacency i j ≠ 0 ↔ P.constraintMatrix i j ≠ 0 := by
  rw [MilpInstance.bipartiteWeightedAdjacency_def, MilpInstance.realMatrix_apply, Rat.cast_ne_zero]

/-- In `firstHalfConv`, the aggregation sum restricts to any `s : Finset n` containing
`{j | G.adjMatrix i j ≠ 0}`. -/
theorem firstHalfConv_eq_sum_support {m n : Type*} [Fintype n] {dc dv dEmb : ℕ}
    {arch : BipartiteGnnArch dc dv dEmb} (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (i : m) (s : Finset n)
    (hs : ∀ j : n, G.adjMatrix i j ≠ 0 → j ∈ s) :
    net.firstHalfConv G i = net.w11 *ᵥ net.embedConstraints G i +
      net.w12 *ᵥ (∑ j ∈ s, G.adjMatrix i j • net.embedVars G j) := by
  rw [BipartiteGnnParams.firstHalfConv_def]; congr 2; symm
  exact Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦ by
    simp [not_not.mp fun hne ↦ hjs (hs j hne)]

/-- In `firstHalfConv`, the sum over all variables restricts to the neighbor set of `i`. -/
theorem firstHalfConv_eq_sum_neighbors {m n : Type*} [Fintype n] {dc dv dEmb : ℕ}
    {arch : BipartiteGnnArch dc dv dEmb} (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (i : m)
    [DecidablePred fun j : n ↦ G.adjMatrix i j ≠ 0] :
    net.firstHalfConv G i = net.w11 *ᵥ net.embedConstraints G i +
      net.w12 *ᵥ (∑ j ∈ Finset.univ.filter (fun j : n ↦ G.adjMatrix i j ≠ 0),
        G.adjMatrix i j • net.embedVars G j) :=
  firstHalfConv_eq_sum_support net G i _ fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩

/-- On `P.toBipartiteGraph cFeat vFeat`, `firstHalfConv` sums unweighted descriptors of variables
appearing with nonzero coefficient in constraint `i`. -/
theorem firstHalfConv_toBipartiteGraph_eq_sum_neighbors {m n : Type*} [Fintype n] {dc dv dEmb : ℕ}
    {arch : BipartiteGnnArch dc dv dEmb} (net : BipartiteGnnParams arch) (P : MilpInstance m n)
    (cFeat : Matrix m (Fin dc) ℝ) (vFeat : Matrix n (Fin dv) ℝ) (i : m) :
    net.firstHalfConv (P.toBipartiteGraph cFeat vFeat) i =
      net.w11 *ᵥ net.embedConstraints (P.toBipartiteGraph cFeat vFeat) i +
        net.w12 *ᵥ (∑ j ∈ Finset.univ.filter (fun j : n ↦ P.constraintMatrix i j ≠ 0),
          net.embedVars (P.toBipartiteGraph cFeat vFeat) j) := by
  rw [firstHalfConv_eq_sum_support net (P.toBipartiteGraph cFeat vFeat) i
    (Finset.univ.filter fun j : n ↦ P.constraintMatrix i j ≠ 0)]
  · congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadj : (P.toBipartiteGraph cFeat vFeat).adjMatrix i j = 1 := by
      rw [MilpInstance.toBipartiteGraph_def]
      exact (bipartiteAdjacency_eq_one_iff P i j).mpr (Finset.mem_filter.mp hj).2
    rw [hadj, one_smul]
  · intro j hj; rw [MilpInstance.toBipartiteGraph_def] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (bipartiteAdjacency_ne_zero_iff P i j).mp hj⟩

/-- In `secondHalfConv`, the aggregation sum restricts to any `s : Finset m` containing
`{i | G.adjMatrix i j ≠ 0}`. -/
theorem secondHalfConv_eq_sum_support {m n : Type*} [Fintype m] [Fintype n] {dc dv dEmb : ℕ}
    {arch : BipartiteGnnArch dc dv dEmb} (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (j : n) (s : Finset m)
    (hs : ∀ i : m, G.adjMatrix i j ≠ 0 → i ∈ s) :
    net.secondHalfConv G j = net.w21 *ᵥ net.embedVars G j +
      net.w22 *ᵥ (∑ i ∈ s, G.adjMatrix i j • net.firstHalfConv G i) := by
  rw [BipartiteGnnParams.secondHalfConv_def]; congr 2; symm
  exact Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ by
    simp [not_not.mp fun hne ↦ his (hs i hne)]

/-- In `secondHalfConv`, the sum over all constraints restricts to the neighbor set of `j`. -/
theorem secondHalfConv_eq_sum_neighbors {m n : Type*} [Fintype m] [Fintype n] {dc dv dEmb : ℕ}
    {arch : BipartiteGnnArch dc dv dEmb} (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (j : n)
    [DecidablePred fun i : m ↦ G.adjMatrix i j ≠ 0] :
    net.secondHalfConv G j = net.w21 *ᵥ net.embedVars G j +
      net.w22 *ᵥ (∑ i ∈ Finset.univ.filter (fun i : m ↦ G.adjMatrix i j ≠ 0),
        G.adjMatrix i j • net.firstHalfConv G i) :=
  secondHalfConv_eq_sum_support net G j _ fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩

/-- On `P.toBipartiteGraph cFeat vFeat`, `secondHalfConv` sums unweighted updated descriptors of
constraints containing variable `j` with nonzero coefficient. -/
theorem secondHalfConv_toBipartiteGraph_eq_sum_neighbors {m n : Type*} [Fintype m] [Fintype n]
    {dc dv dEmb : ℕ} {arch : BipartiteGnnArch dc dv dEmb} (net : BipartiteGnnParams arch)
    (P : MilpInstance m n) (cFeat : Matrix m (Fin dc) ℝ) (vFeat : Matrix n (Fin dv) ℝ) (j : n) :
    net.secondHalfConv (P.toBipartiteGraph cFeat vFeat) j =
      net.w21 *ᵥ net.embedVars (P.toBipartiteGraph cFeat vFeat) j +
        net.w22 *ᵥ (∑ i ∈ Finset.univ.filter (fun i : m ↦ P.constraintMatrix i j ≠ 0),
          net.firstHalfConv (P.toBipartiteGraph cFeat vFeat) i) := by
  rw [secondHalfConv_eq_sum_support net (P.toBipartiteGraph cFeat vFeat) j
    (Finset.univ.filter fun i : m ↦ P.constraintMatrix i j ≠ 0)]
  · congr 2; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hadj : (P.toBipartiteGraph cFeat vFeat).adjMatrix i j = 1 := by
      rw [MilpInstance.toBipartiteGraph_def]
      exact (bipartiteAdjacency_eq_one_iff P i j).mpr (Finset.mem_filter.mp hi).2
    rw [hadj, one_smul]
  · intro i hi; rw [MilpInstance.toBipartiteGraph_def] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (bipartiteAdjacency_ne_zero_iff P i j).mp hi⟩

/-- Constraint-embedding equivariance under node relabelings `σm : m' ≃ m` and `σn : n' ≃ n`. -/
theorem embedConstraints_submatrix {m m' n n' : Type*} {dc dv dEmb : ℕ}
    {arch : BipartiteGnnArch dc dv dEmb} (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (σm : m' ≃ m) (σn : n' ≃ n) (i : m') :
    net.embedConstraints ⟨G.constraintFeat.submatrix σm id, G.varFeat.submatrix σn id,
        G.adjMatrix.submatrix σm σn⟩ i = net.embedConstraints G (σm i) := by
  rw [BipartiteGnnParams.embedConstraints_def, BipartiteGnnParams.embedConstraints_def]; rfl

/-- Variable-embedding equivariance under node relabelings `σm : m' ≃ m` and `σn : n' ≃ n`. -/
theorem embedVars_submatrix {m m' n n' : Type*} {dc dv dEmb : ℕ}
    {arch : BipartiteGnnArch dc dv dEmb} (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (σm : m' ≃ m) (σn : n' ≃ n) (j : n') :
    net.embedVars ⟨G.constraintFeat.submatrix σm id, G.varFeat.submatrix σn id,
        G.adjMatrix.submatrix σm σn⟩ j = net.embedVars G (σn j) := by
  rw [BipartiteGnnParams.embedVars_def, BipartiteGnnParams.embedVars_def]; rfl

/-- First half-convolution equivariance under constraint and variable relabelings. -/
theorem firstHalfConv_submatrix {m m' n n' : Type*} [Fintype n] [Fintype n'] {dc dv dEmb : ℕ}
    {arch : BipartiteGnnArch dc dv dEmb} (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (σm : m' ≃ m) (σn : n' ≃ n) (i : m') :
    net.firstHalfConv ⟨G.constraintFeat.submatrix σm id, G.varFeat.submatrix σn id,
        G.adjMatrix.submatrix σm σn⟩ i = net.firstHalfConv G (σm i) := by
  rw [BipartiteGnnParams.firstHalfConv_def, BipartiteGnnParams.firstHalfConv_def,
    embedConstraints_submatrix]
  congr 2
  have hterm : ∀ j' : n', (G.adjMatrix.submatrix σm σn) i j' •
      net.embedVars ⟨G.constraintFeat.submatrix σm id, G.varFeat.submatrix σn id,
        G.adjMatrix.submatrix σm σn⟩ j' =
      G.adjMatrix (σm i) (σn j') • net.embedVars G (σn j') := fun j' ↦ by
    rw [Matrix.submatrix_apply, embedVars_submatrix]
  simp_rw [hterm]; exact Fintype.sum_equiv σn _ _ fun _ ↦ rfl

/-- Second half-convolution equivariance under constraint and variable relabelings. -/
theorem secondHalfConv_submatrix {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n]
    [Fintype n'] {dc dv dEmb : ℕ} {arch : BipartiteGnnArch dc dv dEmb}
    (net : BipartiteGnnParams arch) (G : BipartiteMilpGraph m n dc dv)
    (σm : m' ≃ m) (σn : n' ≃ n) (j : n') :
    net.secondHalfConv ⟨G.constraintFeat.submatrix σm id, G.varFeat.submatrix σn id,
        G.adjMatrix.submatrix σm σn⟩ j = net.secondHalfConv G (σn j) := by
  rw [BipartiteGnnParams.secondHalfConv_def, BipartiteGnnParams.secondHalfConv_def,
    embedVars_submatrix]
  congr 2
  have hterm : ∀ i' : m', (G.adjMatrix.submatrix σm σn) i' j •
      net.firstHalfConv ⟨G.constraintFeat.submatrix σm id, G.varFeat.submatrix σn id,
        G.adjMatrix.submatrix σm σn⟩ i' =
      G.adjMatrix (σm i') (σn j) • net.firstHalfConv G (σm i') := fun i' ↦ by
    rw [Matrix.submatrix_apply, firstHalfConv_submatrix]
  simp_rw [hterm]; exact Fintype.sum_equiv σm _ _ fun _ ↦ rfl

/-- Per-variable output equivariance under constraint and variable relabelings. -/
theorem gnnNodeOutputs_submatrix {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n]
    [Fintype n'] {dc dv dEmb : ℕ} {arch : BipartiteGnnArch dc dv dEmb}
    (net : BipartiteGnnParams arch) (G : BipartiteMilpGraph m n dc dv)
    (σm : m' ≃ m) (σn : n' ≃ n) (j : n') :
    net.gnnNodeOutputs ⟨G.constraintFeat.submatrix σm id, G.varFeat.submatrix σn id,
        G.adjMatrix.submatrix σm σn⟩ j = net.gnnNodeOutputs G (σn j) := by
  rw [BipartiteGnnParams.gnnNodeOutputs_def, BipartiteGnnParams.gnnNodeOutputs_def,
    secondHalfConv_submatrix]

/-- Permutation invariance of `net.gnnEval` under constraint and variable relabelings. -/
theorem gnnEval_submatrix {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    {dc dv dEmb : ℕ} {arch : BipartiteGnnArch dc dv dEmb} (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (σm : m' ≃ m) (σn : n' ≃ n) :
    net.gnnEval ⟨G.constraintFeat.submatrix σm id, G.varFeat.submatrix σn id,
        G.adjMatrix.submatrix σm σn⟩ = net.gnnEval G := by
  rw [BipartiteGnnParams.gnnEval_eq_div, BipartiteGnnParams.gnnEval_eq_div, Fintype.card_congr σn]
  simp_rw [gnnNodeOutputs_submatrix]; rw [Fintype.sum_equiv σn _ _ fun _ ↦ rfl]

/-- Permutation invariance of `gnnGraphClassifier` under constraint and variable relabelings. -/
theorem gnnGraphClassifier_submatrix {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n]
    [Fintype n'] {dc dv dEmb : ℕ} {arch : BipartiteGnnArch dc dv dEmb}
    (net : BipartiteGnnParams arch) (G : BipartiteMilpGraph m n dc dv)
    (σm : m' ≃ m) (σn : n' ≃ n) (eps zBar : ℝ) :
    gnnGraphClassifier net ⟨G.constraintFeat.submatrix σm id, G.varFeat.submatrix σn id,
        G.adjMatrix.submatrix σm σn⟩ eps zBar = gnnGraphClassifier net G eps zBar := by
  rw [gnnGraphClassifier_def, gnnGraphClassifier_def, gnnEval_submatrix]

/-- Permuting constraints and variables of an MILP permutes `bipartiteAdjacency`. -/
theorem bipartiteAdjacency_submatrix {m m' n n' : Type*} (P : MilpInstance m n)
    (P' : MilpInstance m' n') (σm : m' ≃ m) (σn : n' ≃ n)
    (hmat : P'.constraintMatrix = P.constraintMatrix.submatrix σm σn) :
    P'.bipartiteAdjacency = P.bipartiteAdjacency.submatrix σm σn := by
  ext i' j'; rw [MilpInstance.bipartiteAdjacency_apply, Matrix.submatrix_apply,
    MilpInstance.bipartiteAdjacency_apply, hmat, Matrix.submatrix_apply]

/-- Permuting constraints, variables, and node feature rows of an MILP preserves `net.gnnEval`. -/
theorem gnnEval_milp_submatrix {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n]
    [Fintype n'] {dc dv dEmb : ℕ} {arch : BipartiteGnnArch dc dv dEmb}
    (net : BipartiteGnnParams arch) (P : MilpInstance m n) (P' : MilpInstance m' n')
    (cFeat : Matrix m (Fin dc) ℝ) (vFeat : Matrix n (Fin dv) ℝ) (σm : m' ≃ m) (σn : n' ≃ n)
    (hmat : P'.constraintMatrix = P.constraintMatrix.submatrix σm σn) :
    net.gnnEval (P'.toBipartiteGraph (cFeat.submatrix σm id) (vFeat.submatrix σn id)) =
      net.gnnEval (P.toBipartiteGraph cFeat vFeat) := by
  rw [MilpInstance.toBipartiteGraph_def, MilpInstance.toBipartiteGraph_def,
    bipartiteAdjacency_submatrix P P' σm σn hmat]
  exact gnnEval_submatrix net ⟨cFeat, vFeat, P.bipartiteAdjacency⟩ σm σn

end BipartiteGnnProperties

/-! ### 2. Regression Targets and Error Propagation -/

section RegressionTargetsAndErrors

/-- Direct target prediction error equals objective-space absolute error identically. -/
theorem abs_sub_reconstructDirect (zOpt pred : ℝ) :
    |zOpt - reconstructDirect pred| = |targetDirect zOpt - pred| := by
  rw [reconstructDirect_def, targetDirect_def]

/-- Shift target prediction error in $\Theta_3 = z^* - z^{\mathrm{LP}}$ equals the reconstructed
objective-space absolute error identically. -/
theorem abs_sub_reconstructShift (zOpt pred zLp : ℝ) :
    |zOpt - reconstructShift pred zLp| = |targetShift zOpt zLp - pred| := by
  rw [reconstructShift_def, targetShift_def]; ring_nf

/-- Whenever $z^{\mathrm{LP}} \neq 0$, the relative objective-space error of reconstructing
$\Theta_2 = z^* / z^{\mathrm{LP}}$ equals the relative error in ratio-target space. -/
theorem relError_reconstructRatio {zOpt pred zLp : ℝ} (hzLp : zLp ≠ 0) :
    |zOpt - reconstructRatio pred zLp| / |zOpt| =
      |targetRatio zOpt zLp - pred| / |targetRatio zOpt zLp| := by
  rw [reconstructRatio_def, targetRatio_def]
  have hnum : |zOpt / zLp - pred| = |zOpt - pred * zLp| / |zLp| := by
    rw [← abs_div, sub_div, mul_div_cancel_right₀ _ hzLp]
  rw [hnum, abs_div zOpt zLp]; field_simp [abs_ne_zero.mpr hzLp]

/-- Dataset-level `meanPctRelError` for $\Theta_2$ reconstructed predictions equals the
`meanPctRelError` against ratio targets whenever all $z^{\mathrm{LP}}_i \neq 0$. -/
theorem meanPctRelError_reconstructRatio {N : ℕ} (zOpt pred zLp : Fin N → ℝ)
    (hzLp : ∀ i, zLp i ≠ 0) :
    meanPctRelError zOpt (fun i ↦ reconstructRatio (pred i) (zLp i)) =
      meanPctRelError (fun i ↦ targetRatio (zOpt i) (zLp i)) pred := by
  rw [meanPctRelError_def, meanPctRelError_def]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ relError_reconstructRatio (hzLp i)

/-- Dataset-level `meanPctRelError` for $\Theta_3$ reconstructed predictions expressed via
shift-target errors. -/
theorem meanPctRelError_reconstructShift {N : ℕ} (zOpt pred zLp : Fin N → ℝ) :
    meanPctRelError zOpt (fun i ↦ reconstructShift (pred i) (zLp i)) =
      100 * ((1 / (N : ℝ)) * ∑ i : Fin N, |targetShift (zOpt i) (zLp i) - pred i| / |zOpt i|) := by
  rw [meanPctRelError_def]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_sub_reconstructShift]

/-- On a nonempty sample (`[NeZero N]`) with `∀ i, zTrue i ≠ 0`, `meanPctRelError zTrue zPred = 0`
iff `zPred = zTrue`. -/
theorem meanPctRelError_eq_zero_iff {N : ℕ} [NeZero N] {zTrue zPred : Fin N → ℝ}
    (hzTrue : ∀ i, zTrue i ≠ 0) : meanPctRelError zTrue zPred = 0 ↔ zPred = zTrue := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [meanPctRelError_def, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or, mul_eq_zero, one_div, inv_eq_zero, hN, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)]
  constructor
  · intro h; ext i
    have hi := h i (Finset.mem_univ i)
    rw [div_eq_zero_iff, abs_eq_zero, abs_eq_zero, sub_eq_zero] at hi
    rcases hi with heq | hzero <;> [exact heq.symm; exact absurd hzero (hzTrue i)]
  · rintro rfl i _; simp

/-- Scaling all true and predicted values by `c ≠ 0` leaves `meanPctRelError` invariant. -/
theorem meanPctRelError_const_mul {N : ℕ} {c : ℝ} (hc : c ≠ 0) (zTrue zPred : Fin N → ℝ) :
    meanPctRelError (fun i ↦ c * zTrue i) (fun i ↦ c * zPred i) = meanPctRelError zTrue zPred := by
  rw [meanPctRelError_def, meanPctRelError_def]; congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, abs_mul, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

end RegressionTargetsAndErrors

/-! ### 3. Static GNN Phase-Transition Classifier -/

section StaticGnnClassifier

/-- Monotonicity of `gnnClassifier` in the tolerance parameter $\epsilon$. -/
theorem gnnClassifier_mono_eps (pred zBar : ℝ) {eps1 eps2 : ℝ} (heps : eps1 ≤ eps2) :
    gnnClassifier pred eps1 zBar ≤ gnnClassifier pred eps2 zBar := by
  rcases gnnClassifier_binary pred eps1 zBar with h0 | h1
  · rw [h0]; exact Nat.zero_le _
  · have hlt := (gnnClassifier_eq_one_iff pred eps1 zBar).mp h1
    have hle := add_le_add_right (mul_le_mul_of_nonneg_right heps (abs_nonneg pred)) pred
    rw [h1, (gnnClassifier_eq_one_iff pred eps2 zBar).mpr (lt_of_lt_of_le hlt hle)]

/-- Positive-prediction persistence under increasing $\epsilon$. -/
theorem gnnClassifier_eq_one_of_le_eps {pred zBar eps1 eps2 : ℝ} (heps : eps1 ≤ eps2)
    (h1 : gnnClassifier pred eps1 zBar = 1) : gnnClassifier pred eps2 zBar = 1 :=
  le_antisymm (by rcases gnnClassifier_binary pred eps2 zBar with h | h <;> simp [h])
    (h1 ▸ gnnClassifier_mono_eps pred zBar heps)

/-- Antitonicity of `gnnClassifier` in the incumbent value $\bar{z}$. -/
theorem gnnClassifier_anti_zBar (pred eps : ℝ) {zBar1 zBar2 : ℝ} (hz : zBar1 ≤ zBar2) :
    gnnClassifier pred eps zBar2 ≤ gnnClassifier pred eps zBar1 := by
  rcases gnnClassifier_binary pred eps zBar2 with h0 | h1
  · rw [h0]; exact Nat.zero_le _
  · have hlt := (gnnClassifier_eq_one_iff pred eps zBar2).mp h1
    rw [h1, (gnnClassifier_eq_one_iff pred eps zBar1).mpr (lt_of_le_of_lt hz hlt)]

/-- Positive-prediction persistence as the incumbent improves (`zBar1 ≤ zBar2`). -/
theorem gnnClassifier_eq_one_of_le_zBar {pred eps zBar1 zBar2 : ℝ} (hz : zBar1 ≤ zBar2)
    (h1 : gnnClassifier pred eps zBar2 = 1) : gnnClassifier pred eps zBar1 = 1 :=
  le_antisymm (by rcases gnnClassifier_binary pred eps zBar1 with h | h <;> simp [h])
    (h1 ▸ gnnClassifier_anti_zBar pred eps hz)

/-- At $\epsilon = 0$, `gnnClassifier` returns `1` iff `zBar < pred`. -/
theorem gnnClassifier_zero_eq_one_iff (pred zBar : ℝ) :
    gnnClassifier pred 0 zBar = 1 ↔ zBar < pred := by
  rw [gnnClassifier_eq_one_iff, zero_mul, add_zero]

/-- At $\epsilon = 0$ and exact prediction `pred = zBar`, `gnnClassifier` returns `0`. -/
theorem gnnClassifier_zero_self (pred : ℝ) : gnnClassifier pred 0 pred = 0 := by
  rw [gnnClassifier_eq_zero_iff, zero_mul, add_zero]

/-- With $\epsilon > 0$ and $z^* > 0$, an exact GNN prediction classifies the optimal incumbent as
`1` while rejecting every suboptimal incumbent at or above `(1 + eps) * zOpt`. -/
theorem gnnClassifier_opt_and_subopt_separation {zOpt eps : ℝ} (hzOpt : 0 < zOpt) (heps : 0 < eps) :
    gnnClassifier zOpt eps zOpt = 1 ∧
      ∀ zBar : ℝ, (1 + eps) * zOpt ≤ zBar → gnnClassifier zOpt eps zBar = 0 :=
  ⟨(gnnClassifier_eq_one_iff zOpt eps zOpt).mpr (by
    rw [abs_of_pos hzOpt]; linarith [mul_pos heps hzOpt]),
   fun zBar hzBar ↦ (gnnClassifier_eq_zero_iff zOpt eps zBar).mpr (by
    rw [abs_of_pos hzOpt]; linarith)⟩

/-- At $\epsilon = -1$, for `0 ≤ pred`, `gnnClassifier` predicts `1` iff `zBar < 0`. -/
theorem gnnClassifier_neg_one_eq_one_iff {pred : ℝ} (hpred : 0 ≤ pred) (zBar : ℝ) :
    gnnClassifier pred (-1) zBar = 1 ↔ zBar < 0 := by
  rw [gnnClassifier_eq_one_iff, abs_of_nonneg hpred]; ring_nf

/-- At $\epsilon = 1$, for `0 ≤ pred`, `gnnClassifier` predicts `1` iff `zBar < 2 * pred`. -/
theorem gnnClassifier_one_eq_one_iff {pred : ℝ} (hpred : 0 ≤ pred) (zBar : ℝ) :
    gnnClassifier pred 1 zBar = 1 ↔ zBar < 2 * pred := by
  rw [gnnClassifier_eq_one_iff, abs_of_nonneg hpred]; ring_nf

/-- Pointwise implication of positive predictions increases `falsePositiveCount`. -/
theorem falsePositiveCount_mono_of_imp {N : ℕ} (yTrue yPred1 yPred2 : Fin N → ℕ)
    (h : ∀ i, yPred1 i = 1 → yPred2 i = 1) :
    falsePositiveCount yTrue yPred1 ≤ falsePositiveCount yTrue yPred2 := by
  rw [falsePositiveCount_def, falsePositiveCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨h i hi.1, hi.2⟩

/-- Pointwise implication of zero predictions decreases `falseNegativeCount`. -/
theorem falseNegativeCount_anti_of_imp {N : ℕ} (yTrue yPred1 yPred2 : Fin N → ℕ)
    (h : ∀ i, yPred2 i = 0 → yPred1 i = 0) :
    falseNegativeCount yTrue yPred2 ≤ falseNegativeCount yTrue yPred1 := by
  rw [falseNegativeCount_def, falseNegativeCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨h i hi.1, hi.2⟩

/-- Pointwise implication of positive predictions increases `falsePositiveFraction`. -/
theorem falsePositiveFraction_mono_of_imp {N : ℕ} (yTrue yPred1 yPred2 : Fin N → ℕ)
    (h : ∀ i, yPred1 i = 1 → yPred2 i = 1) :
    falsePositiveFraction yTrue yPred1 ≤ falsePositiveFraction yTrue yPred2 := by
  rw [falsePositiveFraction_def, falsePositiveFraction_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (falsePositiveCount_mono_of_imp yTrue yPred1 yPred2 h)) (Nat.cast_nonneg N)

/-- Pointwise implication of zero predictions decreases `falseNegativeFraction`. -/
theorem falseNegativeFraction_anti_of_imp {N : ℕ} (yTrue yPred1 yPred2 : Fin N → ℕ)
    (h : ∀ i, yPred2 i = 0 → yPred1 i = 0) :
    falseNegativeFraction yTrue yPred2 ≤ falseNegativeFraction yTrue yPred1 := by
  rw [falseNegativeFraction_def, falseNegativeFraction_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (falseNegativeCount_anti_of_imp yTrue yPred1 yPred2 h)) (Nat.cast_nonneg N)

/-- Decreasing $\epsilon$ monotonically decreases the false positive fraction of `gnnClassifier`. -/
theorem falsePositiveFraction_gnnClassifier_mono_eps {N : ℕ} (yTrue : Fin N → ℕ)
    (pred zBar : Fin N → ℝ) {eps1 eps2 : ℝ} (heps : eps1 ≤ eps2) :
    falsePositiveFraction yTrue (fun i ↦ gnnClassifier (pred i) eps1 (zBar i)) ≤
      falsePositiveFraction yTrue (fun i ↦ gnnClassifier (pred i) eps2 (zBar i)) :=
  falsePositiveFraction_mono_of_imp yTrue _ _ fun _ hi ↦ gnnClassifier_eq_one_of_le_eps heps hi

/-- Increasing $\epsilon$ monotonically decreases the false negative fraction of `gnnClassifier`. -/
theorem falseNegativeFraction_gnnClassifier_anti_eps {N : ℕ} (yTrue : Fin N → ℕ)
    (pred zBar : Fin N → ℝ) {eps1 eps2 : ℝ} (heps : eps1 ≤ eps2) :
    falseNegativeFraction yTrue (fun i ↦ gnnClassifier (pred i) eps2 (zBar i)) ≤
      falseNegativeFraction yTrue (fun i ↦ gnnClassifier (pred i) eps1 (zBar i)) :=
  falseNegativeFraction_anti_of_imp yTrue _ _ fun i hi ↦ by
    have h0 := gnnClassifier_mono_eps (pred i) (zBar i) heps; rw [hi] at h0
    exact Nat.eq_zero_of_le_zero h0

/-- Decreasing $\epsilon$ decreases the false positive fraction of `gnnGraphClassifier`. -/
theorem falsePositiveFraction_gnnGraphClassifier_mono_eps {N : ℕ} {m n : Type*} [Fintype m]
    [Fintype n] {dc dv dEmb : ℕ} {arch : BipartiteGnnArch dc dv dEmb}
    (net : BipartiteGnnParams arch) (yTrue : Fin N → ℕ)
    (G : Fin N → BipartiteMilpGraph m n dc dv) (zBar : Fin N → ℝ) {eps1 eps2 : ℝ}
    (heps : eps1 ≤ eps2) :
    falsePositiveFraction yTrue (fun i ↦ gnnGraphClassifier net (G i) eps1 (zBar i)) ≤
      falsePositiveFraction yTrue (fun i ↦ gnnGraphClassifier net (G i) eps2 (zBar i)) := by
  simp_rw [gnnGraphClassifier_def]
  exact falsePositiveFraction_gnnClassifier_mono_eps yTrue _ zBar heps

/-- Increasing $\epsilon$ decreases the false negative fraction of `gnnGraphClassifier`. -/
theorem falseNegativeFraction_gnnGraphClassifier_anti_eps {N : ℕ} {m n : Type*} [Fintype m]
    [Fintype n] {dc dv dEmb : ℕ} {arch : BipartiteGnnArch dc dv dEmb}
    (net : BipartiteGnnParams arch) (yTrue : Fin N → ℕ)
    (G : Fin N → BipartiteMilpGraph m n dc dv) (zBar : Fin N → ℝ) {eps1 eps2 : ℝ}
    (heps : eps1 ≤ eps2) :
    falseNegativeFraction yTrue (fun i ↦ gnnGraphClassifier net (G i) eps2 (zBar i)) ≤
      falseNegativeFraction yTrue (fun i ↦ gnnGraphClassifier net (G i) eps1 (zBar i)) := by
  simp_rw [gnnGraphClassifier_def]
  exact falseNegativeFraction_gnnClassifier_anti_eps yTrue _ zBar heps

end StaticGnnClassifier

/-! ### 4. Dynamic Solver Metrics and Logistic Regression Classifier -/

section TreeWeightAndKraft

private lemma sum_consEmb_dyadic (s : Finset (List Bool)) (b : Bool) :
    ∑ v ∈ s.map (BbTree.consEmb b), (2 : ℝ) ^ (-(nodeDepth v : ℤ)) =
      (1 / 2 : ℝ) * ∑ u ∈ s, (2 : ℝ) ^ (-(nodeDepth u : ℤ)) := by
  rw [Finset.sum_map, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [BbTree.consEmb_apply, nodeDepth_def, nodeDepth_def, List.length_cons, Nat.cast_add,
    Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, mul_comm]; norm_num

private lemma disjoint_map_consEmb (s t : Finset (List Bool)) :
    Disjoint (s.map (BbTree.consEmb false)) (t.map (BbTree.consEmb true)) :=
  Finset.disjoint_left.mpr fun _ hv1 hv2 ↦ by
    rcases Finset.mem_map.mp hv1 with ⟨u, _, hu⟩; rcases Finset.mem_map.mp hv2 with ⟨w, _, hw⟩
    rw [BbTree.consEmb_apply] at hu hw; cases (hu.trans hw.symm)

/-- Tree weight of an open root node is `0`. -/
@[simp] theorem BbTree.treeWeight_openNode (b est : ℝ) :
    (BbTree.openNode b est).treeWeight = 0 := by
  rw [BbTree.treeWeight_def, BbTree.leafNodes_openNode, Finset.sum_empty]

/-- Tree weight of a processed root leaf node is `1`. -/
@[simp] theorem BbTree.treeWeight_leafNode (b est : ℝ) :
    (BbTree.leafNode b est).treeWeight = 1 := by
  rw [BbTree.treeWeight_def, BbTree.leafNodes_leafNode, Finset.sum_singleton, nodeDepth_def,
    List.length_nil, Nat.cast_zero, neg_zero, zpow_zero]

/-- Recurrence for `BbTree.treeWeight` on a branched subtree. -/
theorem BbTree.treeWeight_branchNode (b est : ℝ) (left right : BbTree) :
    (BbTree.branchNode b est left right).treeWeight =
      (1 / 2 : ℝ) * left.treeWeight + (1 / 2 : ℝ) * right.treeWeight := by
  rw [BbTree.treeWeight_def, BbTree.leafNodes_branchNode,
    Finset.sum_union (disjoint_map_consEmb left.leafNodes right.leafNodes),
    sum_consEmb_dyadic, sum_consEmb_dyadic, BbTree.treeWeight_def, BbTree.treeWeight_def]

/-- Kraft--McMillan dyadic partition identity for every binary B&B search tree `T`. -/
theorem BbTree.treeWeight_add_openNodes_sum_eq_one (T : BbTree) :
    T.treeWeight + ∑ v ∈ T.openNodes, (2 : ℝ) ^ (-(nodeDepth v : ℤ)) = 1 := by
  induction T with
  | openNode b est =>
    rw [BbTree.treeWeight_openNode, BbTree.openNodes_openNode, Finset.sum_singleton, nodeDepth_def,
      List.length_nil, Nat.cast_zero, neg_zero, zpow_zero, zero_add]
  | leafNode b est =>
    rw [BbTree.treeWeight_leafNode, BbTree.openNodes_leafNode, Finset.sum_empty, add_zero]
  | branchNode b est left right ihl ihr =>
    rw [BbTree.treeWeight_branchNode, BbTree.openNodes_branchNode,
      Finset.sum_union (disjoint_map_consEmb left.openNodes right.openNodes),
      sum_consEmb_dyadic, sum_consEmb_dyadic]; linarith

/-- Unconditional upper bound `T.treeWeight ≤ 1` for every B&B tree `T`. -/
theorem BbTree.treeWeight_le_one (T : BbTree) : T.treeWeight ≤ 1 := by
  have hnn : 0 ≤ ∑ v ∈ T.openNodes, (2 : ℝ) ^ (-(nodeDepth v : ℤ)) :=
    Finset.sum_nonneg fun _ _ ↦ zpow_nonneg zero_le_two _
  linarith [T.treeWeight_add_openNodes_sum_eq_one]

/-- Every B&B tree `T` satisfies `0 ≤ T.treeWeight ∧ T.treeWeight ≤ 1`. -/
theorem BbTree.treeWeight_mem_Icc (T : BbTree) : 0 ≤ T.treeWeight ∧ T.treeWeight ≤ 1 :=
  ⟨T.treeWeight_nonneg, T.treeWeight_le_one⟩

/-- `T.treeWeight = 0` holds iff `T` has no processed leaf nodes. -/
theorem BbTree.treeWeight_eq_zero_iff (T : BbTree) : T.treeWeight = 0 ↔ T.leafNodes = ∅ := by
  rw [BbTree.treeWeight_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ zpow_nonneg zero_le_two _]
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      absurd (h v hv) (zpow_pos zero_lt_two _).ne',
    fun h v hv ↦ False.elim (by rw [h] at hv; exact Finset.notMem_empty v hv)⟩

/-- `T.treeWeight = 1` holds iff all open nodes have been closed (`T.openNodes = ∅`). -/
theorem BbTree.treeWeight_eq_one_iff (T : BbTree) : T.treeWeight = 1 ↔ T.openNodes = ∅ := by
  have hid := T.treeWeight_add_openNodes_sum_eq_one
  have hsum : T.treeWeight = 1 ↔ ∑ v ∈ T.openNodes, (2 : ℝ) ^ (-(nodeDepth v : ℤ)) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ zpow_nonneg zero_le_two _]
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      absurd (h v hv) (zpow_pos zero_lt_two _).ne',
    fun h v hv ↦ False.elim (by rw [h] at hv; exact Finset.notMem_empty v hv)⟩

/-- `T.treeWeight < 1` holds iff `T` still has at least one open node. -/
theorem BbTree.treeWeight_lt_one_iff (T : BbTree) : T.treeWeight < 1 ↔ T.openNodes.Nonempty := by
  rw [lt_iff_le_and_ne, and_iff_right T.treeWeight_le_one, ne_eq, T.treeWeight_eq_one_iff,
    Finset.nonempty_iff_ne_empty]

end TreeWeightAndKraft

section ScipGapAndMedian

/-- Unconditional upper bound `scipGap hasIncumbent zBar zLower eps ≤ 1` for all parameters. -/
theorem scipGap_le_one (hasIncumbent : Bool) (zBar zLower eps : ℝ) :
    scipGap hasIncumbent zBar zLower eps ≤ 1 := by
  rw [scipGap_def]; dsimp only
  split_ifs with hcond
  · exact le_rfl
  · simp only [Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hcond
    have habs : |zBar - zLower| ≤ max |zBar| |zLower| := by
      rw [abs_le]
      rcases mul_nonneg_iff.mp hcond.2 with ⟨hb, hl⟩ | ⟨hb, hl⟩
      · exact ⟨by linarith [le_max_right |zBar| |zLower|, le_abs_self zLower, abs_nonneg zBar],
               by linarith [le_max_left |zBar| |zLower|, le_abs_self zBar, abs_nonneg zLower]⟩
      · exact ⟨by linarith [le_max_left |zBar| |zLower|, neg_le_abs zBar, abs_nonneg zLower],
               by linarith [le_max_right |zBar| |zLower|, neg_le_abs zLower, abs_nonneg zBar]⟩
    have hden : 0 ≤ max (max |zBar| |zLower|) eps :=
      le_max_of_le_left (le_max_of_le_left (abs_nonneg _))
    rcases eq_or_lt_of_le hden with h0 | hpos
    · rw [← h0, div_zero]; exact zero_le_one
    · exact (div_le_one hpos).mpr (habs.trans (le_max_left _ _))

/-- When `0 < eps`, `scipGap` lies in `[0, 1]`. -/
theorem scipGap_mem_Icc (hasIncumbent : Bool) (zBar zLower : ℝ) {eps : ℝ} (heps : 0 < eps) :
    0 ≤ scipGap hasIncumbent zBar zLower eps ∧ scipGap hasIncumbent zBar zLower eps ≤ 1 :=
  ⟨scipGap_nonneg hasIncumbent zBar zLower heps, scipGap_le_one hasIncumbent zBar zLower eps⟩

/-- With an incumbent present and `0 < eps`, `scipGap` vanishes iff `zBar = zLower`. -/
theorem scipGap_eq_zero_iff (zBar zLower : ℝ) {eps : ℝ} (heps : 0 < eps) :
    scipGap true zBar zLower eps = 0 ↔ zBar = zLower := by
  rw [scipGap_def]; dsimp only
  split_ifs with hcond
  · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcond
    exact ⟨fun h ↦ absurd h one_ne_zero,
      fun h ↦ absurd (h ▸ mul_self_nonneg zBar) (not_le.mpr hcond)⟩
  · have hden : 0 < max (max |zBar| |zLower|) eps := lt_of_lt_of_le heps (le_max_right _ _)
    rw [div_eq_zero_iff, abs_eq_zero, sub_eq_zero]; simp [hden.ne']

/-- When `0 ≤ zLower ≤ zBar1 ≤ zBar2` and `0 < eps`, decreasing the incumbent decreases `scipGap`.
-/
theorem scipGap_mono_zBar_of_nonneg {zLower zBar1 zBar2 eps : ℝ}
    (hzL : 0 ≤ zLower) (h1 : zLower ≤ zBar1) (h12 : zBar1 ≤ zBar2) (heps : 0 < eps) :
    scipGap true zBar1 zLower eps ≤ scipGap true zBar2 zLower eps := by
  have hz1 : 0 ≤ zBar1 := hzL.trans h1
  have hz2 : 0 ≤ zBar2 := hz1.trans h12
  rw [scipGap_def, scipGap_def]; dsimp only
  have hm1 : ¬ zBar1 * zLower < 0 := not_lt.mpr (mul_nonneg hz1 hzL)
  have hm2 : ¬ zBar2 * zLower < 0 := not_lt.mpr (mul_nonneg hz2 hzL)
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, hm1, hm2, ↓reduceIte]
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h12)),
    abs_of_nonneg hz1, abs_of_nonneg hz2, abs_of_nonneg hzL, max_eq_left h1,
    max_eq_left (h1.trans h12)]
  have hden1 : 0 < max zBar1 eps := lt_of_lt_of_le heps (le_max_right _ _)
  have hden2 : 0 < max zBar2 eps := lt_of_lt_of_le heps (le_max_right _ _)
  rw [div_le_div_iff₀ hden1 hden2]
  rcases le_or_gt zBar2 eps with h2e | he2
  · rw [max_eq_right (h12.trans h2e), max_eq_right h2e]; nlinarith
  · rcases le_or_gt zBar1 eps with h1e | he1
    · rw [max_eq_right h1e, max_eq_left he2.le]; nlinarith
    · rw [max_eq_left he1.le, max_eq_left he2.le]; nlinarith

/-- Tree-level SCIP gap equals `1` when no incumbent has been found yet. -/
@[simp] theorem treeScipGap_none (T : BbTree) (eps : ℝ) : treeScipGap T none eps = 1 := by
  rw [treeScipGap_def]; exact scipGap_false _ _ _

/-- When `0 < eps`, `treeScipGap` lies in `[0, 1]`. -/
theorem treeScipGap_mem_Icc (T : BbTree) (incumbentVal : Option ℝ) {eps : ℝ} (heps : 0 < eps) :
    0 ≤ treeScipGap T incumbentVal eps ∧ treeScipGap T incumbentVal eps ≤ 1 := by
  rw [treeScipGap_def]; exact scipGap_mem_Icc _ _ _ heps

/-- With an incumbent `zBar` and `0 < eps`, `treeScipGap` vanishes iff `zBar = T.openLowerBound`.
-/
theorem treeScipGap_some_eq_zero_iff (T : BbTree) (zBar : ℝ) {eps : ℝ} (heps : 0 < eps) :
    treeScipGap T (some zBar) eps = 0 ↔ zBar = T.openLowerBound := by
  rw [treeScipGap_def]; exact scipGap_eq_zero_iff zBar T.openLowerBound heps

/-- On an empty open-node set, `BbTree.openNodeMedian` evaluates to `0`. -/
theorem BbTree.openNodeMedian_eq_zero_of_empty {T : BbTree} (h : T.openNodes = ∅) :
    T.openNodeMedian = 0 := by
  rw [BbTree.openNodeMedian_def, finsetMedian_def]
  split_ifs with hne
  · exact absurd h (Finset.nonempty_iff_ne_empty.mp hne)
  · rfl

/-- Uniform lower bound for `BbTree.openNodeMedian` when `T.openNodes` is nonempty. -/
theorem BbTree.le_openNodeMedian_of_forall_le {T : BbTree} (h : T.openNodes.Nonempty) {l : ℝ}
    (hl : ∀ v ∈ T.openNodes, l ≤ T.lpBoundAt v) : l ≤ T.openNodeMedian := by
  let _ : Nonempty T.openNodes := h.to_subtype
  let _ : NeZero (Fintype.card T.openNodes) := ⟨Fintype.card_ne_zero⟩
  rw [BbTree.openNodeMedian_def, finsetMedian_eq_centralSampleMedian_equiv
    (Fintype.equivFin T.openNodes).symm]
  exact ProbabilityTheory.le_centralSampleMedian_of_forall_le fun k ↦
    hl ((Fintype.equivFin T.openNodes).symm k).1 ((Fintype.equivFin T.openNodes).symm k).2

/-- Uniform upper bound for `BbTree.openNodeMedian` when `T.openNodes` is nonempty. -/
theorem BbTree.openNodeMedian_le_of_forall_le {T : BbTree} (h : T.openNodes.Nonempty) {u : ℝ}
    (hu : ∀ v ∈ T.openNodes, T.lpBoundAt v ≤ u) : T.openNodeMedian ≤ u := by
  let _ : Nonempty T.openNodes := h.to_subtype
  let _ : NeZero (Fintype.card T.openNodes) := ⟨Fintype.card_ne_zero⟩
  rw [BbTree.openNodeMedian_def, finsetMedian_eq_centralSampleMedian_equiv
    (Fintype.equivFin T.openNodes).symm]
  exact ProbabilityTheory.centralSampleMedian_le_of_forall_le fun k ↦
    hu ((Fintype.equivFin T.openNodes).symm k).1 ((Fintype.equivFin T.openNodes).symm k).2

/-- Whenever `T.openNodes` is nonempty, `T.openLowerBound ≤ T.openNodeMedian`. -/
theorem BbTree.openLowerBound_le_openNodeMedian {T : BbTree} (h : T.openNodes.Nonempty) :
    T.openLowerBound ≤ T.openNodeMedian :=
  T.le_openNodeMedian_of_forall_le h fun _ hv ↦ T.openLowerBound_le hv

/-- Whenever `T.openNodes` is nonempty, `T.openNodeMedian ≤ T.openNodes.sup' h T.lpBoundAt`. -/
theorem BbTree.openNodeMedian_le_sup' {T : BbTree} (h : T.openNodes.Nonempty) :
    T.openNodeMedian ≤ T.openNodes.sup' h T.lpBoundAt :=
  T.openNodeMedian_le_of_forall_le h fun _ hv ↦ Finset.le_sup' T.lpBoundAt hv

/-- At initialization (`zBar = zBarInit`, `mVal = zLp`) with `zBarInit ≠ zLp`, `medianGap = 1`. -/
theorem medianGap_eq_one_of_ne {zBarInit zLp : ℝ} (hne : zBarInit ≠ zLp) :
    medianGap zBarInit zLp zBarInit zLp = 1 := by
  rw [medianGap_def, div_self (abs_ne_zero.mpr (sub_ne_zero.mpr hne))]

/-- When `zBar = mVal`, `medianGap` is unconditionally `0`. -/
@[simp] theorem medianGap_self_eq_zero (zBar zBarInit zLp : ℝ) :
    medianGap zBar zBar zBarInit zLp = 0 := by
  rw [medianGap_def, sub_self, abs_zero, zero_div]

/-- Whenever `zBarInit ≠ zLp`, `medianGap` vanishes iff `zBar = mVal`. -/
theorem medianGap_eq_zero_iff {zBar mVal zBarInit zLp : ℝ} (hne : zBarInit ≠ zLp) :
    medianGap zBar mVal zBarInit zLp = 0 ↔ zBar = mVal := by
  rw [medianGap_def, div_eq_zero_iff, abs_eq_zero, abs_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [hne]

/-- Whenever `zBarInit ≠ zLp`, `treeMedianGap` vanishes iff `zBar = T.openNodeMedian`. -/
theorem treeMedianGap_eq_zero_iff (T : BbTree) {zBar zBarInit zLp : ℝ} (hne : zBarInit ≠ zLp) :
    treeMedianGap T zBar zBarInit zLp = 0 ↔ zBar = T.openNodeMedian := by
  rw [treeMedianGap_def]; exact medianGap_eq_zero_iff hne

end ScipGapAndMedian

section OpenNodeTrendAndLogistic

/-- A constant sequence of open-node counts yields zero OLS trend. -/
@[simp] theorem openNodeTrend_const (h : ℕ) (c : ℝ) : openNodeTrend h (fun _ ↦ c) = 0 := by
  rw [openNodeTrend_def, ProbabilityTheory.olsSlope_def,
    ProbabilityTheory.sampleCovariance_const_right, zero_div]

/-- Constant tree-window open-node counts yield zero `treeOpenNodeTrend`. -/
theorem treeOpenNodeTrend_const (h : ℕ) {windowTrees : Fin (h + 1) → BbTree} {c : ℕ}
    (hc : ∀ k, (windowTrees k).openNodes.card = c) : treeOpenNodeTrend h windowTrees = 0 := by
  rw [treeOpenNodeTrend_def]
  have hfn : (fun k ↦ ((windowTrees k).openNodes.card : ℝ)) = fun _ ↦ (c : ℝ) :=
    funext fun k ↦ congrArg Nat.cast (hc k)
  rw [hfn, openNodeTrend_const]

/-- For `1 ≤ h`, the time-index predictor `k ↦ (k : ℝ)` has strictly positive sample variance. -/
private lemma sampleVariance_natCast_pos {h : ℕ} (hh : 1 ≤ h) :
    0 < ProbabilityTheory.sampleVariance (fun k : Fin (h + 1) ↦ (k : ℝ)) := by
  rw [ProbabilityTheory.sampleVariance_pos_iff]; exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

/-- Exact linear trajectory recovery: for `1 ≤ h`, `openNodeTrend` on `k ↦ a + b * (k : ℝ)`
recovers slope `b`. -/
theorem openNodeTrend_linear {h : ℕ} (hh : 1 ≤ h) (a b : ℝ) :
    openNodeTrend h (fun k : Fin (h + 1) ↦ a + b * (k : ℝ)) = b := by
  have hvar := sampleVariance_natCast_pos hh
  rw [openNodeTrend_def, ProbabilityTheory.olsSlope_def]
  have hrew : (fun k : Fin (h + 1) ↦ a + b * (k : ℝ)) =
      fun k : Fin (h + 1) ↦ b * (k : ℝ) + a := by ext k; ring
  rw [hrew, ProbabilityTheory.sampleCovariance_add_const_right,
    ProbabilityTheory.sampleCovariance_const_mul_right, ProbabilityTheory.sampleCovariance_self,
    mul_div_cancel_right₀ _ hvar.ne']

/-- Exact linear open-node trajectory recovery for `treeOpenNodeTrend`. -/
theorem treeOpenNodeTrend_linear {h : ℕ} (hh : 1 ≤ h) (windowTrees : Fin (h + 1) → BbTree)
    (a b : ℝ) (hlin : ∀ k : Fin (h + 1), ((windowTrees k).openNodes.card : ℝ) = a + b * (k : ℝ)) :
    treeOpenNodeTrend h windowTrees = b := by
  rw [treeOpenNodeTrend_def]
  have hfn : (fun k ↦ ((windowTrees k).openNodes.card : ℝ)) =
      fun k : Fin (h + 1) ↦ a + b * (k : ℝ) := funext hlin
  rw [hfn, openNodeTrend_linear hh]

private lemma sampleCovariance_eq_sum_pairwise {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → ℝ) :
    ProbabilityTheory.sampleCovariance x y =
      (∑ i : ι, ∑ j : ι, (x i - x j) * (y i - y j)) / (2 * (Fintype.card ι : ℝ) ^ 2) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : ∀ i j : ι, (x i - x j) * (y i - y j) =
      ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i +
        ProbabilityTheory.centerVec x j * ProbabilityTheory.centerVec y j -
        ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y j -
        ProbabilityTheory.centerVec x j * ProbabilityTheory.centerVec y i := fun i j ↦ by
    simp only [ProbabilityTheory.centerVec_apply]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    ProbabilityTheory.sum_centerVec, mul_zero, zero_mul, sub_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ProbabilityTheory.sampleCovariance_eq_sum_centerVec]
  field_simp; ring

/-- Monotone nondecreasing open-node counts have nonnegative OLS trend. -/
theorem openNodeTrend_nonneg_of_monotone {h : ℕ} (openCard : Fin (h + 1) → ℝ)
    (hmono : Monotone openCard) : 0 ≤ openNodeTrend h openCard := by
  rw [openNodeTrend_def, ProbabilityTheory.olsSlope_def, sampleCovariance_eq_sum_pairwise]
  refine div_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    (by positivity)) (ProbabilityTheory.sampleVariance_nonneg _)
  rcases le_total i j with hij | hji
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij))
      (sub_nonpos.mpr (hmono hij))
  · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hji)) (sub_nonneg.mpr (hmono hji))

/-- Strictly increasing open-node counts with `1 ≤ h` produce strictly positive OLS trend. -/
theorem openNodeTrend_pos_of_strictMono {h : ℕ} (hh : 1 ≤ h) (openCard : Fin (h + 1) → ℝ)
    (hmono : StrictMono openCard) : 0 < openNodeTrend h openCard := by
  have hvar := sampleVariance_natCast_pos hh
  rw [openNodeTrend_def, ProbabilityTheory.olsSlope_def, sampleCovariance_eq_sum_pairwise]
  refine div_pos (div_pos ?_ (by positivity)) hvar
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    ⟨⟨0, by omega⟩, Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦ ?_)
      ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩⟩
  · rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij))
        (sub_nonpos.mpr (hmono.monotone hij))
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hji))
        (sub_nonneg.mpr (hmono.monotone hji))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (Fin.zero_le j)))
      (sub_nonpos.mpr (hmono.monotone (Fin.zero_le j)))
  · have hlt : (⟨0, by omega⟩ : Fin (h + 1)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
    have h01 : ((⟨0, by omega⟩ : Fin (h + 1)) : ℝ) < (⟨1, by omega⟩ : Fin (h + 1)) := by simp
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h01) (sub_neg.mpr (hmono hlt))

/-- Strictly decreasing open-node counts with `1 ≤ h` produce strictly negative OLS trend. -/
theorem openNodeTrend_neg_of_strictAnti {h : ℕ} (hh : 1 ≤ h) (openCard : Fin (h + 1) → ℝ)
    (hanti : StrictAnti openCard) : openNodeTrend h openCard < 0 := by
  have hneg : openNodeTrend h (-openCard) = -openNodeTrend h openCard := by
    rw [openNodeTrend_def, openNodeTrend_def, ProbabilityTheory.olsSlope_def,
      ProbabilityTheory.olsSlope_def, ProbabilityTheory.sampleCovariance_neg_right, neg_div]
  have hpos := openNodeTrend_pos_of_strictMono hh (-openCard) fun _ _ hab ↦ neg_lt_neg (hanti hab)
  linarith

/-- Odds ratio of `dynamicLogisticProb` equals `exp (weights ⬝ᵥ xD.toVec + bias)`. -/
theorem dynamicLogisticProb_div_one_sub (weights : Fin 5 → ℝ) (bias : ℝ) (xD : DynamicFeatures) :
    dynamicLogisticProb weights bias xD / (1 - dynamicLogisticProb weights bias xD) =
      Real.exp (weights ⬝ᵥ xD.toVec + bias) := by
  rw [dynamicLogisticProb_def]; set z : ℝ := weights ⬝ᵥ xD.toVec + bias
  have hpos := Real.sigmoid_pos z
  rw [(Real.sigmoid_neg z).symm, ← Real.sigmoid_mul_rexp_neg z]
  field_simp [hpos.ne']; rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos z).ne']

/-- Log-odds linearity of `C^D`: the logit of `dynamicLogisticProb` equals
`weights ⬝ᵥ xD.toVec + bias`. -/
theorem log_odds_dynamicLogisticProb (weights : Fin 5 → ℝ) (bias : ℝ) (xD : DynamicFeatures) :
    Real.log (dynamicLogisticProb weights bias xD / (1 - dynamicLogisticProb weights bias xD)) =
      weights ⬝ᵥ xD.toVec + bias := by
  rw [dynamicLogisticProb_div_one_sub, Real.log_exp]

/-- Threshold equivalence for `dynamicLogisticProb`: probability is at least `1 / 2` iff
`0 ≤ weights ⬝ᵥ xD.toVec + bias`. -/
theorem dynamicLogisticProb_ge_half_iff (weights : Fin 5 → ℝ) (bias : ℝ) (xD : DynamicFeatures) :
    (1 / 2 : ℝ) ≤ dynamicLogisticProb weights bias xD ↔ 0 ≤ weights ⬝ᵥ xD.toVec + bias := by
  rw [dynamicLogisticProb_def, show (1 / 2 : ℝ) = Real.sigmoid 0 by simp, Real.sigmoid_le_iff]

/-- Equivalence characterization for `dynamicClassifier` returning `0`. -/
theorem dynamicClassifier_eq_zero_iff (weights : Fin 5 → ℝ) (bias : ℝ) (xD : DynamicFeatures) :
    dynamicClassifier weights bias xD = 0 ↔ weights ⬝ᵥ xD.toVec + bias < 0 := by
  rw [dynamicClassifier_def]; dsimp only; split_ifs with h
  · simp [not_lt.mpr ((dynamicLogisticProb_ge_half_iff weights bias xD).mp h)]
  · simp [lt_of_not_ge fun h0 ↦ h ((dynamicLogisticProb_ge_half_iff weights bias xD).mpr h0)]

/-- Monotonicity of `dynamicLogisticProb` with respect to linear-score inequalities. -/
theorem dynamicLogisticProb_mono_of_dotProduct_le (weights : Fin 5 → ℝ) (bias : ℝ)
    {x1 x2 : DynamicFeatures} (hdot : weights ⬝ᵥ x1.toVec ≤ weights ⬝ᵥ x2.toVec) :
    dynamicLogisticProb weights bias x1 ≤ dynamicLogisticProb weights bias x2 := by
  rw [dynamicLogisticProb_def, dynamicLogisticProb_def, Real.sigmoid_le_iff]; linarith

/-- Monotonicity of `dynamicClassifier` with respect to linear-score inequalities. -/
theorem dynamicClassifier_mono_of_dotProduct_le (weights : Fin 5 → ℝ) (bias : ℝ)
    {x1 x2 : DynamicFeatures} (hdot : weights ⬝ᵥ x1.toVec ≤ weights ⬝ᵥ x2.toVec) :
    dynamicClassifier weights bias x1 ≤ dynamicClassifier weights bias x2 := by
  rcases dynamicClassifier_binary weights bias x1 with h0 | h1
  · rw [h0]; exact Nat.zero_le _
  · have hscore1 := (dynamicClassifier_eq_one_iff weights bias x1).mp h1
    rw [h1, (dynamicClassifier_eq_one_iff weights bias x2).mpr (by linarith)]

private lemma dotProduct_le_of_coord_le (weights : Fin 5 → ℝ) {x1 x2 : DynamicFeatures}
    (idx : Fin 5) (hw : 0 ≤ weights idx) (hle : x1.toVec idx ≤ x2.toVec idx)
    (hother : ∀ k, k ≠ idx → x2.toVec k = x1.toVec k) :
    weights ⬝ᵥ x1.toVec ≤ weights ⬝ᵥ x2.toVec :=
  Finset.sum_le_sum fun k _ ↦ by
    rcases eq_or_ne k idx with rfl | hne
    · exact mul_le_mul_of_nonneg_left hle hw
    · rw [hother k hne]

private lemma dotProduct_ge_of_coord_le (weights : Fin 5 → ℝ) {x1 x2 : DynamicFeatures}
    (idx : Fin 5) (hw : weights idx ≤ 0) (hle : x1.toVec idx ≤ x2.toVec idx)
    (hother : ∀ k, k ≠ idx → x2.toVec k = x1.toVec k) :
    weights ⬝ᵥ x2.toVec ≤ weights ⬝ᵥ x1.toVec :=
  Finset.sum_le_sum fun k _ ↦ by
    rcases eq_or_ne k idx with rfl | hne
    · exact mul_le_mul_of_nonpos_left hle hw
    · rw [hother k hne]

/-- Coordinatewise monotonicity of `dynamicLogisticProb` along features with `0 ≤ weights idx`.
-/
theorem dynamicLogisticProb_mono_coord (weights : Fin 5 → ℝ) (bias : ℝ)
    {x1 x2 : DynamicFeatures} (idx : Fin 5) (hw : 0 ≤ weights idx)
    (hle : x1.toVec idx ≤ x2.toVec idx) (hother : ∀ k, k ≠ idx → x2.toVec k = x1.toVec k) :
    dynamicLogisticProb weights bias x1 ≤ dynamicLogisticProb weights bias x2 :=
  dynamicLogisticProb_mono_of_dotProduct_le weights bias
    (dotProduct_le_of_coord_le weights idx hw hle hother)

/-- Coordinatewise antitonicity of `dynamicLogisticProb` along features with `weights idx ≤ 0`. -/
theorem dynamicLogisticProb_anti_coord (weights : Fin 5 → ℝ) (bias : ℝ)
    {x1 x2 : DynamicFeatures} (idx : Fin 5) (hw : weights idx ≤ 0)
    (hle : x1.toVec idx ≤ x2.toVec idx) (hother : ∀ k, k ≠ idx → x2.toVec k = x1.toVec k) :
    dynamicLogisticProb weights bias x2 ≤ dynamicLogisticProb weights bias x1 :=
  dynamicLogisticProb_mono_of_dotProduct_le weights bias
    (dotProduct_ge_of_coord_le weights idx hw hle hother)

/-- Coordinatewise monotonicity of `dynamicClassifier` along features with `0 ≤ weights idx`. -/
theorem dynamicClassifier_mono_coord (weights : Fin 5 → ℝ) (bias : ℝ)
    {x1 x2 : DynamicFeatures} (idx : Fin 5) (hw : 0 ≤ weights idx)
    (hle : x1.toVec idx ≤ x2.toVec idx) (hother : ∀ k, k ≠ idx → x2.toVec k = x1.toVec k) :
    dynamicClassifier weights bias x1 ≤ dynamicClassifier weights bias x2 :=
  dynamicClassifier_mono_of_dotProduct_le weights bias
    (dotProduct_le_of_coord_le weights idx hw hle hother)

/-- Coordinatewise antitonicity of `dynamicClassifier` along features with `weights idx ≤ 0`. -/
theorem dynamicClassifier_anti_coord (weights : Fin 5 → ℝ) (bias : ℝ)
    {x1 x2 : DynamicFeatures} (idx : Fin 5) (hw : weights idx ≤ 0)
    (hle : x1.toVec idx ≤ x2.toVec idx) (hother : ∀ k, k ≠ idx → x2.toVec k = x1.toVec k) :
    dynamicClassifier weights bias x2 ≤ dynamicClassifier weights bias x1 :=
  dynamicClassifier_mono_of_dotProduct_le weights bias
    (dotProduct_ge_of_coord_le weights idx hw hle hother)

end OpenNodeTrendAndLogistic

/-! ### 5. Classification Partition, Majority Baseline, and Concrete End-to-End Witness -/

section ClassificationDecompositionAndMajority

/-- Exact sample-count partition: `correctCount + falsePositiveCount + falseNegativeCount = N`. -/
theorem correctCount_add_falsePositiveCount_add_falseNegativeCount {N : ℕ}
    (yTrue yPred : Fin N → ℕ) (hTrue : ∀ i, yTrue i = 0 ∨ yTrue i = 1)
    (hPred : ∀ i, yPred i = 0 ∨ yPred i = 1) :
    correctCount yTrue yPred + falsePositiveCount yTrue yPred + falseNegativeCount yTrue yPred =
      N := by
  rw [correctCount_def, falsePositiveCount_def, falseNegativeCount_def]
  set A := Finset.univ.filter fun i : Fin N ↦ yPred i = yTrue i
  set B := Finset.univ.filter fun i : Fin N ↦ yPred i = 1 ∧ yTrue i = 0
  set C := Finset.univ.filter fun i : Fin N ↦ yPred i = 0 ∧ yTrue i = 1
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun i hA hB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB; omega
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun i hAB hC ↦ by
    simp only [Finset.mem_union, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hAB hC
    rcases hAB with h | h <;> omega
  have hunion : A ∪ B ∪ C = Finset.univ := by
    ext i; simp only [Finset.mem_union, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases hTrue i with ht | ht <;> rcases hPred i with hp | hp <;> omega
  rw [← Finset.card_union_of_disjoint hAB, ← Finset.card_union_of_disjoint hABC, hunion,
    Finset.card_univ, Fintype.card_fin]

/-- Exact stacked-fraction partition on nonempty binary datasets:
`correctFraction + falsePositiveFraction + falseNegativeFraction = 1`. -/
theorem correctFraction_add_falsePositiveFraction_add_falseNegativeFraction {N : ℕ} [NeZero N]
    (yTrue yPred : Fin N → ℕ) (hTrue : ∀ i, yTrue i = 0 ∨ yTrue i = 1)
    (hPred : ∀ i, yPred i = 0 ∨ yPred i = 1) :
    correctFraction yTrue yPred + falsePositiveFraction yTrue yPred +
        falseNegativeFraction yTrue yPred = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [correctFraction_def, falsePositiveFraction_def, falseNegativeFraction_def,
    ← add_div, ← add_div]
  have hcast : ((correctCount yTrue yPred : ℝ) + falsePositiveCount yTrue yPred +
      falseNegativeCount yTrue yPred) = (N : ℝ) := by
    exact_mod_cast
      correctCount_add_falsePositiveCount_add_falseNegativeCount yTrue yPred hTrue hPred
  rw [hcast, div_self hN]

/-- Each evaluation fraction lies at most `1`. -/
theorem evalFractions_le_one {N : ℕ} (yTrue yPred : Fin N → ℕ) :
    correctFraction yTrue yPred ≤ 1 ∧ falsePositiveFraction yTrue yPred ≤ 1 ∧
      falseNegativeFraction yTrue yPred ≤ 1 := by
  have hcard : ∀ p : Fin N → Prop, [DecidablePred p] →
      ((Finset.univ.filter p).card : ℝ) / (N : ℝ) ≤ 1 := fun p _ ↦ by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hle : (Finset.univ.filter p).card ≤ N := by
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin N)) p
      exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mpr (Nat.cast_le.mpr hle)
  exact ⟨by rw [correctFraction_def, correctCount_def]; exact hcard _,
    by rw [falsePositiveFraction_def, falsePositiveCount_def]; exact hcard _,
    by rw [falseNegativeFraction_def, falseNegativeCount_def]; exact hcard _⟩

/-- `majorityClass` equals `1` iff class-`0` count is at most class-`1` count. -/
theorem majorityClass_eq_one_iff {N : ℕ} (yTrue : Fin N → ℕ) :
    majorityClass yTrue = 1 ↔ (Finset.univ.filter fun i : Fin N ↦ yTrue i = 0).card ≤
      (Finset.univ.filter fun i : Fin N ↦ yTrue i = 1).card := by
  rw [majorityClass_def]; split_ifs with h <;> simp [h]

/-- `majorityClass` equals `0` iff class-`1` count is strictly less than class-`0` count. -/
theorem majorityClass_eq_zero_iff {N : ℕ} (yTrue : Fin N → ℕ) :
    majorityClass yTrue = 0 ↔ (Finset.univ.filter fun i : Fin N ↦ yTrue i = 1).card <
      (Finset.univ.filter fun i : Fin N ↦ yTrue i = 0).card := by
  rw [majorityClass_def]; split_ifs with h <;> [simp [h]; simp [lt_of_not_ge h]]

private lemma card_filter_zero_add_one {N : ℕ} (yTrue : Fin N → ℕ)
    (hTrue : ∀ i, yTrue i = 0 ∨ yTrue i = 1) :
    (Finset.univ.filter fun i : Fin N ↦ yTrue i = 0).card +
        (Finset.univ.filter fun i : Fin N ↦ yTrue i = 1).card = N := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin N ↦ yTrue i = 0)
      (Finset.univ.filter fun i : Fin N ↦ yTrue i = 1) :=
    Finset.disjoint_left.mpr fun i h0 h1 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
  have hunion : (Finset.univ.filter fun i : Fin N ↦ yTrue i = 0) ∪
      (Finset.univ.filter fun i : Fin N ↦ yTrue i = 1) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hTrue i
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- On any nonempty binary dataset, `majorityClassifier` achieves accuracy at least `1 / 2`. -/
theorem half_le_correctFraction_majorityClassifier {N : ℕ} [NeZero N] (yTrue : Fin N → ℕ)
    (hTrue : ∀ i, yTrue i = 0 ∨ yTrue i = 1) :
    (1 / 2 : ℝ) ≤ correctFraction yTrue (majorityClassifier yTrue) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum := card_filter_zero_add_one yTrue hTrue
  rw [correctFraction_def, correctCount_def]
  have hcnt : (Finset.univ.filter fun i : Fin N ↦ majorityClassifier yTrue i = yTrue i).card =
      (Finset.univ.filter fun i : Fin N ↦ yTrue i = majorityClass yTrue).card :=
    congrArg Finset.card (by ext i; simp [majorityClassifier_apply, eq_comm])
  rw [hcnt]
  set c := (Finset.univ.filter fun i : Fin N ↦ yTrue i = majorityClass yTrue).card
  have hle : N ≤ 2 * c := by
    rcases majorityClass_binary yTrue with h0 | h1
    · have := (majorityClass_eq_zero_iff yTrue).mp h0; simp only [c, h0] at *; omega
    · have := (majorityClass_eq_one_iff yTrue).mp h1; simp only [c, h1] at *; omega
  rw [le_div_iff₀ hN]
  linarith [show (N : ℝ) ≤ 2 * (c : ℝ) by exact_mod_cast hle]

/-- Whenever `majorityClass yTrue = 1`, `majorityClassifier` has zero false negative fraction. -/
theorem falseNegativeFraction_majorityClassifier_of_eq_one {N : ℕ} (yTrue : Fin N → ℕ)
    (hmaj : majorityClass yTrue = 1) :
    falseNegativeFraction yTrue (majorityClassifier yTrue) = 0 := by
  rw [falseNegativeFraction_def, falseNegativeCount_def]
  have hempty : (Finset.univ.filter fun i : Fin N ↦
      majorityClassifier yTrue i = 0 ∧ yTrue i = 1) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, majorityClassifier_apply, hmaj] at hi
      exact absurd hi.1 one_ne_zero
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Whenever `majorityClass yTrue = 0`, `majorityClassifier` has zero false positive fraction. -/
theorem falsePositiveFraction_majorityClassifier_of_eq_zero {N : ℕ} (yTrue : Fin N → ℕ)
    (hmaj : majorityClass yTrue = 0) :
    falsePositiveFraction yTrue (majorityClassifier yTrue) = 0 := by
  rw [falsePositiveFraction_def, falsePositiveCount_def]
  have hempty : (Finset.univ.filter fun i : Fin N ↦
      majorityClassifier yTrue i = 1 ∧ yTrue i = 0) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, majorityClassifier_apply, hmaj] at hi
      exact absurd hi.1 zero_ne_one
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Zero-error-side dichotomy: either the false positive or false negative fraction of
`majorityClassifier` vanishes identically. -/
theorem falsePositiveFraction_or_falseNegativeFraction_majorityClassifier_eq_zero {N : ℕ}
    (yTrue : Fin N → ℕ) :
    falsePositiveFraction yTrue (majorityClassifier yTrue) = 0 ∨
      falseNegativeFraction yTrue (majorityClassifier yTrue) = 0 := by
  rcases majorityClass_binary yTrue with h0 | h1
  · exact Or.inl (falsePositiveFraction_majorityClassifier_of_eq_zero yTrue h0)
  · exact Or.inr (falseNegativeFraction_majorityClassifier_of_eq_one yTrue h1)

/-- `majorityClassifier` achieves at least the accuracy of any constant classifier `fun _ ↦ c`. -/
theorem correctFraction_const_le_majorityClassifier {N : ℕ} (yTrue : Fin N → ℕ)
    (hTrue : ∀ i, yTrue i = 0 ∨ yTrue i = 1) (c : ℕ) :
    correctFraction yTrue (fun _ ↦ c) ≤ correctFraction yTrue (majorityClassifier yTrue) := by
  rw [correctFraction_def, correctFraction_def, correctCount_def, correctCount_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg N)
  have h1 : (Finset.univ.filter fun i : Fin N ↦ c = yTrue i).card =
      (Finset.univ.filter fun i : Fin N ↦ yTrue i = c).card :=
    congrArg Finset.card (by ext i; simp [eq_comm])
  have h2 : (Finset.univ.filter fun i : Fin N ↦ majorityClassifier yTrue i = yTrue i).card =
      (Finset.univ.filter fun i : Fin N ↦ yTrue i = majorityClass yTrue).card :=
    congrArg Finset.card (by ext i; simp [majorityClassifier_apply, eq_comm])
  rw [h1, h2]
  rcases eq_or_ne c 0 with rfl | hc0
  · rcases majorityClass_binary yTrue with h | h <;> simp [h, (majorityClass_eq_one_iff yTrue).mp]
  · rcases eq_or_ne c 1 with rfl | hc1
    · rcases majorityClass_binary yTrue with h | h
      · simp [h, ((majorityClass_eq_zero_iff yTrue).mp h).le]
      · simp [h]
    · have hempty : (Finset.univ.filter fun i : Fin N ↦ yTrue i = c) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rcases hTrue i with h0 | h1 <;>
            [exact hc0 (hi.symm.trans h0); exact hc1 (hi.symm.trans h1)]
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _

end ClassificationDecompositionAndMajority

section ConcreteWitness

private noncomputable def witnessMilp : MilpInstance (Fin 2) (Fin 2) where
  constraintMatrix := !![2, 2; 2, 0]; rhs := ![3, 1]; cost := ![1, 3]; intVars := {0}

private noncomputable def witnessGraph : BipartiteMilpGraph (Fin 2) (Fin 2) 2 2 :=
  witnessMilp.toBipartiteGraph !![3, 2; 1, 1] !![1, 2; 3, 1]

private noncomputable def witnessGnnArch : BipartiteGnnArch 2 2 2 where
  kc := 1; kv := 1; ko := 1
  cHidden := fun _ ↦ 2; vHidden := fun _ ↦ 2; outHidden := fun _ ↦ 2

private noncomputable def witnessIdLayer2 :
    (i : Fin 2) →
      Matrix (Fin ((reluMlpSpec (layerWidths 2 2 (fun _ : Fin 1 ↦ 2))).width i.succ))
          (Fin ((reluMlpSpec (layerWidths 2 2 (fun _ : Fin 1 ↦ 2))).width i.castSucc)) ℝ ×
        (Fin ((reluMlpSpec (layerWidths 2 2 (fun _ : Fin 1 ↦ 2))).width i.succ) → ℝ)
  | ⟨0, _⟩ => ((1 : Matrix (Fin 2) (Fin 2) ℝ), 0)
  | ⟨1, _⟩ => ((1 : Matrix (Fin 2) (Fin 2) ℝ), 0)

private noncomputable def witnessOutLayer :
    (i : Fin 2) →
      Matrix (Fin ((reluMlpSpec (layerWidths 2 1 (fun _ : Fin 1 ↦ 2))).width i.succ))
          (Fin ((reluMlpSpec (layerWidths 2 1 (fun _ : Fin 1 ↦ 2))).width i.castSucc)) ℝ ×
        (Fin ((reluMlpSpec (layerWidths 2 1 (fun _ : Fin 1 ↦ 2))).width i.succ) → ℝ)
  | ⟨0, _⟩ => ((1 : Matrix (Fin 2) (Fin 2) ℝ), 0)
  | ⟨1, _⟩ => ((!![1 / 9, 1 / 9] : Matrix (Fin 1) (Fin 2) ℝ), 0)

private noncomputable def witnessGnnParams : BipartiteGnnParams witnessGnnArch where
  cEmbParams := witnessIdLayer2; vEmbParams := witnessIdLayer2
  w11 := 1; w12 := 1; w21 := 1; w22 := 1; outParams := witnessOutLayer

private noncomputable def witnessTree0 : BbTree := BbTree.openNode (3 / 2) (3 / 2)
private noncomputable def witnessTree1 : BbTree :=
  BbTree.branchNode (3 / 2) (3 / 2) (BbTree.openNode (5 / 2) (5 / 2)) (BbTree.openNode 2 2)
private noncomputable def witnessTree2 : BbTree :=
  BbTree.branchNode (3 / 2) (3 / 2) (BbTree.leafNode (5 / 2) (5 / 2))
    (BbTree.branchNode 2 2 (BbTree.openNode 2 2)
      (BbTree.branchNode 3 3 (BbTree.openNode 3 3) (BbTree.openNode 4 4)))
private noncomputable def witnessWindow : Fin 3 → BbTree :=
  ![witnessTree0, witnessTree1, witnessTree2]

private def witnessLowerBox : List Bool → Fin 2 → Option ℚ
  | [true], j => if j = 0 then some 2 else none
  | [true, false], j => if j = 0 then some 2 else none
  | [true, true], j => if j = 0 then some 3 else none
  | [true, true, false], j => if j = 0 then some 3 else none
  | [true, true, true], j => if j = 0 then some 4 else none
  | _, _ => none

private def witnessUpperBox : List Bool → Fin 2 → Option ℚ
  | [false], j => if j = 0 then some 1 else none
  | [true, false], j => if j = 0 then some 2 else none
  | [true, true, false], j => if j = 0 then some 3 else none
  | _, _ => none

private lemma witnessMilp_objective (x : Fin 2 → ℝ) :
    witnessMilp.objective x = x 0 + 3 * x 1 := by
  rw [MilpInstance.objective_apply, Fin.sum_univ_two]
  have hc0 : (witnessMilp.cost 0 : ℝ) = 1 := by norm_num [witnessMilp]
  have hc1 : (witnessMilp.cost 1 : ℝ) = 3 := by norm_num [witnessMilp]
  rw [hc0, hc1]; ring

private lemma witnessMilp_isLpFeasible_iff (x : Fin 2 → ℝ) :
    witnessMilp.IsLpFeasible x ↔
      3 ≤ 2 * x 0 + 2 * x 1 ∧ 1 ≤ 2 * x 0 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  have hm0 : (witnessMilp.realMatrix *ᵥ x) 0 = 2 * x 0 + 2 * x 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, MilpInstance.realMatrix_apply,
      MilpInstance.realMatrix_apply]; norm_num [witnessMilp]
  have hm1 : (witnessMilp.realMatrix *ᵥ x) 1 = 2 * x 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, MilpInstance.realMatrix_apply,
      MilpInstance.realMatrix_apply]; norm_num [witnessMilp]
  rw [MilpInstance.isLpFeasible_iff]
  constructor
  · rintro ⟨hA, hx⟩
    have h0 := hA 0; have h1 := hA 1
    rw [MilpInstance.realRhs_apply, hm0] at h0; rw [MilpInstance.realRhs_apply, hm1] at h1
    norm_num [witnessMilp] at h0 h1; exact ⟨h0, h1, hx 0, hx 1⟩
  · rintro ⟨h0, h1, hx0, hx1⟩
    refine ⟨fun i ↦ ?_, fun j ↦ by fin_cases j <;> assumption⟩
    fin_cases i
    · change (witnessMilp.rhs 0 : ℝ) ≤ (witnessMilp.realMatrix *ᵥ x) 0
      rw [hm0]; norm_num [witnessMilp]; linarith
    · change (witnessMilp.rhs 1 : ℝ) ≤ (witnessMilp.realMatrix *ᵥ x) 1
      rw [hm1]; norm_num [witnessMilp]; linarith

private lemma witnessMilp_isLpOptimal : witnessMilp.IsLpOptimal ![3 / 2, 0] := by
  rw [MilpInstance.isLpOptimal_iff]
  refine ⟨(witnessMilp_isLpFeasible_iff ![3 / 2, 0]).mpr (by norm_num), fun x' hx' ↦ ?_⟩
  obtain ⟨h0, _, _, hx1⟩ := (witnessMilp_isLpFeasible_iff x').mp hx'
  rw [witnessMilp_objective, witnessMilp_objective]; norm_num; linarith

private lemma witnessMilp_isMilpOptimal : witnessMilp.IsMilpOptimal ![2, 0] := by
  rw [MilpInstance.isMilpOptimal_iff]
  refine ⟨?_, fun x' hx' ↦ ?_⟩
  · rw [MilpInstance.isMilpFeasible_iff]
    refine ⟨(witnessMilp_isLpFeasible_iff ![2, 0]).mpr (by norm_num), fun j hj ↦ ?_⟩
    have hj0 : j = 0 := by simpa [witnessMilp] using hj
    subst hj0; exact ⟨2, by norm_num⟩
  · rw [MilpInstance.isMilpFeasible_iff] at hx'
    obtain ⟨h0, h1, _, hx1⟩ := (witnessMilp_isLpFeasible_iff x').mp hx'.1
    obtain ⟨z, hz⟩ := hx'.2 0 (by simp [witnessMilp])
    have hz1 : (1 : ℝ) ≤ 2 * (z : ℝ) := by rw [hz]; exact h1
    have hz_ge : 1 ≤ z := by
      by_contra hlt; have : (z : ℝ) ≤ 0 := by exact_mod_cast show z ≤ 0 by omega
      linarith
    rw [witnessMilp_objective, witnessMilp_objective]; norm_num
    rcases eq_or_lt_of_le hz_ge with rfl | hz2
    · have hx0 : x' 0 = 1 := by rw [← hz]; norm_num
      linarith
    · have hx0 : (2 : ℝ) ≤ x' 0 := by rw [← hz]; exact_mod_cast show (2 : ℤ) ≤ z by omega
      linarith

private lemma evalReluMlp_id2 (x : Fin 2 → ℝ) (hx : ∀ j, 0 ≤ x j) :
    evalReluMlp 2 2 (fun _ : Fin 1 ↦ 2) witnessIdLayer2 x = x := by
  rw [evalReluMlp_def]
  let S := reluMlpSpec (layerWidths 2 2 (fun _ : Fin 1 ↦ 2))
  have heval0 := TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero S witnessIdLayer2 x
  have heval1 := TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ S witnessIdLayer2 x 0
  have hreal := TauCeti.Neuromanifold.MLPSpec.realize_succ S witnessIdLayer2 x
  have hact : S.layerActivation 0 = Real.relu := by
    simpa [S, reluMlpSpec_activation] using
      TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc S 0
  have hmv0 : (witnessIdLayer2 0).1 *ᵥ (S.evalPrefix witnessIdLayer2 x (Fin.castSucc 0)) = x :=
    (congrArg ((witnessIdLayer2 0).1 *ᵥ ·) heval0).trans (Matrix.one_mulVec x)
  have h1 : S.evalPrefix witnessIdLayer2 x (Fin.last 1).castSucc = x := by
    ext k; change S.evalPrefix witnessIdLayer2 x (0 : Fin 2).succ k = x k
    rw [heval1, hact, hmv0]
    change Real.relu (x (k.cast rfl) + (0 : Fin 2 → ℝ) (k.cast rfl)) = x k
    rw [Pi.zero_apply, add_zero]; exact Real.relu_of_nonneg (hx _)
  ext j; rw [hreal]
  have hmv1 := (congrArg ((witnessIdLayer2 (Fin.last 1)).1 *ᵥ ·) h1).trans (Matrix.one_mulVec x)
  rw [Pi.add_apply, hmv1]; change x j + (0 : Fin 2 → ℝ) j = x j; rw [Pi.zero_apply, add_zero]

private lemma evalReluMlp_out2 (x : Fin 2 → ℝ) (hx : ∀ j, 0 ≤ x j) :
    evalReluMlp 2 1 (fun _ : Fin 1 ↦ 2) witnessOutLayer x 0 = (x 0 + x 1) / 9 := by
  rw [evalReluMlp_def]
  let S := reluMlpSpec (layerWidths 2 1 (fun _ : Fin 1 ↦ 2))
  have heval0 := TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero S witnessOutLayer x
  have heval1 := TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ S witnessOutLayer x 0
  have hreal := TauCeti.Neuromanifold.MLPSpec.realize_succ S witnessOutLayer x
  have hact : S.layerActivation 0 = Real.relu := by
    simpa [S, reluMlpSpec_activation] using
      TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc S 0
  have hmv0 : (witnessOutLayer 0).1 *ᵥ (S.evalPrefix witnessOutLayer x (Fin.castSucc 0)) = x :=
    (congrArg ((witnessOutLayer 0).1 *ᵥ ·) heval0).trans (Matrix.one_mulVec x)
  have h1 : S.evalPrefix witnessOutLayer x (Fin.last 1).castSucc = x := by
    ext k; change S.evalPrefix witnessOutLayer x (0 : Fin 2).succ k = x k
    rw [heval1, hact, hmv0]
    change Real.relu (x (k.cast rfl) + (0 : Fin 2 → ℝ) (k.cast rfl)) = x k
    rw [Pi.zero_apply, add_zero]; exact Real.relu_of_nonneg (hx _)
  change (S.realize witnessOutLayer x)
    ((0 : Fin 1).cast (layerWidths_last 2 1 (fun _ : Fin 1 ↦ 2)).symm) = (x 0 + x 1) / 9
  rw [hreal]
  have hmv1 : (witnessOutLayer (Fin.last 1)).1 *ᵥ
      (S.evalPrefix witnessOutLayer x (Fin.last 1).castSucc) =
      (!![1 / 9, 1 / 9] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x :=
    congrArg ((witnessOutLayer (Fin.last 1)).1 *ᵥ ·) h1
  rw [Pi.add_apply, hmv1]
  change ((!![1 / 9, 1 / 9] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x + (0 : Fin 1 → ℝ)) 0 =
    (x 0 + x 1) / 9
  rw [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma witnessGnnParams_gnnEval_witnessGraph :
    witnessGnnParams.gnnEval witnessGraph = 2 := by
  have hadj00 : witnessGraph.adjMatrix 0 0 = 1 := by
    rw [witnessGraph, MilpInstance.toBipartiteGraph_def]
    exact (bipartiteAdjacency_eq_one_iff witnessMilp 0 0).mpr (by norm_num [witnessMilp])
  have hadj01 : witnessGraph.adjMatrix 0 1 = 1 := by
    rw [witnessGraph, MilpInstance.toBipartiteGraph_def]
    exact (bipartiteAdjacency_eq_one_iff witnessMilp 0 1).mpr (by norm_num [witnessMilp])
  have hadj10 : witnessGraph.adjMatrix 1 0 = 1 := by
    rw [witnessGraph, MilpInstance.toBipartiteGraph_def]
    exact (bipartiteAdjacency_eq_one_iff witnessMilp 1 0).mpr (by norm_num [witnessMilp])
  have hadj11 : witnessGraph.adjMatrix 1 1 = 0 := by
    rw [witnessGraph, MilpInstance.toBipartiteGraph_def]
    exact (bipartiteAdjacency_eq_zero_iff witnessMilp 1 1).mpr (by norm_num [witnessMilp])
  have hc0 : witnessGnnParams.embedConstraints witnessGraph 0 = ![3, 2] := by
    rw [BipartiteGnnParams.embedConstraints_def]; exact evalReluMlp_id2 _ fun k ↦ by
      fin_cases k <;> norm_num [witnessGraph, MilpInstance.toBipartiteGraph_def]
  have hc1 : witnessGnnParams.embedConstraints witnessGraph 1 = ![1, 1] := by
    rw [BipartiteGnnParams.embedConstraints_def]; exact evalReluMlp_id2 _ fun k ↦ by
      fin_cases k <;> norm_num [witnessGraph, MilpInstance.toBipartiteGraph_def]
  have hv0 : witnessGnnParams.embedVars witnessGraph 0 = ![1, 2] := by
    rw [BipartiteGnnParams.embedVars_def]; exact evalReluMlp_id2 _ fun k ↦ by
      fin_cases k <;> norm_num [witnessGraph, MilpInstance.toBipartiteGraph_def]
  have hv1 : witnessGnnParams.embedVars witnessGraph 1 = ![3, 1] := by
    rw [BipartiteGnnParams.embedVars_def]; exact evalReluMlp_id2 _ fun k ↦ by
      fin_cases k <;> norm_num [witnessGraph, MilpInstance.toBipartiteGraph_def]
  have hf0 : witnessGnnParams.firstHalfConv witnessGraph 0 = ![7, 5] := by
    rw [BipartiteGnnParams.firstHalfConv_def, Fin.sum_univ_two, hadj00, hadj01, hc0, hv0, hv1]
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![3, 2] +
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((1 : ℝ) • ![1, 2] + (1 : ℝ) • ![3, 1]) = ![7, 5]
    rw [Matrix.one_mulVec, Matrix.one_mulVec, one_smul, one_smul]; ext k; fin_cases k <;> norm_num
  have hf1 : witnessGnnParams.firstHalfConv witnessGraph 1 = ![2, 3] := by
    rw [BipartiteGnnParams.firstHalfConv_def, Fin.sum_univ_two, hadj10, hadj11, hc1, hv0, hv1]
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1] +
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((1 : ℝ) • ![1, 2] + (0 : ℝ) • ![3, 1]) = ![2, 3]
    rw [Matrix.one_mulVec, Matrix.one_mulVec, one_smul, zero_smul, add_zero]
    ext k; fin_cases k <;> norm_num
  have hs0 : witnessGnnParams.secondHalfConv witnessGraph 0 = ![10, 10] := by
    rw [BipartiteGnnParams.secondHalfConv_def, Fin.sum_univ_two, hadj00, hadj10, hv0, hf0, hf1]
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 2] +
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((1 : ℝ) • ![7, 5] + (1 : ℝ) • ![2, 3]) = ![10, 10]
    rw [Matrix.one_mulVec, Matrix.one_mulVec, one_smul, one_smul]; ext k; fin_cases k <;> norm_num
  have hs1 : witnessGnnParams.secondHalfConv witnessGraph 1 = ![10, 6] := by
    rw [BipartiteGnnParams.secondHalfConv_def, Fin.sum_univ_two, hadj01, hadj11, hv1, hf0, hf1]
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![3, 1] +
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((1 : ℝ) • ![7, 5] + (0 : ℝ) • ![2, 3]) = ![10, 6]
    rw [Matrix.one_mulVec, Matrix.one_mulVec, one_smul, zero_smul, add_zero]
    ext k; fin_cases k <;> norm_num
  have ho0 : witnessGnnParams.gnnNodeOutputs witnessGraph 0 = 20 / 9 := by
    rw [BipartiteGnnParams.gnnNodeOutputs_def, hs0]
    exact (evalReluMlp_out2 _ fun k ↦ by fin_cases k <;> norm_num).trans (by norm_num)
  have ho1 : witnessGnnParams.gnnNodeOutputs witnessGraph 1 = 16 / 9 := by
    rw [BipartiteGnnParams.gnnNodeOutputs_def, hs1]
    exact (evalReluMlp_out2 _ fun k ↦ by fin_cases k <;> norm_num).trans (by norm_num)
  rw [BipartiteGnnParams.gnnEval_eq_div, Fin.sum_univ_two, ho0, ho1, Fintype.card_fin]; norm_num

private lemma witnessTree2_isSoundBbSnapshot :
    IsSoundBbSnapshot witnessMilp witnessTree2 witnessLowerBox witnessUpperBox (some ![2, 0]) := by
  rw [isSoundBbSnapshot_def]
  refine ⟨fun j ↦ ⟨rfl, rfl⟩, fun xBar hxBar ↦ ?_, fun v hv x hx ↦ ?_, fun v hv x hx ↦ ?_,
    fun v hv x hx ↦ ?_⟩
  · obtain rfl := Option.some.inj hxBar.symm; exact witnessMilp_isMilpOptimal.isMilpFeasible
  · have hset : witnessTree2.innerNodes = {[], [true], [true, true]} := by decide
    rw [hset] at hv; rw [MilpInstance.mem_nodeMilpFeasibleSet_iff] at hx
    obtain ⟨z, hz⟩ := hx.1.2 0 (by simp [witnessMilp])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rcases le_or_gt z 1 with h | h
      · left; exact ⟨hx.1, hx.2.1, fun j ↦ match j with
          | 0 => (by change x 0 ≤ ((1 : ℚ) : ℝ); rw [← hz]; exact_mod_cast h) | 1 => trivial⟩
      · right; exact ⟨hx.1, fun j ↦ match j with
          | 0 => (by change ((2 : ℚ) : ℝ) ≤ x 0; rw [← hz]
                     exact_mod_cast show (2 : ℤ) ≤ z by omega) | 1 => trivial, hx.2.2⟩
    · rcases le_or_gt z 2 with h | h
      · left; exact ⟨hx.1, hx.2.1, fun j ↦ match j with
          | 0 => (by change x 0 ≤ ((2 : ℚ) : ℝ); rw [← hz]; exact_mod_cast h) | 1 => trivial⟩
      · right; exact ⟨hx.1, fun j ↦ match j with
          | 0 => (by change ((3 : ℚ) : ℝ) ≤ x 0; rw [← hz]
                     exact_mod_cast show (3 : ℤ) ≤ z by omega) | 1 => trivial, hx.2.2⟩
    · rcases le_or_gt z 3 with h | h
      · left; exact ⟨hx.1, hx.2.1, fun j ↦ match j with
          | 0 => (by change x 0 ≤ ((3 : ℚ) : ℝ); rw [← hz]; exact_mod_cast h) | 1 => trivial⟩
      · right; exact ⟨hx.1, fun j ↦ match j with
          | 0 => (by change ((4 : ℚ) : ℝ) ≤ x 0; rw [← hz]
                     exact_mod_cast show (4 : ℤ) ≤ z by omega) | 1 => trivial, hx.2.2⟩
  · have hnodes : witnessTree2.nodes = {[], [false], [true], [true, false], [true, true],
        [true, true, false], [true, true, true]} := by decide
    rw [hnodes] at hv; rw [MilpInstance.mem_nodeLpFeasibleSet_iff] at hx
    obtain ⟨h0, _, _, hx1⟩ := (witnessMilp_isLpFeasible_iff x).mp hx.1
    rw [witnessMilp_objective]; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show witnessTree2.lpBoundAt [] = 3 / 2 from rfl]; linarith
    · have hub : x 0 ≤ ((1 : ℚ) : ℝ) := hx.2.2 0; norm_num at hub
      rw [show witnessTree2.lpBoundAt [false] = 5 / 2 from rfl]; linarith
    · have hlb : ((2 : ℚ) : ℝ) ≤ x 0 := hx.2.1 0; norm_num at hlb
      rw [show witnessTree2.lpBoundAt [true] = 2 from rfl]; linarith
    · have hlb : ((2 : ℚ) : ℝ) ≤ x 0 := hx.2.1 0; norm_num at hlb
      rw [show witnessTree2.lpBoundAt [true, false] = 2 from rfl]; linarith
    · have hlb : ((3 : ℚ) : ℝ) ≤ x 0 := hx.2.1 0; norm_num at hlb
      rw [show witnessTree2.lpBoundAt [true, true] = 3 from rfl]; linarith
    · have hlb : ((3 : ℚ) : ℝ) ≤ x 0 := hx.2.1 0; norm_num at hlb
      rw [show witnessTree2.lpBoundAt [true, true, false] = 3 from rfl]; linarith
    · have hlb : ((4 : ℚ) : ℝ) ≤ x 0 := hx.2.1 0; norm_num at hlb
      rw [show witnessTree2.lpBoundAt [true, true, true] = 4 from rfl]; linarith
  · have hleaf : witnessTree2.leafNodes = {[false]} := by decide
    rw [hleaf, Finset.mem_singleton] at hv; subst hv
    rw [MilpInstance.mem_nodeMilpFeasibleSet_iff] at hx
    obtain ⟨h0, _, _, hx1⟩ := (witnessMilp_isLpFeasible_iff x).mp hx.1.to_isLpFeasible
    have hub : x 0 ≤ ((1 : ℚ) : ℝ) := hx.2.2 0; norm_num at hub
    refine ⟨![2, 0], rfl, ?_⟩; rw [witnessMilp_objective, witnessMilp_objective]; norm_num; linarith

private lemma witnessTree2_openNodes_eq :
    witnessTree2.openNodes = {[true, false], [true, true, false], [true, true, true]} := by decide

private lemma witnessTree2_openLowerBound : witnessTree2.openLowerBound = 2 := by
  have hne : witnessTree2.openNodes.Nonempty := by rw [witnessTree2_openNodes_eq]; simp
  have hmem : [true, false] ∈ witnessTree2.openNodes := by rw [witnessTree2_openNodes_eq]; simp
  rw [BbTree.openLowerBound_eq_inf' hne]
  refine le_antisymm (Finset.inf'_le witnessTree2.lpBoundAt hmem)
    ((Finset.le_inf'_iff hne witnessTree2.lpBoundAt).mpr fun v hv ↦ ?_)
  rw [witnessTree2_openNodes_eq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> norm_num [witnessTree2]

private lemma witnessTree2_openNodeMedian : witnessTree2.openNodeMedian = 3 := by
  let openFn : Fin 3 → List Bool := ![[true, false], [true, true, false], [true, true, true]]
  have hop : ∀ k : Fin 3, openFn k ∈ witnessTree2.openNodes := fun k ↦ by
    rw [witnessTree2_openNodes_eq]; fin_cases k <;> simp [openFn]
  let e : Fin 3 ≃ witnessTree2.openNodes :=
    { toFun := fun k ↦ ⟨openFn k, hop k⟩
      invFun := fun v ↦
        if v.1 = [true, false] then 0 else if v.1 = [true, true, false] then 1 else 2
      left_inv := fun k ↦ by fin_cases k <;> simp [openFn]
      right_inv := fun ⟨v, hv⟩ ↦ by
        rw [witnessTree2_openNodes_eq] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [openFn] }
  rw [BbTree.openNodeMedian_def, finsetMedian_eq_centralSampleMedian_equiv e]
  have hvec : (fun k : Fin 3 ↦ witnessTree2.lpBoundAt (e k).1) = ![2, 3, 4] := by
    ext k; fin_cases k <;> rfl
  rw [hvec, ProbabilityTheory.centralSampleMedian_two_mul_add_one 1 ![2, 3, 4]]
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff]
    refine lt_of_lt_of_le (show ((1 : Fin 3) : ℕ) < ({0, 1} : Finset (Fin 3)).card by decide)
      (Finset.card_le_card fun l hl ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hl with rfl | rfl <;> norm_num
  · refine not_lt.mp fun hlt ↦ ?_; rw [TauCeti.orderStatistic_lt_iff] at hlt
    refine absurd hlt <| not_lt.mpr <|
      (Finset.card_le_card (t := ({0} : Finset (Fin 3))) fun l hl ↦ ?_).trans (by decide)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    fin_cases l
    · simp
    · norm_num at hl
    · norm_num at hl

/-- Concrete non-degenerate end-to-end witness connecting an actual mixed-integer program `P`,
its sparse bipartite graph `G`, a two-half-convolution GNN `net` with hidden ReLU layers, a sound
Branch-and-Bound snapshot `(T, lowerBox, upperBox, incumbent)` with `0 < ω < 1`, the open-node
trend `τ`, the static classifier `C^{GNN}`, and the dynamic logistic classifier `C^D`. -/
theorem exists_concrete_milp_gnn_dynamic_witness :
    ∃ (P : MilpInstance (Fin 2) (Fin 2)) (G : BipartiteMilpGraph (Fin 2) (Fin 2) 2 2)
      (arch : BipartiteGnnArch 2 2 2) (net : BipartiteGnnParams arch)
      (T : BbTree) (windowTrees : Fin 3 → BbTree)
      (lowerBox upperBox : List Bool → Fin 2 → Option ℚ)
      (weights : Fin 5 → ℝ) (bias : ℝ),
      P.IsLpOptimal ![3 / 2, 0] ∧ P.rootLpVal = 3 / 2 ∧
      P.IsMilpOptimal ![2, 0] ∧ P.optVal = 2 ∧ P.rootLpVal < P.optVal ∧
      (P.bipartiteAdjacency 0 0 = 1 ∧ P.bipartiteAdjacency 1 1 = 0) ∧
      IsSoundBbSnapshot P T lowerBox upperBox (some ![2, 0]) ∧
      net.gnnEval G = 2 ∧ gnnGraphClassifier net G 0 2 = 0 ∧
      gnnGraphClassifier net G (1 / 10) 2 = 1 ∧ gnnGraphClassifier net G (1 / 10) (5 / 2) = 0 ∧
      T.treeWeight = 1 / 2 ∧ T.openLowerBound = 2 ∧ T.openNodeMedian = 3 ∧
      treeScipGap T (some 2) (1 / 1000) = 0 ∧ treeMedianGap T 2 (5 / 2) (3 / 2) = 1 ∧
      treeOpenNodeTrend 2 windowTrees = 1 ∧
      dynamicClassifier weights bias
        (DynamicFeatures.ofState 2 windowTrees T (some 2) (5 / 2) (3 / 2)
          (net.gnnEval G) (1 / 1000)) = 1 := by
  let weights : Fin 5 → ℝ := ![-2, 1, -1, -1, 1]
  let bias : ℝ := 1
  refine ⟨witnessMilp, witnessGraph, witnessGnnArch, witnessGnnParams, witnessTree2,
    witnessWindow, witnessLowerBox, witnessUpperBox, weights, bias, ?_⟩
  have hLpVal : witnessMilp.rootLpVal = 3 / 2 := by
    rw [← witnessMilp_isLpOptimal.objective_eq_rootLpVal, witnessMilp_objective]; norm_num
  have hOptVal : witnessMilp.optVal = 2 := by
    rw [← witnessMilp_isMilpOptimal.objective_eq_optVal, witnessMilp_objective]; norm_num
  have hAdj00 : witnessMilp.bipartiteAdjacency 0 0 = 1 :=
    (bipartiteAdjacency_eq_one_iff witnessMilp 0 0).mpr (by norm_num [witnessMilp])
  have hAdj11 : witnessMilp.bipartiteAdjacency 1 1 = 0 :=
    (bipartiteAdjacency_eq_zero_iff witnessMilp 1 1).mpr (by norm_num [witnessMilp])
  have hgnn0 : gnnGraphClassifier witnessGnnParams witnessGraph 0 2 = 0 := by
    rw [gnnGraphClassifier_def, witnessGnnParams_gnnEval_witnessGraph, gnnClassifier_eq_zero_iff]
    norm_num
  have hgnn1 : gnnGraphClassifier witnessGnnParams witnessGraph (1 / 10) 2 = 1 := by
    rw [gnnGraphClassifier_def, witnessGnnParams_gnnEval_witnessGraph, gnnClassifier_eq_one_iff]
    norm_num
  have hgnn2 : gnnGraphClassifier witnessGnnParams witnessGraph (1 / 10) (5 / 2) = 0 := by
    rw [gnnGraphClassifier_def, witnessGnnParams_gnnEval_witnessGraph, gnnClassifier_eq_zero_iff]
    norm_num
  have htw : witnessTree2.treeWeight = 1 / 2 := by
    rw [BbTree.treeWeight_def, show witnessTree2.leafNodes = {[false]} by decide,
      Finset.sum_singleton, nodeDepth_def]; norm_num
  have hgap : treeScipGap witnessTree2 (some 2) (1 / 1000) = 0 :=
    (treeScipGap_some_eq_zero_iff witnessTree2 2 (by norm_num)).mpr witnessTree2_openLowerBound.symm
  have hmedgap : treeMedianGap witnessTree2 2 (5 / 2) (3 / 2) = 1 := by
    rw [treeMedianGap_def, witnessTree2_openNodeMedian, medianGap_def]; norm_num
  have htrend : treeOpenNodeTrend 2 witnessWindow = 1 := by
    refine treeOpenNodeTrend_linear (by norm_num) witnessWindow 1 1 fun k ↦ ?_
    fin_cases k
    · have h0 : witnessTree0.openNodes = {[]} := by decide
      norm_num [witnessWindow, h0]
    · have h1 : witnessTree1.openNodes = {[false], [true]} := by decide
      have hc : ({[false], [true]} : Finset (List Bool)).card = 2 := by decide
      norm_num [witnessWindow, h1, hc]
    · have h2 := witnessTree2_openNodes_eq
      have hc : ({[true, false], [true, true, false], [true, true, true]} :
          Finset (List Bool)).card = 3 := by decide
      norm_num [witnessWindow, h2, hc]
  have hpr : gnnPredictionRatio (witnessGnnParams.gnnEval witnessGraph) 2 = 1 := by
    rw [gnnPredictionRatio_def, witnessGnnParams_gnnEval_witnessGraph]; norm_num
  have hdyn : dynamicClassifier weights bias
      (DynamicFeatures.ofState 2 witnessWindow witnessTree2 (some 2) (5 / 2) (3 / 2)
        (witnessGnnParams.gnnEval witnessGraph) (1 / 1000)) = 1 := by
    rw [dynamicClassifier_eq_one_iff, DynamicFeatures.ofState_def, dotProduct, Fin.sum_univ_five]
    simp only [DynamicFeatures.toVec_zero, DynamicFeatures.toVec_one, DynamicFeatures.toVec_two,
      DynamicFeatures.toVec_three, DynamicFeatures.toVec_four, Option.getD_some]
    rw [hgap, htw, hmedgap, htrend, hpr]; norm_num [weights, bias]
  exact ⟨witnessMilp_isLpOptimal, hLpVal, witnessMilp_isMilpOptimal, hOptVal, by linarith,
    ⟨hAdj00, hAdj11⟩, witnessTree2_isSoundBbSnapshot, witnessGnnParams_gnnEval_witnessGraph,
    hgnn0, hgnn1, hgnn2, htw, witnessTree2_openLowerBound, witnessTree2_openNodeMedian,
    hgap, hmedgap, htrend, hdyn⟩

end ConcreteWitness

end Papers.arxiv_2411_18321
