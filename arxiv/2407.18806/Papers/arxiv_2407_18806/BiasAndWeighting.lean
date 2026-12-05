module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alix Jeannerot, Malcolm Egan, and Jean-Marie Gorce, "Exploiting Device Heterogeneity in Grant-Free
Random Access: A Data-Driven Approach", arXiv:2407.18806 (v1), https://arxiv.org/abs/2407.18806v1
(IEEE Transactions on Vehicular Technology, 2024, DOI: 10.1109/TVT.2024.3396825). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2407_18806/README.md. -/

public import Papers.arxiv_2407_18806.Gradient

/-!
# Gradient Bias Under Identification Errors, Importance Weighting, and Clipped SGA

This file formalizes Section IV.A, Section IV.B, Section IV.C (Algorithm 3 and Eq. (16)–(17)), and
Section IV.D (Algorithm 4) of Alix Jeannerot, Malcolm Egan, and Jean-Marie Gorce,
*"Exploiting Device Heterogeneity in Grant-Free Random Access: A Data-Driven Approach"*
(`arXiv:2407.18806v1`).

Specifically, we formalize:

* **Section IV.A — Example 1 (`\label{exmp:userdetection_errors}` and Fig. 1)**: The 3-device,
  2-slot heterogeneous network with true activation probabilities
  $\mathbf{p} = [0.3, 0.4, 0.9]$, misidentified distribution $\hat{\mathbf{p}} = [0.9, 0.4, 0.3]$,
  mixture observed distribution $\mathbf{p}' = (1 - \epsilon)\mathbf{p} + \epsilon\hat{\mathbf{p}}$,
  global optimality of the true optimal allocation $\mathbf{A}^*$ ($T^N = 0.85$) and the
  misidentified optimal allocation $\hat{\mathbf{A}}^*$ ($T^N = 0.55$), standard slotted ALOHA
  throughput ($T^N = 931/1600 = 0.581875$), and proofs of both quantitative claims of Example 1:
  optimizing under $\hat{\mathbf{p}}$ yields strictly lower throughput than slotted ALOHA
  ($0.55 < 0.581875$) and reduces throughput by over $35\%$ ($6/17 \approx 35.29\%$).
* **Section IV.B — Kushner–Yin biased SGA decomposition (Eq. (13)–(15))**: Decomposition of the
  projected SGA update under noisy activity samples $\hat{\mathbf{X}}^{t+1} \sim \hat{P}$ into the
  true expected gradient $\mathbb{E}_{\mathbf{X} \sim P}[g(\mathbf{A}^t; \mathbf{X})]$, gradient
  bias $\beta^{t+1}$, zero-mean martingale-difference noise $\partial \mathbf{M}^{t+1}$, and
  minimum-norm projection reflection $\mathbf{Z}^{t+1}$, together with a proof that the gradient
  bias is strictly nonzero in Example 1.
* **Section IV.C — Importance weighting and Algorithm 3**: Importance weight
  $w(\mathbf{x}) = P(\mathbf{x}) / \hat{P}(\mathbf{x})$ with the $\frac{0}{0} = 0$ convention,
  the finiteness condition $w(\mathbf{x}) < \infty$, the exact importance-sampling unbiasedness
  identity $\mathbb{E}_{\hat{\mathbf{X}} \sim \hat{P}}[w(\hat{\mathbf{X}})
  g(\mathbf{A}; \hat{\mathbf{X}})] = \nabla_{\mathbf{A}} T(\mathbf{A}; P)$
  (`\eqref{eq:IS_identity}`), and the importance-weighted projected SGA update and trajectory
  (Algorithm 3).
* **Section IV.D — Perturbed target distribution, clipped importance weights, and Algorithm 4**:
  Clipped perturbed
  prior $\tilde{\mathbf{p}} = \mathrm{clip}_{[0,1]}(\mathbf{p} + \bm{\eta})$, clipped importance
  weights $\tilde{w}_\kappa(\mathbf{x}) = \min(\kappa, \tilde{w}(\mathbf{x}))$, the clipped
  importance-weighted projected SGA algorithm (Algorithm 4), and its uniform step-size stability
  bound $\|\mathbf{A}^{t+1} - \mathbf{A}^t\| \le |\gamma^{t+1}| \kappa^t \|g(\mathbf{A}^t;
  \hat{\mathbf{X}}^{t+1})\|$.

## Main declarations

* `Papers.arxiv_2407_18806.example1TrueProb`, `Papers.arxiv_2407_18806.example1ErrProb`,
  `Papers.arxiv_2407_18806.example1ObsDist`: True, misidentified, and $\epsilon$-mixture activity
  distributions of Example 1.
* `Papers.arxiv_2407_18806.example1TrueOptAlloc`, `Papers.arxiv_2407_18806.example1ErrOptAlloc`,
  `Papers.arxiv_2407_18806.example1TrueOptAlloc_isGlobalMax`,
  `Papers.arxiv_2407_18806.example1ErrOptAlloc_isGlobalMax`: Global maximizers of expected
  throughput under $\mathbf{p}$ and $\hat{\mathbf{p}}$ in Example 1.
* `Papers.arxiv_2407_18806.example1_errOpt_lt_aloha`,
  `Papers.arxiv_2407_18806.example1_relative_degradation_gt_35_percent`: Formal proofs of the two
  headline performance degradation claims of Example 1 and Fig. 1.
* `Papers.arxiv_2407_18806.sgaProjReflection`,
  `Papers.arxiv_2407_18806.norm_smul_sgaProjReflection_le`,
  `Papers.arxiv_2407_18806.gradBiasDist`,
  `Papers.arxiv_2407_18806.gradBias`, `Papers.arxiv_2407_18806.unweightedNoiseIncrementDist`,
  `Papers.arxiv_2407_18806.sgaUnweightedStep_eq_biased_decomp`: Biased SGA Kushner–Yin
  decomposition (Section IV.B, Eq. (13)–(15)) and minimum-norm property of $\gamma \mathbf{Z}$.
* `Papers.arxiv_2407_18806.importanceWeightDist`, `Papers.arxiv_2407_18806.importanceWeight`,
  `Papers.arxiv_2407_18806.IsFiniteImportanceWeightDist`,
  `Papers.arxiv_2407_18806.IsFiniteImportanceWeight`,
  `Papers.arxiv_2407_18806.weightedGradEstDist`, `Papers.arxiv_2407_18806.weightedGradEst`:
  Importance weight `\eqref{eq:weight}` and weighted gradient estimator.
* `Papers.arxiv_2407_18806.expected_weightedGradEstDist_eq_expectedGradientDist`,
  `Papers.arxiv_2407_18806.expected_weightedGradEst_eq_expectedGradient`: Importance-sampling
  unbiasedness identity `\eqref{eq:IS_identity}`.
* `Papers.arxiv_2407_18806.sgaWeightedStepDist`, `Papers.arxiv_2407_18806.sgaWeightedStep`,
  `Papers.arxiv_2407_18806.sgaWeightedIterDist`, `Papers.arxiv_2407_18806.sgaWeightedIter`:
  Algorithm 3.
* `Papers.arxiv_2407_18806.perturbedActivityProb`,
  `Papers.arxiv_2407_18806.clippedImportanceWeightDist`,
  `Papers.arxiv_2407_18806.clippedImportanceWeight`,
  `Papers.arxiv_2407_18806.sgaClippedStepDist`, `Papers.arxiv_2407_18806.sgaClippedStep`,
  `Papers.arxiv_2407_18806.sgaClippedIterDist`, `Papers.arxiv_2407_18806.sgaClippedIter`,
  `Papers.arxiv_2407_18806.norm_sgaClippedStepDist_sub_le`: Clipped importance-weighted SGA
  (Algorithm 4) and step stability bound.

## Source correspondence

* Section IV.A, Example 1 (`\label{exmp:userdetection_errors}`, Fig. 1, lines 308–322):
  `Papers.arxiv_2407_18806.example1TrueProb`, `Papers.arxiv_2407_18806.example1ErrProb`,
  `Papers.arxiv_2407_18806.example1ObsDist`, `Papers.arxiv_2407_18806.example1TrueOptAlloc`,
  `Papers.arxiv_2407_18806.example1ErrOptAlloc`,
  `Papers.arxiv_2407_18806.example1TrueOptAlloc_isGlobalMax`,
  `Papers.arxiv_2407_18806.example1ErrOptAlloc_isGlobalMax`,
  `Papers.arxiv_2407_18806.example1_errOpt_lt_aloha`,
  `Papers.arxiv_2407_18806.example1_relative_degradation_gt_35_percent`
* Section IV.B, Eq. (13)–(15) (lines 326–344):
  `Papers.arxiv_2407_18806.sgaProjReflection`,
  `Papers.arxiv_2407_18806.norm_smul_sgaProjReflection_le`,
  `Papers.arxiv_2407_18806.gradBiasDist`,
  `Papers.arxiv_2407_18806.gradBias`, `Papers.arxiv_2407_18806.unweightedNoiseIncrementDist`,
  `Papers.arxiv_2407_18806.sum_unweightedNoiseIncrementDist_eq_zero`,
  `Papers.arxiv_2407_18806.sgaUnweightedStep_eq_biased_decomp`,
  `Papers.arxiv_2407_18806.example1_gradBias_ne_zero`
* Section IV.C, Eq. `\eqref{eq:weight}` (Eq. (16)), `\eqref{eq:IS_identity}` (Eq. (17)), and
  Algorithm 3 (`\label{alg:SGA_bias_reduced}`, lines 349–373):
  `Papers.arxiv_2407_18806.importanceWeightDist`, `Papers.arxiv_2407_18806.importanceWeight`,
  `Papers.arxiv_2407_18806.IsFiniteImportanceWeightDist`,
  `Papers.arxiv_2407_18806.IsFiniteImportanceWeight`,
  `Papers.arxiv_2407_18806.weightedGradEstDist`, `Papers.arxiv_2407_18806.weightedGradEst`,
  `Papers.arxiv_2407_18806.expected_weightedGradEstDist_eq_expectedGradientDist`,
  `Papers.arxiv_2407_18806.expected_weightedGradEst_eq_expectedGradient`,
  `Papers.arxiv_2407_18806.sgaWeightedStepDist`, `Papers.arxiv_2407_18806.sgaWeightedStep`,
  `Papers.arxiv_2407_18806.sgaWeightedIterDist`, `Papers.arxiv_2407_18806.sgaWeightedIter`
* Section IV.D, Algorithm 4 (`\label{sec:computing_IW}`, lines 388–413):
  `Papers.arxiv_2407_18806.perturbedActivityProb`,
  `Papers.arxiv_2407_18806.clippedImportanceWeightDist`,
  `Papers.arxiv_2407_18806.clippedImportanceWeight`,
  `Papers.arxiv_2407_18806.sgaClippedStepDist`, `Papers.arxiv_2407_18806.sgaClippedStep`,
  `Papers.arxiv_2407_18806.sgaClippedIterDist`, `Papers.arxiv_2407_18806.sgaClippedIter`,
  `Papers.arxiv_2407_18806.norm_sgaClippedStepDist_sub_le`

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2407_18806

/-! ### Section IV.A: Example 1 — Impact of user identification errors -/

/-- True device activation probability vector $\mathbf{p} = [0.3, 0.4, 0.9]$ for the $N = 3$
device, $K = 2$ slot network of Example 1 (`\label{exmp:userdetection_errors}`, line 310 of
`tvt.tex`). -/
noncomputable def example1TrueProb : Fin 3 → ℝ :=
  ![3 / 10, 4 / 10, 9 / 10]

lemma example1TrueProb_def : example1TrueProb = ![3 / 10, 4 / 10, 9 / 10] :=
  rfl

/-- Misidentified device activation probability vector $\hat{\mathbf{p}} = [0.9, 0.4, 0.3]$ in
Example 1 (`\label{exmp:userdetection_errors}`, line 310 of `tvt.tex`), where the identification
algorithm swaps the first and third devices. -/
noncomputable def example1ErrProb : Fin 3 → ℝ :=
  ![9 / 10, 4 / 10, 3 / 10]

/-- Mixture observed activity distribution
$P_\epsilon(\mathbf{x}) = (1 - \epsilon)\mathrm{Pr}(\mathbf{X} = \mathbf{x}) +
\epsilon\mathrm{Pr}(\hat{\mathbf{X}} = \mathbf{x})$ in Example 1 when user identification swaps
devices $0$ and $2$ with probability $\epsilon \in [0, 1]$. -/
noncomputable def example1ObsDist (ε : ℝ) (X : ActivityProfile 3) : ℝ :=
  (1 - ε) * bernoulliJointDist example1TrueProb X + ε * bernoulliJointDist example1ErrProb X

theorem isValidActivityProb_example1TrueProb : IsValidActivityProb example1TrueProb := by
  intro i
  fin_cases i <;> simp [example1TrueProb, Set.mem_Icc] <;> norm_num

theorem isValidActivityProb_example1ErrProb : IsValidActivityProb example1ErrProb := by
  intro i
  fin_cases i <;> simp [example1ErrProb, Set.mem_Icc] <;> norm_num

/-- For every error probability $\epsilon \in [0, 1]$, `example1ObsDist ε` is a valid probability
distribution on $\{0, 1\}^3$. -/
theorem isProbDist_example1ObsDist {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ProbabilityTheory.IsProbDist (example1ObsDist ε) := by
  have htrue := isProbDist_bernoulliJointDist isValidActivityProb_example1TrueProb
  have herr := isProbDist_bernoulliJointDist isValidActivityProb_example1ErrProb
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun X ↦ ?_, ?_⟩
  · unfold example1ObsDist
    have h1 : 0 ≤ 1 - ε := by linarith
    exact add_nonneg (mul_nonneg h1 (htrue.1 X)) (mul_nonneg hε0 (herr.1 X))
  · unfold example1ObsDist
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htrue.2, herr.2]
    ring

@[simp]
lemma sum_example1TrueProb : (∑ i : Fin 3, example1TrueProb i) = 8 / 5 := by
  rw [Fin.sum_univ_three]
  simp [example1TrueProb]
  norm_num

@[simp]
lemma sum_example1ErrProb : (∑ i : Fin 3, example1ErrProb i) = 8 / 5 := by
  rw [Fin.sum_univ_three]
  simp [example1ErrProb]
  norm_num

/-- Optimal resource allocation matrix $\mathbf{A}^* \in \mathcal{H}$ for `example1TrueProb`
($\mathbf{p} = [0.3, 0.4, 0.9]$): low-activity devices $0$ and $1$ share slot $0$, while
high-activity device $2$ is assigned exclusively to slot $1$. -/
noncomputable def example1TrueOptAlloc : AllocMatrix 3 2 :=
  WithLp.toLp 2 fun ⟨i, k⟩ ↦
    if i.1 < 2 then (if k.1 = 0 then 1 else 0) else (if k.1 = 1 then 1 else 0)

/-- Optimal resource allocation matrix $\hat{\mathbf{A}}^* \in \mathcal{H}$ for `example1ErrProb`
($\hat{\mathbf{p}} = [0.9, 0.4, 0.3]$): device $0$ (perceived as high-activity) is assigned
exclusively to slot $1$, while devices $1$ and $2$ share slot $0$. -/
noncomputable def example1ErrOptAlloc : AllocMatrix 3 2 :=
  WithLp.toLp 2 fun ⟨i, k⟩ ↦
    if i.1 = 0 then (if k.1 = 1 then 1 else 0) else (if k.1 = 0 then 1 else 0)

theorem example1TrueOptAlloc_mem_allocSimplex : example1TrueOptAlloc ∈ allocSimplex 3 2 := by
  rw [mem_allocSimplex_iff]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> simp [example1TrueOptAlloc]
  · rw [Fin.sum_univ_two]
    fin_cases i <;> simp [example1TrueOptAlloc]

theorem example1ErrOptAlloc_mem_allocSimplex : example1ErrOptAlloc ∈ allocSimplex 3 2 := by
  rw [mem_allocSimplex_iff]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> simp [example1ErrOptAlloc]
  · rw [Fin.sum_univ_two]
    fin_cases i <;> simp [example1ErrOptAlloc]

private lemma prod_erase_fin3_zero (g : Fin 3 → ℝ) :
    (∏ j ∈ Finset.univ.erase (0 : Fin 3), g j) = g 1 * g 2 := by
  have h : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  rw [h, Finset.prod_pair (by decide)]

private lemma prod_erase_fin3_one (g : Fin 3 → ℝ) :
    (∏ j ∈ Finset.univ.erase (1 : Fin 3), g j) = g 0 * g 2 := by
  have h : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  rw [h, Finset.prod_pair (by decide)]

private lemma prod_erase_fin3_two (g : Fin 3 → ℝ) :
    (∏ j ∈ Finset.univ.erase (2 : Fin 3), g j) = g 0 * g 1 := by
  have h : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [h, Finset.prod_pair (by decide)]

private lemma closedFormThroughput_fin3_fin2 (p : Fin 3 → ℝ) (A : AllocMatrix 3 2) :
    closedFormThroughput p A =
      p 0 * (A (0, 0) * ((1 - p 1 * A (1, 0)) * (1 - p 2 * A (2, 0))) +
          A (0, 1) * ((1 - p 1 * A (1, 1)) * (1 - p 2 * A (2, 1)))) +
        p 1 * (A (1, 0) * ((1 - p 0 * A (0, 0)) * (1 - p 2 * A (2, 0))) +
          A (1, 1) * ((1 - p 0 * A (0, 1)) * (1 - p 2 * A (2, 1)))) +
        p 2 * (A (2, 0) * ((1 - p 0 * A (0, 0)) * (1 - p 1 * A (1, 0))) +
          A (2, 1) * ((1 - p 0 * A (0, 1)) * (1 - p 1 * A (1, 1)))) := by
  change (∑ i : Fin 3, p i * ∑ k : Fin 2,
      A (i, k) * ∏ j ∈ Finset.univ.erase i, (1 - p j * A (j, k))) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_two, prod_erase_fin3_zero, prod_erase_fin3_one, prod_erase_fin3_two]

/-- Expected throughput of the true optimal allocation $\mathbf{A}^*$ in Example 1 equals
$34/25 = 1.36$. -/
theorem expectedThroughput_example1_trueOpt :
    expectedThroughput example1TrueProb example1TrueOptAlloc = 34 / 25 := by
  rw [expectedThroughput_eq_closedFormThroughput, closedFormThroughput_fin3_fin2]
  simp [example1TrueProb, example1TrueOptAlloc]
  norm_num

/-- Normalized expected throughput $T^N(\mathbf{A}^*; \mathbf{p})$ in Example 1 (Fig. 1 baseline at
$\epsilon = 0$) equals $17/20 = 0.85$. -/
theorem normalizedThroughput_example1_trueOpt :
    normalizedThroughput example1TrueProb example1TrueOptAlloc = 17 / 20 := by
  change expectedThroughput example1TrueProb example1TrueOptAlloc /
    (∑ i : Fin 3, example1TrueProb i) = 17 / 20
  rw [expectedThroughput_example1_trueOpt, sum_example1TrueProb]
  norm_num

/-- Expected throughput of uniform frame slotted ALOHA ($A_{i,k} = 1/2$) in Example 1 equals
$931/1000 = 0.931$. -/
theorem expectedThroughput_example1_aloha :
    expectedThroughput example1TrueProb (uniformAlloc 3 2) = 931 / 1000 := by
  rw [expectedThroughput_eq_closedFormThroughput, closedFormThroughput_fin3_fin2]
  simp [example1TrueProb, uniformAlloc_apply]
  norm_num

/-- Normalized expected throughput of uniform frame slotted ALOHA ($A_{i,k} = 1/2$) in Example 1
(Fig. 1 green dashed line) equals $931/1600 = 0.581875$. -/
theorem normalizedThroughput_example1_aloha :
    normalizedThroughput example1TrueProb (uniformAlloc 3 2) = 931 / 1600 := by
  change expectedThroughput example1TrueProb (uniformAlloc 3 2) /
    (∑ i : Fin 3, example1TrueProb i) = 931 / 1600
  rw [expectedThroughput_example1_aloha, sum_example1TrueProb]
  norm_num

/-- Expected throughput of the misidentified optimal allocation $\hat{\mathbf{A}}^*$ evaluated
under the true activity distribution $\mathbf{p}$ in Example 1 equals $22/25 = 0.88$. -/
theorem expectedThroughput_example1_errOpt :
    expectedThroughput example1TrueProb example1ErrOptAlloc = 22 / 25 := by
  rw [expectedThroughput_eq_closedFormThroughput, closedFormThroughput_fin3_fin2]
  simp [example1TrueProb, example1ErrOptAlloc]
  norm_num

/-- Normalized expected throughput $T^N(\hat{\mathbf{A}}^*; \mathbf{p})$ of the misidentified
allocation in Example 1 (Fig. 1 at $\epsilon = 1$) equals $11/20 = 0.55$. -/
theorem normalizedThroughput_example1_errOpt :
    normalizedThroughput example1TrueProb example1ErrOptAlloc = 11 / 20 := by
  change expectedThroughput example1TrueProb example1ErrOptAlloc /
    (∑ i : Fin 3, example1TrueProb i) = 11 / 20
  rw [expectedThroughput_example1_errOpt, sum_example1TrueProb]
  norm_num

/-- Global optimality of `example1TrueOptAlloc` over the entire feasible allocation simplex
$\mathcal{H} = \mathrm{allocSimplex}\; 3\; 2$ for the true distribution
$\mathbf{p} = [0.3, 0.4, 0.9]$. -/
theorem example1TrueOptAlloc_isGlobalMax :
    ∀ A ∈ allocSimplex 3 2,
      expectedThroughput example1TrueProb A ≤
        expectedThroughput example1TrueProb example1TrueOptAlloc := by
  intro A hA
  rw [expectedThroughput_example1_trueOpt, expectedThroughput_eq_closedFormThroughput,
    closedFormThroughput_fin3_fin2]
  have hrow0 : A (0, 1) = 1 - A (0, 0) := by
    have h := sum_row_eq_one_of_mem_allocSimplex hA 0
    rw [Fin.sum_univ_two] at h
    linarith
  have hrow1 : A (1, 1) = 1 - A (1, 0) := by
    have h := sum_row_eq_one_of_mem_allocSimplex hA 1
    rw [Fin.sum_univ_two] at h
    linarith
  have hrow2 : A (2, 1) = 1 - A (2, 0) := by
    have h := sum_row_eq_one_of_mem_allocSimplex hA 2
    rw [Fin.sum_univ_two] at h
    linarith
  rw [hrow0, hrow1, hrow2]
  simp only [example1TrueProb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have ha0 : 0 ≤ A (0, 0) := entry_nonneg_of_mem_allocSimplex hA 0 0
  have ha1 : 0 ≤ A (1, 0) := entry_nonneg_of_mem_allocSimplex hA 1 0
  have ha2 : 0 ≤ A (2, 0) := entry_nonneg_of_mem_allocSimplex hA 2 0
  have hb0 : 0 ≤ 1 - A (0, 0) := sub_nonneg.mpr (entry_le_one_of_mem_allocSimplex hA 0 0)
  have hb1 : 0 ≤ 1 - A (1, 0) := sub_nonneg.mpr (entry_le_one_of_mem_allocSimplex hA 1 0)
  have hb2 : 0 ≤ 1 - A (2, 0) := sub_nonneg.mpr (entry_le_one_of_mem_allocSimplex hA 2 0)
  have hdiff :
      0 ≤ ((300 * (1 - A (0, 0)) + 480 * (1 - A (1, 0)) +
            156 * (1 - A (0, 0)) * (1 - A (1, 0))) * (1 - A (2, 0)) +
          (300 * A (0, 0) + 480 * A (1, 0) + 156 * A (0, 0) * A (1, 0)) * A (2, 0)) / 1000 := by
    positivity
  linarith

/-- Global optimality of `example1ErrOptAlloc` over the entire feasible allocation simplex
$\mathcal{H} = \mathrm{allocSimplex}\; 3\; 2$ for the misidentified distribution
$\hat{\mathbf{p}} = [0.9, 0.4, 0.3]$. -/
theorem example1ErrOptAlloc_isGlobalMax :
    ∀ A ∈ allocSimplex 3 2,
      expectedThroughput example1ErrProb A ≤
        expectedThroughput example1ErrProb example1ErrOptAlloc := by
  intro A hA
  have hopt : expectedThroughput example1ErrProb example1ErrOptAlloc = 34 / 25 := by
    rw [expectedThroughput_eq_closedFormThroughput, closedFormThroughput_fin3_fin2]
    simp [example1ErrProb, example1ErrOptAlloc]
    norm_num
  rw [hopt, expectedThroughput_eq_closedFormThroughput, closedFormThroughput_fin3_fin2]
  have hrow0 : A (0, 1) = 1 - A (0, 0) := by
    have h := sum_row_eq_one_of_mem_allocSimplex hA 0
    rw [Fin.sum_univ_two] at h
    linarith
  have hrow1 : A (1, 1) = 1 - A (1, 0) := by
    have h := sum_row_eq_one_of_mem_allocSimplex hA 1
    rw [Fin.sum_univ_two] at h
    linarith
  have hrow2 : A (2, 1) = 1 - A (2, 0) := by
    have h := sum_row_eq_one_of_mem_allocSimplex hA 2
    rw [Fin.sum_univ_two] at h
    linarith
  rw [hrow0, hrow1, hrow2]
  simp only [example1ErrProb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have ha0 : 0 ≤ A (0, 0) := entry_nonneg_of_mem_allocSimplex hA 0 0
  have ha1 : 0 ≤ A (1, 0) := entry_nonneg_of_mem_allocSimplex hA 1 0
  have ha2 : 0 ≤ A (2, 0) := entry_nonneg_of_mem_allocSimplex hA 2 0
  have hb0 : 0 ≤ 1 - A (0, 0) := sub_nonneg.mpr (entry_le_one_of_mem_allocSimplex hA 0 0)
  have hb1 : 0 ≤ 1 - A (1, 0) := sub_nonneg.mpr (entry_le_one_of_mem_allocSimplex hA 1 0)
  have hb2 : 0 ≤ 1 - A (2, 0) := sub_nonneg.mpr (entry_le_one_of_mem_allocSimplex hA 2 0)
  have hdiff :
      0 ≤ ((300 * (1 - A (2, 0)) + 480 * (1 - A (1, 0)) +
            156 * (1 - A (2, 0)) * (1 - A (1, 0))) * (1 - A (0, 0)) +
          (300 * A (2, 0) + 480 * A (1, 0) + 156 * A (2, 0) * A (1, 0)) * A (0, 0)) / 1000 := by
    positivity
  linarith

/-- **Example 1 Claim 1** (Section IV.A, line 314 of `tvt.tex`): when activity estimation errors
cause the AP to optimize for $\hat{\mathbf{p}}$ instead of $\mathbf{p}$, the resulting normalized
throughput $T^N(\hat{\mathbf{A}}^*; \mathbf{p}) = 11/20 = 0.55$ is strictly worse than standard
frame slotted ALOHA $T^N(\mathbf{A}_{\mathrm{ALOHA}}; \mathbf{p}) = 931/1600 = 0.581875$. -/
theorem example1_errOpt_lt_aloha :
    normalizedThroughput example1TrueProb example1ErrOptAlloc <
      normalizedThroughput example1TrueProb (uniformAlloc 3 2) := by
  rw [normalizedThroughput_example1_errOpt, normalizedThroughput_example1_aloha]
  norm_num

/-- **Example 1 Claim 2** (Section IV.A, Fig. 1 caption, line 319 of `tvt.tex`): drawing activity
samples from $\hat{\mathbf{p}}$ instead of $\mathbf{p}$ reduces the optimal normalized throughput
by $6/17 \approx 35.29\% > 35\%$. -/
theorem example1_relative_degradation_gt_35_percent :
    (normalizedThroughput example1TrueProb example1TrueOptAlloc -
        normalizedThroughput example1TrueProb example1ErrOptAlloc) /
      normalizedThroughput example1TrueProb example1TrueOptAlloc = 6 / 17 ∧
      (35 : ℝ) / 100 < 6 / 17 := by
  rw [normalizedThroughput_example1_trueOpt, normalizedThroughput_example1_errOpt]
  norm_num

/-! ### Section IV.B: Kushner–Yin biased SGA decomposition -/

/-- Minimum-norm projection reflection term $\mathbf{Z}^{t+1}$ in Eq. (13)–(14) (lines 329–335 of
`tvt.tex`), defined for $\gamma \ne 0$ so that
$$\Pi_{\mathcal{H}}(\mathbf{A} + \gamma \mathbf{v}) =
  \mathbf{A} + \gamma \mathbf{v} + \gamma \mathbf{Z}.$$ -/
noncomputable def sgaProjReflection {N K : ℕ} (hK : 0 < K) (A : AllocMatrix N K)
    (γ : ℝ) (v : AllocMatrix N K) : AllocMatrix N K :=
  if γ = 0 then 0
  else
    γ⁻¹ •
      (GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
        (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) (A + γ • v) - A) - v

lemma sgaProjReflection_of_ne_zero {N K : ℕ} (hK : 0 < K) (A : AllocMatrix N K)
    {γ : ℝ} (hγ : γ ≠ 0) (v : AllocMatrix N K) :
    sgaProjReflection hK A γ v =
      γ⁻¹ •
        (GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
          (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K)
          (A + γ • v) - A) - v := by
  unfold sgaProjReflection
  exact ite_eq_right_iff.mpr fun h ↦ (hγ h).elim

lemma hilbertProjection_eq_add_sgaProjReflection {N K : ℕ} (hK : 0 < K) (A : AllocMatrix N K)
    {γ : ℝ} (hγ : γ ≠ 0) (v : AllocMatrix N K) :
    GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
        (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) (A + γ • v) =
      A + γ • v + γ • sgaProjReflection hK A γ v := by
  unfold sgaProjReflection
  rw [ite_eq_right_iff.mpr fun h ↦ (hγ h).elim, smul_sub, smul_inv_smul₀ hγ]
  abel

/-- **Minimum-norm property of the projection reflection $\gamma \mathbf{Z}$** (Section IV.B,
line 331 of `tvt.tex`): for $\gamma \ne 0$, $\gamma \mathbf{Z} = \Pi_{\mathcal{H}}(\mathbf{A} +
\gamma \mathbf{v}) - (\mathbf{A} + \gamma \mathbf{v})$ is the vector of minimum Euclidean norm
taking $\mathbf{A} + \gamma \mathbf{v}$ back into $\mathcal{H}$. -/
theorem norm_smul_sgaProjReflection_le {N K : ℕ} (hK : 0 < K) (A : AllocMatrix N K)
    {γ : ℝ} (hγ : γ ≠ 0) (v w : AllocMatrix N K)
    (hw : A + γ • v + w ∈ allocSimplex N K) :
    ‖γ • sgaProjReflection hK A γ v‖ ≤ ‖w‖ := by
  set z : AllocMatrix N K := A + γ • v
  set p : AllocMatrix N K := GameTheory.hilbertProjection (allocSimplex N K)
    (allocSimplex_nonempty hK) (isClosed_allocSimplex N K).isComplete
    (convex_allocSimplex N K) z
  have hproj : p = z + γ • sgaProjReflection hK A γ v :=
    hilbertProjection_eq_add_sgaProjReflection hK A hγ v
  have hinner : inner ℝ (z - p) (z + w - p) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero (allocSimplex_nonempty hK)
      (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) z hw
  have hsq : ‖z - (z + w)‖ ^ 2 =
      ‖z - p‖ ^ 2 - 2 * inner ℝ (z - p) (z + w - p) + ‖z + w - p‖ ^ 2 := by
    have hsplit : z - (z + w) = (z - p) - (z + w - p) := by abel
    rw [hsplit, norm_sub_sq_real]
  have hnorm_sq : ‖z - p‖ ^ 2 ≤ ‖z - (z + w)‖ ^ 2 := by
    nlinarith [sq_nonneg ‖z + w - p‖]
  have hnorm : ‖z - p‖ ≤ ‖z - (z + w)‖ := by
    nlinarith [norm_nonneg (z - p), norm_nonneg (z - (z + w))]
  have h1 : z - p = -(γ • sgaProjReflection hK A γ v) := by
    rw [hproj]; abel
  have h2 : z - (z + w) = -w := by abel
  rw [h1, h2, norm_neg, norm_neg] at hnorm
  exact hnorm

/-- Gradient bias
$\beta(\mathbf{A}) = \mathbb{E}_{\hat{\mathbf{X}} \sim \hat{P}}[g(\mathbf{A}; \hat{\mathbf{X}})] -
\mathbb{E}_{\mathbf{X} \sim P}[g(\mathbf{A}; \mathbf{X})]$ induced by replacing the true activity
distribution $P$ with the estimated activity distribution $\hat{P}$ (Section IV.B, Eq. (14),
line 334 of `tvt.tex`). -/
noncomputable def gradBiasDist {N K : ℕ} (P P_hat : ActivityProfile N → ℝ)
    (A : AllocMatrix N K) : AllocMatrix N K :=
  expectedGradientDist P_hat A - expectedGradientDist P A

/-- Gradient bias under independent Bernoulli true and estimated activity distributions
$\mathbf{p}$ and $\hat{\mathbf{p}}$ (Section IV.B, Eq. (14), line 334 of `tvt.tex`). -/
noncomputable def gradBias {N K : ℕ} (p p_hat : Fin N → ℝ)
    (A : AllocMatrix N K) : AllocMatrix N K :=
  gradBiasDist (bernoulliJointDist p) (bernoulliJointDist p_hat) A

/-- When the estimated activity distribution coincides with the true distribution ($\hat{P} = P$),
the gradient bias vanishes identically (Section IV.B, line 343 of `tvt.tex`). -/
@[simp]
theorem gradBiasDist_self {N K : ℕ} (P : ActivityProfile N → ℝ) (A : AllocMatrix N K) :
    gradBiasDist P P A = 0 :=
  sub_self _

@[simp]
theorem gradBias_self {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K) :
    gradBias p p A = 0 :=
  sub_self _

/-- Martingale-difference noise increment
$\partial \mathbf{M}^{t+1} = g(\mathbf{A}^t; \hat{\mathbf{X}}^{t+1}) - \beta^{t+1} -
\mathbb{E}_{\mathbf{X} \sim P}[g(\mathbf{A}^t; \mathbf{X})]$ of the unweighted SGA algorithm
under estimated activity sample $\hat{\mathbf{X}}^{t+1} \sim \hat{P}$ (Section IV.B, Eq. (15),
line 339 of `tvt.tex`). -/
noncomputable def unweightedNoiseIncrementDist {N K : ℕ} (P P_hat : ActivityProfile N → ℝ)
    (A : AllocMatrix N K) (X_hat : ActivityProfile N) : AllocMatrix N K :=
  stochGradEst A X_hat - gradBiasDist P P_hat A - expectedGradientDist P A

/-- Cancellation of the true expected gradient in `unweightedNoiseIncrementDist`:
$\partial \mathbf{M} = g(\mathbf{A}; \hat{\mathbf{X}}) -
\mathbb{E}_{\hat{\mathbf{X}} \sim \hat{P}}[g(\mathbf{A}; \hat{\mathbf{X}})]$. -/
theorem unweightedNoiseIncrementDist_eq {N K : ℕ} (P P_hat : ActivityProfile N → ℝ)
    (A : AllocMatrix N K) (X_hat : ActivityProfile N) :
    unweightedNoiseIncrementDist P P_hat A X_hat =
      stochGradEst A X_hat - expectedGradientDist P_hat A := by
  unfold unweightedNoiseIncrementDist gradBiasDist
  abel

/-- Conditional expectation identity $\mathbb{E}_{\hat{\mathbf{X}} \sim \hat{P}}[\partial
\mathbf{M}] = 0$ (Section IV.B, line 341 of `tvt.tex`). -/
theorem sum_unweightedNoiseIncrementDist_eq_zero {N K : ℕ}
    {P P_hat : ActivityProfile N → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    (A : AllocMatrix N K) :
    (∑ X_hat : ActivityProfile N, P_hat X_hat • unweightedNoiseIncrementDist P P_hat A X_hat) =
      0 := by
  simp_rw [unweightedNoiseIncrementDist_eq, smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hP_hat.2, one_smul]
  exact sub_self (expectedGradientDist P_hat A)

/-- **Kushner–Yin biased SGA update decomposition** (Section IV.B, Eq. (13)–(15), lines 328–339 of
`tvt.tex`): for $\gamma \ne 0$, one step of Algorithm 2 driven by estimated activity sample
$\hat{\mathbf{X}}$ decomposes into the true expected gradient, the gradient bias $\beta$, the
zero-mean martingale difference $\partial \mathbf{M}$, and the projection reflection
$\mathbf{Z}$. -/
theorem sgaUnweightedStep_eq_biased_decomp {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) (A : AllocMatrix N K) {γ : ℝ} (hγ : γ ≠ 0)
    (X_hat : ActivityProfile N) :
    sgaUnweightedStep hK A γ X_hat =
      A + γ • (expectedGradientDist P A + gradBiasDist P P_hat A +
          unweightedNoiseIncrementDist P P_hat A X_hat) +
        γ • sgaProjReflection hK A γ (stochGradEst A X_hat) := by
  have hsum :
      expectedGradientDist P A + gradBiasDist P P_hat A +
          unweightedNoiseIncrementDist P P_hat A X_hat =
        stochGradEst A X_hat := by
    unfold unweightedNoiseIncrementDist gradBiasDist
    abel
  rw [hsum]
  exact hilbertProjection_eq_add_sgaProjReflection hK A hγ (stochGradEst A X_hat)

/-- In Example 1, the gradient bias $\beta(\mathbf{A}_{\mathrm{ALOHA}})$ between the true
distribution $\mathbf{p} = [0.3, 0.4, 0.9]$ and the misidentified distribution
$\hat{\mathbf{p}} = [0.9, 0.4, 0.3]$ at the uniform ALOHA allocation is strictly nonzero. -/
theorem example1_gradBias_ne_zero :
    gradBias example1TrueProb example1ErrProb (uniformAlloc 3 2) ≠ 0 := by
  intro hzero
  have h00 : gradBias example1TrueProb example1ErrProb (uniformAlloc 3 2) (0, 0) = 0 := by
    rw [hzero]
    rfl
  change (expectedGradient example1ErrProb (uniformAlloc 3 2) -
      expectedGradient example1TrueProb (uniformAlloc 3 2)) (0, 0) = 0 at h00
  rw [expectedGradient_eq_closedFormGradient, expectedGradient_eq_closedFormGradient,
    PiLp.sub_apply, closedFormGradient_apply, closedFormGradient_apply] at h00
  have herase1 : (Finset.univ.erase (1 : Fin 3)).erase 0 = {2} := by decide
  have herase2 : (Finset.univ.erase (2 : Fin 3)).erase 0 = {1} := by decide
  have hsum_erase (f : Fin 3 → ℝ) :
      (∑ n ∈ Finset.univ.erase (0 : Fin 3), f n) = f 1 + f 2 := by
    have h : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [h, Finset.sum_pair (by decide)]
  rw [prod_erase_fin3_zero, prod_erase_fin3_zero, hsum_erase, hsum_erase] at h00
  simp only [herase1, herase2, Finset.prod_singleton, example1TrueProb, example1ErrProb,
    uniformAlloc_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h00
  norm_num at h00

/-! ### Section IV.C: Importance weighting and Algorithm 3 -/

/-- Importance weight $w(\mathbf{x}) = P(\mathbf{x}) / \hat{P}(\mathbf{x})$ between a target
activity distribution $P$ and an estimated (proposal) activity distribution $\hat{P}$
(Section IV.C, Eq. `\eqref{eq:weight}`, line 351 of `tvt.tex`), where division by zero defaults
to $0$ in accordance with the paper's convention $\frac{0}{0} = 0$ (line 353). -/
noncomputable def importanceWeightDist {N : ℕ} (P P_hat : ActivityProfile N → ℝ)
    (X : ActivityProfile N) : ℝ :=
  P X / P_hat X

/-- Importance weight $w(\mathbf{x})$ between independent Bernoulli target and proposal activity
distributions $\mathbf{p}$ and $\hat{\mathbf{p}}$ (`\eqref{eq:weight}`). -/
noncomputable def importanceWeight {N : ℕ} (p p_hat : Fin N → ℝ)
    (X : ActivityProfile N) : ℝ :=
  importanceWeightDist (bernoulliJointDist p) (bernoulliJointDist p_hat) X

@[simp]
lemma importanceWeightDist_self {N : ℕ} (P : ActivityProfile N → ℝ) (X : ActivityProfile N)
    (hX : P X ≠ 0) :
    importanceWeightDist P P X = 1 :=
  div_self hX

lemma importanceWeightDist_nonneg {N : ℕ} {P P_hat : ActivityProfile N → ℝ}
    {X : ActivityProfile N} (hP : 0 ≤ P X) (hP_hat : 0 ≤ P_hat X) :
    0 ≤ importanceWeightDist P P_hat X :=
  div_nonneg hP hP_hat

/-- Absolute-continuity / finite-weight condition $w(\mathbf{x}) < \infty$ under the convention
$\frac{0}{0} = 0$ (Section IV.C, lines 353 and 359 of `tvt.tex`): every activity profile
$\mathbf{x} \in \{0, 1\}^N$ with nonzero target probability $P(\mathbf{x}) \ne 0$ must also have
nonzero proposal probability $\hat{P}(\mathbf{x}) \ne 0$. -/
def IsFiniteImportanceWeightDist {N : ℕ} (P P_hat : ActivityProfile N → ℝ) : Prop :=
  ∀ X : ActivityProfile N, P X ≠ 0 → P_hat X ≠ 0

/-- Finite-weight condition $w(\mathbf{x}) < \infty$ for independent Bernoulli target and proposal
activity distributions $\mathbf{p}$ and $\hat{\mathbf{p}}$. -/
def IsFiniteImportanceWeight {N : ℕ} (p p_hat : Fin N → ℝ) : Prop :=
  IsFiniteImportanceWeightDist (bernoulliJointDist p) (bernoulliJointDist p_hat)

/-- Strict positivity of the proposal distribution $\hat{P}(\mathbf{x}) > 0$ for all
$\mathbf{x} \in \{0, 1\}^N$ implies `IsFiniteImportanceWeightDist P P_hat`. -/
lemma isFiniteImportanceWeightDist_of_pos {N : ℕ} (P : ActivityProfile N → ℝ)
    {P_hat : ActivityProfile N → ℝ} (hpos : ∀ X : ActivityProfile N, 0 < P_hat X) :
    IsFiniteImportanceWeightDist P P_hat :=
  fun X _ ↦ (hpos X).ne'

/-- When every device has estimated activation probability strictly in $(0, 1)$,
`bernoulliJointDist p_hat` is strictly positive on $\{0, 1\}^N$ and hence
`IsFiniteImportanceWeight p p_hat` holds for any target vector $\mathbf{p}$. -/
theorem isFiniteImportanceWeight_of_mem_Ioo {N : ℕ} (p : Fin N → ℝ) {p_hat : Fin N → ℝ}
    (hp_hat : ∀ i : Fin N, p_hat i ∈ Set.Ioo (0 : ℝ) 1) :
    IsFiniteImportanceWeight p p_hat := by
  refine isFiniteImportanceWeightDist_of_pos _ fun X ↦ ?_
  rw [bernoulliJointDist_apply]
  refine Finset.prod_pos fun i _ ↦ ?_
  split_ifs
  · exact (hp_hat i).1
  · linarith [(hp_hat i).2]

/-- In Example 1, $\hat{\mathbf{p}} = [0.9, 0.4, 0.3] \in (0, 1)^3$, so the importance weights
$w(\mathbf{x})$ are finite on all $\mathbf{x} \in \{0, 1\}^3$. -/
theorem isFiniteImportanceWeight_example1 :
    IsFiniteImportanceWeight example1TrueProb example1ErrProb := by
  refine isFiniteImportanceWeight_of_mem_Ioo example1TrueProb fun i ↦ ?_
  fin_cases i <;> simp [example1ErrProb, Set.mem_Ioo] <;> norm_num

/-- Fundamental cancellation identity $\hat{P}(\mathbf{x}) w(\mathbf{x}) = P(\mathbf{x})$ for
all $\mathbf{x} \in \{0, 1\}^N$ under `IsFiniteImportanceWeightDist P P_hat` (including when
$P(\mathbf{x}) = \hat{P}(\mathbf{x}) = 0$ via $\frac{0}{0} = 0$). -/
theorem mul_importanceWeightDist_eq {N : ℕ} {P P_hat : ActivityProfile N → ℝ}
    (hw : IsFiniteImportanceWeightDist P P_hat) (X : ActivityProfile N) :
    P_hat X * importanceWeightDist P P_hat X = P X := by
  unfold importanceWeightDist
  by_cases hPX : P X = 0
  · simp [hPX]
  · exact mul_div_cancel₀ (P X) (hw X hPX)

/-- Importance-weighted stochastic gradient estimator
$w(\hat{\mathbf{X}}) g(\mathbf{A}; \hat{\mathbf{X}})$ under general target and proposal
distributions $P$ and $\hat{P}$ (Section IV.C, lines 357–359 and Algorithm 3). -/
noncomputable def weightedGradEstDist {N K : ℕ} (P P_hat : ActivityProfile N → ℝ)
    (A : AllocMatrix N K) (X_hat : ActivityProfile N) : AllocMatrix N K :=
  importanceWeightDist P P_hat X_hat • stochGradEst A X_hat

lemma weightedGradEstDist_def {N K : ℕ} (P P_hat : ActivityProfile N → ℝ)
    (A : AllocMatrix N K) (X_hat : ActivityProfile N) :
    weightedGradEstDist P P_hat A X_hat =
      importanceWeightDist P P_hat X_hat • stochGradEst A X_hat :=
  rfl

/-- Importance-weighted stochastic gradient estimator
$w(\hat{\mathbf{X}}) g(\mathbf{A}; \hat{\mathbf{X}})$ under independent Bernoulli target and
proposal parameters $\mathbf{p}$ and $\hat{\mathbf{p}}$. -/
noncomputable def weightedGradEst {N K : ℕ} (p p_hat : Fin N → ℝ)
    (A : AllocMatrix N K) (X_hat : ActivityProfile N) : AllocMatrix N K :=
  weightedGradEstDist (bernoulliJointDist p) (bernoulliJointDist p_hat) A X_hat

/-- **Importance-Sampling Unbiasedness Identity** (Section IV.C, Eq. `\eqref{eq:IS_identity}`,
lines 354–359 of `tvt.tex`): when `IsFiniteImportanceWeightDist P P_hat` holds, the expectation of
the importance-weighted gradient estimator $w(\hat{\mathbf{X}}) g(\mathbf{A}; \hat{\mathbf{X}})$
under the proposal distribution $\hat{P}$ equals the exact gradient
$\nabla_{\mathbf{A}} T(\mathbf{A}; P) = \mathbb{E}_{\mathbf{X} \sim P}[g(\mathbf{A}; \mathbf{X})]$
under the target distribution $P$. -/
theorem expected_weightedGradEstDist_eq_expectedGradientDist {N K : ℕ}
    {P P_hat : ActivityProfile N → ℝ} (hw : IsFiniteImportanceWeightDist P P_hat)
    (A : AllocMatrix N K) :
    (∑ X_hat : ActivityProfile N, P_hat X_hat • weightedGradEstDist P P_hat A X_hat) =
      expectedGradientDist P A := by
  unfold weightedGradEstDist
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [smul_smul, mul_importanceWeightDist_eq hw X]

/-- **Importance-Sampling Unbiasedness Identity for Bernoulli Activity** (Section IV.C,
Eq. `\eqref{eq:IS_identity}`): under `IsFiniteImportanceWeight p p_hat`,
$$\mathbb{E}_{\hat{\mathbf{X}} \sim \hat{\mathbf{p}}}\bigl[w(\hat{\mathbf{X}})
  g(\mathbf{A}; \hat{\mathbf{X}})\bigr] =
  \mathbb{E}_{\mathbf{X} \sim \mathbf{p}}\bigl[g(\mathbf{A}; \mathbf{X})\bigr] =
  \nabla_{\mathbf{A}} T(\mathbf{A}; \mathbf{p}).$$ -/
theorem expected_weightedGradEst_eq_expectedGradient {N K : ℕ}
    {p p_hat : Fin N → ℝ} (hw : IsFiniteImportanceWeight p p_hat)
    (A : AllocMatrix N K) :
    (∑ X_hat : ActivityProfile N,
        bernoulliJointDist p_hat X_hat • weightedGradEst p p_hat A X_hat) =
      expectedGradient p A :=
  expected_weightedGradEstDist_eq_expectedGradientDist hw A

/-- One-step update of Algorithm 3 (`\label{alg:SGA_bias_reduced}`, line 368 of `tvt.tex`) for
general target and proposal activity distributions $P$ and $\hat{P}$:
$$\mathbf{A}^{t+1} = \Pi_{\mathcal{H}}\bigl(\mathbf{A}^t +
  \gamma^{t+1} w(\hat{\mathbf{X}}^{t+1}) g(\mathbf{A}^t; \hat{\mathbf{X}}^{t+1})\bigr).$$ -/
noncomputable def sgaWeightedStepDist {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) (A : AllocMatrix N K) (γ : ℝ)
    (X_hat : ActivityProfile N) : AllocMatrix N K :=
  GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
    (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K)
    (A + γ • weightedGradEstDist P P_hat A X_hat)

lemma sgaWeightedStepDist_def {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) (A : AllocMatrix N K) (γ : ℝ)
    (X_hat : ActivityProfile N) :
    sgaWeightedStepDist hK P P_hat A γ X_hat =
      GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
        (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K)
        (A + γ • weightedGradEstDist P P_hat A X_hat) :=
  rfl

/-- One-step update of Algorithm 3 under independent Bernoulli
target and proposal activity parameters $\mathbf{p}$ and $\hat{\mathbf{p}}$. -/
noncomputable def sgaWeightedStep {N K : ℕ} (hK : 0 < K)
    (p p_hat : Fin N → ℝ) (A : AllocMatrix N K) (γ : ℝ)
    (X_hat : ActivityProfile N) : AllocMatrix N K :=
  sgaWeightedStepDist hK (bernoulliJointDist p) (bernoulliJointDist p_hat) A γ X_hat

lemma sgaWeightedStep_def {N K : ℕ} (hK : 0 < K)
    (p p_hat : Fin N → ℝ) (A : AllocMatrix N K) (γ : ℝ)
    (X_hat : ActivityProfile N) :
    sgaWeightedStep hK p p_hat A γ X_hat =
      sgaWeightedStepDist hK (bernoulliJointDist p) (bernoulliJointDist p_hat) A γ X_hat :=
  rfl

theorem sgaWeightedStepDist_mem_allocSimplex {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) (A : AllocMatrix N K) (γ : ℝ)
    (X_hat : ActivityProfile N) :
    sgaWeightedStepDist hK P P_hat A γ X_hat ∈ allocSimplex N K :=
  GameTheory.hilbertProjection_mem (allocSimplex N K) (allocSimplex_nonempty hK)
    (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) _

theorem sgaWeightedStep_mem_allocSimplex {N K : ℕ} (hK : 0 < K)
    (p p_hat : Fin N → ℝ) (A : AllocMatrix N K) (γ : ℝ)
    (X_hat : ActivityProfile N) :
    sgaWeightedStep hK p p_hat A γ X_hat ∈ allocSimplex N K :=
  sgaWeightedStepDist_mem_allocSimplex hK _ _ A γ X_hat

/-- Recursive sequence of iterates $\{\mathbf{A}^t\}_{t \in \mathbb{N}}$ generated by Algorithm
3 for general distributions $P$ and $\hat{P}$. -/
noncomputable def sgaWeightedIterDist {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) : ℕ → AllocMatrix N K
  | 0 => A₀
  | t + 1 =>
    sgaWeightedStepDist hK P P_hat (sgaWeightedIterDist hK P P_hat A₀ γ X_hat t) (γ t) (X_hat t)

/-- Recursive sequence of iterates $\{\mathbf{A}^t\}_{t \in \mathbb{N}}$ generated by Algorithm
3 under independent Bernoulli parameters $\mathbf{p}$ and
$\hat{\mathbf{p}}$. -/
noncomputable def sgaWeightedIter {N K : ℕ} (hK : 0 < K)
    (p p_hat : Fin N → ℝ) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) : ℕ → AllocMatrix N K :=
  sgaWeightedIterDist hK (bernoulliJointDist p) (bernoulliJointDist p_hat) A₀ γ X_hat

@[simp]
lemma sgaWeightedIterDist_zero {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) :
    sgaWeightedIterDist hK P P_hat A₀ γ X_hat 0 = A₀ :=
  rfl

@[simp]
lemma sgaWeightedIterDist_succ {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) (t : ℕ) :
    sgaWeightedIterDist hK P P_hat A₀ γ X_hat (t + 1) =
      sgaWeightedStepDist hK P P_hat
        (sgaWeightedIterDist hK P P_hat A₀ γ X_hat t) (γ t) (X_hat t) :=
  rfl

@[simp]
lemma sgaWeightedIter_zero {N K : ℕ} (hK : 0 < K)
    (p p_hat : Fin N → ℝ) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) :
    sgaWeightedIter hK p p_hat A₀ γ X_hat 0 = A₀ :=
  rfl

@[simp]
lemma sgaWeightedIter_succ {N K : ℕ} (hK : 0 < K)
    (p p_hat : Fin N → ℝ) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) (t : ℕ) :
    sgaWeightedIter hK p p_hat A₀ γ X_hat (t + 1) =
      sgaWeightedStep hK p p_hat (sgaWeightedIter hK p p_hat A₀ γ X_hat t) (γ t) (X_hat t) :=
  rfl

theorem sgaWeightedIterDist_mem_allocSimplex {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) {A₀ : AllocMatrix N K} (hA₀ : A₀ ∈ allocSimplex N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) (t : ℕ) :
    sgaWeightedIterDist hK P P_hat A₀ γ X_hat t ∈ allocSimplex N K := by
  induction t with
  | zero => exact hA₀
  | succ t _ => exact sgaWeightedStepDist_mem_allocSimplex hK P P_hat _ (γ t) (X_hat t)

theorem sgaWeightedIter_mem_allocSimplex {N K : ℕ} (hK : 0 < K)
    (p p_hat : Fin N → ℝ) {A₀ : AllocMatrix N K} (hA₀ : A₀ ∈ allocSimplex N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) (t : ℕ) :
    sgaWeightedIter hK p p_hat A₀ γ X_hat t ∈ allocSimplex N K :=
  sgaWeightedIterDist_mem_allocSimplex hK _ _ hA₀ γ X_hat t

/-! ### Section IV.D: Perturbed target distribution, weight clipping, and Algorithm 4 -/

/-- Clipped perturbed target activation probability vector
$\tilde{\mathbf{p}} = \mathrm{clip}_{[0, 1]}(\mathbf{p} + \bm{\eta})$ modeling imperfect knowledge
of the prior distribution $\mathbf{p}$ (Section IV.D.(i), line 396 of `tvt.tex`). -/
def perturbedActivityProb {N : ℕ} (p η : Fin N → ℝ) (i : Fin N) : ℝ :=
  min 1 (max 0 (p i + η i))

/-- For any base vector $\mathbf{p}$ and perturbation $\bm{\eta}$, `perturbedActivityProb p η` lies
in $[0, 1]^N$ (`IsValidActivityProb`). -/
theorem isValidActivityProb_perturbedActivityProb {N : ℕ} (p η : Fin N → ℝ) :
    IsValidActivityProb (perturbedActivityProb p η) := by
  intro i
  unfold perturbedActivityProb
  refine ⟨le_min (by norm_num) (le_max_left 0 _), min_le_left 1 _⟩

/-- At zero perturbation ($\bm{\eta} = 0$), `perturbedActivityProb p 0` recovers $\mathbf{p}$
whenever $\mathbf{p} \in [0, 1]^N$. -/
@[simp]
theorem perturbedActivityProb_zero {N : ℕ} {p : Fin N → ℝ} (hp : IsValidActivityProb p) :
    perturbedActivityProb p 0 = p := by
  ext i
  unfold perturbedActivityProb
  simp only [Pi.zero_apply, add_zero, max_eq_right (hp i).1, min_eq_right (hp i).2]

/-- Clipped importance weight
$\tilde{w}_\kappa(\mathbf{x}) = \min\bigl(\kappa,
\frac{\tilde{P}(\mathbf{x})}{\hat{P}(\mathbf{x})}\bigr)$ with clipping threshold $\kappa$
(Section IV.D, Algorithm 4, line 409 of `tvt.tex`). -/
noncomputable def clippedImportanceWeightDist {N : ℕ} (κ : ℝ)
    (P_tilde P_hat : ActivityProfile N → ℝ) (X : ActivityProfile N) : ℝ :=
  min κ (importanceWeightDist P_tilde P_hat X)

/-- Clipped importance weight $\tilde{w}_\kappa(\mathbf{x})$ under independent Bernoulli estimated
target and proposal parameters $\tilde{\mathbf{p}}$ and $\hat{\mathbf{p}}$ (Algorithm 4,
line 409 of `tvt.tex`). -/
noncomputable def clippedImportanceWeight {N : ℕ} (κ : ℝ)
    (p_tilde p_hat : Fin N → ℝ) (X : ActivityProfile N) : ℝ :=
  clippedImportanceWeightDist κ (bernoulliJointDist p_tilde) (bernoulliJointDist p_hat) X

theorem clippedImportanceWeightDist_le_clip {N : ℕ} (κ : ℝ)
    (P_tilde P_hat : ActivityProfile N → ℝ) (X : ActivityProfile N) :
    clippedImportanceWeightDist κ P_tilde P_hat X ≤ κ :=
  min_le_left κ _

theorem clippedImportanceWeightDist_le_importanceWeightDist {N : ℕ} (κ : ℝ)
    (P_tilde P_hat : ActivityProfile N → ℝ) (X : ActivityProfile N) :
    clippedImportanceWeightDist κ P_tilde P_hat X ≤ importanceWeightDist P_tilde P_hat X :=
  min_le_right κ _

theorem clippedImportanceWeightDist_nonneg {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {P_tilde P_hat : ActivityProfile N → ℝ} {X : ActivityProfile N}
    (hP_tilde : 0 ≤ P_tilde X) (hP_hat : 0 ≤ P_hat X) :
    0 ≤ clippedImportanceWeightDist κ P_tilde P_hat X :=
  le_min hκ (importanceWeightDist_nonneg hP_tilde hP_hat)

/-- When the clipping threshold $\kappa$ is at least `importanceWeightDist P_tilde P_hat X`,
clipped importance weighting coincides with unclipped importance weighting. -/
theorem clippedImportanceWeightDist_eq_importanceWeightDist_of_ge {N : ℕ} {κ : ℝ}
    {P_tilde P_hat : ActivityProfile N → ℝ} {X : ActivityProfile N}
    (hκ : importanceWeightDist P_tilde P_hat X ≤ κ) :
    clippedImportanceWeightDist κ P_tilde P_hat X = importanceWeightDist P_tilde P_hat X :=
  min_eq_right hκ

/-- Clipped importance-weighted stochastic gradient estimator
$\tilde{w}_\kappa(\hat{\mathbf{X}}) g(\mathbf{A}; \hat{\mathbf{X}})$ (Section IV.D, Algorithm 4,
lines 409–410 of `tvt.tex`). -/
noncomputable def clippedGradEstDist {N K : ℕ} (κ : ℝ)
    (P_tilde P_hat : ActivityProfile N → ℝ) (A : AllocMatrix N K)
    (X_hat : ActivityProfile N) : AllocMatrix N K :=
  clippedImportanceWeightDist κ P_tilde P_hat X_hat • stochGradEst A X_hat

/-- Clipped importance-weighted stochastic gradient estimator under independent Bernoulli
parameters $\tilde{\mathbf{p}}$ and $\hat{\mathbf{p}}$. -/
noncomputable def clippedGradEst {N K : ℕ} (κ : ℝ)
    (p_tilde p_hat : Fin N → ℝ) (A : AllocMatrix N K)
    (X_hat : ActivityProfile N) : AllocMatrix N K :=
  clippedGradEstDist κ (bernoulliJointDist p_tilde) (bernoulliJointDist p_hat) A X_hat

/-- One-step update of Algorithm 4 (`\label{alg:SGA_bias_reduced_imperfect_w}`, line 410 of
`tvt.tex`) with approximate target distribution $\tilde{P}$ and clipping threshold $\kappa$:
$$\mathbf{A}^{t+1} = \Pi_{\mathcal{H}}\bigl(\mathbf{A}^t +
  \gamma^{t+1} \tilde{w}_{\kappa^t}(\hat{\mathbf{X}}^{t+1})
  g(\mathbf{A}^t; \hat{\mathbf{X}}^{t+1})\bigr).$$ -/
noncomputable def sgaClippedStepDist {N K : ℕ} (hK : 0 < K) (κ : ℝ)
    (P_tilde P_hat : ActivityProfile N → ℝ) (A : AllocMatrix N K) (γ : ℝ)
    (X_hat : ActivityProfile N) : AllocMatrix N K :=
  GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
    (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K)
    (A + γ • clippedGradEstDist κ P_tilde P_hat A X_hat)

/-- One-step update of Algorithm 4 under independent
Bernoulli parameters $\tilde{\mathbf{p}}$ and $\hat{\mathbf{p}}$. -/
noncomputable def sgaClippedStep {N K : ℕ} (hK : 0 < K) (κ : ℝ)
    (p_tilde p_hat : Fin N → ℝ) (A : AllocMatrix N K) (γ : ℝ)
    (X_hat : ActivityProfile N) : AllocMatrix N K :=
  sgaClippedStepDist hK κ (bernoulliJointDist p_tilde) (bernoulliJointDist p_hat) A γ X_hat

theorem sgaClippedStepDist_mem_allocSimplex {N K : ℕ} (hK : 0 < K) (κ : ℝ)
    (P_tilde P_hat : ActivityProfile N → ℝ) (A : AllocMatrix N K) (γ : ℝ)
    (X_hat : ActivityProfile N) :
    sgaClippedStepDist hK κ P_tilde P_hat A γ X_hat ∈ allocSimplex N K :=
  GameTheory.hilbertProjection_mem (allocSimplex N K) (allocSimplex_nonempty hK)
    (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) _

theorem sgaClippedStep_mem_allocSimplex {N K : ℕ} (hK : 0 < K) (κ : ℝ)
    (p_tilde p_hat : Fin N → ℝ) (A : AllocMatrix N K) (γ : ℝ)
    (X_hat : ActivityProfile N) :
    sgaClippedStep hK κ p_tilde p_hat A γ X_hat ∈ allocSimplex N K :=
  sgaClippedStepDist_mem_allocSimplex hK κ _ _ A γ X_hat

/-- **Step-size stability bound of Algorithm 4** (Section IV.D, line 400 of `tvt.tex`): clipping
the importance weight to $\kappa \ge 0$ guarantees that the step displacement
$\|\mathbf{A}^{t+1} - \mathbf{A}^t\|$ from any $\mathbf{A}^t \in \mathcal{H}$ is bounded above by
$|\gamma| \kappa \|g(\mathbf{A}^t; \hat{\mathbf{X}}^{t+1})\|$, preventing large destabilizing
jumps when $\hat{P}(\hat{\mathbf{X}}^{t+1})$ is close to $0$. -/
theorem norm_sgaClippedStepDist_sub_le {N K : ℕ} (hK : 0 < K) {κ : ℝ} (hκ : 0 ≤ κ)
    {P_tilde P_hat : ActivityProfile N → ℝ} {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K)
    (γ : ℝ) {X_hat : ActivityProfile N}
    (hP_tilde : 0 ≤ P_tilde X_hat) (hP_hat : 0 ≤ P_hat X_hat) :
    ‖sgaClippedStepDist hK κ P_tilde P_hat A γ X_hat - A‖ ≤
      |γ| * κ * ‖stochGradEst A X_hat‖ := by
  have hlip := GameTheory.lipschitzWith_one_hilbertProjection (allocSimplex N K)
    (allocSimplex_nonempty hK) (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K)
  have hself :
      GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
        (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) A = A :=
    GameTheory.hilbertProjection_eq_self _ _ _ hA
  have hproj :
      ‖sgaClippedStepDist hK κ P_tilde P_hat A γ X_hat - A‖ ≤
        ‖γ • clippedGradEstDist κ P_tilde P_hat A X_hat‖ := by
    have hd := hlip.dist_le_mul (A + γ • clippedGradEstDist κ P_tilde P_hat A X_hat) A
    rw [hself] at hd
    simpa [sgaClippedStepDist, dist_eq_norm] using hd
  have hw_nonneg : 0 ≤ clippedImportanceWeightDist κ P_tilde P_hat X_hat :=
    clippedImportanceWeightDist_nonneg hκ hP_tilde hP_hat
  have hw_le : clippedImportanceWeightDist κ P_tilde P_hat X_hat ≤ κ :=
    clippedImportanceWeightDist_le_clip κ P_tilde P_hat X_hat
  calc
    ‖sgaClippedStepDist hK κ P_tilde P_hat A γ X_hat - A‖
      ≤ ‖γ • clippedGradEstDist κ P_tilde P_hat A X_hat‖ := hproj
    _ = |γ| * clippedImportanceWeightDist κ P_tilde P_hat X_hat * ‖stochGradEst A X_hat‖ := by
      unfold clippedGradEstDist
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw_nonneg,
        mul_assoc]
    _ ≤ |γ| * κ * ‖stochGradEst A X_hat‖ := by
      gcongr

/-- Recursive sequence of iterates $\{\mathbf{A}^t\}_{t \in \mathbb{N}}$ generated by Algorithm
4 with time-varying clipping thresholds $\kappa^t$ and
step sizes $\gamma^t$. -/
noncomputable def sgaClippedIterDist {N K : ℕ} (hK : 0 < K) (κ : ℕ → ℝ)
    (P_tilde P_hat : ActivityProfile N → ℝ) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) : ℕ → AllocMatrix N K
  | 0 => A₀
  | t + 1 =>
    sgaClippedStepDist hK (κ t) P_tilde P_hat
      (sgaClippedIterDist hK κ P_tilde P_hat A₀ γ X_hat t) (γ t) (X_hat t)

/-- Recursive sequence of iterates $\{\mathbf{A}^t\}_{t \in \mathbb{N}}$ generated by Algorithm
4 under independent Bernoulli parameters
$\tilde{\mathbf{p}}$ and $\hat{\mathbf{p}}$. -/
noncomputable def sgaClippedIter {N K : ℕ} (hK : 0 < K) (κ : ℕ → ℝ)
    (p_tilde p_hat : Fin N → ℝ) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) : ℕ → AllocMatrix N K :=
  sgaClippedIterDist hK κ (bernoulliJointDist p_tilde) (bernoulliJointDist p_hat) A₀ γ X_hat

@[simp]
lemma sgaClippedIterDist_zero {N K : ℕ} (hK : 0 < K) (κ : ℕ → ℝ)
    (P_tilde P_hat : ActivityProfile N → ℝ) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) :
    sgaClippedIterDist hK κ P_tilde P_hat A₀ γ X_hat 0 = A₀ :=
  rfl

@[simp]
lemma sgaClippedIterDist_succ {N K : ℕ} (hK : 0 < K) (κ : ℕ → ℝ)
    (P_tilde P_hat : ActivityProfile N → ℝ) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) (t : ℕ) :
    sgaClippedIterDist hK κ P_tilde P_hat A₀ γ X_hat (t + 1) =
      sgaClippedStepDist hK (κ t) P_tilde P_hat
        (sgaClippedIterDist hK κ P_tilde P_hat A₀ γ X_hat t) (γ t) (X_hat t) :=
  rfl

@[simp]
lemma sgaClippedIter_zero {N K : ℕ} (hK : 0 < K) (κ : ℕ → ℝ)
    (p_tilde p_hat : Fin N → ℝ) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) :
    sgaClippedIter hK κ p_tilde p_hat A₀ γ X_hat 0 = A₀ :=
  rfl

@[simp]
lemma sgaClippedIter_succ {N K : ℕ} (hK : 0 < K) (κ : ℕ → ℝ)
    (p_tilde p_hat : Fin N → ℝ) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) (t : ℕ) :
    sgaClippedIter hK κ p_tilde p_hat A₀ γ X_hat (t + 1) =
      sgaClippedStep hK (κ t) p_tilde p_hat
        (sgaClippedIter hK κ p_tilde p_hat A₀ γ X_hat t) (γ t) (X_hat t) :=
  rfl

theorem sgaClippedIterDist_mem_allocSimplex {N K : ℕ} (hK : 0 < K) (κ : ℕ → ℝ)
    (P_tilde P_hat : ActivityProfile N → ℝ) {A₀ : AllocMatrix N K} (hA₀ : A₀ ∈ allocSimplex N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) (t : ℕ) :
    sgaClippedIterDist hK κ P_tilde P_hat A₀ γ X_hat t ∈ allocSimplex N K := by
  induction t with
  | zero => exact hA₀
  | succ t _ => exact sgaClippedStepDist_mem_allocSimplex hK (κ t) P_tilde P_hat _ (γ t) (X_hat t)

theorem sgaClippedIter_mem_allocSimplex {N K : ℕ} (hK : 0 < K) (κ : ℕ → ℝ)
    (p_tilde p_hat : Fin N → ℝ) {A₀ : AllocMatrix N K} (hA₀ : A₀ ∈ allocSimplex N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → ActivityProfile N) (t : ℕ) :
    sgaClippedIter hK κ p_tilde p_hat A₀ γ X_hat t ∈ allocSimplex N K :=
  sgaClippedIterDist_mem_allocSimplex hK κ _ _ hA₀ γ X_hat t

end Papers.arxiv_2407_18806
