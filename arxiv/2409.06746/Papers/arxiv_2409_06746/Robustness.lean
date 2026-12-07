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

public import Papers.arxiv_2409_06746.ReliabilityWeights

/-!
# Formal Refutations of Theorem 4 and Robust Erratum Repairs (`arXiv:2409.06746v2`, §4.4)

This module formalizes the standard-Lean-axioms formal disproofs of Theorem 4 (`lines 319–369`)
and the external damped erratum-repair robust convergence theorems from Section 4.4 of Ronald
Katende, *"Decentralized Neural Networks for Robust and Scalable Eigenvalue Computation"*
(`arXiv:2409.06746v2`).

## Main declarations

- **Formal refutations of Theorem 4 (`lines 319–369`)**:
  - `thm4_refuted_expected_mean_drift_general`, `thm4_refuted_expected_mean_drift`: under
    genuine infinite-product Bernoulli link failures on `linkFailureMeasure`, adapted doubly
    stochastic weights, and uniform failure probability $p_{\mathrm{fail}} = 1/2 < 1$,
    $\mathbb{E}[\boldsymbol{\lambda}^{(k)}] = 3k\mathbf{1} \to +\infty$, refuting convergence
    to $\lambda^* \mathbf{1}$.
  - `thm4_refuted_localDiffUpdate_failures`: literal `eq. 355` (`localDiffUpdateIterate`)
    diverges at rate $2^k$ on connected $C_{10}$ even with zero link failures.
  - `thm4_refuted_unionGraph_cesaro_freeze`: even with `unionGraph G = C₁₀` connected, $G_0 =
    C_{10}$ and $G_{t+1} = \bot$ ($W_{t+1} = \mathbf{I}$) yields Cesàro limit $\mathbf{I}$
    (eigenvalue $1$ with multiplicity $10$, refuting `line 365`) and freezes away from consensus.
- **External erratum-repair expected convergence (`timeVaryingDampedIterate` & stochastic
  Assumption 4)**:
  - `timeVaryingDampedIterate`, `erratumRepair_timeVarying_consensus_error_decay`,
    `erratumRepair_dampedConsensus_robust_expectation`,
    `erratumRepair_dampedConsensus_stochastic_error_bound`.

## Source correspondence

Corresponds to `Distributed_NN_Eigen_Paper.tex`
(`arXiv:2409.06746v2`):
- §4.4 Theorem 4 (`lines 319–370`).
- `README.md#formalization-notes` for full refutation and repair analysis.
-/

public section

namespace Papers.arxiv_2409_06746

open Matrix SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology Papers.arxiv_2409_06746

/-! ### 1. Formal Refutations of Theorem 4 (`lines 319–369`) -/

section RefutationsThm4

/-- **Formal Refutation of Theorem 4 — General Mean Drift (`lines 319–369`)**:
For ANY nonempty agent set `V`, ANY sequence of doubly stochastic expected weight matrices `W`,
ANY positive target eigenvalue `0 < lamStar` (Assumption 1), and exact consistent estimator
`f := fun _ ↦ lamStar`, the deterministic expected trajectory `timeVaryingConsensusIterate`
diverges linearly in mean as $\bar{\lambda}^{(0)} + k\lambda^* \to +\infty$, refuting convergence
to $\lambda^*\mathbf{1}$. -/
theorem thm4_refuted_expected_mean_drift_general {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {W : ℕ → Matrix V V ℝ} (hW : ∀ k : ℕ, W k ∈ doublyStochastic ℝ V)
    {lamStar : ℝ} (hlam : 0 < lamStar) (lam₀ : V → ℝ) :
    (∀ k : ℕ,
      agentMean (timeVaryingConsensusIterate W (fun _ ↦ lamStar) lam₀ k) =
        agentMean lam₀ + (k : ℝ) * lamStar) ∧
    Tendsto (fun k : ℕ ↦ agentMean (timeVaryingConsensusIterate W (fun _ ↦ lamStar) lam₀ k))
      atTop atTop ∧
    ¬ (∀ i : V,
      Tendsto (fun k : ℕ ↦ timeVaryingConsensusIterate W (fun _ ↦ lamStar) lam₀ k i)
        atTop (nhds lamStar)) := by
  have hmean : ∀ k : ℕ,
      agentMean (timeVaryingConsensusIterate W (fun _ ↦ lamStar) lam₀ k) =
        agentMean lam₀ + (k : ℝ) * lamStar := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [timeVaryingConsensusIterate_succ, ← matrixConsensusStep_def,
        agentMean_matrixConsensusStep (hW k), agentMean_const, ih, Nat.cast_add, Nat.cast_one]
      ring
  have htend :
      Tendsto (fun k : ℕ ↦ agentMean (timeVaryingConsensusIterate W (fun _ ↦ lamStar) lam₀ k))
        atTop atTop := by
    have hrew :
        (fun k : ℕ ↦ agentMean (timeVaryingConsensusIterate W (fun _ ↦ lamStar) lam₀ k)) =
          fun k : ℕ ↦ agentMean lam₀ + (k : ℝ) * lamStar := by
      ext k
      exact hmean k
    rw [hrew]
    exact tendsto_const_nhds.add_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_pos hlam tendsto_const_nhds)
  refine ⟨hmean, htend, fun hconv ↦ ?_⟩
  have hsum : Tendsto (fun k : ℕ ↦
      ∑ i : V, timeVaryingConsensusIterate W (fun _ ↦ lamStar) lam₀ k i)
      atTop (nhds (∑ _i : V, lamStar)) := by
    classical
    have hind : ∀ s : Finset V,
        Tendsto (fun k : ℕ ↦ ∑ i ∈ s, timeVaryingConsensusIterate W (fun _ ↦ lamStar) lam₀ k i)
          atTop (nhds (∑ _i ∈ s, lamStar)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert u s hu ih =>
        simp_rw [Finset.sum_insert hu]
        exact (hconv u).add ih
    exact hind Finset.univ
  have hmul :
      Tendsto (fun k : ℕ ↦ agentMean (timeVaryingConsensusIterate W (fun _ ↦ lamStar) lam₀ k))
        atTop (nhds ((Fintype.card V : ℝ)⁻¹ * ∑ _i : V, lamStar)) := by
    simp_rw [agentMean_def]
    exact tendsto_const_nhds.mul hsum
  have hval : (Fintype.card V : ℝ)⁻¹ * ∑ _i : V, lamStar = lamStar := by
    have hc := agentMean_const (V := V) lamStar
    rw [agentMean_def] at hc
    exact hc
  rw [hval] at hmul
  exact not_tendsto_nhds_of_tendsto_atTop htend lamStar hmul

/-- **Formal Refutation of Theorem 4 — Genuine Bernoulli Link Failures (`lines 319–369`)**:
On `EdgeFailureSpace (Fin 10)` with `linkFailureMeasure q` (`p_fail = 1 / 2 ≤ 1 / 2 < 1`),
connected `G t := cycleGraph 10` (`unionGraph G = C₁₀`), doubly stochastic `W k ω :=
randomLaplacianWeightMatrix G (1 / 10) k ω` (adapted to `randomActiveGraph G k ω`), expected
matrix `laplacianWeightMatrix C₁₀ (1/20)` (strict mean-zero contraction!), non-diagonal SPD
`A₂₀` (`λ* = 3 > 0`), exact estimator `f := fun _ ↦ 3`, and `lam₀ = 0`:
$\mathbb{E}[\boldsymbol{\lambda}^{(k)}] = 3k\,\mathbf{1} \to +\infty$,
refuting Theorem 4's claim $\mathbb{E}[\boldsymbol{\lambda}^{(k)}] \to \lambda^*\mathbf{1}$. -/
theorem thm4_refuted_expected_mean_drift :
    let q : ℕ → Sym2 (Fin 10) → unitInterval := fun _ _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    let μ := linkFailureMeasure q
    let G : TimeVaryingGraph (Fin 10) := fun _ ↦ cycleGraph 10
    let W := randomLaplacianWeightMatrix G (1 / 10)
    let f : Fin 10 → ℝ := fun _ ↦ 3
    (unionGraph G).Connected ∧
    (∀ k e, 1 - (q k e : ℝ) = 1 / 2) ∧
    (∀ k ω, W k ω ∈ doublyStochastic ℝ (Fin 10)) ∧
    (∀ k ω i j, i ≠ j → ¬ (randomActiveGraph G k ω).Adj i j → W k ω i j = 0) ∧
    expectedStepWeightMatrix μ W 0 = laplacianWeightMatrix (cycleGraph 10) (1 / 20) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ IsMeanZeroContraction (expectedStepWeightMatrix μ W 0) (1 - δ)) ∧
    (∀ k : ℕ,
      (∫ ω : EdgeFailureSpace (Fin 10), randomConsensusProcess W f 0 k ω ∂μ) =
        fun _ ↦ (k : ℝ) * 3) ∧
    (∀ i : Fin 10,
      Tendsto (fun k : ℕ ↦
        (∫ ω : EdgeFailureSpace (Fin 10), randomConsensusProcess W f 0 k ω ∂μ) i)
        atTop atTop ∧
      ¬ Tendsto (fun k : ℕ ↦
        (∫ ω : EdgeFailureSpace (Fin 10), randomConsensusProcess W f 0 k ω ∂μ) i)
        atTop (nhds 3)) := by
  intro q μ G W f
  have hG_conn : (unionGraph G).Connected := by
    have hle : cycleGraph 10 ≤ unionGraph G := le_unionGraph G 0
    exact (SimpleGraph.connected_cycleGraph_of_ge_three (by omega : 3 ≤ 10)).mono hle
  have hq_fail : ∀ k e, 1 - (q k e : ℝ) = 1 / 2 := fun _ _ ↦ by norm_num [q]
  have hα_nn : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hdeg : ∀ i : Fin 10, (1 / 10 : ℝ) * ((cycleGraph 10).degree i : ℝ) ≤ 1 := fun i ↦ by
    rw [SimpleGraph.cycleGraph_degree_three_le]
    norm_num
  have hW_ds : ∀ k ω, W k ω ∈ doublyStochastic ℝ (Fin 10) := fun k ω ↦
    randomLaplacianWeightMatrix_mem_doublyStochastic G hα_nn hdeg ω
  have hW_adapt : ∀ k ω i j, i ≠ j → ¬ (randomActiveGraph G k ω).Adj i j → W k ω i j = 0 := by
    intro k ω i j hij hadj
    change randomLaplacianWeightMatrix G (1 / 10) k ω i j = 0
    rw [randomLaplacianWeightMatrix_apply]
    simp only [hij, ↓reduceIte]
    rw [randomActiveGraph_adj_iff] at hadj
    simp [hadj]
  have hW_meas : ∀ k i j, Measurable[stepSigma (Fin 10) k] (fun ω ↦ W k ω i j) := fun k i j ↦
    measurable_randomLaplacianWeightMatrix_apply G (1 / 10) k i j
  have hEW_eq : ∀ k : ℕ,
      expectedStepWeightMatrix μ W k = laplacianWeightMatrix (cycleGraph 10) (1 / 20) := by
    intro k
    rw [expectedStepWeightMatrix_randomLaplacianWeightMatrix]
    ext i j
    rw [reliabilityWeightedLaplacian_apply, laplacianWeightMatrix_def, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    have hq_val : ∀ a b : Fin 10, ((q k s(a, b) : unitInterval) : ℝ) = 1 / 2 := fun _ _ ↦ rfl
    simp_rw [hq_val]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero,
        SimpleGraph.degree_eq_sum_if_adj (G := cycleGraph 10) (R := ℝ)]
      have hsum : (∑ l : Fin 10, if (G k).Adj i l then (1 / 10 : ℝ) * (1 / 2) else 0) =
          (1 / 20 : ℝ) * ∑ l : Fin 10, if (cycleGraph 10).Adj i l then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hadj : (cycleGraph 10).Adj i l
        · have hadj' : (G k).Adj i l := hadj
          simp only [hadj, hadj', ↓reduceIte]
          ring
        · have hadj' : ¬ (G k).Adj i l := hadj
          simp only [hadj, hadj', ↓reduceIte, mul_zero]
      rw [hsum]
    · simp only [hij, ↓reduceIte, zero_sub, mul_neg, sub_neg_eq_add, zero_add]
      by_cases hadj : (cycleGraph 10).Adj i j
      · have hadj' : (G k).Adj i j := hadj
        simp only [hadj, hadj', ↓reduceIte]
        ring
      · have hadj' : ¬ (G k).Adj i j := hadj
        simp only [hadj, hadj', ↓reduceIte, mul_zero]
  have hEW_ds : ∀ k : ℕ, expectedStepWeightMatrix μ W k ∈ doublyStochastic ℝ (Fin 10) := fun k ↦ by
    rw [hEW_eq k]
    refine laplacianWeightMatrix_mem_doublyStochastic (cycleGraph 10) (by norm_num) fun i ↦ ?_
    rw [SimpleGraph.cycleGraph_degree_three_le]
    norm_num
  have hmax : (1 / 20 : ℝ) * (cycleGraph 10).maxLapEigenvalue < 1 := by
    rw [SimpleGraph.maxLapEigenvalue_cycleGraph_ten]
    norm_num
  obtain ⟨hδ_pos, hδ_lt, hcontr⟩ := isMeanZeroContraction_laplacianWeightMatrix
    (SimpleGraph.connected_cycleGraph_of_ge_three (by omega : 3 ≤ 10))
    (by norm_num : (0 : ℝ) < 1 / 20) hmax
  have hcontr0 : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      IsMeanZeroContraction (expectedStepWeightMatrix μ W 0) (1 - δ) := by
    rw [hEW_eq 0]
    exact ⟨_, hδ_pos, hδ_lt, hcontr⟩
  have hmean_iter : ∀ k : ℕ,
      (∫ ω : EdgeFailureSpace (Fin 10), randomConsensusProcess W f 0 k ω ∂μ) =
        fun _ ↦ (k : ℝ) * 3 := by
    intro k
    rw [integral_randomConsensusProcess_eq_timeVarying q hW_meas hW_ds f 0 k]
    induction k with
    | zero =>
      ext i
      simp
    | succ k ih =>
      rw [timeVaryingConsensusIterate_succ, ih, mulVec_const_of_mem_doublyStochastic (hEW_ds k)]
      ext i
      simp only [f, Pi.add_apply, Nat.cast_add, Nat.cast_one]
      ring
  refine ⟨hG_conn, hq_fail, hW_ds, hW_adapt, hEW_eq 0, hcontr0, hmean_iter, fun i ↦ ?_⟩
  have htend :
      Tendsto (fun k : ℕ ↦
        (∫ ω : EdgeFailureSpace (Fin 10), randomConsensusProcess W f 0 k ω ∂μ) i) atTop atTop := by
    have hrew :
        (fun k : ℕ ↦
          (∫ ω : EdgeFailureSpace (Fin 10), randomConsensusProcess W f 0 k ω ∂μ) i) =
          fun k : ℕ ↦ (k : ℝ) * 3 := by
      ext k
      exact congr_fun (hmean_iter k) i
    rw [hrew]
    exact tendsto_natCast_atTop_atTop.atTop_mul_pos (by norm_num : (0 : ℝ) < 3) tendsto_const_nhds
  exact ⟨htend, not_tendsto_nhds_of_tendsto_atTop htend 3⟩

/-- **Formal Refutation of Theorem 4 on Literal Equation (355) (`localDiffUpdateIterate`,
`lines 319–355`)**:
Even with deterministic zero link failures ($p_{ij}(t) = 0 < 1$ so $\mathcal{G}_t = C_{10}$ is
connected at every step) and exact consistent predictor $\mathbf{f} = 3\mathbf{1}$, literal
equation (355) (`localDiffUpdateIterate`) diverges at rate $2^k$ from `altVec 10`. -/
theorem thm4_refuted_localDiffUpdate_failures :
    let G := cycleGraph 10
    let α := cycleNeighborWeights 10
    G.Connected ∧
    (α.IsSymm ∧ (∀ i l, 0 ≤ α i l) ∧ (∀ i l, l ∉ G.neighborFinset i → α i l = 0) ∧
      (∀ i, ∑ l ∈ G.neighborFinset i, α i l = 1)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ i : Fin 10,
      |localDiffUpdateIterate G α (fun _ ↦ 3) (altVec 10) k i - 3| = 2 ^ k) ∧
    (∀ i : Fin 10,
      ¬ Tendsto (fun k : ℕ ↦ localDiffUpdateIterate G α (fun _ ↦ 3) (altVec 10) k i)
        atTop (nhds 3)) := by
  have h := cor1_refuted_localDiffUpdate
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Formal Refutation of Theorem 4 Union-Graph & Cesàro Eigenvalue Claim (`lines 350, 365–366`)**:
Even when $\mathcal{G}^\infty = \bigcup_{t=0}^\infty \mathcal{G}_t = C_{10}$ is connected,
each $\mathbf{W}_t$ is doubly stochastic and adapted to $\mathcal{G}_t$ (`line 352`), and each
active edge of $\mathcal{G}_t$ fails with probability $0 < 1$ (`line 351`), taking
$\mathcal{G}_0 = C_{10}$ and $\mathcal{G}_{t+1} = \bot$ ($\mathbf{W}_{t+1} = \mathbf{I}$)
produces:
1. Cesàro averages $\overline{\mathbf{W}}^{(K)}$ converging to $\mathbf{I}$ (`line 365`), whose
   eigenvalue $1$ has full multiplicity $10$ (both `1` and non-constant `altVec 10` are
   $1$-eigenvectors), directly refuting the `line 365` claim that $\overline{\mathbf{W}}^\infty$
   has a single eigenvalue equal to $1$ and all others strictly less than $1$.
2. For pure consensus ($\mathbf{f} = 0$) from `altVec 10`, every iterate $k \ge 1$ freezes at
   $\frac{3}{5}\mathrm{altVec}\ 10$ with consensus error $6/5 > 0$, failing to reach consensus. -/
theorem thm4_refuted_unionGraph_cesaro_freeze :
    let G : TimeVaryingGraph (Fin 10) := fun t ↦ if t = 0 then cycleGraph 10 else ⊥
    let W : ℕ → Matrix (Fin 10) (Fin 10) ℝ :=
      fun t ↦ if t = 0 then laplacianWeightMatrix (cycleGraph 10) (1 / 10) else 1
    (unionGraph G).Connected ∧
    (∀ t : ℕ, W t ∈ doublyStochastic ℝ (Fin 10)) ∧
    (∀ t : ℕ, ∀ i j : Fin 10, i ≠ j → ¬ (G t).Adj i j → W t i j = 0) ∧
    (∀ K : ℕ, 1 ≤ K →
      cesaroWeightMatrix W K =
        (K : ℝ)⁻¹ • laplacianWeightMatrix (cycleGraph 10) (1 / 10) +
          (((K - 1 : ℕ) : ℝ) / (K : ℝ)) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) ∧
    (∀ i j : Fin 10,
      Tendsto (fun K : ℕ ↦ cesaroWeightMatrix W K i j) atTop
        (nhds ((1 : Matrix (Fin 10) (Fin 10) ℝ) i j))) ∧
    (Module.End.HasEigenvalue (Matrix.toLin' (1 : Matrix (Fin 10) (Fin 10) ℝ)) 1 ∧
      ((1 : Matrix (Fin 10) (Fin 10) ℝ) *ᵥ altVec 10 = (1 : ℝ) • altVec 10 ∧
        ¬ ∃ c : ℝ, IsConsensusVector (altVec 10) c)) ∧
    (∀ k : ℕ, 1 ≤ k →
      pairwiseConsensusError (timeVaryingConsensusIterate W 0 (altVec 10) k) = 6 / 5) := by
  intro G W
  have hG_conn : (unionGraph G).Connected := by
    have hle : cycleGraph 10 ≤ unionGraph G := by
      have h0 : G 0 = cycleGraph 10 := by simp [G]
      rw [← h0]
      exact le_unionGraph G 0
    exact (SimpleGraph.connected_cycleGraph_of_ge_three (by omega : 3 ≤ 10)).mono hle
  have hW_ds : ∀ t : ℕ, W t ∈ doublyStochastic ℝ (Fin 10) := by
    intro t
    by_cases ht : t = 0
    · simp only [W, ht, ↓reduceIte]
      refine laplacianWeightMatrix_mem_doublyStochastic (cycleGraph 10) (by norm_num) fun i ↦ ?_
      rw [SimpleGraph.cycleGraph_degree_three_le]
      norm_num
    · simp only [W, ht, ↓reduceIte]
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ by simp [Matrix.one_apply], fun j ↦ by simp [Matrix.one_apply]⟩
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
  have hW_adapt : ∀ t : ℕ, ∀ i j : Fin 10, i ≠ j → ¬ (G t).Adj i j → W t i j = 0 := by
    intro t i j hij hadj
    by_cases ht : t = 0
    · simp only [G, ht, ↓reduceIte] at hadj
      simp only [W, ht, ↓reduceIte, laplacianWeightMatrix_def, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, hij, ↓reduceIte,
        hadj, mul_zero, sub_zero]
    · simp only [W, ht, ↓reduceIte, Matrix.one_apply, hij, ↓reduceIte]
  have hcesaro : ∀ K : ℕ, 1 ≤ K →
      cesaroWeightMatrix W K =
        (K : ℝ)⁻¹ • laplacianWeightMatrix (cycleGraph 10) (1 / 10) +
          (((K - 1 : ℕ) : ℝ) / (K : ℝ)) • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
    intro K hK
    have hrange : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 K := by simp
    have hsum_eq : ∑ t ∈ Finset.range K, W t =
        laplacianWeightMatrix (cycleGraph 10) (1 / 10) +
          ((K - 1 : ℕ) : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
      rw [hrange, Finset.sum_insert h0_not]
      have h0 : W 0 = laplacianWeightMatrix (cycleGraph 10) (1 / 10) := by simp [W]
      have hrest : ∑ t ∈ Finset.Ico 1 K, W t =
          ((K - 1 : ℕ) : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
        have hcongr : ∑ t ∈ Finset.Ico 1 K, W t =
            ∑ _t ∈ Finset.Ico 1 K, (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht0 : t ≠ 0 := by
            rw [Finset.mem_Ico] at ht
            omega
          simp [W, ht0]
        rw [hcongr, Finset.sum_const, Nat.card_Ico, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [h0, hrest]
    rw [cesaroWeightMatrix_def, hsum_eq, smul_add, smul_smul, mul_comm (K : ℝ)⁻¹, ← div_eq_mul_inv]
  have htend_cesaro : ∀ i j : Fin 10,
      Tendsto (fun K : ℕ ↦ cesaroWeightMatrix W K i j) atTop
        (nhds ((1 : Matrix (Fin 10) (Fin 10) ℝ) i j)) := by
    intro i j
    have hev : ∀ᶠ K : ℕ in atTop,
        cesaroWeightMatrix W K i j =
          (K : ℝ)⁻¹ * laplacianWeightMatrix (cycleGraph 10) (1 / 10) i j +
            (1 - (K : ℝ)⁻¹) * (1 : Matrix (Fin 10) (Fin 10) ℝ) i j := by
      filter_upwards [eventually_ge_atTop 1] with K hK
      have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub_cast : (((K - 1 : ℕ) : ℝ) / (K : ℝ)) = 1 - (K : ℝ)⁻¹ := by
        rw [Nat.cast_sub hK, Nat.cast_one]
        field_simp [hK_ne]
      rw [hcesaro K hK, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, hsub_cast]
    rw [tendsto_congr' hev]
    have hinv : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht1 : Tendsto (fun K : ℕ ↦
        (K : ℝ)⁻¹ * laplacianWeightMatrix (cycleGraph 10) (1 / 10) i j) atTop (nhds 0) := by
      simpa using hinv.mul_const (laplacianWeightMatrix (cycleGraph 10) (1 / 10) i j)
    have ht2 : Tendsto (fun K : ℕ ↦
        (1 - (K : ℝ)⁻¹) * (1 : Matrix (Fin 10) (Fin 10) ℝ) i j) atTop
          (nhds ((1 : Matrix (Fin 10) (Fin 10) ℝ) i j)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const
        ((1 : Matrix (Fin 10) (Fin 10) ℝ) i j)
    simpa using ht1.add ht2
  have heig1 : Module.End.HasEigenvalue (Matrix.toLin' (1 : Matrix (Fin 10) (Fin 10) ℝ)) 1 := by
    rw [hasEigenvalue_toLin'_iff]
    refine ⟨(1 : Fin 10 → ℝ), ?_, by simp⟩
    intro h0
    have := congr_fun h0 ⟨0, by omega⟩
    simp at this
  have halt_eig : (1 : Matrix (Fin 10) (Fin 10) ℝ) *ᵥ altVec 10 = (1 : ℝ) • altVec 10 := by
    simp
  have halt_not_cons : ¬ ∃ c : ℝ, IsConsensusVector (altVec 10) c := by
    rintro ⟨c, hc⟩
    rw [isConsensusVector_iff] at hc
    have h0 := hc ⟨0, by omega⟩
    have h1 := hc ⟨1, by omega⟩
    simp only [altVec_apply, pow_zero, pow_one] at h0 h1
    linarith
  have hL_eig : (cycleGraph 10).lapMatrix ℝ *ᵥ altVec 10 = (4 : ℝ) • altVec 10 := by
    ext i
    have h1 : (1 : Fin 10).val = 1 := by simp
    have hsub : altVec 10 (i - 1) = -altVec 10 i := by
      simp only [altVec_apply, Fin.val_sub, h1]
      by_cases hx0 : i.val = 0
      · rw [hx0, show (10 - 1 + 0) % 10 = 9 from by decide]
        norm_num
      · have hix : i.val < 10 := i.isLt
        have hmod : (10 - 1 + i.val) % 10 = i.val - 1 := by omega
        rw [hmod]
        conv_rhs => rw [show i.val = (i.val - 1) + 1 by omega, pow_succ]
        ring
    have hadd : altVec 10 (i + 1) = -altVec 10 i := by
      simp only [altVec_apply, Fin.val_add, h1]
      by_cases hxl : i.val = 9
      · rw [hxl, show (9 + 1) % 10 = 0 from by decide]
        norm_num
      · have hix : i.val < 10 := i.isLt
        rw [Nat.mod_eq_of_lt (by omega), pow_succ]
        ring
    have hne : i - 1 ≠ i + 1 := by
      simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
      exact ne_of_beq_false rfl
    rw [lapMatrix_mulVec_apply, SimpleGraph.cycleGraph_degree_three_le,
      SimpleGraph.cycleGraph_neighborFinset, Finset.sum_pair hne, Pi.smul_apply, smul_eq_mul,
      hsub, hadd]
    push_cast
    ring
  have hW0_eig : laplacianWeightMatrix (cycleGraph 10) (1 / 10) *ᵥ altVec 10 =
      (3 / 5 : ℝ) • altVec 10 := by
    rw [laplacianWeightMatrix_def, sub_mulVec, one_mulVec, smul_mulVec, hL_eig, smul_smul]
    ext i
    simp
    ring
  have hiter_freeze : ∀ k : ℕ, 1 ≤ k →
      timeVaryingConsensusIterate W 0 (altVec 10) k = (3 / 5 : ℝ) • altVec 10 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        rw [timeVaryingConsensusIterate_succ, timeVaryingConsensusIterate_zero, add_zero]
        simpa [W] using hW0_eig
      · have hk1 : 1 ≤ k := by omega
        rw [timeVaryingConsensusIterate_succ, ih hk1, add_zero]
        have hWk : W k = (1 : Matrix (Fin 10) (Fin 10) ℝ) := by simp [W, hk0]
        rw [hWk, one_mulVec]
  have herr_freeze : ∀ k : ℕ, 1 ≤ k →
      pairwiseConsensusError (timeVaryingConsensusIterate W 0 (altVec 10) k) = 6 / 5 := by
    intro k hk
    rw [hiter_freeze k hk]
    refine pairwiseConsensusError_eq_of_pair _ (fun i l ↦ ?_) ?_
    · have hi : |altVec 10 i| = 1 := by simp [altVec_apply]
      have hl : |altVec 10 l| = 1 := by simp [altVec_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (3 / 5 : ℝ) * altVec 10 i - (3 / 5 : ℝ) * altVec 10 l =
          (3 / 5 : ℝ) * (altVec 10 i - altVec 10 l) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
      linarith [abs_sub (altVec 10 i) (altVec 10 l)]
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, altVec_apply, pow_zero, mul_one, pow_one, mul_neg]
      norm_num
  exact ⟨hG_conn, hW_ds, hW_adapt, hcesaro, htend_cesaro,
    ⟨heig1, halt_eig, halt_not_cons⟩, herr_freeze⟩

end RefutationsThm4

/-! ### 2. External Erratum-Repair Robust Convergence (`timeVaryingDampedIterate`) -/

section ExternalErratumRepairRobust

variable {V : Type*} [Fintype V]

/-- Time-varying external erratum-repair anchored/damped expected trajectory:
$$\bar{\boldsymbol{\lambda}}^{(k+1)} =
  (1 - \gamma)\overline{\mathbf{W}}_k \bar{\boldsymbol{\lambda}}^{(k)} + \gamma \mathbf{f}.$$ -/
def timeVaryingDampedIterate (γ : ℝ) (W : ℕ → Matrix V V ℝ) (f lam₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => lam₀
  | k + 1 => dampedConsensusStep γ (W k) f (timeVaryingDampedIterate γ W f lam₀ k)

/-- Base case $k = 0$ of `timeVaryingDampedIterate`. -/
@[simp, grind =]
theorem timeVaryingDampedIterate_zero (γ : ℝ) (W : ℕ → Matrix V V ℝ)
    (f lam₀ : V → ℝ) :
    timeVaryingDampedIterate γ W f lam₀ 0 = lam₀ := by
  rfl

/-- Successor step $k + 1$ of `timeVaryingDampedIterate`. -/
@[simp, grind =]
theorem timeVaryingDampedIterate_succ (γ : ℝ) (W : ℕ → Matrix V V ℝ)
    (f lam₀ : V → ℝ) (k : ℕ) :
    timeVaryingDampedIterate γ W f lam₀ (k + 1) =
      dampedConsensusStep γ (W k) f (timeVaryingDampedIterate γ W f lam₀ k) := by
  rfl

variable [DecidableEq V]

/-- **External Erratum Repair (Time-Varying Consensus Error Decay under Constant `f`)**:
If $\overline{\mathbf{W}}_k$ has uniform mean-zero contraction factor $\rho \in [0, 1)$ and
additionally $e_2(\mathbf{f}) = 0$, then $e_2(\bar{\boldsymbol{\lambda}}^{(k)}) \le
\rho^k e_2(\bar{\boldsymbol{\lambda}}^{(0)}) \to 0$. -/
theorem erratumRepair_timeVarying_consensus_error_decay
    {W : ℕ → Matrix V V ℝ} {ρ : ℝ}
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hW_contr : ∀ k : ℕ, IsMeanZeroContraction (W k) ρ)
    {f : V → ℝ} (hf : l2ConsensusError f = 0) (lam₀ : V → ℝ) :
    (∀ k : ℕ, l2ConsensusError (timeVaryingConsensusIterate W f lam₀ k) ≤
      ρ ^ k * l2ConsensusError lam₀) ∧
    Tendsto (fun k : ℕ ↦ l2ConsensusError (timeVaryingConsensusIterate W f lam₀ k))
      atTop (nhds 0) := by
  have hbound : ∀ k : ℕ, l2ConsensusError (timeVaryingConsensusIterate W f lam₀ k) ≤
      ρ ^ k * l2ConsensusError lam₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [timeVaryingConsensusIterate_succ, ← matrixConsensusStep_def]
      have h1 := l2ConsensusError_matrixConsensusStep_le (hW_contr k) f
        (timeVaryingConsensusIterate W f lam₀ k)
      rw [hf, add_zero] at h1
      calc l2ConsensusError
            (matrixConsensusStep (W k) f (timeVaryingConsensusIterate W f lam₀ k))
          ≤ ρ * l2ConsensusError (timeVaryingConsensusIterate W f lam₀ k) := h1
        _ ≤ ρ * (ρ ^ k * l2ConsensusError lam₀) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ ^ (k + 1) * l2ConsensusError lam₀ := by ring
  refine ⟨hbound, ?_⟩
  have htend : Tendsto (fun k : ℕ ↦ ρ ^ k * l2ConsensusError lam₀) atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const (l2ConsensusError lam₀)
  exact squeeze_zero (fun _ ↦ l2ConsensusError_nonneg _) hbound htend

/-- **External Erratum Repair (Robust Convergence in Expectation with Damping)**:
When each doubly stochastic expected weight matrix $\overline{\mathbf{W}}_k$ satisfies
`IsMeanZeroContraction (W k) ρ` ($\rho \le 1$) and damping $\gamma \in (0, 1)$ is applied with
exact estimator $\mathbf{f} = \lambda^*\mathbf{1}$, `timeVaryingDampedIterate` converges
componentwise to $\lambda^* \mathbf{1}$. -/
theorem erratumRepair_dampedConsensus_robust_expectation
    {W : ℕ → Matrix V V ℝ}
    (hW_ds : ∀ k : ℕ, W k ∈ doublyStochastic ℝ V) {ρ γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ 1)
    (hW_contr : ∀ k : ℕ, IsMeanZeroContraction (W k) ρ)
    (lamStar : ℝ) (lam₀ : V → ℝ) (i : V) :
    (∀ k : ℕ,
      estimationError (timeVaryingDampedIterate γ W (fun _ ↦ lamStar) lam₀ k) lamStar i ≤
        ((1 - γ) * ρ) ^ k * l2ConsensusError lam₀ +
          (1 - γ) ^ k * |agentMean lam₀ - lamStar|) ∧
    Tendsto (fun k : ℕ ↦ timeVaryingDampedIterate γ W (fun _ ↦ lamStar) lam₀ k i)
      atTop (nhds lamStar) ∧
    IsConsensusVector (fun _ : V ↦ lamStar) lamStar := by
  have : Nonempty V := ⟨i⟩
  have h1_sub_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have h1_sub_lt : 1 - γ < 1 := by linarith
  have hρ_eff_nn : 0 ≤ (1 - γ) * ρ := mul_nonneg h1_sub_pos.le hρ_nn
  have hρ_eff_lt : (1 - γ) * ρ < 1 := by
    calc (1 - γ) * ρ ≤ (1 - γ) * 1 := mul_le_mul_of_nonneg_left hρ_le h1_sub_pos.le
      _ < 1 := by linarith
  have hcons_ind : ∀ k : ℕ,
      l2ConsensusError (timeVaryingDampedIterate γ W (fun _ ↦ lamStar) lam₀ k) ≤
        ((1 - γ) * ρ) ^ k * l2ConsensusError lam₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [timeVaryingDampedIterate_succ]
      have h1 := l2ConsensusError_dampedConsensusStep_le hγ_pos.le hγ_lt.le (hW_contr k)
        (fun _ ↦ lamStar) (timeVaryingDampedIterate γ W (fun _ ↦ lamStar) lam₀ k)
      rw [l2ConsensusError_const, mul_zero, add_zero] at h1
      calc l2ConsensusError
            (dampedConsensusStep γ (W k) (fun _ ↦ lamStar)
              (timeVaryingDampedIterate γ W (fun _ ↦ lamStar) lam₀ k))
          ≤ ((1 - γ) * ρ) *
              l2ConsensusError (timeVaryingDampedIterate γ W (fun _ ↦ lamStar) lam₀ k) := h1
        _ ≤ ((1 - γ) * ρ) * (((1 - γ) * ρ) ^ k * l2ConsensusError lam₀) :=
            mul_le_mul_of_nonneg_left ih hρ_eff_nn
        _ = ((1 - γ) * ρ) ^ (k + 1) * l2ConsensusError lam₀ := by ring
  have hmean_ind : ∀ k : ℕ,
      agentMean (timeVaryingDampedIterate γ W (fun _ ↦ lamStar) lam₀ k) - lamStar =
        (1 - γ) ^ k * (agentMean lam₀ - lamStar) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [timeVaryingDampedIterate_succ, agentMean_dampedConsensusStep (hW_ds k), agentMean_const]
      have hlin :
          (1 - γ) * agentMean (timeVaryingDampedIterate γ W (fun _ ↦ lamStar) lam₀ k) +
              γ * lamStar - lamStar =
            (1 - γ) *
              (agentMean (timeVaryingDampedIterate γ W (fun _ ↦ lamStar) lam₀ k) - lamStar) := by
        ring
      rw [hlin, ih]
      ring
  have hbound : ∀ k : ℕ,
      estimationError (timeVaryingDampedIterate γ W (fun _ ↦ lamStar) lam₀ k) lamStar i ≤
        ((1 - γ) * ρ) ^ k * l2ConsensusError lam₀ +
          (1 - γ) ^ k * |agentMean lam₀ - lamStar| := fun k ↦ by
    refine (estimationError_le_l2ConsensusError_add_abs_agentMean_sub _ lamStar i).trans ?_
    have hm :
        |agentMean (timeVaryingDampedIterate γ W (fun _ ↦ lamStar) lam₀ k) - lamStar| =
          (1 - γ) ^ k * |agentMean lam₀ - lamStar| := by
      rw [hmean_ind k, abs_mul, abs_of_nonneg (pow_nonneg h1_sub_pos.le k)]
    linarith [hcons_ind k]
  refine ⟨hbound, ?_, isConsensusVector_const lamStar⟩
  rw [← tendsto_sub_nhds_zero_iff]
  have htend :
      Tendsto (fun k : ℕ ↦
        ((1 - γ) * ρ) ^ k * l2ConsensusError lam₀ +
          (1 - γ) ^ k * |agentMean lam₀ - lamStar|) atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_eff_nn hρ_eff_lt).mul_const
      (l2ConsensusError lam₀)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one h1_sub_pos.le h1_sub_lt).mul_const
      |agentMean lam₀ - lamStar|
    simpa using h1.add h2
  exact squeeze_zero_norm
    (fun k ↦ by simpa [Real.norm_eq_abs, estimationError_def] using hbound k) htend

private lemma integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg_int : Integrable g μ) (hg_sq : Integrable (fun ω ↦ (g ω) ^ 2) μ) :
    ∫ ω, g ω ∂μ ≤ Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  set c : ℝ := ∫ ω, g ω ∂μ
  have hnonneg : 0 ≤ ∫ ω, (g ω) ^ 2 - 2 * c * g ω + c ^ 2 ∂μ := by
    refine integral_nonneg fun ω ↦ ?_
    have hsq : (g ω) ^ 2 - 2 * c * g ω + c ^ 2 = (g ω - c) ^ 2 := by ring
    rw [hsq]
    exact sq_nonneg _
  have hsub_int : Integrable (fun ω ↦ (g ω) ^ 2 - 2 * c * g ω) μ :=
    hg_sq.sub (hg_int.const_mul (2 * c))
  have hexpand :
      ∫ ω, (g ω) ^ 2 - 2 * c * g ω + c ^ 2 ∂μ =
        (∫ ω, (g ω) ^ 2 ∂μ) - c ^ 2 := by
    rw [integral_add hsub_int (integrable_const (c ^ 2)),
      integral_sub hg_sq (hg_int.const_mul (2 * c)), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, (g ω) ^ 2 ∂μ) - 2 * c * c + c ^ 2 = (∫ ω, (g ω) ^ 2 ∂μ) - c ^ 2
    ring
  have hsq_le : c ^ 2 ≤ ∫ ω, (g ω) ^ 2 ∂μ := by linarith [hnonneg, hexpand]
  exact Real.le_sqrt_of_sq_le hsq_le

private lemma l2ConsensusError_sq_le_sum_sub_sq
    [Nonempty V] (x : V → ℝ) (c : ℝ) :
    l2ConsensusError x ^ 2 ≤ ∑ v : V, (x v - c) ^ 2 := by
  rw [l2ConsensusError_sq]
  have hsum_zero : ∑ v : V, (x v - agentMean x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, agentMean_def]
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
    ring
  have hdecomp :
      ∑ v : V, (x v - c) ^ 2 =
        (∑ v : V, ((Matrix.centeringProj V *ᵥ x) v) ^ 2) +
          (Fintype.card V : ℝ) * (agentMean x - c) ^ 2 := by
    have hpt : ∀ v : V, (x v - c) ^ 2 =
        ((Matrix.centeringProj V *ᵥ x) v) ^ 2 +
          2 * (agentMean x - c) * (x v - agentMean x) + (agentMean x - c) ^ 2 := fun v ↦ by
      rw [centeringProj_mulVec_eq_sub_agentMean]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnn : 0 ≤ (Fintype.card V : ℝ) * (agentMean x - c) ^ 2 := by positivity
  linarith

omit [DecidableEq V] in
private lemma integrable_dampedConsensusIterate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (γ : ℝ) (W : Matrix V V ℝ)
    (f : Ω → V → ℝ) (hf_int : ∀ v : V, Integrable (fun ω ↦ f ω v) μ)
    (lam₀ : V → ℝ) (k : ℕ) :
    ∀ i : V, Integrable (fun ω ↦ dampedConsensusIterate γ W (f ω) lam₀ k i) μ := by
  induction k with
  | zero =>
    intro i
    simp
  | succ k ih =>
    intro i
    have hrew : (fun ω ↦ dampedConsensusIterate γ W (f ω) lam₀ (k + 1) i) =
        fun ω ↦ (1 - γ) * (∑ j : V, W i j * dampedConsensusIterate γ W (f ω) lam₀ k j) +
          γ * f ω i := by
      ext ω
      simp [dampedConsensusIterate_succ, Matrix.mulVec, dotProduct]
    rw [hrew]
    refine Integrable.add ?_ ((hf_int i).const_mul γ)
    refine (integrable_finsetSum _ fun j _ ↦ (ih j).const_mul (W i j)).const_mul (1 - γ)

/-- **External Erratum Repair (Stochastic Assumption-4 Expectation Error Bound)**:
For a random neural-network estimator `f : Ω → V → ℝ` on a probability space `(Ω, μ)` satisfying
the finite second-moment / Assumption-4 variance bound
$\mathbb{E}[(f_v - \lambda_j^*)^2] \le \sigma^2$ for every agent $v \in V$ (for example, unbiased
estimators $\mathbb{E}[f_v] = \lambda_j^*$ with $\mathrm{Var}[f_v] \le \sigma^2$), the expected
estimation error of `dampedConsensusIterate γ W (f ω) lam₀ k` satisfies
$$\mathbb{E}\left[\epsilon_j^{(i, k)}\right] \le
  e_2(\boldsymbol{\lambda}_j^{(0)}) ((1 - \gamma)\rho)^k +
  \left|\bar{\lambda}_j^{(0)} - \lambda_j^*\right| (1 - \gamma)^k +
  \left(1 + \frac{\gamma \sqrt{|V|}}{1 - (1 - \gamma)\rho}\right) \sigma.$$ -/
theorem erratumRepair_dampedConsensus_stochastic_error_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Matrix V V ℝ} (hW : W ∈ doublyStochastic ℝ V) {ρ γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (hρ : IsMeanZeroContraction W ρ) (hρ_le : ρ ≤ 1)
    {f : Ω → V → ℝ} {lamStar σ : ℝ} (hσ : 0 ≤ σ)
    (hf_meas : ∀ v : V, AEStronglyMeasurable (fun ω ↦ f ω v) μ)
    (hf_sq_int : ∀ v : V, Integrable (fun ω ↦ (f ω v - lamStar) ^ 2) μ)
    (hf_sq_le : ∀ v : V, ∫ ω, (f ω v - lamStar) ^ 2 ∂μ ≤ σ ^ 2)
    (lam₀ : V → ℝ) (k : ℕ) (i : V) :
    (∫ ω, estimationError (dampedConsensusIterate γ W (f ω) lam₀ k) lamStar i ∂μ) ≤
      l2ConsensusError lam₀ * ((1 - γ) * ρ) ^ k +
        |agentMean lam₀ - lamStar| * (1 - γ) ^ k +
        (1 + γ * Real.sqrt (Fintype.card V : ℝ) / (1 - (1 - γ) * ρ)) * σ := by
  have : Nonempty V := ⟨i⟩
  have h1_sub_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have h1_sub_lt : 1 - γ < 1 := by linarith
  have hρ_eff_lt : (1 - γ) * ρ < 1 := by
    calc (1 - γ) * ρ ≤ (1 - γ) * 1 := mul_le_mul_of_nonneg_left hρ_le h1_sub_pos.le
      _ < 1 := by linarith
  have h1_sub_ρ_pos : 0 < 1 - (1 - γ) * ρ := sub_pos.mpr hρ_eff_lt
  have hf_abs_int : ∀ v : V, Integrable (fun ω ↦ |f ω v - lamStar|) μ := fun v ↦ by
    have hm : AEStronglyMeasurable (fun ω ↦ |f ω v - lamStar|) μ :=
      continuous_abs.comp_aestronglyMeasurable ((hf_meas v).sub aestronglyMeasurable_const)
    refine ((integrable_const (1 : ℝ)).add (hf_sq_int v)).mono' hm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|f ω v - lamStar| - 1), sq_abs (f ω v - lamStar)]
  have hf_int : ∀ v : V, Integrable (fun ω ↦ f ω v) μ := fun v ↦ by
    have hsub : Integrable (fun ω ↦ f ω v - lamStar) μ := by
      refine (hf_abs_int v).mono' ((hf_meas v).sub aestronglyMeasurable_const)
        (ae_of_all _ fun ω ↦ ?_)
      simp [Real.norm_eq_abs]
    have hadd := hsub.add (integrable_const lamStar)
    convert hadd using 1
    ext ω
    simp
  have hiter_int :
      Integrable (fun ω ↦ estimationError (dampedConsensusIterate γ W (f ω) lam₀ k) lamStar i)
        μ := by
    have hsub := (integrable_dampedConsensusIterate γ W f hf_int lam₀ k i).sub
      (integrable_const lamStar)
    simpa only [estimationError_def, Pi.sub_apply] using hsub.abs
  have hsum_sq_int : Integrable (fun ω ↦ ∑ v : V, (f ω v - lamStar) ^ 2) μ :=
    integrable_finsetSum _ fun v _ ↦ hf_sq_int v
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2)) μ := by
    have hm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hsum_sq_int.aestronglyMeasurable
    refine ((integrable_const (1 : ℝ)).add hsum_sq_int).mono' hm (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ ∑ v : V, (f ω v - lamStar) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [Real.sq_sqrt hnn, sq_nonneg (Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2) - 1)]
  let C₀ : ℝ := l2ConsensusError lam₀ * ((1 - γ) * ρ) ^ k + |agentMean lam₀ - lamStar| * (1 - γ) ^ k
  let cγ : ℝ := γ / (1 - (1 - γ) * ρ)
  have hpt : ∀ ω : Ω,
      estimationError (dampedConsensusIterate γ W (f ω) lam₀ k) lamStar i ≤
        C₀ + cγ * Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2) +
          (Fintype.card V : ℝ)⁻¹ * ∑ v : V, |f ω v - lamStar| := fun ω ↦ by
    refine (estimationError_le_l2ConsensusError_add_abs_agentMean_sub _ lamStar i).trans ?_
    have hcons :
        l2ConsensusError (dampedConsensusIterate γ W (f ω) lam₀ k) ≤
          ((1 - γ) * ρ) ^ k * l2ConsensusError lam₀ +
            cγ * Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2) := by
      refine (l2ConsensusError_dampedConsensusIterate_le hγ_pos.le hγ_lt.le hρ hρ_eff_lt
        (f ω) lam₀ k).trans ?_
      have hl2_le : l2ConsensusError (f ω) ≤ Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2) :=
        Real.le_sqrt_of_sq_le (l2ConsensusError_sq_le_sum_sub_sq (f ω) lamStar)
      have hdiv :
          γ * l2ConsensusError (f ω) / (1 - (1 - γ) * ρ) ≤
            cγ * Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2) := by
        calc γ * l2ConsensusError (f ω) / (1 - (1 - γ) * ρ)
            = cγ * l2ConsensusError (f ω) := by simp [cγ]; ring
          _ ≤ cγ * Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2) :=
              mul_le_mul_of_nonneg_left hl2_le (div_nonneg hγ_pos.le h1_sub_ρ_pos.le)
      linarith
    have hmean :
        |agentMean (dampedConsensusIterate γ W (f ω) lam₀ k) - lamStar| ≤
          (1 - γ) ^ k * |agentMean lam₀ - lamStar| +
            (Fintype.card V : ℝ)⁻¹ * ∑ v : V, |f ω v - lamStar| := by
      rw [agentMean_dampedConsensusIterate_sub hW γ (f ω) lam₀ lamStar k]
      refine (abs_add_le _ _).trans ?_
      have h1 : |(1 - γ) ^ k * (agentMean lam₀ - lamStar)| =
          (1 - γ) ^ k * |agentMean lam₀ - lamStar| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg h1_sub_pos.le _)]
      have hpow_le : (1 - γ) ^ k ≤ 1 := pow_le_one₀ h1_sub_pos.le h1_sub_lt.le
      have hpow_nn : 0 ≤ (1 - γ) ^ k := pow_nonneg h1_sub_pos.le _
      have habs1 : |1 - (1 - γ) ^ k| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hmean_f :
          |agentMean (f ω) - lamStar| ≤ (Fintype.card V : ℝ)⁻¹ * ∑ v : V, |f ω v - lamStar| := by
        rw [agentMean_def]
        have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
        have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
        have hsub_eq :
            (Fintype.card V : ℝ)⁻¹ * ∑ v : V, f ω v - lamStar =
              (Fintype.card V : ℝ)⁻¹ * ∑ v : V, (f ω v - lamStar) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub]
          field_simp
        rw [hsub_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (inv_nonneg.mpr hcard_pos.le)
      calc |(1 - γ) ^ k * (agentMean lam₀ - lamStar)| +
            |(1 - (1 - γ) ^ k) * (agentMean (f ω) - lamStar)|
          = (1 - γ) ^ k * |agentMean lam₀ - lamStar| +
              |1 - (1 - γ) ^ k| * |agentMean (f ω) - lamStar| := by rw [h1, abs_mul]
        _ ≤ (1 - γ) ^ k * |agentMean lam₀ - lamStar| +
              1 * ((Fintype.card V : ℝ)⁻¹ * ∑ v : V, |f ω v - lamStar|) := by
            gcongr
        _ = (1 - γ) ^ k * |agentMean lam₀ - lamStar| +
              (Fintype.card V : ℝ)⁻¹ * ∑ v : V, |f ω v - lamStar| := by ring
    dsimp [C₀]
    linarith
  have hrhs_int :
      Integrable (fun ω ↦ C₀ + cγ * Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2) +
        (Fintype.card V : ℝ)⁻¹ * ∑ v : V, |f ω v - lamStar|) μ :=
    ((integrable_const C₀).add (hsqrt_int.const_mul cγ)).add
      ((integrable_finsetSum _ fun v _ ↦ hf_abs_int v).const_mul _)
  have hint_mono := integral_mono hiter_int hrhs_int hpt
  have hexp_abs : ∀ v : V, ∫ ω, |f ω v - lamStar| ∂μ ≤ σ := fun v ↦ by
    have hsq_eq : (fun ω ↦ |f ω v - lamStar| ^ 2) = fun ω ↦ (f ω v - lamStar) ^ 2 := by
      ext ω; exact sq_abs _
    have h1 := integral_le_sqrt_integral_sq (hf_abs_int v) (by simpa [hsq_eq] using hf_sq_int v)
    rw [hsq_eq] at h1
    exact h1.trans ((Real.sqrt_le_sqrt (hf_sq_le v)).trans (by rw [Real.sqrt_sq hσ]))
  have hexp_sqrt :
      ∫ ω, Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2) ∂μ ≤
        Real.sqrt (Fintype.card V : ℝ) * σ := by
    have hsq_eq :
        (fun ω ↦ (Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2)) ^ 2) =
          fun ω ↦ ∑ v : V, (f ω v - lamStar) ^ 2 := by
      ext ω
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h1 := integral_le_sqrt_integral_sq hsqrt_int (by simpa [hsq_eq] using hsum_sq_int)
    rw [hsq_eq, integral_finsetSum _ fun v _ ↦ hf_sq_int v] at h1
    have hsum_le : ∑ v : V, ∫ ω, (f ω v - lamStar) ^ 2 ∂μ ≤ (Fintype.card V : ℝ) * σ ^ 2 := by
      calc ∑ v : V, ∫ ω, (f ω v - lamStar) ^ 2 ∂μ
          ≤ ∑ _v : V, σ ^ 2 := Finset.sum_le_sum fun v _ ↦ hf_sq_le v
        _ = (Fintype.card V : ℝ) * σ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine h1.trans ((Real.sqrt_le_sqrt hsum_le).trans ?_)
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hσ]
  have hexp_mean :
      (Fintype.card V : ℝ)⁻¹ * ∫ ω, ∑ v : V, |f ω v - lamStar| ∂μ ≤ σ := by
    rw [integral_finsetSum _ fun v _ ↦ hf_abs_int v]
    have hsum_le : ∑ v : V, ∫ ω, |f ω v - lamStar| ∂μ ≤ (Fintype.card V : ℝ) * σ := by
      calc ∑ v : V, ∫ ω, |f ω v - lamStar| ∂μ
          ≤ ∑ _v : V, σ := Finset.sum_le_sum fun v _ ↦ hexp_abs v
        _ = (Fintype.card V : ℝ) * σ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    calc (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∫ ω, |f ω v - lamStar| ∂μ
        ≤ (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) * σ) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
      _ = σ := by field_simp
  have hc_int : Integrable (fun ω ↦ C₀ + cγ * Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2)) μ :=
    (integrable_const C₀).add (hsqrt_int.const_mul cγ)
  have hs_int : Integrable (fun ω ↦ (Fintype.card V : ℝ)⁻¹ * ∑ v : V, |f ω v - lamStar|) μ :=
    (integrable_finsetSum _ fun v _ ↦ hf_abs_int v).const_mul _
  have hrhs_eval :
      ∫ ω, C₀ + cγ * Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2) +
          (Fintype.card V : ℝ)⁻¹ * ∑ v : V, |f ω v - lamStar| ∂μ =
        C₀ + cγ * (∫ ω, Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2) ∂μ) +
          (Fintype.card V : ℝ)⁻¹ * (∫ ω, ∑ v : V, |f ω v - lamStar| ∂μ) := by
    rw [integral_add hc_int hs_int,
      integral_add (integrable_const C₀) (hsqrt_int.const_mul cγ),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul]
  rw [hrhs_eval] at hint_mono
  have hcγ_nn : 0 ≤ cγ := div_nonneg hγ_pos.le h1_sub_ρ_pos.le
  calc (∫ ω, estimationError (dampedConsensusIterate γ W (f ω) lam₀ k) lamStar i ∂μ)
      ≤ C₀ + cγ * (∫ ω, Real.sqrt (∑ v : V, (f ω v - lamStar) ^ 2) ∂μ) +
          (Fintype.card V : ℝ)⁻¹ * (∫ ω, ∑ v : V, |f ω v - lamStar| ∂μ) := hint_mono
    _ ≤ C₀ + cγ * (Real.sqrt (Fintype.card V : ℝ) * σ) + σ := by
        gcongr
    _ = l2ConsensusError lam₀ * ((1 - γ) * ρ) ^ k +
          |agentMean lam₀ - lamStar| * (1 - γ) ^ k +
          (1 + γ * Real.sqrt (Fintype.card V : ℝ) / (1 - (1 - γ) * ρ)) * σ := by
        simp only [C₀, cγ]
        ring

end ExternalErratumRepairRobust

end Papers.arxiv_2409_06746
