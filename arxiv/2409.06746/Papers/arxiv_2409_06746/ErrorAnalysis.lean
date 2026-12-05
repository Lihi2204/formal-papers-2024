module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Decentralized Neural
   Networks for Robust and Scalable Eigenvalue Computation", arXiv:2409.06746 (v1),
   https://arxiv.org/abs/2409.06746. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06746.Convergence

/-!
# Mean Drift, Error Decomposition, and Refutations of Corollary 1 & Theorem 2 (`arXiv:2409.06746v1`)

This module formalizes the mean-drift analysis, the §4.2 estimation-error triangle decomposition,
the standard-Lean-axioms Case-2 disproofs of Corollary 1 (`lines 227–270`) and Theorem 2
(`lines 281–295`), and the external anchored/damped erratum-repair bounds for Ronald Katende,
*"Decentralized Neural Networks for Robust and Scalable Eigenvalue Computation"*
(`arXiv:2409.06746v1`).

## Main declarations

1. **Mean drift and error decomposition (§4.1–§4.2)**:
   - `agentMean_matrixConsensusStep`, `agentMean_matrixConsensusIterate`,
     `matrixConsensusIterate_const`, `matrixConsensusIterate_exact_estimator_zero_init`: exact
     linear mean drift $\bar{\lambda}^{(k)} = \bar{\lambda}^{(0)} + k \bar{f}$ for
     $\boldsymbol{\lambda}^{(k+1)} = \mathbf{W}\boldsymbol{\lambda}^{(k)} + \mathbf{f}$.
   - `globalEigenEstimate_error_bound_of_agent_bound`: convex aggregation bound for
     `globalEigenEstimate`.
   - `estimationError_le_l2ConsensusError_add_abs_agentMean_sub`: proof-line (`line 291`) error
     decomposition $\lambda_j^{(i)} - \lambda_j^* = (\lambda_j^{(i)} - \bar{\lambda}_j) +
     (\bar{\lambda}_j - \lambda_j^*)$.
2. **Case-2 refutations of Corollary 1 (`lines 227–270`) and Theorem 2 (`lines 281–295`)**:
   - `cor1_refuted_matrixConsensus_general`, `cor1_refuted_matrixConsensus`,
     `cor1_refuted_localDiffUpdate`: under all standing Assumptions (i)–(iii) and consistent
     estimators $\mathbf{f}_N \to \lambda^*\mathbf{1}$ ($\lambda^* > 0$),
     `matrixConsensusIterate` diverges linearly in mean to $+\infty$ and `localDiffUpdateIterate`
     diverges at rate $2^k$, refuting Corollary 1.
   - `thm2_refuted_matrixConsensus_general`, `thm2_refuted_matrixConsensus`,
     `thm2_refuted_localDiffUpdate`: under all standing Assumptions (i)–(iv) (even deterministic
     exact zero-variance estimators $\mathbf{f} = \lambda^*\mathbf{1}$), no constants
     $\beta, \gamma$ and $\rho \in [0, 1]$ satisfy
     $\epsilon_j^{(i, k)} \le \beta \rho^k + \gamma$ for all $k, i$, refuting Theorem 2.
3. **External erratum-repair bounds (`dampedConsensusIterate` & pure consensus)**:
   - `agentMean_dampedConsensusStep`, `agentMean_dampedConsensusIterate_sub`,
     `l2ConsensusError_dampedConsensusStep_le`, `l2ConsensusError_dampedConsensusIterate_le`,
     `erratumRepair_dampedConsensus_exact_convergence`,
     `erratumRepair_dampedConsensus_asymptotic_consistency`,
     `erratumRepair_dampedConsensus_estimation_error_bound`, `erratumRepair_pureConsensus_init_f`.

## Source correspondence

Corresponds to `Distributed_NN_Eigen_Paper.tex`
(`arXiv:2409.06746v1`):
- §4.1 Corollary 1 (`lines 227–270`) & §4.2 Theorem 2 (`lines 272–296`).
- `README.md#formalization-notes` for full Case-2 refutation and repair analysis.
-/

public section

namespace Papers.arxiv_2409_06746

open Matrix SimpleGraph Filter
open scoped BigOperators Matrix Topology

/-! ### 1. Mean Drift and Error Decomposition (§4.1–§4.2) -/

section MeanDriftAndDecomposition

variable {V : Type*} [Fintype V]

/-- **Global Eigenvalue Estimate Aggregation Bound (§2.2.2 eq. 121)**:
If every agent's estimation error satisfies $\epsilon_j^{(i)} \le B$ and aggregation weights satisfy
$w_i \ge 0$ and $\sum_{i \in V} w_i = 1$, then $|\Lambda_j - \lambda_j^*| \le B$. -/
theorem globalEigenEstimate_error_bound_of_agent_bound {w : V → ℝ}
    (hw_nonneg : ∀ i : V, 0 ≤ w i) (hw_sum : ∑ i : V, w i = 1)
    {lam : V → ℝ} {lamStar B : ℝ}
    (h_agent : ∀ i : V, estimationError lam lamStar i ≤ B) :
    |globalEigenEstimate w lam - lamStar| ≤ B := by
  refine (abs_globalEigenEstimate_sub_le hw_nonneg hw_sum lam lamStar).trans ?_
  calc ∑ i : V, w i * |lam i - lamStar|
      ≤ ∑ i : V, w i * B := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (by simpa [estimationError_def] using h_agent i) (hw_nonneg i)
    _ = (∑ i : V, w i) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [hw_sum, one_mul]

variable [DecidableEq V]

/-- Under `W ∈ doublyStochastic ℝ V`, one step of `matrixConsensusStep W f` shifts `agentMean`
by `agentMean f`. -/
@[simp, grind =]
theorem agentMean_matrixConsensusStep {W : Matrix V V ℝ} (hW : W ∈ doublyStochastic ℝ V)
    (f lam : V → ℝ) :
    agentMean (matrixConsensusStep W f lam) = agentMean lam + agentMean f := by
  rw [matrixConsensusStep_def, agentMean_add, agentMean_mulVec_of_mem_doublyStochastic hW]

/-- Under `W ∈ doublyStochastic ℝ V`, $k$ steps of the matrix update
$\boldsymbol{\lambda}^{(k+1)} = \mathbf{W}\boldsymbol{\lambda}^{(k)} + \mathbf{f}$ produce the
exact linear mean drift
$$\bar{\lambda}^{(k)} = \bar{\lambda}^{(0)} + k\, \bar{f}.$$ -/
theorem agentMean_matrixConsensusIterate {W : Matrix V V ℝ} (hW : W ∈ doublyStochastic ℝ V)
    (f lam₀ : V → ℝ) (k : ℕ) :
    agentMean (matrixConsensusIterate W f lam₀ k) = agentMean lam₀ + (k : ℝ) * agentMean f := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [matrixConsensusIterate_succ, ← matrixConsensusStep_def,
      agentMean_matrixConsensusStep hW, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Explicit closed form of `matrixConsensusIterate` for any constant predictor `fun _ ↦ c` and
doubly stochastic `W`: $\boldsymbol{\lambda}^{(k)} = \mathbf{W}^k \boldsymbol{\lambda}^{(0)} +
k c \mathbf{1}$. -/
theorem matrixConsensusIterate_const {W : Matrix V V ℝ} (hW : W ∈ doublyStochastic ℝ V)
    (c : ℝ) (lam₀ : V → ℝ) (k : ℕ) :
    matrixConsensusIterate W (fun _ ↦ c) lam₀ k =
      (W ^ k) *ᵥ lam₀ + fun _ ↦ (k : ℝ) * c := by
  induction k with
  | zero =>
    ext i
    simp
  | succ k ih =>
    rw [matrixConsensusIterate_succ, ih, mulVec_add,
      mulVec_const_of_mem_doublyStochastic hW ((k : ℝ) * c), pow_succ', mulVec_mulVec]
    ext i
    simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one]
    ring

/-- Exact closed form from zero initialization (`lam₀ = 0`) with constant estimator `fun _ ↦ c`:
every agent's iterate equals `(k : ℝ) * c`. -/
theorem matrixConsensusIterate_exact_estimator_zero_init {W : Matrix V V ℝ}
    (hW : W ∈ doublyStochastic ℝ V) (c : ℝ) (k : ℕ) :
    matrixConsensusIterate W (fun _ ↦ c) 0 k = fun _ ↦ (k : ℝ) * c := by
  rw [matrixConsensusIterate_const hW c 0 k, mulVec_zero, zero_add]

/-- **Section 4.2 Proof-Line Error Decomposition (`line 291`)**:
For any agent estimate vector $\boldsymbol{\lambda} \in \mathbb{R}^V$, true eigenvalue
$\lambda_j^* \in \mathbb{R}$, and agent $i \in V$,
$$\left|\lambda_j^{(i)} - \lambda_j^*\right| \le
  e_2(\boldsymbol{\lambda}) + \left|\bar{\lambda}_j - \lambda_j^*\right|.$$ -/
theorem estimationError_le_l2ConsensusError_add_abs_agentMean_sub
    (lam : V → ℝ) (lamStar : ℝ) (i : V) :
    estimationError lam lamStar i ≤ l2ConsensusError lam + |agentMean lam - lamStar| := by
  rw [estimationError_def]
  have htri : |lam i - lamStar| ≤ |lam i - agentMean lam| + |agentMean lam - lamStar| := by
    simpa using abs_add_le (lam i - agentMean lam) (agentMean lam - lamStar)
  have hcons := abs_sub_agentMean_le_l2ConsensusError lam i
  linarith

end MeanDriftAndDecomposition

/-! ### 2. Case-2 Refutations of Corollary 1 (`lines 227–270`) and Theorem 2 (`lines 281–295`) -/

section Case2RefutationsCor1Thm2

/-- Helper: componentwise convergence implies `agentMean` convergence. -/
private lemma tendsto_agentMean {V : Type*} [Fintype V] [Nonempty V]
    {g : ℕ → V → ℝ} {c : ℝ}
    (hg : ∀ i : V, Tendsto (fun N : ℕ ↦ g N i) atTop (nhds c)) :
    Tendsto (fun N : ℕ ↦ agentMean (g N)) atTop (nhds c) := by
  have hsum : Tendsto (fun N : ℕ ↦ ∑ i : V, g N i) atTop (nhds (∑ _i : V, c)) := by
    classical
    have hind : ∀ s : Finset V,
        Tendsto (fun N : ℕ ↦ ∑ i ∈ s, g N i) atTop (nhds (∑ _i ∈ s, c)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert u s hu ih =>
        simp_rw [Finset.sum_insert hu]
        exact (hg u).add ih
    exact hind Finset.univ
  have hmul :
      Tendsto (fun N : ℕ ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, g N i) atTop
        (nhds ((Fintype.card V : ℝ)⁻¹ * ∑ _i : V, c)) :=
    tendsto_const_nhds.mul hsum
  have hval : (Fintype.card V : ℝ)⁻¹ * ∑ _i : V, c = c := by
    have hconst := agentMean_const (V := V) c
    rw [agentMean_def] at hconst
    exact hconst
  simpa only [agentMean_def, hval] using hmul

/-- Helper: `(3 : ℝ) • 1 + G.lapMatrix ℝ` on a nonempty vertex set is symmetric positive definite
with exact eigenvalue `3`. -/
private lemma posDef_three_smul_add_lapMatrix {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (G : SimpleGraph n) [DecidableRel G.Adj] :
    ((3 : ℝ) • (1 : Matrix n n ℝ) + G.lapMatrix ℝ).PosDef ∧
      Module.End.HasEigenvalue
        (Matrix.toLin' ((3 : ℝ) • (1 : Matrix n n ℝ) + G.lapMatrix ℝ)) 3 := by
  let A : Matrix n n ℝ := (3 : ℝ) • 1 + G.lapMatrix ℝ
  have hA : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_one.smul (by simp : IsSelfAdjoint (3 : ℝ))).add
        (G.isHermitian_lapMatrix ℝ), fun x hx ↦ ?_⟩
    rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hL : 0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
      simpa only [RCLike.re_to_real, star_trivial] using
        (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    have hxx : 0 < x ⬝ᵥ x := by
      simpa [dotProduct, sq] using Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
    linarith
  have heig : Module.End.HasEigenvalue (Matrix.toLin' A) 3 := by
    rw [hasEigenvalue_toLin'_iff]
    refine ⟨(1 : n → ℝ), ?_, ?_⟩
    · intro h0
      have hi : (1 : n → ℝ) (Classical.arbitrary n) = 0 := congr_fun h0 (Classical.arbitrary n)
      simp at hi
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec,
        G.lapMatrix_mulVec_one_eq_zero ℝ, add_zero]
  exact ⟨hA, heig⟩

/-- Helper: exact trajectory formula for `localDiffUpdateIterate` on `cycleGraph 10` with
`cycleNeighborWeights 10`, constant predictor `fun _ ↦ c`, and alternating vector `altVec 10`. -/
private lemma localDiffUpdateIterate_cycleNeighborWeights_altVec (c : ℝ) (k : ℕ) :
    localDiffUpdateIterate (cycleGraph 10) (cycleNeighborWeights 10) (fun _ ↦ c)
      (altVec 10) k =
      fun i ↦ (-2 : ℝ) ^ k * altVec 10 i + (if k = 0 then 0 else c) := by
  let G : SimpleGraph (Fin 10) := cycleGraph 10
  let α : Matrix (Fin 10) (Fin 10) ℝ := cycleNeighborWeights 10
  obtain ⟨_, _, hsupp, hsum, hds⟩ := cycleNeighborWeights_assumptions 7
  have hstep_vec : ∀ x : Fin 10 → ℝ,
      localDiffUpdateStep G α (fun _ ↦ c) x = (α - 1) *ᵥ x + fun _ ↦ c :=
    fun x ↦ localDiffUpdateStep_eq_sub_one_mulVec G α (fun _ ↦ c) x hsupp hsum
  have hmul_alt : (α - 1) *ᵥ altVec 10 = (-2 : ℝ) • altVec 10 := by
    rw [Matrix.sub_mulVec, one_mulVec, cycleNeighborWeights_mulVec_altVec 7 5 (by norm_num)]
    ext i
    simp
    ring
  have hmul_const : ∀ r : ℝ, (α - 1) *ᵥ (fun _ : Fin 10 ↦ r) = 0 := fun r ↦ by
    rw [Matrix.sub_mulVec, one_mulVec, mulVec_const_of_mem_doublyStochastic hds r]
    ext i
    simp
  induction k with
  | zero =>
    ext i
    simp
  | succ k ih =>
    rw [localDiffUpdateIterate_succ]
    change localDiffUpdateStep G α (fun _ ↦ c)
        (localDiffUpdateIterate G α (fun _ ↦ c) (altVec 10) k) = _
    rw [hstep_vec, ih]
    have hdecomp :
        (fun i ↦ (-2 : ℝ) ^ k * altVec 10 i + if k = 0 then 0 else c) =
          (-2 : ℝ) ^ k • altVec 10 + fun _ ↦ if k = 0 then 0 else c := by
      ext i; simp
    rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, hmul_alt, hmul_const, add_zero]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, pow_succ]
    ring

/-- **Case-2 Refutation of Corollary 1 — General Form (`lines 227–270`)**:
For ANY nonempty agent set `V`, ANY doubly stochastic matrix `W ∈ doublyStochastic ℝ V`, ANY
positive target eigenvalue `0 < lamStar` (Assumption 1), ANY initial vector `lam₀ : V → ℝ`,
ANY consistent sequence of estimators `f : ℕ → V → ℝ` (`∀ i, Tendsto (fun N ↦ f N i) atTop
(nhds lamStar)`), and ANY schedule `k : ℕ → ℕ` with `Tendsto k atTop atTop`:
1. The inter-agent mean of `matrixConsensusIterate W (f N) lam₀ (k N)` diverges to `+∞` as
   `N → ∞`, refuting pointwise convergence of all agents to `lamStar`.
2. For all sufficiently large `N`, `matrixConsensusIterate W (f N) lam₀ t` diverges in mean to
   `+∞` as `t → ∞`, refuting `lim_{t → ∞} λ^{(i, t)} = λ*` for all `i`. -/
theorem cor1_refuted_matrixConsensus_general {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : W ∈ doublyStochastic ℝ V)
    {lamStar : ℝ} (hlam : 0 < lamStar) (lam₀ : V → ℝ)
    {f : ℕ → V → ℝ} (hf_cons : ∀ i : V, Tendsto (fun N : ℕ ↦ f N i) atTop (nhds lamStar))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun N : ℕ ↦ agentMean (matrixConsensusIterate W (f N) lam₀ (k N))) atTop atTop ∧
    ¬ (∀ i : V, Tendsto (fun N : ℕ ↦ matrixConsensusIterate W (f N) lam₀ (k N) i)
      atTop (nhds lamStar)) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      Tendsto (fun t : ℕ ↦ agentMean (matrixConsensusIterate W (f N) lam₀ t)) atTop atTop ∧
      ¬ (∀ i : V, Tendsto (fun t : ℕ ↦ matrixConsensusIterate W (f N) lam₀ t i)
        atTop (nhds lamStar)) := by
  have hmean_f : Tendsto (fun N : ℕ ↦ agentMean (f N)) atTop (nhds lamStar) :=
    tendsto_agentMean hf_cons
  have htend_diag :
      Tendsto (fun N : ℕ ↦ agentMean (matrixConsensusIterate W (f N) lam₀ (k N))) atTop atTop := by
    have hrew : (fun N : ℕ ↦ agentMean (matrixConsensusIterate W (f N) lam₀ (k N))) =
        fun N : ℕ ↦ agentMean lam₀ + (k N : ℝ) * agentMean (f N) := by
      ext N
      exact agentMean_matrixConsensusIterate hW (f N) lam₀ (k N)
    rw [hrew]
    have hk_real : Tendsto (fun N : ℕ ↦ (k N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hk
    exact tendsto_const_nhds.add_atTop (hk_real.atTop_mul_pos hlam hmean_f)
  have hnot_diag :
      ¬ (∀ i : V, Tendsto (fun N : ℕ ↦ matrixConsensusIterate W (f N) lam₀ (k N) i)
        atTop (nhds lamStar)) := fun hconv ↦
    not_tendsto_nhds_of_tendsto_atTop htend_diag lamStar (tendsto_agentMean hconv)
  have hev_pos : ∀ᶠ N in atTop, 0 < agentMean (f N) :=
    hmean_f.eventually (Ioi_mem_nhds hlam)
  rw [eventually_atTop] at hev_pos
  obtain ⟨N₀, hN₀⟩ := hev_pos
  refine ⟨htend_diag, hnot_diag, N₀, fun N hN ↦ ?_⟩
  have hposN : 0 < agentMean (f N) := hN₀ N hN
  have htend_t :
      Tendsto (fun t : ℕ ↦ agentMean (matrixConsensusIterate W (f N) lam₀ t)) atTop atTop := by
    have hrew : (fun t : ℕ ↦ agentMean (matrixConsensusIterate W (f N) lam₀ t)) =
        fun t : ℕ ↦ agentMean lam₀ + (t : ℝ) * agentMean (f N) := by
      ext t
      exact agentMean_matrixConsensusIterate hW (f N) lam₀ t
    rw [hrew]
    exact tendsto_const_nhds.add_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_pos hposN tendsto_const_nhds)
  exact ⟨htend_t, fun hconv ↦
    not_tendsto_nhds_of_tendsto_atTop htend_t lamStar (tendsto_agentMean hconv)⟩

/-- **Case-2 Refutation of Corollary 1 — Concrete Joint Witness on `matrixConsensusIterate`
(`lines 227–270`)**:
For the non-diagonal `20 × 20` SPD matrix $\mathbf{A}_{20} = 3\mathbf{I} + \mathbf{L}_{C_{20}}$
(with exact positive eigenvalue $\lambda^* = 3$), connected graph $G = C_{10}$, doubly stochastic
Laplacian contraction weight matrix $\mathbf{W} = \mathbf{I} - \frac{1}{10}\mathbf{L}_{C_{10}}$
($0 < \delta < 1$), exact consistent estimators $f_N(i) = 3$, and $\boldsymbol{\lambda}^{(0)} = 0$,
every agent's iterate satisfies $\lambda^{(i, k)} = 3k \to +\infty$, refuting convergence to $3$. -/
theorem cor1_refuted_matrixConsensus :
    let A : Matrix (Fin 20) (Fin 20) ℝ := (3 : ℝ) • 1 + (cycleGraph 20).lapMatrix ℝ
    let G : SimpleGraph (Fin 10) := cycleGraph 10
    let W : Matrix (Fin 10) (Fin 10) ℝ := laplacianWeightMatrix G (1 / 10)
    let f : ℕ → Fin 10 → ℝ := fun _ _ ↦ 3
    A.PosDef ∧
    Module.End.HasEigenvalue (Matrix.toLin' A) 3 ∧
    G.Connected ∧
    W ∈ doublyStochastic ℝ (Fin 10) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ IsMeanZeroContraction W (1 - δ)) ∧
    (∀ i : Fin 10, Tendsto (fun N : ℕ ↦ f N i) atTop (nhds 3)) ∧
    (∀ k : ℕ, ∀ i : Fin 10, matrixConsensusIterate W (f 0) 0 k i = (k : ℝ) * 3) ∧
    (∀ i : Fin 10,
      ¬ Tendsto (fun k : ℕ ↦ matrixConsensusIterate W (f 0) 0 k i) atTop (nhds 3)) ∧
    (∀ {k : ℕ → ℕ}, Tendsto k atTop atTop → ∀ i : Fin 10,
      ¬ Tendsto (fun N : ℕ ↦ matrixConsensusIterate W (f N) 0 (k N) i) atTop (nhds 3)) := by
  intro A G W f
  obtain ⟨hA, heig⟩ := posDef_three_smul_add_lapMatrix (cycleGraph 20)
  have hG : G.Connected := SimpleGraph.connected_cycleGraph_of_ge_three (by omega)
  have hα_pos : (0 : ℝ) < 1 / 10 := by norm_num
  have hdeg : ∀ i : Fin 10, (1 / 10 : ℝ) * (G.degree i : ℝ) ≤ 1 := fun i ↦ by
    rw [SimpleGraph.cycleGraph_degree_three_le]
    norm_num
  have hmax : (1 / 10 : ℝ) * G.maxLapEigenvalue < 1 := by
    rw [SimpleGraph.maxLapEigenvalue_cycleGraph_ten]
    norm_num
  have hds := laplacianWeightMatrix_mem_doublyStochastic G hα_pos.le hdeg
  obtain ⟨hδ_pos, hδ_lt, hcontr⟩ := isMeanZeroContraction_laplacianWeightMatrix hG hα_pos hmax
  have hcons : ∀ i : Fin 10, Tendsto (fun N : ℕ ↦ f N i) atTop (nhds 3) :=
    fun _ ↦ tendsto_const_nhds
  have hform : ∀ N k : ℕ, ∀ i : Fin 10,
      matrixConsensusIterate W (f N) 0 k i = (k : ℝ) * 3 := fun N k i ↦ by
    have h := matrixConsensusIterate_exact_estimator_zero_init hds (3 : ℝ) k
    exact congr_fun h i
  refine ⟨hA, heig, hG, hds, ⟨_, hδ_pos, hδ_lt, hcontr⟩, hcons, hform 0, ?_, ?_⟩
  · intro i hconv
    have hrew : (fun k : ℕ ↦ matrixConsensusIterate W (f 0) 0 k i) =
        fun k : ℕ ↦ (k : ℝ) * 3 := by
      ext k
      exact hform 0 k i
    rw [hrew] at hconv
    have htend : Tendsto (fun k : ℕ ↦ (k : ℝ) * 3) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_pos (by norm_num : (0 : ℝ) < 3) tendsto_const_nhds
    exact absurd hconv (not_tendsto_nhds_of_tendsto_atTop htend 3)
  · intro k hk i hconv
    have hrew : (fun N : ℕ ↦ matrixConsensusIterate W (f N) 0 (k N) i) =
        fun N : ℕ ↦ (k N : ℝ) * 3 := by
      ext N
      exact hform N (k N) i
    rw [hrew] at hconv
    have htend : Tendsto (fun N : ℕ ↦ (k N : ℝ) * 3) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hk).atTop_mul_pos (by norm_num : (0 : ℝ) < 3)
        tendsto_const_nhds
    exact absurd hconv (not_tendsto_nhds_of_tendsto_atTop htend 3)

/-- **Case-2 Refutation of Corollary 1 on Literal Algorithm 1 (`localDiffUpdateIterate`,
`lines 227–241`)**:
Under all standing Assumptions (i)–(iii) on $\mathbf{A}_{20}$ ($\lambda^* = 3$), $G = C_{10}$, and
literal Assumption (iii) weights $\alpha = \mathrm{cycleNeighborWeights}\ 10$, even with exact
consistent estimator $f_N(i) = 3$, starting from $\boldsymbol{\lambda}^{(0)} = \mathrm{altVec}\ 10$
every agent satisfies $|\lambda^{(i, k)} - 3| = 2^k \to +\infty$ for all $k \ge 1$. -/
theorem cor1_refuted_localDiffUpdate :
    let A : Matrix (Fin 20) (Fin 20) ℝ := (3 : ℝ) • 1 + (cycleGraph 20).lapMatrix ℝ
    let G : SimpleGraph (Fin 10) := cycleGraph 10
    let α : Matrix (Fin 10) (Fin 10) ℝ := cycleNeighborWeights 10
    let f : ℕ → Fin 10 → ℝ := fun _ _ ↦ 3
    A.PosDef ∧
    Module.End.HasEigenvalue (Matrix.toLin' A) 3 ∧
    G.Connected ∧
    (α.IsSymm ∧ (∀ i l, 0 ≤ α i l) ∧ (∀ i l, l ∉ G.neighborFinset i → α i l = 0) ∧
      (∀ i, ∑ l ∈ G.neighborFinset i, α i l = 1)) ∧
    (∀ i : Fin 10, Tendsto (fun N : ℕ ↦ f N i) atTop (nhds 3)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ i : Fin 10,
      |localDiffUpdateIterate G α (f 0) (altVec 10) k i - 3| = 2 ^ k) ∧
    (∀ i : Fin 10,
      ¬ Tendsto (fun k : ℕ ↦ localDiffUpdateIterate G α (f 0) (altVec 10) k i) atTop
        (nhds 3)) := by
  intro A G α f
  obtain ⟨hA, heig⟩ := posDef_three_smul_add_lapMatrix (cycleGraph 20)
  have hG : G.Connected := SimpleGraph.connected_cycleGraph_of_ge_three (by omega)
  obtain ⟨hsymm, hnn, hsupp, hsum, _⟩ := cycleNeighborWeights_assumptions 7
  have herr : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin 10,
      |localDiffUpdateIterate G α (f 0) (altVec 10) k i - 3| = 2 ^ k := by
    intro k hk i
    have hk0 : k ≠ 0 := by omega
    have hiter := congr_fun (localDiffUpdateIterate_cycleNeighborWeights_altVec (3 : ℝ) k) i
    change localDiffUpdateIterate G α (f 0) (altVec 10) k i =
        (-2 : ℝ) ^ k * altVec 10 i + (if k = 0 then 0 else 3) at hiter
    simp only [hiter, hk0, ↓reduceIte, add_sub_cancel_right, abs_mul, abs_pow,
      show |(-2 : ℝ)| = 2 by norm_num, altVec_apply, show |(-1 : ℝ)| = 1 by norm_num,
      one_pow, mul_one]
  refine ⟨hA, heig, hG, ⟨hsymm, hnn, hsupp, hsum⟩, fun _ ↦ tendsto_const_nhds, herr, ?_⟩
  intro i hconv
  have hzero : Tendsto (fun k : ℕ ↦ |localDiffUpdateIterate G α (f 0) (altVec 10) k i - 3|)
      atTop (nhds 0) := by
    simpa only [abs_zero] using (tendsto_sub_nhds_zero_iff.mpr hconv).abs
  have hev : ∀ᶠ k in atTop,
      |localDiffUpdateIterate G α (f 0) (altVec 10) k i - 3| < (1 : ℝ) :=
    hzero.eventually (Iio_mem_nhds one_pos)
  rw [eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  let m := max K 1
  have hm_k := hK m (le_max_left K 1)
  rw [herr m (le_max_right K 1) i] at hm_k
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  linarith

/-- **Case-2 Refutation of Theorem 2 — General Form (`lines 281–295`)**:
For ANY nonempty agent set `V`, ANY doubly stochastic matrix `W ∈ doublyStochastic ℝ V`, ANY
positive target eigenvalue `0 < lamStar` (Assumption 1), ANY initial vector `lam₀ : V → ℝ`, and
the exact unbiased zero-variance deterministic estimator `f := fun _ ↦ lamStar` (satisfying
Assumption 4 with variance `0 ≤ σ^2` for all `σ`), NO constants `β, γ : ℝ` and `ρ ∈ [0, 1]`
satisfy $\epsilon_j^{(i, k)} \le \beta \rho^k + \gamma$ for all $k, i$. -/
theorem thm2_refuted_matrixConsensus_general {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : W ∈ doublyStochastic ℝ V)
    {lamStar : ℝ} (hlam : 0 < lamStar) (lam₀ : V → ℝ) :
    ∀ β γ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      ¬ (∀ k : ℕ, ∀ i : V,
        estimationError (matrixConsensusIterate W (fun _ ↦ lamStar) lam₀ k) lamStar i ≤
          β * ρ ^ k + γ) := by
  intro β γ ρ hρ_nn hρ_le hbound
  let M : ℝ := max β 0 + γ
  have hM : ∀ k : ℕ, β * ρ ^ k + γ ≤ M := fun k ↦ by
    have hpow_nn : 0 ≤ ρ ^ k := pow_nonneg hρ_nn k
    have hpow_le : ρ ^ k ≤ 1 := pow_le_one₀ hρ_nn hρ_le
    have hβ : β * ρ ^ k ≤ max β 0 := by
      by_cases hsign : 0 ≤ β
      · calc β * ρ ^ k ≤ β * 1 := mul_le_mul_of_nonneg_left hpow_le hsign
          _ = β := mul_one β
          _ ≤ max β 0 := le_max_left β 0
      · have hneg : β ≤ 0 := le_of_not_ge hsign
        calc β * ρ ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hpow_nn
          _ ≤ max β 0 := le_max_right β 0
    dsimp [M]
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((M + |agentMean lam₀| + lamStar) / lamStar)
  have hk_mul : M + |agentMean lam₀| + lamStar < (k : ℝ) * lamStar := by
    rwa [div_lt_iff₀ hlam] at hk
  have hmean_bound :
      |agentMean (matrixConsensusIterate W (fun _ ↦ lamStar) lam₀ k) - lamStar| ≤ M := by
    refine abs_agentMean_sub_le_of_forall_le fun i ↦ ?_
    rw [← estimationError_def]
    exact (hbound k i).trans (hM k)
  rw [agentMean_matrixConsensusIterate hW, agentMean_const] at hmean_bound
  have hle_abs : agentMean lam₀ + (k : ℝ) * lamStar - lamStar ≤
      |agentMean lam₀ + (k : ℝ) * lamStar - lamStar| := le_abs_self _
  have hneg_abs : -|agentMean lam₀| ≤ agentMean lam₀ := neg_abs_le (agentMean lam₀)
  linarith

/-- **Case-2 Refutation of Theorem 2 — Concrete Joint Witness on `matrixConsensusIterate`
(`lines 281–295`)**:
Under all standing Assumptions (i)–(iv) on $\mathbf{A}_{20}$ ($\lambda^* = 3$), $G = C_{10}$,
Laplacian contraction $\mathbf{W} = \mathbf{I} - \frac{1}{10}\mathbf{L}_{C_{10}}$
($0 < \delta < 1$), and deterministic unbiased zero-variance estimator
$\mathbf{f} = 3\mathbf{1}$ ($\mathbb{E}[f] = 3$, $\mathrm{Var}[f] = 0 \le \sigma^2$), every
agent's error equals $|k - 1| \cdot 3 \to +\infty$, refuting Theorem 2. -/
theorem thm2_refuted_matrixConsensus :
    let A : Matrix (Fin 20) (Fin 20) ℝ := (3 : ℝ) • 1 + (cycleGraph 20).lapMatrix ℝ
    let G : SimpleGraph (Fin 10) := cycleGraph 10
    let W : Matrix (Fin 10) (Fin 10) ℝ := laplacianWeightMatrix G (1 / 10)
    let f : Fin 10 → ℝ := fun _ ↦ 3
    A.PosDef ∧
    Module.End.HasEigenvalue (Matrix.toLin' A) 3 ∧
    G.Connected ∧
    W ∈ doublyStochastic ℝ (Fin 10) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ IsMeanZeroContraction W (1 - δ)) ∧
    (∀ k : ℕ, ∀ i : Fin 10,
      estimationError (matrixConsensusIterate W f 0 k) 3 i = |(k : ℝ) - 1| * 3) ∧
    ¬ (∃ β γ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ ∀ k : ℕ, ∀ i : Fin 10,
      estimationError (matrixConsensusIterate W f 0 k) 3 i ≤ β * ρ ^ k + γ) := by
  intro A G W f
  obtain ⟨hA, heig⟩ := posDef_three_smul_add_lapMatrix (cycleGraph 20)
  have hG : G.Connected := SimpleGraph.connected_cycleGraph_of_ge_three (by omega)
  have hα_pos : (0 : ℝ) < 1 / 10 := by norm_num
  have hdeg : ∀ i : Fin 10, (1 / 10 : ℝ) * (G.degree i : ℝ) ≤ 1 := fun i ↦ by
    rw [SimpleGraph.cycleGraph_degree_three_le]
    norm_num
  have hmax : (1 / 10 : ℝ) * G.maxLapEigenvalue < 1 := by
    rw [SimpleGraph.maxLapEigenvalue_cycleGraph_ten]
    norm_num
  have hds := laplacianWeightMatrix_mem_doublyStochastic G hα_pos.le hdeg
  obtain ⟨hδ_pos, hδ_lt, hcontr⟩ := isMeanZeroContraction_laplacianWeightMatrix hG hα_pos hmax
  have herr : ∀ k : ℕ, ∀ i : Fin 10,
      estimationError (matrixConsensusIterate W f 0 k) 3 i = |(k : ℝ) - 1| * 3 := by
    intro k i
    have hiter := congr_fun (matrixConsensusIterate_exact_estimator_zero_init hds (3 : ℝ) k) i
    change matrixConsensusIterate W f 0 k i = (k : ℝ) * 3 at hiter
    rw [estimationError_def, hiter, show (k : ℝ) * 3 - 3 = ((k : ℝ) - 1) * 3 by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  refine ⟨hA, heig, hG, hds, ⟨_, hδ_pos, hδ_lt, hcontr⟩, herr, ?_⟩
  rintro ⟨β, γ, ρ, hρ_nn, hρ_le, hbound⟩
  exact thm2_refuted_matrixConsensus_general hds (by norm_num : (0 : ℝ) < 3) 0 β γ ρ
    hρ_nn hρ_le hbound

/-- **Case-2 Refutation of Theorem 2 on Literal Algorithm 1 (`localDiffUpdateIterate`,
`lines 281–295`)**:
Under all standing Assumptions (i)–(iv) on $\mathbf{A}_{20}$ ($\lambda^* = 3$), $G = C_{10}$,
literal Assumption (iii) weights $\alpha = \mathrm{cycleNeighborWeights}\ 10$, and deterministic
unbiased zero-variance estimator $\mathbf{f} = 3\mathbf{1}$, starting from `altVec 10` every agent
has `estimationError ... k i = 2 ^ k` for $k \ge 1$, refuting Theorem 2. -/
theorem thm2_refuted_localDiffUpdate :
    let A : Matrix (Fin 20) (Fin 20) ℝ := (3 : ℝ) • 1 + (cycleGraph 20).lapMatrix ℝ
    let G : SimpleGraph (Fin 10) := cycleGraph 10
    let α : Matrix (Fin 10) (Fin 10) ℝ := cycleNeighborWeights 10
    let f : Fin 10 → ℝ := fun _ ↦ 3
    A.PosDef ∧
    Module.End.HasEigenvalue (Matrix.toLin' A) 3 ∧
    G.Connected ∧
    (α.IsSymm ∧ (∀ i l, 0 ≤ α i l) ∧ (∀ i l, l ∉ G.neighborFinset i → α i l = 0) ∧
      (∀ i, ∑ l ∈ G.neighborFinset i, α i l = 1)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ i : Fin 10,
      estimationError (localDiffUpdateIterate G α f (altVec 10) k) 3 i = 2 ^ k) ∧
    ¬ (∃ β γ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ ∀ k : ℕ, ∀ i : Fin 10,
      estimationError (localDiffUpdateIterate G α f (altVec 10) k) 3 i ≤ β * ρ ^ k + γ) := by
  intro A G α f
  obtain ⟨hA, heig⟩ := posDef_three_smul_add_lapMatrix (cycleGraph 20)
  have hG : G.Connected := SimpleGraph.connected_cycleGraph_of_ge_three (by omega)
  obtain ⟨hsymm, hnn, hsupp, hsum, _⟩ := cycleNeighborWeights_assumptions 7
  have herr : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin 10,
      estimationError (localDiffUpdateIterate G α f (altVec 10) k) 3 i = 2 ^ k := by
    intro k hk i
    have hk0 : k ≠ 0 := by omega
    have hiter := congr_fun (localDiffUpdateIterate_cycleNeighborWeights_altVec (3 : ℝ) k) i
    change localDiffUpdateIterate G α f (altVec 10) k i =
        (-2 : ℝ) ^ k * altVec 10 i + (if k = 0 then 0 else 3) at hiter
    simp only [estimationError_def, hiter, hk0, ↓reduceIte, add_sub_cancel_right, abs_mul,
      abs_pow, show |(-2 : ℝ)| = 2 by norm_num, altVec_apply,
      show |(-1 : ℝ)| = 1 by norm_num, one_pow, mul_one]
  refine ⟨hA, heig, hG, ⟨hsymm, hnn, hsupp, hsum⟩, herr, ?_⟩
  rintro ⟨β, γ, ρ, hρ_nn, hρ_le, hbound⟩
  let M : ℝ := max β 0 + γ
  have hM : ∀ k : ℕ, β * ρ ^ k + γ ≤ M := fun k ↦ by
    have hpow_nn : 0 ≤ ρ ^ k := pow_nonneg hρ_nn k
    have hpow_le : ρ ^ k ≤ 1 := pow_le_one₀ hρ_nn hρ_le
    have hβ : β * ρ ^ k ≤ max β 0 := by
      by_cases hsign : 0 ≤ β
      · calc β * ρ ^ k ≤ β * 1 := mul_le_mul_of_nonneg_left hpow_le hsign
          _ = β := mul_one β
          _ ≤ max β 0 := le_max_left β 0
      · calc β * ρ ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) hpow_nn
          _ ≤ max β 0 := le_max_right β 0
    dsimp [M]
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hk_pos : 1 ≤ k + 1 := by omega
  have hb := (hbound (k + 1) ⟨0, by omega⟩).trans (hM (k + 1))
  rw [herr (k + 1) hk_pos ⟨0, by omega⟩] at hb
  have hpow_ge : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1) := by
    have hnat : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_two_pow_self).le
    exact_mod_cast hnat
  linarith

end Case2RefutationsCor1Thm2

/-! ### 3. External Erratum-Repair Analysis (`dampedConsensusIterate` & Pure Consensus) -/

section ExternalErratumRepairAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under `W ∈ doublyStochastic ℝ V`, one step of the external erratum-repair update
`dampedConsensusStep γ W f lam = (1 - γ)(W lam) + γ f` satisfies
$\bar{\lambda}^{(k+1)} = (1 - \gamma)\bar{\lambda}^{(k)} + \gamma \bar{f}$. -/
@[simp, grind =]
theorem agentMean_dampedConsensusStep {W : Matrix V V ℝ} (hW : W ∈ doublyStochastic ℝ V)
    (γ : ℝ) (f lam : V → ℝ) :
    agentMean (dampedConsensusStep γ W f lam) =
      (1 - γ) * agentMean lam + γ * agentMean f := by
  rw [dampedConsensusStep_def, agentMean_add, agentMean_smul, agentMean_smul,
    agentMean_mulVec_of_mem_doublyStochastic hW]

/-- Exact mean-error recurrence for the external repair `dampedConsensusIterate`:
$$\bar{\lambda}^{(k)} - \lambda_j^* =
  (1 - \gamma)^k \left(\bar{\lambda}^{(0)} - \lambda_j^*\right) +
  \left(1 - (1 - \gamma)^k\right) \left(\bar{f} - \lambda_j^*\right).$$ -/
theorem agentMean_dampedConsensusIterate_sub {W : Matrix V V ℝ}
    (hW : W ∈ doublyStochastic ℝ V) (γ : ℝ) (f lam₀ : V → ℝ) (lamStar : ℝ) (k : ℕ) :
    agentMean (dampedConsensusIterate γ W f lam₀ k) - lamStar =
      (1 - γ) ^ k * (agentMean lam₀ - lamStar) +
        (1 - (1 - γ) ^ k) * (agentMean f - lamStar) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [dampedConsensusIterate_succ, ← dampedConsensusStep_def,
      agentMean_dampedConsensusStep hW]
    have hlin :
        (1 - γ) * agentMean (dampedConsensusIterate γ W f lam₀ k) +
            γ * agentMean f - lamStar =
          (1 - γ) * (agentMean (dampedConsensusIterate γ W f lam₀ k) - lamStar) +
            γ * (agentMean f - lamStar) := by ring
    rw [hlin, ih]
    ring

/-- One-step consensus-error contraction for `dampedConsensusStep` ($0 \le \gamma \le 1$). -/
theorem l2ConsensusError_dampedConsensusStep_le {W : Matrix V V ℝ} {ρ γ : ℝ}
    (hγ_nn : 0 ≤ γ) (hγ_le : γ ≤ 1) (hρ : IsMeanZeroContraction W ρ) (f lam : V → ℝ) :
    l2ConsensusError (dampedConsensusStep γ W f lam) ≤
      ((1 - γ) * ρ) * l2ConsensusError lam + γ * l2ConsensusError f := by
  rw [dampedConsensusStep_def]
  have h1 : 0 ≤ 1 - γ := by linarith
  have htri := l2ConsensusError_add_le ((1 - γ) • (W *ᵥ lam)) (γ • f)
  rw [l2ConsensusError_smul, l2ConsensusError_smul, abs_of_nonneg h1, abs_of_nonneg hγ_nn] at htri
  have hcontr : l2ConsensusError (W *ᵥ lam) ≤ ρ * l2ConsensusError lam :=
    (isMeanZeroContraction_iff W ρ).mp hρ |>.2 lam
  have hmul := mul_le_mul_of_nonneg_left hcontr h1
  linarith

/-- $k$-step consensus-error bound for `dampedConsensusIterate` ($0 \le \gamma \le 1$,
$(1 - \gamma)\rho < 1$). -/
theorem l2ConsensusError_dampedConsensusIterate_le {W : Matrix V V ℝ} {ρ γ : ℝ}
    (hγ_nn : 0 ≤ γ) (hγ_le : γ ≤ 1) (hρ : IsMeanZeroContraction W ρ)
    (h_lt : (1 - γ) * ρ < 1) (f lam₀ : V → ℝ) (k : ℕ) :
    l2ConsensusError (dampedConsensusIterate γ W f lam₀ k) ≤
      ((1 - γ) * ρ) ^ k * l2ConsensusError lam₀ +
        γ * l2ConsensusError f / (1 - (1 - γ) * ρ) := by
  have h1 : 0 ≤ 1 - γ := by linarith
  have hρ_nn : 0 ≤ ρ := (isMeanZeroContraction_iff W ρ).mp hρ |>.1
  have hρ_eff_nn : 0 ≤ (1 - γ) * ρ := mul_nonneg h1 hρ_nn
  have hind : ∀ n : ℕ,
      l2ConsensusError (dampedConsensusIterate γ W f lam₀ n) ≤
        ((1 - γ) * ρ) ^ n * l2ConsensusError lam₀ +
          (∑ t ∈ Finset.range n, ((1 - γ) * ρ) ^ t) * (γ * l2ConsensusError f) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [dampedConsensusIterate_succ, ← dampedConsensusStep_def, Finset.sum_range_succ']
      have h_one := l2ConsensusError_dampedConsensusStep_le hγ_nn hγ_le hρ f
        (dampedConsensusIterate γ W f lam₀ n)
      have h_ih := mul_le_mul_of_nonneg_left ih hρ_eff_nn
      have hsum :
          ((1 - γ) * ρ) * (∑ t ∈ Finset.range n, ((1 - γ) * ρ) ^ t) =
            ∑ x ∈ Finset.range n, ((1 - γ) * ρ) ^ (x + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      have halg :
          ((1 - γ) * ρ) * (((1 - γ) * ρ) ^ n * l2ConsensusError lam₀ +
              (∑ t ∈ Finset.range n, ((1 - γ) * ρ) ^ t) * (γ * l2ConsensusError f)) +
              γ * l2ConsensusError f =
            ((1 - γ) * ρ) ^ (n + 1) * l2ConsensusError lam₀ +
              ((∑ x ∈ Finset.range n, ((1 - γ) * ρ) ^ (x + 1)) + 1) *
                (γ * l2ConsensusError f) := by
        calc ((1 - γ) * ρ) * (((1 - γ) * ρ) ^ n * l2ConsensusError lam₀ +
                (∑ t ∈ Finset.range n, ((1 - γ) * ρ) ^ t) * (γ * l2ConsensusError f)) +
                γ * l2ConsensusError f
            = ((1 - γ) * ρ) ^ (n + 1) * l2ConsensusError lam₀ +
                ((((1 - γ) * ρ) * ∑ t ∈ Finset.range n, ((1 - γ) * ρ) ^ t) + 1) *
                  (γ * l2ConsensusError f) := by ring
          _ = ((1 - γ) * ρ) ^ (n + 1) * l2ConsensusError lam₀ +
                ((∑ x ∈ Finset.range n, ((1 - γ) * ρ) ^ (x + 1)) + 1) *
                  (γ * l2ConsensusError f) := by rw [hsum]
      linarith
  refine (hind k).trans ?_
  have hgeom := sum_geom_le_inv_one_sub hρ_eff_nn h_lt k
  have hmul :
      (∑ t ∈ Finset.range k, ((1 - γ) * ρ) ^ t) * (γ * l2ConsensusError f) ≤
        (1 / (1 - (1 - γ) * ρ)) * (γ * l2ConsensusError f) :=
    mul_le_mul_of_nonneg_right hgeom (mul_nonneg hγ_nn (l2ConsensusError_nonneg f))
  linarith [show (1 / (1 - (1 - γ) * ρ)) * (γ * l2ConsensusError f) =
    γ * l2ConsensusError f / (1 - (1 - γ) * ρ) by ring]

/-- **External Erratum Repair (Exact Estimator)**:
For the external anchored/damped update `dampedConsensusIterate γ W (fun _ ↦ lamStar) lam₀ k`
($0 < \gamma < 1$, `W ∈ doublyStochastic ℝ V`, `IsMeanZeroContraction W ρ` with $\rho \le 1$),
all agents converge exponentially to `lamStar`. -/
theorem erratumRepair_dampedConsensus_exact_convergence {W : Matrix V V ℝ}
    (hW : W ∈ doublyStochastic ℝ V) {ρ γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (hρ : IsMeanZeroContraction W ρ) (hρ_le : ρ ≤ 1)
    (lamStar : ℝ) (lam₀ : V → ℝ) (i : V) :
    (∀ k : ℕ,
      estimationError (dampedConsensusIterate γ W (fun _ ↦ lamStar) lam₀ k) lamStar i ≤
        ((1 - γ) * ρ) ^ k * l2ConsensusError lam₀ +
          (1 - γ) ^ k * |agentMean lam₀ - lamStar|) ∧
    Tendsto (fun k : ℕ ↦ dampedConsensusIterate γ W (fun _ ↦ lamStar) lam₀ k i)
      atTop (nhds lamStar) := by
  have : Nonempty V := ⟨i⟩
  have h1_sub_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have h1_sub_lt : 1 - γ < 1 := by linarith
  have hρ_nn : 0 ≤ ρ := (isMeanZeroContraction_iff W ρ).mp hρ |>.1
  have hρ_eff_nn : 0 ≤ (1 - γ) * ρ := mul_nonneg h1_sub_pos.le hρ_nn
  have hρ_eff_lt : (1 - γ) * ρ < 1 := by
    calc (1 - γ) * ρ ≤ (1 - γ) * 1 := mul_le_mul_of_nonneg_left hρ_le h1_sub_pos.le
      _ < 1 := by linarith
  have hbound : ∀ k : ℕ,
      estimationError (dampedConsensusIterate γ W (fun _ ↦ lamStar) lam₀ k) lamStar i ≤
        ((1 - γ) * ρ) ^ k * l2ConsensusError lam₀ +
          (1 - γ) ^ k * |agentMean lam₀ - lamStar| := fun k ↦ by
    set lam_k := dampedConsensusIterate γ W (fun _ ↦ lamStar) lam₀ k
    have htri :
        |lam_k i - lamStar| ≤ |lam_k i - agentMean lam_k| + |agentMean lam_k - lamStar| := by
      simpa using abs_add_le (lam_k i - agentMean lam_k) (agentMean lam_k - lamStar)
    have hcons : |lam_k i - agentMean lam_k| ≤ ((1 - γ) * ρ) ^ k * l2ConsensusError lam₀ := by
      refine (abs_sub_agentMean_le_l2ConsensusError lam_k i).trans ?_
      have h := l2ConsensusError_dampedConsensusIterate_le hγ_pos.le hγ_lt.le hρ hρ_eff_lt
        (fun _ ↦ lamStar) lam₀ k
      simpa [l2ConsensusError_const] using h
    have hmean : |agentMean lam_k - lamStar| = (1 - γ) ^ k * |agentMean lam₀ - lamStar| := by
      have hm := agentMean_dampedConsensusIterate_sub hW γ (fun _ ↦ lamStar) lam₀ lamStar k
      rw [agentMean_const, sub_self, mul_zero, add_zero] at hm
      rw [hm, abs_mul, abs_of_nonneg (pow_nonneg h1_sub_pos.le k)]
    rw [estimationError_def]
    linarith
  refine ⟨hbound, ?_⟩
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

omit [Fintype V] [DecidableEq V] in
private lemma tendsto_sum_abs_sub_zero {f : ℕ → V → ℝ} {lamStar : ℝ}
    (hf : ∀ v : V, Tendsto (fun N : ℕ ↦ f N v) atTop (nhds lamStar)) (s : Finset V) :
    Tendsto (fun N : ℕ ↦ ∑ v ∈ s, |f N v - lamStar|) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert u s hu ih =>
    simp_rw [Finset.sum_insert hu]
    have hu_tend : Tendsto (fun N : ℕ ↦ |f N u - lamStar|) atTop (nhds 0) := by
      have hsub : Tendsto (fun N : ℕ ↦ f N u - lamStar) atTop (nhds 0) :=
        tendsto_sub_nhds_zero_iff.mpr (hf u)
      simpa using hsub.abs
    simpa using hu_tend.add ih

/-- **External Erratum Repair (Two-Stage Consistent Estimator Limit)**:
For `dampedConsensusIterate γ W (f N) lam₀ (k N)`, if $f_N(i) \to \lambda_j^*$ for all $i \in V$
and $k_N \to \infty$, then every agent converges to $\lambda_j^*$. -/
theorem erratumRepair_dampedConsensus_asymptotic_consistency {W : Matrix V V ℝ}
    (hW : W ∈ doublyStochastic ℝ V) {ρ γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (hρ : IsMeanZeroContraction W ρ) (hρ_le : ρ ≤ 1)
    {f : ℕ → V → ℝ} {lamStar : ℝ}
    (hf_cons : ∀ i : V, Tendsto (fun N : ℕ ↦ f N i) atTop (nhds lamStar))
    (lam₀ : V → ℝ) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (i : V) :
    Tendsto (fun N : ℕ ↦ dampedConsensusIterate γ W (f N) lam₀ (k N) i)
      atTop (nhds lamStar) := by
  have : Nonempty V := ⟨i⟩
  have h1_sub_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have h1_sub_lt : 1 - γ < 1 := by linarith
  have hρ_nn : 0 ≤ ρ := (isMeanZeroContraction_iff W ρ).mp hρ |>.1
  have hρ_eff_nn : 0 ≤ (1 - γ) * ρ := mul_nonneg h1_sub_pos.le hρ_nn
  have hρ_eff_lt : (1 - γ) * ρ < 1 := by
    calc (1 - γ) * ρ ≤ (1 - γ) * 1 := mul_le_mul_of_nonneg_left hρ_le h1_sub_pos.le
      _ < 1 := by linarith
  have h1_sub_ρ_pos : 0 < 1 - (1 - γ) * ρ := sub_pos.mpr hρ_eff_lt
  let errF : ℕ → ℝ := fun N ↦ ∑ v : V, |f N v - lamStar|
  have herrF_nn : ∀ N, 0 ≤ errF N := fun N ↦ Finset.sum_nonneg fun v _ ↦ abs_nonneg _
  have herrF_le : ∀ N (v : V), |f N v - lamStar| ≤ errF N := fun N v ↦
    Finset.single_le_sum (fun u _ ↦ abs_nonneg (f N u - lamStar)) (Finset.mem_univ v)
  have herrF_tend : Tendsto errF atTop (nhds 0) :=
    tendsto_sum_abs_sub_zero hf_cons Finset.univ
  have hbound : ∀ N : ℕ,
      |dampedConsensusIterate γ W (f N) lam₀ (k N) i - lamStar| ≤
        ((1 - γ) * ρ) ^ (k N) * l2ConsensusError lam₀ +
          (1 - γ) ^ (k N) * |agentMean lam₀ - lamStar| +
          (γ * Real.sqrt (Fintype.card V : ℝ) / (1 - (1 - γ) * ρ) + 1) * errF N := fun N ↦ by
    set lam_N := dampedConsensusIterate γ W (f N) lam₀ (k N)
    have htri :
        |lam_N i - lamStar| ≤ |lam_N i - agentMean lam_N| + |agentMean lam_N - lamStar| := by
      simpa using abs_add_le (lam_N i - agentMean lam_N) (agentMean lam_N - lamStar)
    have hcons :
        |lam_N i - agentMean lam_N| ≤
          ((1 - γ) * ρ) ^ (k N) * l2ConsensusError lam₀ +
            (γ * Real.sqrt (Fintype.card V : ℝ) / (1 - (1 - γ) * ρ)) * errF N := by
      refine (abs_sub_agentMean_le_l2ConsensusError lam_N i).trans ?_
      refine (l2ConsensusError_dampedConsensusIterate_le hγ_pos.le hγ_lt.le hρ hρ_eff_lt
        (f N) lam₀ (k N)).trans ?_
      have hf_l2 : l2ConsensusError (f N) ≤ Real.sqrt (Fintype.card V : ℝ) * errF N :=
        l2ConsensusError_le_sqrt_card_mul_of_forall_sub_le (herrF_nn N) (herrF_le N)
      have hdiv :
          γ * l2ConsensusError (f N) / (1 - (1 - γ) * ρ) ≤
            (γ * Real.sqrt (Fintype.card V : ℝ) / (1 - (1 - γ) * ρ)) * errF N := by
        calc γ * l2ConsensusError (f N) / (1 - (1 - γ) * ρ)
            = (γ / (1 - (1 - γ) * ρ)) * l2ConsensusError (f N) := by ring
          _ ≤ (γ / (1 - (1 - γ) * ρ)) * (Real.sqrt (Fintype.card V : ℝ) * errF N) :=
              mul_le_mul_of_nonneg_left hf_l2 (div_nonneg hγ_pos.le h1_sub_ρ_pos.le)
          _ = (γ * Real.sqrt (Fintype.card V : ℝ) / (1 - (1 - γ) * ρ)) * errF N := by ring
      linarith
    have hmean :
        |agentMean lam_N - lamStar| ≤
          (1 - γ) ^ (k N) * |agentMean lam₀ - lamStar| + errF N := by
      rw [agentMean_dampedConsensusIterate_sub hW γ (f N) lam₀ lamStar (k N)]
      refine (abs_add_le _ _).trans ?_
      have h1 : |(1 - γ) ^ (k N) * (agentMean lam₀ - lamStar)| =
          (1 - γ) ^ (k N) * |agentMean lam₀ - lamStar| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg h1_sub_pos.le _)]
      have h2 : |(1 - (1 - γ) ^ (k N)) * (agentMean (f N) - lamStar)| ≤ errF N := by
        rw [abs_mul]
        have hpow_le : (1 - γ) ^ (k N) ≤ 1 := pow_le_one₀ h1_sub_pos.le h1_sub_lt.le
        have hpow_nn : 0 ≤ (1 - γ) ^ (k N) := pow_nonneg h1_sub_pos.le _
        have habs1 : |1 - (1 - γ) ^ (k N)| ≤ 1 := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        calc |1 - (1 - γ) ^ (k N)| * |agentMean (f N) - lamStar|
            ≤ 1 * errF N := mul_le_mul habs1
              (abs_agentMean_sub_le_of_forall_le (herrF_le N)) (abs_nonneg _) zero_le_one
          _ = errF N := one_mul _
      linarith
    linarith
  rw [← tendsto_sub_nhds_zero_iff]
  have htend :
      Tendsto (fun N : ℕ ↦
        ((1 - γ) * ρ) ^ (k N) * l2ConsensusError lam₀ +
          (1 - γ) ^ (k N) * |agentMean lam₀ - lamStar| +
          (γ * Real.sqrt (Fintype.card V : ℝ) / (1 - (1 - γ) * ρ) + 1) * errF N)
        atTop (nhds 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_eff_nn hρ_eff_lt).comp hk).mul_const
      (l2ConsensusError lam₀)
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one h1_sub_pos.le h1_sub_lt).comp hk).mul_const
      |agentMean lam₀ - lamStar|
    have h3 := herrF_tend.const_mul
      (γ * Real.sqrt (Fintype.card V : ℝ) / (1 - (1 - γ) * ρ) + 1)
    simpa using (h1.add h2).add h3
  exact squeeze_zero_norm
    (fun N ↦ by simpa [Real.norm_eq_abs] using hbound N) htend

/-- **External Erratum Repair (Bounded-Error Trajectory Bound)**:
For `dampedConsensusIterate γ W f lam₀ k` ($0 < \gamma < 1$, `W ∈ doublyStochastic ℝ V`,
`IsMeanZeroContraction W ρ` with $\rho \le 1$), if $|f_v - \lambda_j^*| \le \sigma$ for all $v$,
then
$$\epsilon_j^{(i, k)} \le
  e_2(\boldsymbol{\lambda}_j^{(0)}) ((1 - \gamma)\rho)^k +
  \left|\bar{\lambda}_j^{(0)} - \lambda_j^*\right| (1 - \gamma)^k +
  \left(1 + \frac{\gamma \sqrt{|V|}}{1 - (1 - \gamma)\rho}\right) \sigma.$$ -/
theorem erratumRepair_dampedConsensus_estimation_error_bound {W : Matrix V V ℝ}
    (hW : W ∈ doublyStochastic ℝ V) {ρ γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (hρ : IsMeanZeroContraction W ρ) (hρ_le : ρ ≤ 1)
    {f : V → ℝ} {lamStar σ : ℝ} (hσ : 0 ≤ σ) (hf : ∀ v : V, |f v - lamStar| ≤ σ)
    (lam₀ : V → ℝ) (k : ℕ) (i : V) :
    estimationError (dampedConsensusIterate γ W f lam₀ k) lamStar i ≤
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
  set lam_k := dampedConsensusIterate γ W f lam₀ k
  refine (estimationError_le_l2ConsensusError_add_abs_agentMean_sub lam_k lamStar i).trans ?_
  have hcons :
      l2ConsensusError lam_k ≤
        ((1 - γ) * ρ) ^ k * l2ConsensusError lam₀ +
          (γ * Real.sqrt (Fintype.card V : ℝ) / (1 - (1 - γ) * ρ)) * σ := by
    refine (l2ConsensusError_dampedConsensusIterate_le hγ_pos.le hγ_lt.le hρ hρ_eff_lt
      f lam₀ k).trans ?_
    have hf_l2 := l2ConsensusError_le_sqrt_card_mul_of_forall_sub_le hσ hf
    have hdiv :
        γ * l2ConsensusError f / (1 - (1 - γ) * ρ) ≤
          (γ * Real.sqrt (Fintype.card V : ℝ) / (1 - (1 - γ) * ρ)) * σ := by
      calc γ * l2ConsensusError f / (1 - (1 - γ) * ρ)
          = (γ / (1 - (1 - γ) * ρ)) * l2ConsensusError f := by ring
        _ ≤ (γ / (1 - (1 - γ) * ρ)) * (Real.sqrt (Fintype.card V : ℝ) * σ) :=
            mul_le_mul_of_nonneg_left hf_l2 (div_nonneg hγ_pos.le h1_sub_ρ_pos.le)
        _ = (γ * Real.sqrt (Fintype.card V : ℝ) / (1 - (1 - γ) * ρ)) * σ := by ring
    linarith
  have hmean :
      |agentMean lam_k - lamStar| ≤
        (1 - γ) ^ k * |agentMean lam₀ - lamStar| + σ := by
    rw [agentMean_dampedConsensusIterate_sub hW γ f lam₀ lamStar k]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(1 - γ) ^ k * (agentMean lam₀ - lamStar)| =
        (1 - γ) ^ k * |agentMean lam₀ - lamStar| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg h1_sub_pos.le _)]
    have h2 : |(1 - (1 - γ) ^ k) * (agentMean f - lamStar)| ≤ σ := by
      rw [abs_mul]
      have hpow_le : (1 - γ) ^ k ≤ 1 := pow_le_one₀ h1_sub_pos.le h1_sub_lt.le
      have hpow_nn : 0 ≤ (1 - γ) ^ k := pow_nonneg h1_sub_pos.le _
      have habs1 : |1 - (1 - γ) ^ k| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      calc |1 - (1 - γ) ^ k| * |agentMean f - lamStar|
          ≤ 1 * σ := mul_le_mul habs1
            (abs_agentMean_sub_le_of_forall_le hf) (abs_nonneg _) zero_le_one
        _ = σ := one_mul _
    linarith
  linarith

/-- **External Erratum Repair (Pure Consensus Initialized at Neural Predictions)**:
When the homogeneous consensus recurrence $\boldsymbol{\lambda}^{(k+1)} = \mathbf{W}
\boldsymbol{\lambda}^{(k)}$ (`matrixConsensusIterate W 0 f k`) is initialized at `f`, every
agent converges exponentially to `agentMean f`. -/
theorem erratumRepair_pureConsensus_init_f {W : Matrix V V ℝ}
    (hW : W ∈ doublyStochastic ℝ V) {ρ : ℝ}
    (hρ : IsMeanZeroContraction W ρ) (hρ_lt : ρ < 1)
    (f : V → ℝ) (i : V) :
    Tendsto (fun k : ℕ ↦ matrixConsensusIterate W 0 f k i)
      atTop (nhds (agentMean f)) := by
  have hρ_nn : 0 ≤ ρ := (isMeanZeroContraction_iff W ρ).mp hρ |>.1
  have hbound : ∀ k : ℕ,
      |matrixConsensusIterate W 0 f k i - agentMean f| ≤
        ρ ^ k * l2ConsensusError f := fun k ↦ by
    have hmean : agentMean (matrixConsensusIterate W 0 f k) = agentMean f := by
      have hm := agentMean_matrixConsensusIterate hW 0 f k
      have hm0 : agentMean (0 : V → ℝ) = 0 := by simp [agentMean_def]
      rw [hm, hm0, mul_zero, add_zero]
    rw [← hmean]
    refine (abs_sub_agentMean_le_l2ConsensusError _ i).trans ?_
    have hl2 := l2ConsensusError_matrixConsensusIterate_le hρ 0 f k
    have hl2_0 : l2ConsensusError (0 : V → ℝ) = 0 := l2ConsensusError_const 0
    simpa [hl2_0] using hl2
  rw [← tendsto_sub_nhds_zero_iff]
  have htend : Tendsto (fun k : ℕ ↦ ρ ^ k * l2ConsensusError f) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const (l2ConsensusError f)
  exact squeeze_zero_norm
    (fun k ↦ by simpa [Real.norm_eq_abs] using hbound k) htend

end ExternalErratumRepairAnalysis

end Papers.arxiv_2409_06746
