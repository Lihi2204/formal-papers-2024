module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weilin Chen, Clifford Lam, "Factor Strength
   Estimation in Vector and Matrix Time Series Factor Models", arXiv:2405.07294 (v1),
   https://arxiv.org/abs/2405.07294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07294.LinearProcessMoments
public import Papers.arxiv_2405_07294.VectorModel

/-!
# Consistency and Improved Convergence Rates for Vector Factor Strength Estimation

This module formalizes Section 2.2 (Theorems 1 and 2) and its connections to literal Assumptions
`(V1)`--`(V5)`, `(V4')`, `(V5')` and causal linear factor processes (`VectorFactorModelSeq`,
`VectorFactorModelSeq.ofCausal`) in Weilin Chen and Clifford Lam, *Factor Strength Estimation in
Vector and Matrix Time Series Factor Models* (`arXiv:2405.07294v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».VectorFactorModelSeq`,
  `Papers.«arxiv-2405.07294».VectorFactorModelSeq.ofCausal`,
  `Papers.«arxiv-2405.07294».HasVectorV4`, `Papers.«arxiv-2405.07294».HasVectorV5`,
  `Papers.«arxiv-2405.07294».HasVectorV4Prime`, `Papers.«arxiv-2405.07294».HasVectorV5Prime`,
  `Papers.«arxiv-2405.07294».HasVectorFactorSqRate`: vector factor model sequence bundle,
  causal linear process constructor, and hypothesis predicates.
* `Papers.«arxiv-2405.07294».thm_vector_consistency_unlogged_ratio`,
  `Papers.«arxiv-2405.07294».thm_vector_consistency`,
  `Papers.«arxiv-2405.07294».thm_vector_consistency_of_littleO`: Theorem 1 consistency of
  $\hat{\alpha}_j$ at rate $O_{\mathbb{P}}(1 / \log(d_n))$ (unlogged ratio bound, lower-tail
  guarded consistency under $O_{\mathbb{P}}$ Assumption `(V4)`, and unconditional consistency
  under `(V4') + (V5')`).
* `Papers.«arxiv-2405.07294».thm_vector_improved_rate_part1`,
  `Papers.«arxiv-2405.07294».thm_vector_improved_rate_part2`: Theorem 2 improved convergence rates
  under $C_j = 1$ and short-memory sample second-moment rate `HasVectorFactorSqRate`.

## Source correspondence

* Section 2.2 (`main.tex` lines 403--474): `VectorFactorModelSeq`, `HasVectorV4`, `HasVectorV5`,
  `HasVectorV4Prime`, `HasVectorV5Prime`, `thm_vector_consistency_unlogged_ratio`,
  `thm_vector_consistency`, `thm_vector_consistency_of_littleO`,
  `thm_vector_improved_rate_part1`, `thm_vector_improved_rate_part2`.
* Section 5 Appendix, Proofs of Theorems 1 and 2 (`main.tex` lines 1054--1170):
  `isBigOInProb_vector_cross_and_noise_part`, `vector_alignment_error_le`, `projS_div_sub_C_eq`,
  `isBigOInProb_vector_alignment_of_V4`, `isLittleOInProb_vector_alignment_of_V4Prime`.

## Formalization notes

* Under $O_{\mathbb{P}}$ Assumption `(V4)` alone, Theorem 1 (`main.tex` lines 429--434, 1108--1125)
  requires a stochastic lower-tail positivity guard (`hS_lower` via `IsBoundedAwayFromZeroInProb`)
  to take logarithms (`thm_vector_consistency`), whereas `(V4') + (V5')` yields unconditional
  consistency (`thm_vector_consistency_of_littleO`). See `RademacherProcess.lean`,
  `CausalSharpness.lean`, and `Papers/arxiv-2405.07294/README.md#formalization-notes`.
* Theorem 1 holds unconditionally for every square-summable causal linear process `(V2)` via
  `hF_diag_little`, whereas Theorem 2 additionally requires `HasVectorFactorSqRate` (fulfilled under
  square-summable autocovariances via `HasVectorFactorSqRate.of_causal_summable_sq_autocov`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology ENNReal

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Vector Factor Model Sequence Bundle and Causal Bridges -/

/-- Sequence of vector time series factor models encoding standing Assumptions `(V1)`, `(V2)`
(unit sample second-moment consistency and Gram operator-norm boundedness), and `(V3)`. -/
structure VectorFactorModelSeq (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (r : ℕ) where
  /-- Cross-sectional dimension sequence $d_n$. -/
  d : ℕ → ℕ
  /-- Sample size sequence $T_n$. -/
  T : ℕ → ℕ
  /-- Standing assumption $d_n > 1$ (so $\log(d_n) > 0$). -/
  hd_gt_one : ∀ n, 1 < d n
  /-- Standing assumption $T_n > 0$. -/
  hT_pos : ∀ n, 0 < T n
  /-- Factor strength vector $\alpha = (\alpha_1, \dots, \alpha_r) \in (0, 1]^r$. -/
  α : Fin r → ℝ
  /-- Index of the strongest factor ($\alpha_{i_{\max}} = \max_j \alpha_j$). -/
  i_max : Fin r
  /-- Index of the weakest factor ($\alpha_{i_{\min}} = \min_j \alpha_j$). -/
  i_min : Fin r
  /-- Assumption `(V1)`: $\alpha_j > 0$ for all $j \in [r]$. -/
  hα_pos : ∀ j, 0 < α j
  /-- Assumption `(V1)`: $\alpha_j \le 1$ for all $j \in [r]$. -/
  hα_le_one : ∀ j, α j ≤ 1
  /-- Extremality of $i_{\min}$: $\alpha_{i_{\min}} \le \alpha_j$ for all $j \in [r]$. -/
  hα_min : ∀ j, α i_min ≤ α j
  /-- Extremality of $i_{\max}$: $\alpha_j \le \alpha_{i_{\max}}$ for all $j \in [r]$. -/
  hα_max : ∀ j, α j ≤ α i_max
  /-- Scaling constants $C_j > 0$ in $D_{jj} = C_j d_n^{\alpha_j}$ under Assumption `(V1)`. -/
  C_const : Fin r → ℝ
  /-- Strict positivity $C_j > 0$ for all $j \in [r]$. -/
  hC_pos : ∀ j, 0 < C_const j
  /-- True orthonormal loading direction matrix sequence $\mathbf{Q}_n$. -/
  Q : ∀ n, Ω → Matrix (Fin (d n)) (Fin r) ℝ
  /-- Estimated orthonormal loading direction matrix sequence $\hat{\mathbf{Q}}_n$. -/
  Q_hat : ∀ n, Ω → Matrix (Fin (d n)) (Fin r) ℝ
  /-- Stacked factor series matrix sequence $\mathbf{F}_n \in \mathbb{R}^{T_n \times r}$. -/
  F : ∀ n, Ω → Matrix (Fin (T n)) (Fin r) ℝ
  /-- Stacked noise matrix sequence $\mathbf{E}_n \in \mathbb{R}^{T_n \times d_n}$. -/
  E : ∀ n, Ω → Matrix (Fin (T n)) (Fin (d n)) ℝ
  /-- Orthonormal columns of $\mathbf{Q}_n$: $\mathbf{Q}_n^\top \mathbf{Q}_n = \mathbf{I}_r$. -/
  hQ_orth : ∀ n ω, (Q n ω)ᵀ * (Q n ω) = 1
  /-- Orthonormal columns of $\hat{\mathbf{Q}}_n$:
  $\hat{\mathbf{Q}}_n^\top \hat{\mathbf{Q}}_n = \mathbf{I}_r$. -/
  hQ_hat_orth : ∀ n ω, (Q_hat n ω)ᵀ * (Q_hat n ω) = 1
  /-- Consequence of Assumption `(V2)`:
  $\|T_n^{-1} \mathbf{F}_n^\top \mathbf{F}_n\| = O_{\mathbb{P}}(1)$. -/
  hF_opNorm : IsBigOInProb μ
    (fun n ω ↦ ‖(1 / (T n : ℝ)) • ((F n ω)ᵀ * (F n ω))‖) (fun _ ↦ 1)
  /-- Unconditional consequence of Assumption `(V2)` for causal linear processes:
  $(T_n^{-1} \mathbf{F}_n^\top \mathbf{F}_n)_{jj} - 1 = o_{\mathbb{P}}(1)$. -/
  hF_diag_little : ∀ j : Fin r, IsLittleOInProb μ
    (fun n ω ↦ ((1 / (T n : ℝ)) • ((F n ω)ᵀ * (F n ω))) j j - 1) (fun _ ↦ 1)
  /-- Assumption `(V3)`:
  $\|T_n^{-1} \mathbf{E}_n^\top \mathbf{E}_n\| = O_{\mathbb{P}}(1 + d_n / T_n)$. -/
  hE_opNorm : IsBigOInProb μ
    (fun n ω ↦ ‖(1 / (T n : ℝ)) • ((E n ω)ᵀ * (E n ω))‖)
    (fun n ↦ 1 + (d n : ℝ) / (T n : ℝ))

variable {Ω : Type*} [MeasurableSpace Ω]

namespace VectorFactorModelSeq

variable {μ : Measure Ω} {r : ℕ} (M : VectorFactorModelSeq Ω μ r)

/-- Diagonal entries $d_{jj}(n) = C_j d_n^{\alpha_j}$ of $\mathbf{D}_n$. -/
noncomputable def dDiag (n : ℕ) (j : Fin r) : ℝ := M.C_const j * (M.d n : ℝ) ^ (M.α j)

theorem dDiag_def (n : ℕ) (j : Fin r) :
    M.dDiag n j = M.C_const j * (M.d n : ℝ) ^ (M.α j) := by rfl

theorem dDiag_pos (n : ℕ) (j : Fin r) : 0 < M.dDiag n j := by
  rw [dDiag_def]
  have hd : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
  exact mul_pos (M.hC_pos j) (Real.rpow_pos_of_pos hd _)

theorem dDiag_nonneg (n : ℕ) (j : Fin r) : 0 ≤ M.dDiag n j := (M.dDiag_pos n j).le

/-- True factor loading matrix $\mathbf{A}_n = \mathbf{Q}_n \mathbf{D}_n^{1/2}$. -/
noncomputable def loadingA (n : ℕ) (ω : Ω) : Matrix (Fin (M.d n)) (Fin r) ℝ :=
  M.Q n ω * diagSqrt (M.dDiag n)

theorem loadingA_def (n : ℕ) (ω : Ω) :
    M.loadingA n ω = M.Q n ω * diagSqrt (M.dDiag n) := by rfl

/-- Stacked observation matrix $\mathbf{X}_n = \mathbf{F}_n \mathbf{A}_n^\top + \mathbf{E}_n$. -/
noncomputable def obsX (n : ℕ) (ω : Ω) : Matrix (Fin (M.T n)) (Fin (M.d n)) ℝ :=
  vectorObsMatrix (M.F n ω) (M.loadingA n ω) (M.E n ω)

theorem obsX_def (n : ℕ) (ω : Ω) :
    M.obsX n ω = vectorObsMatrix (M.F n ω) (M.loadingA n ω) (M.E n ω) := by rfl

/-- Projected sample covariance matrix $\hat{\mathbf{S}}_n = \hat{\mathbf{Q}}_n^\top
\hat{\boldsymbol{\Sigma}}_{x,n} \hat{\mathbf{Q}}_n$. -/
noncomputable def projS (n : ℕ) (ω : Ω) : Matrix (Fin r) (Fin r) ℝ :=
  vectorProjectedCov (M.Q_hat n ω) (M.obsX n ω)

theorem projS_def (n : ℕ) (ω : Ω) :
    M.projS n ω = vectorProjectedCov (M.Q_hat n ω) (M.obsX n ω) := by rfl

/-- Estimated factor strength $\hat{\alpha}_{n,j} = \log((\hat{\mathbf{S}}_n)_{jj}) /
\log(d_n)$. -/
noncomputable def estAlpha (n : ℕ) (ω : Ω) (j : Fin r) : ℝ :=
  vectorEstStrength (M.d n) (M.projS n ω) j

theorem estAlpha_def (n : ℕ) (ω : Ω) (j : Fin r) :
    M.estAlpha n ω j = vectorEstStrength (M.d n) (M.projS n ω) j := by rfl

/-- Construct a `VectorFactorModelSeq` from literal `VectorAssumptionV1`, `VectorAssumptionV3`,
and causal linear factor processes `(V2)` as $T_n \to \infty$. -/
@[expose] noncomputable def ofCausal {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ} (hr : 0 < r)
    {M₄ : ℝ} {d T : ℕ → ℕ} {α C : Fin r → ℝ}
    {A Q : (n : ℕ) → Matrix (Fin (d n)) (Fin r) ℝ}
    {Q_hat : (n : ℕ) → Ω → Matrix (Fin (d n)) (Fin r) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r → Ω → ℝ}
    {E : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (d n)) ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hV1 : VectorAssumptionV1 d α C A Q)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n))
    (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hV3 : VectorAssumptionV3 μ d T E)
    (hQ_hat : ∀ n ω, (Q_hat n ω)ᵀ * Q_hat n ω = 1) :
    VectorFactorModelSeq Ω μ r where
  d := d
  T := T
  hd_gt_one := hV1.hd_gt_one
  hT_pos := hT_pos
  α := α
  i_max := vecStrongIdx hr
  i_min := vecWeakIdx hr
  hα_pos := hV1.hα_pos
  hα_le_one := hV1.hα_le_one
  hα_min := α_vecWeakIdx_le hr hV1.hα_antitone
  hα_max := le_α_vecStrongIdx hr hV1.hα_antitone
  C_const := C
  hC_pos := hV1.hC_pos
  Q := fun n _ ↦ Q n
  Q_hat := Q_hat
  F := fun n ω ↦ Matrix.of fun (t : Fin (T n)) (j : Fin r) ↦ f n (t : ℤ) j ω
  E := E
  hQ_orth := fun n _ ↦ hV1.hQ_ortho n
  hQ_hat_orth := hQ_hat
  hF_opNorm := isBigOInProb_causal_gram_opNorm hT_pos hz hf
  hF_diag_little := fun j ↦ by
    have hl := isLittleOInProb_causal_sample_sq_sub_one hT_pos hT_top hz hf j
    refine hl.mono_bound (Eventually.of_forall fun n ω ↦ le_of_eq (congrArg abs ?_))
    congr 1
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, ← sq]
  hE_opNorm := (vectorAssumptionV3_iff μ d T E).mp hV3

theorem ofCausal_loadingA_eq {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ} (hr : 0 < r)
    {M₄ : ℝ} {d T : ℕ → ℕ} {α C : Fin r → ℝ}
    {A Q : (n : ℕ) → Matrix (Fin (d n)) (Fin r) ℝ}
    {Q_hat : (n : ℕ) → Ω → Matrix (Fin (d n)) (Fin r) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r → Ω → ℝ}
    {E : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (d n)) ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hV1 : VectorAssumptionV1 d α C A Q)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n))
    (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hV3 : VectorAssumptionV3 μ d T E)
    (hQ_hat : ∀ n ω, (Q_hat n ω)ᵀ * Q_hat n ω = 1) (n : ℕ) (ω : Ω) :
    (ofCausal hr hT_pos hT_top hV1 hz hf hV3 hQ_hat).loadingA n ω = A n := by
  rw [loadingA_def]; exact (hV1.hA_eq n).symm

end VectorFactorModelSeq

/-- Assumption `(V4)`: $\|\hat{\mathbf{Q}}_n - \mathbf{Q}_n\| =
O_{\mathbb{P}}(d_n^{\alpha_r - \alpha_1})$. -/
def HasVectorV4 {μ : Measure Ω} {r : ℕ} (M : VectorFactorModelSeq Ω μ r) : Prop :=
  IsBigOInProb μ (fun n ω ↦ ‖M.Q_hat n ω - M.Q n ω‖)
    (fun n ↦ (M.d n : ℝ) ^ (M.α M.i_min - M.α M.i_max))

/-- Assumption `(V5)`: $\alpha_r \ge \alpha_1 / 2$ and
$d_n^{1 + \alpha_1 - 2\alpha_r} / T_n = O(1)$. -/
def HasVectorV5 {μ : Measure Ω} {r : ℕ} (M : VectorFactorModelSeq Ω μ r) : Prop :=
  M.α M.i_max / 2 ≤ M.α M.i_min ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, (M.d n : ℝ) ^ (1 + M.α M.i_max - 2 * M.α M.i_min) / (M.T n : ℝ) ≤ B

/-- Assumption `(V4')`: $\|\hat{\mathbf{Q}}_n - \mathbf{Q}_n\| =
o_{\mathbb{P}}(d_n^{\alpha_r - \alpha_1})$. -/
def HasVectorV4Prime {μ : Measure Ω} {r : ℕ} (M : VectorFactorModelSeq Ω μ r) : Prop :=
  IsLittleOInProb μ (fun n ω ↦ ‖M.Q_hat n ω - M.Q n ω‖)
    (fun n ↦ (M.d n : ℝ) ^ (M.α M.i_min - M.α M.i_max))

/-- Assumption `(V5')`: $\alpha_r > \alpha_1 / 2$, $d_n \to \infty$, and
$d_n^{1 + \alpha_1 - 2\alpha_r} / T_n \to 0$. -/
def HasVectorV5Prime {μ : Measure Ω} {r : ℕ} (M : VectorFactorModelSeq Ω μ r) : Prop :=
  M.α M.i_max / 2 < M.α M.i_min ∧
    Filter.Tendsto (fun n ↦ (M.d n : ℝ)) Filter.atTop Filter.atTop ∧
    Filter.Tendsto
      (fun n ↦ (M.d n : ℝ) ^ (1 + M.α M.i_max - 2 * M.α M.i_min) / (M.T n : ℝ))
      Filter.atTop (nhds 0)

/-- Short-memory factor sample second-moment rate $(T_n^{-1} \mathbf{F}_n^\top \mathbf{F}_n)_{jj}
- 1 = O_{\mathbb{P}}(T_n^{-1/2})$ used in Theorem 2. -/
def HasVectorFactorSqRate {μ : Measure Ω} {r : ℕ} (M : VectorFactorModelSeq Ω μ r) : Prop :=
  ∀ j : Fin r, IsBigOInProb μ
    (fun n ω ↦ ((1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))) j j - 1)
    (fun n ↦ (M.T n : ℝ) ^ (- (1 / 2 : ℝ)))

theorem HasVectorV4Prime.toV4 {μ : Measure Ω} {r : ℕ} {M : VectorFactorModelSeq Ω μ r}
    (h : HasVectorV4Prime M) : HasVectorV4 M :=
  h.isBigOInProb

theorem HasVectorV5Prime.toV5 {μ : Measure Ω} {r : ℕ} {M : VectorFactorModelSeq Ω μ r}
    (h : HasVectorV5Prime M) : HasVectorV5 M := by
  refine ⟨h.1.le, ?_⟩
  let f : ℕ → ℝ :=
    fun n ↦ (M.d n : ℝ) ^ (1 + M.α M.i_max - 2 * M.α M.i_min) / (M.T n : ℝ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.2.2.eventually (gt_mem_nhds zero_lt_one))
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, |f k| :=
    Finset.sum_nonneg fun k _ ↦ abs_nonneg (f k)
  refine ⟨1 + ∑ k ∈ Finset.range N, |f k|, by linarith, fun n ↦ ?_⟩
  by_cases hn : n < N
  · linarith [le_abs_self (f n),
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (f k)) (Finset.mem_range.mpr hn)]
  · have hlt : f n < 1 := hN n (Nat.le_of_not_lt hn)
    dsimp [f] at hlt; linarith

/-- Under `HasVectorV5Prime`, $T_n \to \infty$ follows from $1 + \alpha_1 - 2 \alpha_r \ge 0$ and
$d_n^{1 + \alpha_1 - 2\alpha_r} / T_n \to 0$. -/
theorem HasVectorV5Prime.tendsto_T {μ : Measure Ω} {r : ℕ} {M : VectorFactorModelSeq Ω μ r}
    (h : HasVectorV5Prime M) :
    Filter.Tendsto (fun n ↦ (M.T n : ℝ)) Filter.atTop Filter.atTop := by
  have h_inv : Filter.Tendsto (fun n ↦ (1 : ℝ) / (M.T n : ℝ)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) h.2.2
    have hd1 : (1 : ℝ) ≤ (M.d n : ℝ) := by exact_mod_cast (M.hd_gt_one n).le
    have hT_pos : (0 : ℝ) < (M.T n : ℝ) := by exact_mod_cast M.hT_pos n
    have hexp : 0 ≤ 1 + M.α M.i_max - 2 * M.α M.i_min := by
      have := M.hα_le_one M.i_min
      have := M.hα_min M.i_max
      linarith
    exact div_le_div_of_nonneg_right (Real.one_le_rpow hd1 hexp) hT_pos.le
  rw [Filter.tendsto_atTop]
  intro B
  let K : ℝ := max B 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  refine (h_inv.eventually (gt_mem_nhds (one_div_pos.mpr hK_pos))).mono fun n hn ↦ ?_
  refine (le_max_left B 1).trans ?_
  by_contra hlt
  push Not at hlt
  have hT_pos : (0 : ℝ) < (M.T n : ℝ) := by exact_mod_cast M.hT_pos n
  have := one_div_le_one_div_of_le hT_pos hlt.le
  linarith

theorem HasVectorFactorSqRate.of_causal_summable_sq_autocov {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℕ} (hr : 0 < r) {M₄ : ℝ} {d T : ℕ → ℕ} {α C : Fin r → ℝ}
    {A Q : (n : ℕ) → Matrix (Fin (d n)) (Fin r) ℝ}
    {Q_hat : (n : ℕ) → Ω → Matrix (Fin (d n)) (Fin r) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r → Ω → ℝ}
    {E : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (d n)) ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hV1 : VectorAssumptionV1 d α C A Q)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n))
    (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hγ_sum : Summable (fun h ↦ (linearFilterAutocov a h) ^ 2))
    (hV3 : VectorAssumptionV3 μ d T E)
    (hQ_hat : ∀ n ω, (Q_hat n ω)ᵀ * Q_hat n ω = 1) :
    HasVectorFactorSqRate
      (VectorFactorModelSeq.ofCausal hr hT_pos hT_top hV1 hz hf hV3 hQ_hat) := by
  intro j
  have h_rate := isBigOInProb_causal_sample_sq_sub_one_of_summable_sq_autocov
    (a := fun _ ↦ a) hT_pos hz hf (fun _ ↦ hγ_sum) (fun _ ↦ le_rfl) j
  refine h_rate.mono_bound (Eventually.of_forall fun n ω ↦ le_of_eq (congrArg abs ?_))
  congr 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  rfl

/-- Bridge from literal `VectorAssumptionV4` on `VectorFactorModelSeq.ofCausal`. -/
theorem HasVectorV4.of_causal_assumption {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ}
    (hr : 0 < r) {M₄ : ℝ} {d T : ℕ → ℕ} {α C : Fin r → ℝ}
    {A Q : (n : ℕ) → Matrix (Fin (d n)) (Fin r) ℝ}
    {Q_hat : (n : ℕ) → Ω → Matrix (Fin (d n)) (Fin r) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r → Ω → ℝ}
    {E : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (d n)) ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hV1 : VectorAssumptionV1 d α C A Q)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n))
    (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hV3 : VectorAssumptionV3 μ d T E)
    (hV4 : VectorAssumptionV4 μ hr d α Q Q_hat) :
    HasVectorV4 (VectorFactorModelSeq.ofCausal hr hT_pos hT_top hV1 hz hf hV3 hV4.hQ_hat_ortho) :=
  hV4.hQ_hat_rate

/-- Bridge from literal `VectorAssumptionV4Prime` on `VectorFactorModelSeq.ofCausal`. -/
theorem HasVectorV4Prime.of_causal_assumption {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ}
    (hr : 0 < r) {M₄ : ℝ} {d T : ℕ → ℕ} {α C : Fin r → ℝ}
    {A Q : (n : ℕ) → Matrix (Fin (d n)) (Fin r) ℝ}
    {Q_hat : (n : ℕ) → Ω → Matrix (Fin (d n)) (Fin r) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r → Ω → ℝ}
    {E : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (d n)) ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hV1 : VectorAssumptionV1 d α C A Q)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n))
    (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hV3 : VectorAssumptionV3 μ d T E)
    (hV4P : VectorAssumptionV4Prime μ hr d α Q Q_hat) :
    HasVectorV4Prime
      (VectorFactorModelSeq.ofCausal hr hT_pos hT_top hV1 hz hf hV3 hV4P.hQ_hat_ortho) :=
  hV4P.hQ_hat_rate

/-- Bridge from literal `VectorAssumptionV5` on `VectorFactorModelSeq.ofCausal`. -/
theorem HasVectorV5.of_causal_assumption {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ}
    (hr : 0 < r) {M₄ : ℝ} {d T : ℕ → ℕ} {α C : Fin r → ℝ}
    {A Q : (n : ℕ) → Matrix (Fin (d n)) (Fin r) ℝ}
    {Q_hat : (n : ℕ) → Ω → Matrix (Fin (d n)) (Fin r) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r → Ω → ℝ}
    {E : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (d n)) ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hV1 : VectorAssumptionV1 d α C A Q)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n))
    (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hV3 : VectorAssumptionV3 μ d T E)
    (hQ_hat : ∀ n ω, (Q_hat n ω)ᵀ * Q_hat n ω = 1)
    (hV5 : VectorAssumptionV5 hr d T α) :
    HasVectorV5 (VectorFactorModelSeq.ofCausal hr hT_pos hT_top hV1 hz hf hV3 hQ_hat) :=
  ⟨hV5.hα_half, hV5.hrate_bdd⟩

/-- Bridge from literal `VectorAssumptionV5Prime` on `VectorFactorModelSeq.ofCausal`. -/
theorem HasVectorV5Prime.of_causal_assumption {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ}
    (hr : 0 < r) {M₄ : ℝ} {d T : ℕ → ℕ} {α C : Fin r → ℝ}
    {A Q : (n : ℕ) → Matrix (Fin (d n)) (Fin r) ℝ}
    {Q_hat : (n : ℕ) → Ω → Matrix (Fin (d n)) (Fin r) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r → Ω → ℝ}
    {E : (n : ℕ) → Ω → Matrix (Fin (T n)) (Fin (d n)) ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hV1 : VectorAssumptionV1 d α C A Q)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n))
    (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hV3 : VectorAssumptionV3 μ d T E)
    (hQ_hat : ∀ n ω, (Q_hat n ω)ᵀ * Q_hat n ω = 1)
    (hd_top : Filter.Tendsto (fun n ↦ (d n : ℝ)) Filter.atTop Filter.atTop)
    (hV5P : VectorAssumptionV5Prime hr d T α) :
    HasVectorV5Prime (VectorFactorModelSeq.ofCausal hr hT_pos hT_top hV1 hz hf hV3 hQ_hat) :=
  ⟨hV5P.hα_half_lt, hd_top, hV5P.hrate_zero⟩

/-! ### Section 2: Diagonal Signal, Cross, Noise, and Alignment Perturbation Bounds -/

private theorem vector_dDiag_opNorm_le {μ : Measure Ω} {r : ℕ}
    (M : VectorFactorModelSeq Ω μ r) (n : ℕ) :
    ‖Matrix.diagonal (M.dDiag n)‖ ≤
        (∑ k : Fin r, M.C_const k) * (M.d n : ℝ) ^ (M.α M.i_max) ∧
      ‖diagSqrt (M.dDiag n)‖ ≤
        Real.sqrt (∑ k : Fin r, M.C_const k) * (M.d n : ℝ) ^ (M.α M.i_max / 2) := by
  let C_sum : ℝ := ∑ k : Fin r, M.C_const k
  have hC_sum_nonneg : 0 ≤ C_sum := Finset.sum_nonneg (fun k _ ↦ (M.hC_pos k).le)
  have hd1 : (1 : ℝ) ≤ (M.d n : ℝ) := by exact_mod_cast (M.hd_gt_one n).le
  have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by linarith
  have h_entry (k : Fin r) : M.dDiag n k ≤ C_sum * (M.d n : ℝ) ^ (M.α M.i_max) := by
    rw [VectorFactorModelSeq.dDiag_def]
    exact mul_le_mul (Finset.single_le_sum (fun i _ ↦ (M.hC_pos i).le) (Finset.mem_univ k))
      (Real.rpow_le_rpow_of_exponent_le hd1 (M.hα_max k))
      (Real.rpow_nonneg hd_pos.le _) hC_sum_nonneg
  refine ⟨l2_opNorm_diagonal_le (by positivity) (M.dDiag_nonneg n) h_entry, ?_⟩
  have hsqrt := l2_opNorm_diagSqrt_le (by positivity) (M.dDiag_nonneg n) h_entry
  rw [Real.sqrt_mul hC_sum_nonneg, Real.sqrt_eq_rpow ((M.d n : ℝ) ^ (M.α M.i_max)),
    ← Real.rpow_mul hd_pos.le, ← div_eq_mul_one_div] at hsqrt
  exact hsqrt

/-- In any `VectorFactorModelSeq`, the cross-and-noise relative diagonal error
$(\mathbf{S}_{12} + \mathbf{S}_{21} + \mathbf{S}_{22})_{jj} / d_n^{\alpha_j}$ is
$O_{\mathbb{P}}(c_j(n))$ unconditionally. -/
private theorem isBigOInProb_vector_cross_and_noise_part {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : ℕ} (M : VectorFactorModelSeq Ω μ r) (j : Fin r) :
    IsBigOInProb μ
      (fun n ω ↦
        ((vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
          vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω)) j j +
          vectorS22 (M.Q_hat n ω) (M.E n ω) j j) / (M.d n : ℝ) ^ (M.α j))
      (fun n ↦ vectorRateC M.d M.T M.α M.i_max j n) := by
  have hT2 : IsBigOInProb μ
      (fun n ω ↦ (vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
        vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω)) j j /
        (M.d n : ℝ) ^ (M.α j))
      (fun n ↦ vectorRateC M.d M.T M.α M.i_max j n) := by
    rw [isBigOInProb_iff]; intro ε hε
    obtain ⟨M₁, hM₁, hMe₁⟩ := (isBigOInProb_iff _ _ _).mp M.hF_opNorm (ε / 2) (half_pos hε)
    obtain ⟨M₂, hM₂, hMe₂⟩ := (isBigOInProb_iff _ _ _).mp M.hE_opNorm (ε / 2) (half_pos hε)
    let C_sum : ℝ := ∑ k : Fin r, M.C_const k
    let K : ℝ := 2 * Real.sqrt C_sum * Real.sqrt M₁ * Real.sqrt M₂ + 1
    refine ⟨K, by positivity, (hMe₁.and hMe₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
    have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
    have hT_pos : (0 : ℝ) < (M.T n : ℝ) := by exact_mod_cast M.hT_pos n
    have hsub : {ω | K * |vectorRateC M.d M.T M.α M.i_max j n| <
          |(vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
            vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω)) j j /
            (M.d n : ℝ) ^ (M.α j)|} ⊆
        {ω | M₁ * |(1 : ℝ)| < |‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖|} ∪
        {ω | M₂ * |1 + (M.d n : ℝ) / (M.T n : ℝ)| <
          |‖(1 / (M.T n : ℝ)) • ((M.E n ω)ᵀ * (M.E n ω))‖|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hnot; push Not at hnot
      have hF_le : Real.sqrt ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ ≤ Real.sqrt M₁ := by
        refine Real.sqrt_le_sqrt ?_
        have := hnot.1; rwa [abs_one, mul_one, abs_of_nonneg (norm_nonneg _)] at this
      have hE_rate_pos : 0 < 1 + (M.d n : ℝ) / (M.T n : ℝ) := by positivity
      have hE_le : Real.sqrt ‖(1 / (M.T n : ℝ)) • ((M.E n ω)ᵀ * (M.E n ω))‖ ≤
          Real.sqrt M₂ * (1 + (M.d n : ℝ) ^ (1 / 2 : ℝ) * (M.T n : ℝ) ^ (- (1 / 2 : ℝ))) := by
        have h1 : Real.sqrt ‖(1 / (M.T n : ℝ)) • ((M.E n ω)ᵀ * (M.E n ω))‖ ≤
            Real.sqrt M₂ * Real.sqrt (1 + (M.d n : ℝ) / (M.T n : ℝ)) := by
          rw [← Real.sqrt_mul hM₂.le]; refine Real.sqrt_le_sqrt ?_
          have := hnot.2; rwa [abs_of_pos hE_rate_pos, abs_of_nonneg (norm_nonneg _)] at this
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        have hsq : ((M.d n : ℝ) ^ (1 / 2 : ℝ) * (M.T n : ℝ) ^ (- (1 / 2 : ℝ))) ^ 2 =
            (M.d n : ℝ) / (M.T n : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((M.d n : ℝ) ^ _) 2, ← Real.rpow_mul hd_pos.le,
            ← Real.rpow_natCast ((M.T n : ℝ) ^ _) 2, ← Real.rpow_mul hT_pos.le]
          norm_num; rw [Real.rpow_neg_one, div_eq_mul_inv]
        nlinarith [Real.rpow_nonneg hd_pos.le (1 / 2 : ℝ),
          Real.rpow_nonneg hT_pos.le (- (1 / 2 : ℝ))]
      have h_diag := (vectorS12_add_vectorS21_diag_abs_le
        (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) j).trans
        (vector_l2_opNorm_vectorS12_add_vectorS21_le (M.dDiag n) (M.F n ω) (M.E n ω)
          (M.hQ_hat_orth n ω) (M.hQ_orth n ω) (M.hT_pos n))
      have h_dSqrt := (vector_dDiag_opNorm_le M n).2
      have h_prod : |(vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
            vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω)) j j| ≤
          (2 * Real.sqrt C_sum * Real.sqrt M₁ * Real.sqrt M₂) *
            ((M.d n : ℝ) ^ (M.α M.i_max / 2) *
              (1 + (M.d n : ℝ) ^ (1 / 2 : ℝ) * (M.T n : ℝ) ^ (- (1 / 2 : ℝ)))) := by
        calc |(vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
              vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω)) j j|
            ≤ 2 * ‖diagSqrt (M.dDiag n)‖ *
                Real.sqrt ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ *
                Real.sqrt ‖(1 / (M.T n : ℝ)) • ((M.E n ω)ᵀ * (M.E n ω))‖ := h_diag
          _ ≤ 2 * (Real.sqrt C_sum * (M.d n : ℝ) ^ (M.α M.i_max / 2)) * Real.sqrt M₁ *
                (Real.sqrt M₂ *
                  (1 + (M.d n : ℝ) ^ (1 / 2 : ℝ) * (M.T n : ℝ) ^ (- (1 / 2 : ℝ)))) := by gcongr
          _ = (2 * Real.sqrt C_sum * Real.sqrt M₁ * Real.sqrt M₂) *
                ((M.d n : ℝ) ^ (M.α M.i_max / 2) *
                  (1 + (M.d n : ℝ) ^ (1 / 2 : ℝ) * (M.T n : ℝ) ^ (- (1 / 2 : ℝ)))) := by ring
      have hr_pos : 0 < (M.d n : ℝ) ^ (M.α j) := Real.rpow_pos_of_pos hd_pos _
      rw [abs_div, abs_of_pos hr_pos,
        abs_of_nonneg (vectorRateC_nonneg M.d M.T M.α M.i_max j n)] at hω
      have h_rpow_div : (M.d n : ℝ) ^ (M.α M.i_max / 2) / (M.d n : ℝ) ^ (M.α j) =
          (M.d n : ℝ) ^ (M.α M.i_max / 2 - M.α j) :=
        (Real.rpow_sub hd_pos (M.α M.i_max / 2) (M.α j)).symm
      have h_div : |(vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
            vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω)) j j| /
            (M.d n : ℝ) ^ (M.α j) ≤ K * vectorRateC M.d M.T M.α M.i_max j n := by
        calc |(vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
              vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω)) j j| /
              (M.d n : ℝ) ^ (M.α j)
            ≤ ((2 * Real.sqrt C_sum * Real.sqrt M₁ * Real.sqrt M₂) *
                ((M.d n : ℝ) ^ (M.α M.i_max / 2) *
                  (1 + (M.d n : ℝ) ^ (1 / 2 : ℝ) * (M.T n : ℝ) ^ (- (1 / 2 : ℝ))))) /
                (M.d n : ℝ) ^ (M.α j) := div_le_div_of_nonneg_right h_prod hr_pos.le
          _ = (2 * Real.sqrt C_sum * Real.sqrt M₁ * Real.sqrt M₂) *
                (((M.d n : ℝ) ^ (M.α M.i_max / 2) / (M.d n : ℝ) ^ (M.α j)) *
                  (1 + (M.d n : ℝ) ^ (1 / 2 : ℝ) * (M.T n : ℝ) ^ (- (1 / 2 : ℝ)))) := by ring
          _ = (2 * Real.sqrt C_sum * Real.sqrt M₁ * Real.sqrt M₂) *
                ((M.d n : ℝ) ^ (M.α M.i_max / 2 - M.α j) *
                  (1 + (M.d n : ℝ) ^ (1 / 2 : ℝ) * (M.T n : ℝ) ^ (- (1 / 2 : ℝ)))) := by
              rw [h_rpow_div]
          _ ≤ K * vectorRateC M.d M.T M.α M.i_max j n := by
              rw [vectorRateC_def]
              have hA : 0 ≤ (M.d n : ℝ) ^ (M.α M.i_max / 2 - M.α j) *
                  (1 + (M.d n : ℝ) ^ (1 / 2 : ℝ) * (M.T n : ℝ) ^ (- (1 / 2 : ℝ))) := by positivity
              have hB : 0 ≤ (M.d n : ℝ) ^ (- M.α j) *
                  (1 + (M.d n : ℝ) * (M.T n : ℝ) ^ (- (1 : ℝ))) := by positivity
              have hC : 0 ≤ 2 * Real.sqrt C_sum * Real.sqrt M₁ * Real.sqrt M₂ := by positivity
              dsimp [K]; nlinarith
      linarith
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      ((add_le_add hn₁ hn₂).trans_eq (add_halves ε))
  have hT3 : IsBigOInProb μ
      (fun n ω ↦ vectorS22 (M.Q_hat n ω) (M.E n ω) j j / (M.d n : ℝ) ^ (M.α j))
      (fun n ↦ vectorRateC M.d M.T M.α M.i_max j n) := by
    rw [isBigOInProb_iff]; intro ε hε
    obtain ⟨M₂, hM₂, hMe₂⟩ := (isBigOInProb_iff _ _ _).mp M.hE_opNorm ε hε
    refine ⟨M₂, hM₂, hMe₂.mono fun n hn₂ ↦ ?_⟩
    have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
    have hT_pos : (0 : ℝ) < (M.T n : ℝ) := by exact_mod_cast M.hT_pos n
    refine (measureReal_mono fun ω hω ↦ ?_).trans hn₂
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h_diag := (vectorS22_diag_abs_le (M.Q_hat n ω) (M.E n ω) j).trans
      (vector_l2_opNorm_vectorS22_le (M.E n ω) (M.hQ_hat_orth n ω))
    have hr_pos : 0 < (M.d n : ℝ) ^ (M.α j) := Real.rpow_pos_of_pos hd_pos _
    rw [abs_div, abs_of_pos hr_pos,
      abs_of_nonneg (vectorRateC_nonneg M.d M.T M.α M.i_max j n)] at hω
    have h_rpow_inv : ((M.d n : ℝ) ^ (M.α j))⁻¹ = (M.d n : ℝ) ^ (- M.α j) :=
      (Real.rpow_neg hd_pos.le (M.α j)).symm
    have h_rate_le : (M.d n : ℝ) ^ (- M.α j) * (1 + (M.d n : ℝ) / (M.T n : ℝ)) ≤
        vectorRateC M.d M.T M.α M.i_max j n := by
      rw [vectorRateC_def, Real.rpow_neg_one, ← div_eq_mul_inv]
      have : 0 ≤ (M.d n : ℝ) ^ (M.α M.i_max / 2 - M.α j) *
          (1 + (M.d n : ℝ) ^ (1 / 2 : ℝ) * (M.T n : ℝ) ^ (- (1 / 2 : ℝ))) := by positivity
      linarith
    have h_in : M₂ * ((M.d n : ℝ) ^ (- M.α j) * (1 + (M.d n : ℝ) / (M.T n : ℝ))) <
        ‖(1 / (M.T n : ℝ)) • ((M.E n ω)ᵀ * (M.E n ω))‖ * (M.d n : ℝ) ^ (- M.α j) := by
      rw [div_eq_mul_inv, h_rpow_inv] at hω
      calc M₂ * ((M.d n : ℝ) ^ (- M.α j) * (1 + (M.d n : ℝ) / (M.T n : ℝ)))
          ≤ M₂ * vectorRateC M.d M.T M.α M.i_max j n := mul_le_mul_of_nonneg_left h_rate_le hM₂.le
        _ < |vectorS22 (M.Q_hat n ω) (M.E n ω) j j| * (M.d n : ℝ) ^ (- M.α j) := hω
        _ ≤ ‖(1 / (M.T n : ℝ)) • ((M.E n ω)ᵀ * (M.E n ω))‖ * (M.d n : ℝ) ^ (- M.α j) :=
            mul_le_mul_of_nonneg_right h_diag (Real.rpow_nonneg hd_pos.le _)
    have h_pos_neg : 0 < (M.d n : ℝ) ^ (- M.α j) := Real.rpow_pos_of_pos hd_pos _
    have h_cancel : M₂ * (1 + (M.d n : ℝ) / (M.T n : ℝ)) <
        ‖(1 / (M.T n : ℝ)) • ((M.E n ω)ᵀ * (M.E n ω))‖ :=
      lt_of_mul_lt_mul_right (by linarith) h_pos_neg.le
    have hE_rate_pos : 0 < 1 + (M.d n : ℝ) / (M.T n : ℝ) := by positivity
    simpa [abs_of_pos hE_rate_pos, abs_of_nonneg (norm_nonneg _)] using h_cancel
  simpa only [add_div] using hT2.add hT3

private theorem isLittleOInProb_vector_diag_part {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : ℕ} (M : VectorFactorModelSeq Ω μ r) (j : Fin r) :
    IsLittleOInProb μ
      (fun n ω ↦ (vectorS11_1 (M.dDiag n) (M.F n ω) j j - M.dDiag n j) /
        (M.d n : ℝ) ^ (M.α j))
      (fun _ ↦ 1) := by
  refine (M.hF_diag_little j).const_mul (M.C_const j) |>.mono_bound
    (Eventually.of_forall fun n ω ↦ le_of_eq (congrArg abs ?_))
  have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
  have hr_ne : (M.d n : ℝ) ^ (M.α j) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  rw [vectorS11_1_diag_apply (M.F n ω) j (M.dDiag_nonneg n j), VectorFactorModelSeq.dDiag_def]
  field_simp [hr_ne]

private theorem isBigOInProb_vector_diag_part_of_sq_rate {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : ℕ} (M : VectorFactorModelSeq Ω μ r) (hF_rate : HasVectorFactorSqRate M) (j : Fin r) :
    IsBigOInProb μ
      (fun n ω ↦ (vectorS11_1 (M.dDiag n) (M.F n ω) j j - M.dDiag n j) /
        (M.d n : ℝ) ^ (M.α j))
      (fun n ↦ vectorRateC M.d M.T M.α M.i_max j n) := by
  have h1 : IsBigOInProb μ
      (fun n ω ↦ (vectorS11_1 (M.dDiag n) (M.F n ω) j j - M.dDiag n j) /
        (M.d n : ℝ) ^ (M.α j))
      (fun n ↦ (M.T n : ℝ) ^ (- (1 / 2 : ℝ))) := by
    refine ((hF_rate j).const_mul (M.C_const j)).mono_bound
      (Eventually.of_forall fun n ω ↦ le_of_eq (congrArg abs ?_))
    have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
    have hr_ne : (M.d n : ℝ) ^ (M.α j) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
    rw [vectorS11_1_diag_apply (M.F n ω) j (M.dDiag_nonneg n j), VectorFactorModelSeq.dDiag_def]
    field_simp [hr_ne]
  refine h1.mono_rate zero_le_one (Eventually.of_forall fun n ↦ ?_)
  have hTn_pos : (0 : ℝ) < (M.T n : ℝ) := by exact_mod_cast M.hT_pos n
  rw [abs_of_pos (Real.rpow_pos_of_pos hTn_pos _),
    abs_of_nonneg (vectorRateC_nonneg M.d M.T M.α M.i_max j n), one_mul]
  exact vectorRateC_ge_inv_sqrt_T (M.hd_gt_one n).le (M.hT_pos n) (M.hα_max j) (M.hα_le_one j)

/-- Alignment error bound for $(\mathbf{S}_{11,2} + \mathbf{S}_{11,3} + \mathbf{S}_{11,4})_{jj} /
d_n^{\alpha_j}$. -/
private theorem vector_alignment_error_le {μ : Measure Ω} {r : ℕ}
    (M : VectorFactorModelSeq Ω μ r) (j : Fin r) (n : ℕ) (ω : Ω) :
    |((vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
        vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j +
        vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j) /
        (M.d n : ℝ) ^ (M.α j)| ≤
      4 * (∑ k : Fin r, M.C_const k) *
        ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ *
        ((M.d n : ℝ) ^ (M.α M.i_max - M.α j) * ‖M.Q_hat n ω - M.Q n ω‖) := by
  have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
  have hr_pos : 0 < (M.d n : ℝ) ^ (M.α j) := Real.rpow_pos_of_pos hd_pos _
  have hC_sum : 0 ≤ ∑ k : Fin r, M.C_const k := Finset.sum_nonneg (fun k _ ↦ (M.hC_pos k).le)
  have ⟨hQh1, hQh2⟩ := l2_opNorm_of_orthonormalCols (M.hQ_hat_orth n ω)
  have ⟨hQ1, _⟩ := l2_opNorm_of_orthonormalCols (M.hQ_orth n ω)
  have hM_le : ‖(M.Q_hat n ω)ᵀ * (M.Q n ω)‖ ≤ 1 := by
    calc ‖(M.Q_hat n ω)ᵀ * (M.Q n ω)‖
        ≤ ‖(M.Q_hat n ω)ᵀ‖ * ‖M.Q n ω‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hQh2 hQ1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hM_sub_le : ‖(M.Q_hat n ω)ᵀ * (M.Q n ω) - 1‖ ≤ ‖M.Q_hat n ω - M.Q n ω‖ :=
    l2_opNorm_sub_one_le (M.hQ_hat_orth n ω)
  have hM_sub_le_two : ‖(M.Q_hat n ω)ᵀ * (M.Q n ω) - 1‖ ≤ 2 := by
    calc ‖(M.Q_hat n ω)ᵀ * (M.Q n ω) - 1‖ ≤ ‖M.Q_hat n ω - M.Q n ω‖ := hM_sub_le
      _ ≤ ‖M.Q_hat n ω‖ + ‖M.Q n ω‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hQh1 hQ1
      _ = 2 := by norm_num
  have hD_le := (vector_dDiag_opNorm_le M n).1
  have h23 := (vectorS11_2_add_vectorS11_3_diag_abs_le
    (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j).trans
    (vector_l2_opNorm_vectorS11_2_add_vectorS11_3_le
      (M.Q_hat n ω) (M.Q n ω) (M.F n ω) (M.dDiag_nonneg n))
  have h4 := (vectorS11_4_diag_abs_le
    (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j).trans
    (vector_l2_opNorm_vectorS11_4_le
      (M.Q_hat n ω) (M.Q n ω) (M.F n ω) (M.dDiag_nonneg n))
  have h_sum_abs :
      |(vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
          vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j +
        vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j| ≤
      4 * ((∑ k : Fin r, M.C_const k) * (M.d n : ℝ) ^ (M.α M.i_max)) *
        ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ * ‖M.Q_hat n ω - M.Q n ω‖ := by
    have h4_sq : ‖(M.Q_hat n ω)ᵀ * (M.Q n ω) - 1‖ ^ 2 ≤ 2 * ‖M.Q_hat n ω - M.Q n ω‖ := by
      rw [sq]; exact mul_le_mul hM_sub_le_two hM_sub_le (norm_nonneg _) zero_le_two
    have h23' : |(vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
          vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j| ≤
        2 * ((∑ k : Fin r, M.C_const k) * (M.d n : ℝ) ^ (M.α M.i_max)) *
          ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ * ‖M.Q_hat n ω - M.Q n ω‖ := by
      calc |(vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
            vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j|
          ≤ 2 * ‖(M.Q_hat n ω)ᵀ * (M.Q n ω)‖ * ‖Matrix.diagonal (M.dDiag n)‖ *
              ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ *
              ‖(M.Q_hat n ω)ᵀ * (M.Q n ω) - 1‖ := h23
        _ ≤ 2 * 1 * ((∑ k : Fin r, M.C_const k) * (M.d n : ℝ) ^ (M.α M.i_max)) *
              ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ * ‖M.Q_hat n ω - M.Q n ω‖ := by gcongr
        _ = 2 * ((∑ k : Fin r, M.C_const k) * (M.d n : ℝ) ^ (M.α M.i_max)) *
              ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ * ‖M.Q_hat n ω - M.Q n ω‖ := by ring
    have h4' : |vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j| ≤
        2 * ((∑ k : Fin r, M.C_const k) * (M.d n : ℝ) ^ (M.α M.i_max)) *
          ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ * ‖M.Q_hat n ω - M.Q n ω‖ := by
      calc |vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j|
          ≤ ‖Matrix.diagonal (M.dDiag n)‖ *
              ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ *
              ‖(M.Q_hat n ω)ᵀ * (M.Q n ω) - 1‖ ^ 2 := h4
        _ ≤ ((∑ k : Fin r, M.C_const k) * (M.d n : ℝ) ^ (M.α M.i_max)) *
              ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ *
              (2 * ‖M.Q_hat n ω - M.Q n ω‖) := by gcongr
        _ = 2 * ((∑ k : Fin r, M.C_const k) * (M.d n : ℝ) ^ (M.α M.i_max)) *
              ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ * ‖M.Q_hat n ω - M.Q n ω‖ := by ring
    exact (abs_add_le _ _).trans (by linarith)
  rw [abs_div, abs_of_pos hr_pos]
  have h_rpow : (M.d n : ℝ) ^ (M.α M.i_max) / (M.d n : ℝ) ^ (M.α j) =
      (M.d n : ℝ) ^ (M.α M.i_max - M.α j) :=
    (Real.rpow_sub hd_pos (M.α M.i_max) (M.α j)).symm
  calc |((vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
          vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j +
        vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j)| /
        (M.d n : ℝ) ^ (M.α j)
      ≤ (4 * ((∑ k : Fin r, M.C_const k) * (M.d n : ℝ) ^ (M.α M.i_max)) *
          ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ *
          ‖M.Q_hat n ω - M.Q n ω‖) / (M.d n : ℝ) ^ (M.α j) :=
        div_le_div_of_nonneg_right h_sum_abs hr_pos.le
    _ = 4 * (∑ k : Fin r, M.C_const k) *
          ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ *
          (((M.d n : ℝ) ^ (M.α M.i_max) / (M.d n : ℝ) ^ (M.α j)) *
            ‖M.Q_hat n ω - M.Q n ω‖) := by ring
    _ = 4 * (∑ k : Fin r, M.C_const k) *
          ‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ *
          ((M.d n : ℝ) ^ (M.α M.i_max - M.α j) * ‖M.Q_hat n ω - M.Q n ω‖) := by rw [h_rpow]

/-- Exact diagonal decomposition of $(\hat{\mathbf{S}}_n)_{jj} / d_n^{\alpha_j} - C_j$. -/
private theorem projS_div_sub_C_eq {μ : Measure Ω} {r : ℕ}
    (M : VectorFactorModelSeq Ω μ r) (j : Fin r) (n : ℕ) (ω : Ω) :
    M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) - M.C_const j =
      ((vectorS11_1 (M.dDiag n) (M.F n ω) j j - M.dDiag n j) / (M.d n : ℝ) ^ (M.α j) +
        ((vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
          vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω)) j j +
          vectorS22 (M.Q_hat n ω) (M.E n ω) j j) / (M.d n : ℝ) ^ (M.α j)) +
      ((vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
        vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j +
        vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j) /
        (M.d n : ℝ) ^ (M.α j) := by
  have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
  have hr_ne : (M.d n : ℝ) ^ (M.α j) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  have hS : M.projS n ω =
      vectorS11_1 (M.dDiag n) (M.F n ω) +
        vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
        vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
        vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
        vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
        vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
        vectorS22 (M.Q_hat n ω) (M.E n ω) := by
    rw [VectorFactorModelSeq.projS_def, VectorFactorModelSeq.obsX_def,
      VectorFactorModelSeq.loadingA_def, vectorProjectedCov_eq_add, vectorS11_eq_add]
  have hS_apply : M.projS n ω j j =
      vectorS11_1 (M.dDiag n) (M.F n ω) j j +
        (vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
          vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j +
        vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j +
        (vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
          vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω)) j j +
        vectorS22 (M.Q_hat n ω) (M.E n ω) j j := by
    rw [hS]; simp only [Matrix.add_apply]; ring
  have hC : M.C_const j = M.dDiag n j / (M.d n : ℝ) ^ (M.α j) := by
    rw [VectorFactorModelSeq.dDiag_def]; exact (mul_div_cancel_right₀ _ hr_ne).symm
  rw [hS_apply, hC]; ring

/-- Under `HasVectorV4`, the alignment error term is $O_{\mathbb{P}}(d_n^{\alpha_r - \alpha_j})$. -/
private theorem isBigOInProb_vector_alignment_of_V4 {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : ℕ} (M : VectorFactorModelSeq Ω μ r) (hV4 : HasVectorV4 M) (j : Fin r) :
    IsBigOInProb μ
      (fun n ω ↦
        ((vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
          vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j +
          vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j) /
          (M.d n : ℝ) ^ (M.α j))
      (fun n ↦ (M.d n : ℝ) ^ (M.α M.i_min - M.α j)) := by
  have h_scaled : IsBigOInProb μ
      (fun n ω ↦ (M.d n : ℝ) ^ (M.α M.i_max - M.α j) * ‖M.Q_hat n ω - M.Q n ω‖)
      (fun n ↦ (M.d n : ℝ) ^ (M.α M.i_min - M.α j)) := by
    rw [isBigOInProb_iff]; intro ε hε
    obtain ⟨M₀, hM₀, hMe₀⟩ := (isBigOInProb_iff _ _ _).mp hV4 ε hε
    refine ⟨M₀, hM₀, hMe₀.mono fun n hn₀ ↦ ?_⟩
    have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
    have h_rpow : (M.d n : ℝ) ^ (M.α M.i_min - M.α j) =
        (M.d n : ℝ) ^ (M.α M.i_max - M.α j) * (M.d n : ℝ) ^ (M.α M.i_min - M.α M.i_max) := by
      rw [← Real.rpow_add hd_pos]; ring_nf
    refine (measureReal_mono fun ω hω ↦ ?_).trans hn₀
    simp only [Set.mem_ofPred_eq, h_rpow, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hd_pos _)] at hω ⊢
    have h_pos : 0 < (M.d n : ℝ) ^ (M.α M.i_max - M.α j) := Real.rpow_pos_of_pos hd_pos _
    exact lt_of_mul_lt_mul_left (a := (M.d n : ℝ) ^ (M.α M.i_max - M.α j)) (by linarith) h_pos.le
  have h_prod := (M.hF_opNorm.mul h_scaled).const_mul (4 * ∑ k : Fin r, M.C_const k)
  have h_prod' : IsBigOInProb μ
      (fun n ω ↦ (4 * ∑ k : Fin r, M.C_const k) *
        (‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ *
          ((M.d n : ℝ) ^ (M.α M.i_max - M.α j) * ‖M.Q_hat n ω - M.Q n ω‖)))
      (fun n ↦ (M.d n : ℝ) ^ (M.α M.i_min - M.α j)) := by simpa only [one_mul] using h_prod
  refine h_prod'.of_le zero_le_one (Eventually.of_forall fun n ω ↦ ?_)
  rw [one_mul]
  have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
  have hC : 0 ≤ ∑ k : Fin r, M.C_const k := Finset.sum_nonneg (fun k _ ↦ (M.hC_pos k).le)
  have h_rhs_nonneg : 0 ≤ (4 * ∑ k : Fin r, M.C_const k) *
      (‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ *
        ((M.d n : ℝ) ^ (M.α M.i_max - M.α j) * ‖M.Q_hat n ω - M.Q n ω‖)) := by positivity
  rw [abs_of_nonneg h_rhs_nonneg, ← mul_assoc]
  exact vector_alignment_error_le M j n ω

/-- Under `HasVectorV4Prime`, the alignment error term is
$o_{\mathbb{P}}(d_n^{\alpha_r - \alpha_j})$. -/
private theorem isLittleOInProb_vector_alignment_of_V4Prime {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : ℕ} (M : VectorFactorModelSeq Ω μ r) (hV4P : HasVectorV4Prime M) (j : Fin r) :
    IsLittleOInProb μ
      (fun n ω ↦
        ((vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
          vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j +
          vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j) /
          (M.d n : ℝ) ^ (M.α j))
      (fun n ↦ (M.d n : ℝ) ^ (M.α M.i_min - M.α j)) := by
  have h_scaled : IsLittleOInProb μ
      (fun n ω ↦ (M.d n : ℝ) ^ (M.α M.i_max - M.α j) * ‖M.Q_hat n ω - M.Q n ω‖)
      (fun n ↦ (M.d n : ℝ) ^ (M.α M.i_min - M.α j)) := by
    rw [isLittleOInProb_iff]; intro δ hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      ((isLittleOInProb_iff _ _ _).mp hV4P δ hδ)
    have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
    have h_rpow : (M.d n : ℝ) ^ (M.α M.i_min - M.α j) =
        (M.d n : ℝ) ^ (M.α M.i_max - M.α j) * (M.d n : ℝ) ^ (M.α M.i_min - M.α M.i_max) := by
      rw [← Real.rpow_add hd_pos]; ring_nf
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, h_rpow, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hd_pos _)] at hω ⊢
    have h_pos : 0 < (M.d n : ℝ) ^ (M.α M.i_max - M.α j) := Real.rpow_pos_of_pos hd_pos _
    exact lt_of_mul_lt_mul_left (a := (M.d n : ℝ) ^ (M.α M.i_max - M.α j)) (by linarith) h_pos.le
  have h_prod :=
    (M.hF_opNorm.mul_isLittleOInProb h_scaled).const_mul (4 * ∑ k : Fin r, M.C_const k)
  have h_prod' : IsLittleOInProb μ
      (fun n ω ↦ (4 * ∑ k : Fin r, M.C_const k) *
        (‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ *
          ((M.d n : ℝ) ^ (M.α M.i_max - M.α j) * ‖M.Q_hat n ω - M.Q n ω‖)))
      (fun n ↦ (M.d n : ℝ) ^ (M.α M.i_min - M.α j)) := by simpa only [one_mul] using h_prod
  refine h_prod'.of_le zero_le_one (Eventually.of_forall fun n ω ↦ ?_)
  rw [one_mul]
  have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
  have hC : 0 ≤ ∑ k : Fin r, M.C_const k := Finset.sum_nonneg (fun k _ ↦ (M.hC_pos k).le)
  have h_rhs_nonneg : 0 ≤ (4 * ∑ k : Fin r, M.C_const k) *
      (‖(1 / (M.T n : ℝ)) • ((M.F n ω)ᵀ * (M.F n ω))‖ *
        ((M.d n : ℝ) ^ (M.α M.i_max - M.α j) * ‖M.Q_hat n ω - M.Q n ω‖)) := by positivity
  rw [abs_of_nonneg h_rhs_nonneg, ← mul_assoc]
  exact vector_alignment_error_le M j n ω

/-! ### Section 3: Theorem 1 and Theorem 2 -/

/-- **Unconditional unlogged ratio bound (Theorem 1 core)**: under Assumptions `(V1)`--`(V5)`,
$(\hat{\mathbf{S}}_n)_{jj} / d_n^{\alpha_j} - C_j = O_{\mathbb{P}}(1)$ and
$(\hat{\mathbf{S}}_n)_{jj} / d_n^{\alpha_j} = O_{\mathbb{P}}(1)$. -/
theorem thm_vector_consistency_unlogged_ratio {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : ℕ} (M : VectorFactorModelSeq Ω μ r)
    (hV4 : HasVectorV4 M) (hV5 : HasVectorV5 M) (j : Fin r) :
    IsBigOInProb μ (fun n ω ↦ M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) - M.C_const j)
        (fun _ ↦ 1) ∧
      IsBigOInProb μ (fun n ω ↦ M.projS n ω j j / (M.d n : ℝ) ^ (M.α j)) (fun _ ↦ 1) := by
  obtain ⟨hV5_half, B, hB, hV5_rate⟩ := hV5
  have h_diag : IsBigOInProb μ
      (fun n ω ↦ (vectorS11_1 (M.dDiag n) (M.F n ω) j j - M.dDiag n j) /
        (M.d n : ℝ) ^ (M.α j))
      (fun _ ↦ 1) :=
    (isLittleOInProb_vector_diag_part M j).isBigOInProb
  have h_cross_noise : IsBigOInProb μ
      (fun n ω ↦
        ((vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
          vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω)) j j +
          vectorS22 (M.Q_hat n ω) (M.E n ω) j j) / (M.d n : ℝ) ^ (M.α j))
      (fun _ ↦ 1) := by
    refine (isBigOInProb_vector_cross_and_noise_part M j).mono_rate
      (show 0 ≤ 2 + Real.sqrt B + B by positivity) (Eventually.of_forall fun n ↦ ?_)
    rw [abs_one, mul_one, abs_of_nonneg (vectorRateC_nonneg M.d M.T M.α M.i_max j n)]
    exact vectorRateC_isBounded_of_V5 (fun m ↦ (M.hd_gt_one m).le) M.hT_pos
      (M.hα_pos M.i_max).le (M.hα_min j) (M.hα_max j) hV5_half hV5_rate n
  have h_align : IsBigOInProb μ
      (fun n ω ↦
        ((vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
          vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j +
          vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j) /
          (M.d n : ℝ) ^ (M.α j))
      (fun _ ↦ 1) := by
    refine (isBigOInProb_vector_alignment_of_V4 M hV4 j).mono_rate zero_le_one
      (Eventually.of_forall fun n ↦ ?_)
    have hd1 : (1 : ℝ) ≤ (M.d n : ℝ) := by exact_mod_cast (M.hd_gt_one n).le
    have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by linarith
    rw [abs_of_pos (Real.rpow_pos_of_pos hd_pos _), abs_one, mul_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith [M.hα_min j])
  have h_diff : IsBigOInProb μ
      (fun n ω ↦ M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) - M.C_const j) (fun _ ↦ 1) := by
    refine ((h_diag.add h_cross_noise).add h_align).mono_bound
      (Eventually.of_forall fun n ω ↦ le_of_eq (congrArg abs (projS_div_sub_C_eq M j n ω)))
  refine ⟨h_diff, ?_⟩
  have h_const : IsBigOInProb μ (fun _ _ ↦ M.C_const j) (fun _ ↦ 1) :=
    isBigOInProb_of_bdd (M.hC_pos j).le
      (Eventually.of_forall fun _ _ ↦ by rw [abs_of_pos (M.hC_pos j), abs_one, mul_one])
  refine (h_diff.add h_const).mono_bound (Eventually.of_forall fun n ω ↦ le_of_eq ?_)
  rw [sub_add_cancel]

/-- **Vector factor strength consistency (Theorem 1 with stochastic lower-tail guard)**: under
Assumptions `(V1)`--`(V5)`, if $(\hat{\mathbf{S}}_n)_{jj} / d_n^{\alpha_j}$ is bounded away from
zero in probability (`IsBoundedAwayFromZeroInProb` at unit scale), then
$|\hat{\alpha}_{n,j} - \alpha_j| = O_{\mathbb{P}}(1 / \log(d_n))$. -/
theorem thm_vector_consistency {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : ℕ} (M : VectorFactorModelSeq Ω μ r)
    (hV4 : HasVectorV4 M) (hV5 : HasVectorV5 M) (j : Fin r)
    (hS_lower : IsBoundedAwayFromZeroInProb μ
      (fun n ω ↦ M.projS n ω j j / (M.d n : ℝ) ^ (M.α j)) (fun _ ↦ 1)) :
    IsBigOInProb μ (fun n ω ↦ |M.estAlpha n ω j - M.α j|)
      (fun n ↦ 1 / Real.log (M.d n : ℝ)) := by
  have h_upper := (thm_vector_consistency_unlogged_ratio M hV4 hV5 j).2
  have h_log := isBigOInProb_div_log_of_bounded_inProb one_pos M.hd_gt_one h_upper hS_lower
  refine h_log.of_tendsto_measure_ne_zero ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, h_ev⟩ := (isBoundedAwayFromZeroInProb_iff _ _ _).mp hS_lower (ε / 2) (half_pos hε)
  refine h_ev.mono fun n hn ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
  have hlogd : 0 < Real.log (M.d n : ℝ) := Real.log_pos (by exact_mod_cast M.hd_gt_one n)
  have hsub :
      {ω | |M.estAlpha n ω j - M.α j| ≠
        |Real.log (1 * (M.projS n ω j j / (M.d n : ℝ) ^ (M.α j)))| /
          Real.log (M.d n : ℝ)} ⊆
      {ω | M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) ≤ η * |(1 : ℝ)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hS_nonpos : M.projS n ω j j ≤ 0 := by
      by_contra! hS_pos
      apply hω
      rw [VectorFactorModelSeq.estAlpha_def,
        vectorEstStrength_sub_eq (M.projS n ω) M.α j (M.hd_gt_one n) hS_pos,
        abs_div, abs_of_pos hlogd, one_mul]
    have h_div_nonpos : M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hS_nonpos (Real.rpow_pos_of_pos hd_pos _).le
    exact h_div_nonpos.trans (mul_nonneg hη.le (abs_nonneg _))
  exact lt_of_le_of_lt ((measureReal_mono hsub).trans hn) (half_lt_self hε)

/-- Helper identity for $\hat{\alpha}_{n,j} - \alpha_j$ when the relative deviation $R$ satisfies
$(\hat{\mathbf{S}}_n)_{jj} / d_n^{\alpha_j} = C_j (1 + R)$ with $|R| \le 1/2$. -/
private theorem estAlpha_sub_eq_of_rel_err {μ : Measure Ω} {r : ℕ}
    (M : VectorFactorModelSeq Ω μ r) (j : Fin r) (n : ℕ) (ω : Ω) {R : ℝ}
    (hR : |R| ≤ 1 / 2)
    (h_ratio : M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) = M.C_const j * (1 + R)) :
    M.estAlpha n ω j - M.α j =
      (Real.log (M.C_const j) + Real.log (1 + R)) / Real.log (M.d n : ℝ) := by
  have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
  have h1R_pos : 0 < 1 + R := by linarith [(abs_le.mp hR).1]
  have hS_pos : 0 < M.projS n ω j j := by
    have h_pos_div : 0 < M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) := by
      rw [h_ratio]; exact mul_pos (M.hC_pos j) h1R_pos
    exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hd_pos _)).mp h_pos_div
  rw [VectorFactorModelSeq.estAlpha_def,
    vectorEstStrength_sub_eq (M.projS n ω) M.α j (M.hd_gt_one n) hS_pos,
    h_ratio, Real.log_mul (M.hC_pos j).ne' h1R_pos.ne']

/-- **Unconditional vector factor strength consistency under `(V4')` and `(V5')`**: when
Assumptions `(V1)`--`(V3)`, `(V4')`, and `(V5')` hold (for any unknown scaling constant $C_j > 0$),
the lower-tail positivity guard holds automatically and
$|\hat{\alpha}_{n,j} - \alpha_j| = O_{\mathbb{P}}(1 / \log(d_n))$. -/
theorem thm_vector_consistency_of_littleO {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : ℕ} (M : VectorFactorModelSeq Ω μ r)
    (hV4P : HasVectorV4Prime M) (hV5P : HasVectorV5Prime M) (j : Fin r) :
    IsBigOInProb μ (fun n ω ↦ |M.estAlpha n ω j - M.α j|)
      (fun n ↦ 1 / Real.log (M.d n : ℝ)) := by
  obtain ⟨hV5P_half, hd_top, hV5P_rate⟩ := hV5P
  have hc_to_zero := vectorRateC_tendsto_zero_of_V5Prime
    (fun n ↦ (M.hd_gt_one n).le) M.hT_pos (M.hα_pos M.i_max).le
    (M.hα_min j) (M.hα_max j) hV5P_half hd_top hV5P_rate
  have h_cross_little :=
    (isBigOInProb_vector_cross_and_noise_part M j).isLittleOInProb_of_tendsto_zero hc_to_zero
  have h_align_little : IsLittleOInProb μ
      (fun n ω ↦
        ((vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
          vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j +
          vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j) /
          (M.d n : ℝ) ^ (M.α j)) (fun _ ↦ 1) := by
    refine (isLittleOInProb_vector_alignment_of_V4Prime M hV4P j).mono_rate zero_le_one
      (Eventually.of_forall fun n ↦ ?_)
    have hd1 : (1 : ℝ) ≤ (M.d n : ℝ) := by exact_mod_cast (M.hd_gt_one n).le
    have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by linarith
    rw [abs_of_pos (Real.rpow_pos_of_pos hd_pos _), abs_one, mul_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith [M.hα_min j])
  have h_diff_little : IsLittleOInProb μ
      (fun n ω ↦ M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) - M.C_const j) (fun _ ↦ 1) :=
    (((isLittleOInProb_vector_diag_part M j).add h_cross_little).add h_align_little).mono_bound
      (Eventually.of_forall fun n ω ↦ le_of_eq (congrArg abs (projS_div_sub_C_eq M j n ω)))
  let R : ℕ → Ω → ℝ := fun n ω ↦
    (M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) - M.C_const j) / M.C_const j
  have hR_little : IsLittleOInProb μ R (fun _ ↦ 1) := by
    simpa only [R, div_eq_inv_mul] using h_diff_little.const_mul (M.C_const j)⁻¹
  rw [isBigOInProb_iff]
  intro ε hε
  have h_ev : ∀ᶠ n in Filter.atTop, μ.real {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |R n ω|} ≤ ε :=
    ((isLittleOInProb_iff _ _ _).mp hR_little (1 / 2) (by norm_num)).eventually (ge_mem_nhds hε)
  let K : ℝ := |Real.log (M.C_const j)| + 2
  refine ⟨K, by positivity, h_ev.mono fun n hn ↦ ?_⟩
  have hlogd : 0 < Real.log (M.d n : ℝ) := Real.log_pos (by exact_mod_cast M.hd_gt_one n)
  refine (measureReal_mono fun ω hω ↦ ?_).trans hn
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  by_contra hnot; push Not at hnot
  have h_ratio : M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) = M.C_const j * (1 + R n ω) := by
    dsimp [R]; have hC_ne : M.C_const j ≠ 0 := (M.hC_pos j).ne'; field_simp [hC_ne]; ring
  have h_est_eq := estAlpha_sub_eq_of_rel_err M j n ω hnot h_ratio
  have h_log_R : |Real.log (1 + R n ω)| ≤ 1 :=
    (abs_log_one_add_le_two_mul_abs hnot).trans (by linarith)
  have h_abs_le : |M.estAlpha n ω j - M.α j| ≤ K * |1 / Real.log (M.d n : ℝ)| := by
    rw [h_est_eq, abs_div, abs_of_pos hlogd, abs_of_pos (div_pos one_pos hlogd), mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hlogd.le
    have h_tri := abs_add_le (Real.log (M.C_const j)) (Real.log (1 + R n ω))
    dsimp [K]; linarith
  rw [abs_abs] at hω; linarith

/-- **Improved convergence rate for vector factor strength estimation (Theorem 2, Part 1)**: under
Assumptions `(V1)`--`(V4)` and `(V5')` with $C_j = 1$ and short-memory factor second-moment rate
`HasVectorFactorSqRate`, for every factor $j$ strictly stronger than the weakest factor
($\alpha_j > \alpha_r$),
$|\hat{\alpha}_{n,j} - \alpha_j| = O_{\mathbb{P}}((c_j(n) + d_n^{\alpha_r - \alpha_j}) /
\log(d_n))$. -/
theorem thm_vector_improved_rate_part1 {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : ℕ} (M : VectorFactorModelSeq Ω μ r) (hF_rate : HasVectorFactorSqRate M)
    (hV4 : HasVectorV4 M) (hV5P : HasVectorV5Prime M)
    (j : Fin r) (hC1 : M.C_const j = 1) (hα_gt : M.α M.i_min < M.α j) :
    IsBigOInProb μ (fun n ω ↦ |M.estAlpha n ω j - M.α j|)
      (fun n ↦ (vectorRateC M.d M.T M.α M.i_max j n +
        (M.d n : ℝ) ^ (M.α M.i_min - M.α j)) / Real.log (M.d n : ℝ)) := by
  obtain ⟨hV5P_half, hd_top, hV5P_rate⟩ := hV5P
  let R : ℕ → Ω → ℝ := fun n ω ↦ M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) - 1
  let u : ℕ → ℝ := fun n ↦
    vectorRateC M.d M.T M.α M.i_max j n + (M.d n : ℝ) ^ (M.α M.i_min - M.α j)
  have hR_big : IsBigOInProb μ R u := by
    have h1 : IsBigOInProb μ
        (fun n ω ↦
          (vectorS11_1 (M.dDiag n) (M.F n ω) j j - M.dDiag n j) / (M.d n : ℝ) ^ (M.α j) +
          ((vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
            vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω)) j j +
            vectorS22 (M.Q_hat n ω) (M.E n ω) j j) / (M.d n : ℝ) ^ (M.α j)) u := by
      refine ((isBigOInProb_vector_diag_part_of_sq_rate M hF_rate j).add
        (isBigOInProb_vector_cross_and_noise_part M j)).mono_rate zero_le_one
        (Eventually.of_forall fun n ↦ ?_)
      have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
      have hu_nonneg : 0 ≤ u n :=
        add_nonneg (vectorRateC_nonneg M.d M.T M.α M.i_max j n) (Real.rpow_nonneg hd_pos.le _)
      rw [abs_of_nonneg (vectorRateC_nonneg M.d M.T M.α M.i_max j n),
        abs_of_nonneg hu_nonneg, one_mul]
      dsimp [u]; linarith [Real.rpow_nonneg hd_pos.le (M.α M.i_min - M.α j)]
    have h2 : IsBigOInProb μ
        (fun n ω ↦
          ((vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
            vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j +
            vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j) /
            (M.d n : ℝ) ^ (M.α j)) u := by
      refine (isBigOInProb_vector_alignment_of_V4 M hV4 j).mono_rate zero_le_one
        (Eventually.of_forall fun n ↦ ?_)
      have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by exact_mod_cast (zero_lt_one.trans (M.hd_gt_one n))
      have hu_nonneg : 0 ≤ u n :=
        add_nonneg (vectorRateC_nonneg M.d M.T M.α M.i_max j n) (Real.rpow_nonneg hd_pos.le _)
      rw [abs_of_pos (Real.rpow_pos_of_pos hd_pos _), abs_of_nonneg hu_nonneg, one_mul]
      dsimp [u]; linarith [vectorRateC_nonneg M.d M.T M.α M.i_max j n]
    refine (h1.add h2).mono_bound (Eventually.of_forall fun n ω ↦ le_of_eq (congrArg abs ?_))
    have h_eq := projS_div_sub_C_eq M j n ω; rw [hC1] at h_eq; exact h_eq
  have hu_to_zero : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hc_to_zero := vectorRateC_tendsto_zero_of_V5Prime
      (fun n ↦ (M.hd_gt_one n).le) M.hT_pos (M.hα_pos M.i_max).le
      (M.hα_min j) (M.hα_max j) hV5P_half hd_top hV5P_rate
    have hd_to_zero : Filter.Tendsto (fun n ↦ (M.d n : ℝ) ^ (M.α M.i_min - M.α j))
        Filter.atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < M.α j - M.α M.i_min)).comp hd_top).congr
        (fun n ↦ by dsimp; ring_nf)
    simpa only [add_zero] using hc_to_zero.add hd_to_zero
  have hR_little : IsLittleOInProb μ R (fun _ ↦ 1) :=
    hR_big.isLittleOInProb_of_tendsto_zero hu_to_zero
  have h_log := isBigOInProb_log_one_add hR_little hR_big
  rw [isBigOInProb_iff]
  intro ε hε
  obtain ⟨K, hK, hKe⟩ := (isBigOInProb_iff _ _ _).mp h_log (ε / 2) (half_pos hε)
  have h_ev : ∀ᶠ n in Filter.atTop,
      μ.real {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |R n ω|} ≤ ε / 2 :=
    ((isLittleOInProb_iff _ _ _).mp hR_little (1 / 2) (by norm_num)).eventually
      (ge_mem_nhds (half_pos hε))
  refine ⟨K, hK, (hKe.and h_ev).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  have hlogd : 0 < Real.log (M.d n : ℝ) := Real.log_pos (by exact_mod_cast M.hd_gt_one n)
  have hsub : {ω | K * |u n / Real.log (M.d n : ℝ)| <
        |(|M.estAlpha n ω j - M.α j|)|} ⊆
      {ω | K * |u n| < |Real.log (1 + R n ω)|} ∪
      {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |R n ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, abs_one, mul_one, abs_abs] at hω ⊢
    by_cases hhalf : (1 / 2 : ℝ) < |R n ω|
    · exact Or.inr hhalf
    · push Not at hhalf; left
      have h_ratio : M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) = M.C_const j * (1 + R n ω) := by
        rw [hC1, one_mul]; dsimp [R]; ring
      have h_est := estAlpha_sub_eq_of_rel_err M j n ω hhalf h_ratio
      rw [hC1, Real.log_one, zero_add] at h_est
      rw [h_est, abs_div, abs_div, abs_of_pos hlogd, mul_div_assoc',
        div_lt_div_iff_of_pos_right hlogd] at hω
      exact hω
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hn₁ hn₂).trans_eq (add_halves ε))

/-- **Improved convergence rate for vector factor strength estimation (Theorem 2, Part 2)**: under
Assumptions `(V1)`--`(V3)`, `(V4')`, and `(V5')` with $C_j = 1$ and short-memory factor
second-moment rate `HasVectorFactorSqRate`, for every factor $j \in [r]$ (including the weakest
factor), $\hat{\alpha}_{n,j} - \alpha_j = O_{\mathbb{P}}(c_j(n) / \log(d_n)) +
o_{\mathbb{P}}(d_n^{\alpha_r - \alpha_j} / \log(d_n))$. -/
theorem thm_vector_improved_rate_part2 {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : ℕ} (M : VectorFactorModelSeq Ω μ r) (hF_rate : HasVectorFactorSqRate M)
    (hV4P : HasVectorV4Prime M) (hV5P : HasVectorV5Prime M)
    (j : Fin r) (hC1 : M.C_const j = 1) :
    ∃ U V : ℕ → Ω → ℝ,
      (∀ n ω, M.estAlpha n ω j - M.α j = U n ω + V n ω) ∧
      (∀ n ω, |M.estAlpha n ω j - M.α j| ≤ |U n ω| + |V n ω|) ∧
      IsBigOInProb μ U (fun n ↦ vectorRateC M.d M.T M.α M.i_max j n / Real.log (M.d n : ℝ)) ∧
      IsLittleOInProb μ V
        (fun n ↦ (M.d n : ℝ) ^ (M.α M.i_min - M.α j) / Real.log (M.d n : ℝ)) := by
  obtain ⟨hV5P_half, hd_top, hV5P_rate⟩ := hV5P
  let U_raw : ℕ → Ω → ℝ := fun n ω ↦
    (vectorS11_1 (M.dDiag n) (M.F n ω) j j - M.dDiag n j) / (M.d n : ℝ) ^ (M.α j) +
      ((vectorS12 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω) +
        vectorS21 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) (M.E n ω)) j j +
        vectorS22 (M.Q_hat n ω) (M.E n ω) j j) / (M.d n : ℝ) ^ (M.α j)
  let V_raw : ℕ → Ω → ℝ := fun n ω ↦
    ((vectorS11_2 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) +
      vectorS11_3 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω)) j j +
      vectorS11_4 (M.Q_hat n ω) (M.Q n ω) (M.dDiag n) (M.F n ω) j j) /
      (M.d n : ℝ) ^ (M.α j)
  have hU_raw : IsBigOInProb μ U_raw (fun n ↦ vectorRateC M.d M.T M.α M.i_max j n) :=
    (isBigOInProb_vector_diag_part_of_sq_rate M hF_rate j).add
      (isBigOInProb_vector_cross_and_noise_part M j)
  have hV_raw : IsLittleOInProb μ V_raw (fun n ↦ (M.d n : ℝ) ^ (M.α M.i_min - M.α j)) :=
    isLittleOInProb_vector_alignment_of_V4Prime M hV4P j
  have hc_to_zero := vectorRateC_tendsto_zero_of_V5Prime
    (fun n ↦ (M.hd_gt_one n).le) M.hT_pos (M.hα_pos M.i_max).le
    (M.hα_min j) (M.hα_max j) hV5P_half hd_top hV5P_rate
  have hU_little : IsLittleOInProb μ U_raw (fun _ ↦ 1) :=
    hU_raw.isLittleOInProb_of_tendsto_zero hc_to_zero
  have hV_little : IsLittleOInProb μ V_raw (fun _ ↦ 1) := by
    refine hV_raw.mono_rate zero_le_one (Eventually.of_forall fun n ↦ ?_)
    have hd1 : (1 : ℝ) ≤ (M.d n : ℝ) := by exact_mod_cast (M.hd_gt_one n).le
    have hd_pos : (0 : ℝ) < (M.d n : ℝ) := by linarith
    rw [abs_of_pos (Real.rpow_pos_of_pos hd_pos _), abs_one, mul_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith [M.hα_min j])
  have hR_little : IsLittleOInProb μ (fun n ω ↦ U_raw n ω + V_raw n ω) (fun _ ↦ 1) :=
    hU_little.add hV_little
  obtain ⟨U', V', h_decomp, hU', hV'⟩ :=
    isBigOInProb_add_isLittleOInProb_log_one_add M.hd_gt_one hU_raw hV_raw hR_little
  let U : ℕ → Ω → ℝ := fun n ω ↦
    if |U_raw n ω + V_raw n ω| ≤ 1 / 2 then U' n ω else M.estAlpha n ω j - M.α j
  let V : ℕ → Ω → ℝ := fun n ω ↦
    if |U_raw n ω + V_raw n ω| ≤ 1 / 2 then V' n ω else 0
  have h_eq : ∀ n ω, M.estAlpha n ω j - M.α j = U n ω + V n ω := by
    intro n ω; dsimp [U, V]
    by_cases hhalf : |U_raw n ω + V_raw n ω| ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hhalf h,
        ite_eq_left_iff.mpr fun h ↦ absurd hhalf h, ← h_decomp n ω]
      have h_ratio : M.projS n ω j j / (M.d n : ℝ) ^ (M.α j) =
          M.C_const j * (1 + (U_raw n ω + V_raw n ω)) := by
        have h_sub := projS_div_sub_C_eq M j n ω
        rw [hC1] at h_sub ⊢; linarith
      have h_est := estAlpha_sub_eq_of_rel_err M j n ω hhalf h_ratio
      rw [hC1, Real.log_one, zero_add] at h_est; exact h_est
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hhalf,
        ite_eq_right_iff.mpr fun h ↦ absurd h hhalf, add_zero]
  refine ⟨U, V, h_eq, fun n ω ↦ by rw [h_eq n ω]; exact abs_add_le _ _, ?_, ?_⟩
  · refine hU'.of_tendsto_measure_ne_zero ?_
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      ((isLittleOInProb_iff _ _ _).mp hR_little (1 / 2) (by norm_num))
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
    by_contra! hle
    exact hω (by dsimp [U]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h])
  · refine hV'.mono_bound (Eventually.of_forall fun n ω ↦ ?_)
    dsimp [V]; split_ifs
    · exact le_rfl
    · simp

end Papers.arxiv_2405_07294

end
