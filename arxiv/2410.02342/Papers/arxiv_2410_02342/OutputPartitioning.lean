module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Tolga M. Duman, "Capacity
   Bounds for the Poisson-Repeat Channel", arXiv:2410.02342 (v1),
   https://arxiv.org/abs/2410.02342. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02342.ChannelModel

import PaperLib.InformationTheory.ChannelCapacity.Converse
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Genie-Aided DMC Output Partitioning, Channel Concatenation, and PRC Upper Bounds

Formalizes Section III (Subsections III.A, III.B, and III.C) of Mohammad Kazemi and Tolga M. Duman,
*Capacity Bounds for the Poisson-Repeat Channel* (`arXiv:2410.02342v1`):

- **Section III.A (DMC output partitioning and pruning bounds)**:
  - The entropy scaling identity
    $\sum_i p_i \log_2 p_i = c \sum_i \frac{p_i}{c} \log_2\left(\frac{p_i}{c}\right) +
    \log_2 c \sum_i p_i$ (`sum_mul_logb_div_const`, `tsum_mul_logb_div_const`).
  - The output-restricted normalized discrete memoryless channel $Ch(L, \mathcal{B}_k)$
    (`restrictedChannel`) on an output subset $\mathcal{B}_k \subseteq Y$ with input-independent
    row mass $P(\mathcal{B}_k) > 0$.
  - **Lemma 1 (`\label{lemma1}`, Eqs. `\eqref{eq10b}`, `\eqref{eq10}`)**: the DMC output
    partitioning theorem
    $I(X^L; Y^{L'}) = \sum_k P(\mathcal{B}_k) R(Ch(L, \mathcal{B}_k), P(X^L))$
    (`countableChannelMutualInfo_eq_tsum_partition`,
    `countableChannelMutualInfo_eq_sum_partition`).
  - A compiling counterexample on the noiseless binary channel (`L = 1`,
    $\mathcal{B}_0 = \{0\}, \mathcal{B}_1 = \{1\}$) demonstrating that input-independence of the
    partition mass $\sum_{y \in \mathcal{B}_k} W(y \mid x) = P(\mathcal{B}_k)$ is required for
    Lemma 1 (`noiselessBinary_partition_counterexample`).
  - **Equations `\eqref{I_bound1}` and `\eqref{I_bound2}`**: lower and upper bounds on
    $I(X^L; Y^{L'})$ from keeping a desired output subset $\mathcal{B}_1$
    (`restrictedChannel_mutualInfo_lower_bound`, `restrictedChannel_mutualInfo_upper_bound`).
  - **Equations `\eqref{cap_ineq1}`, `\eqref{new5}`, and `\eqref{cap_ineq}`**: lower and upper
    bounds on the auxiliary channel capacity $C_V$ in terms of the finite-output capacity
    $f(Ch_\lambda(L, \mathcal{B}_1)) = \mathrm{infoCapacity}(Ch_\lambda(L, \mathcal{B}_1))$.
- **Section III.B (Alternative explanation via channel concatenation and data processing)**:
  - General countable-output Data Processing Inequality
    $I(p, W \gg= K) \le I(p, W)$ (`countableChannelMutualInfo_bind_le`) and deterministic output
    post-processing inequality $I(p, g_\# W) \le I(p, W)$ (`countableChannelMutualInfo_map_le`).
  - The lower-bound output-merging post-processor $Ch_1 : Y \to \mathrm{Option}\,\mathcal{B}_1$
    (Fig. 2, `pruneMergeMap`) that passes desired outputs in $\mathcal{B}_1$ unchanged and merges
    undesired outputs into `none`, with exact mutual information
    $I(p, (Ch_1)_\# W) = P(\mathcal{B}_1) R(Ch(L, \mathcal{B}_1), p)$
    (`countableChannelMutualInfo_map_pruneMergeMap`).
  - The upper-bound two-stage stochastic channel factorization
    $P_V = \left[P_V^{des} \mid P_{out} I_{2^L}\right]
    \begin{bmatrix} I_{|\mathcal{B}_1|} & \mathbf{0} \\ \mathbf{0} & P_{out}^{-1} P_V^{out}
    \end{bmatrix}$ (`upperStageOneChannel`, `upperStageTwoChannel`), proof that their monadic
    cascade equals $W$ (`upperStageOneChannel_bind_upperStageTwoChannel`), exact evaluation of the
    stage-one mutual information
    $I(p, W^{(1)}) = P(\mathcal{B}_1) R(Ch(L, \mathcal{B}_1), p) + (1 - P(\mathcal{B}_1)) H_2(p)$,
    and recovery of the upper bound `\eqref{I_bound2}` via Data Processing Inequality.
- **Section III.C (Genie-aided upper bound on the PRC capacity)**:
  - The length-truncated finite-output PRC $Ch_\lambda(L, R \le R_m)$
    (`prcLengthTruncatedChannel : DiscreteChannel (Fin L → Bool) (BoundedBitWord R_m)`).
  - **Equation `\eqref{eq9}`**:
    $$C_\lambda \le C_V \le
      \frac{1}{L} F(R_m; L \lambda) f(Ch_\lambda(L, R \le R_m)) + 1 - F(R_m; L \lambda)$$
    (`prcAuxCapacity_le_lengthTruncated`, `prcCapacity_le_lengthTruncated`).

## Main declarations

- `Papers.arxiv_2410_02342.sum_mul_logb_div_const`,
  `Papers.arxiv_2410_02342.tsum_mul_logb_div_const`.
- `Papers.arxiv_2410_02342.restrictedPMF`, `Papers.arxiv_2410_02342.restrictedChannel`,
  `Papers.arxiv_2410_02342.outputInfoTerm_restrictedChannel`,
  `Papers.arxiv_2410_02342.tsum_outputInfoTerm_eq_mul_restrictedChannel`.
- `Papers.arxiv_2410_02342.countableChannelMutualInfo_eq_tsum_partition`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo_eq_sum_partition`,
  `Papers.arxiv_2410_02342.noiselessBinary_partition_counterexample`.
- `Papers.arxiv_2410_02342.restrictedChannel_mutualInfo_lower_bound`,
  `Papers.arxiv_2410_02342.restrictedChannel_mutualInfo_upper_bound`,
  `Papers.arxiv_2410_02342.restrictedChannel_mutualInfo_upper_bound_fin_bool`.
- `Papers.arxiv_2410_02342.countableChannelMutualInfo_bind_le`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo_map_le`,
  `Papers.arxiv_2410_02342.pruneMergeMap`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo_map_pruneMergeMap`,
  `Papers.arxiv_2410_02342.upperStageOneChannel`,
  `Papers.arxiv_2410_02342.upperStageTwoChannel`,
  `Papers.arxiv_2410_02342.upperStageOneChannel_bind_upperStageTwoChannel`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo_upperStageOneChannel`,
  `Papers.arxiv_2410_02342.restrictedChannel_mutualInfo_lower_bound_via_dpi`,
  `Papers.arxiv_2410_02342.restrictedChannel_mutualInfo_upper_bound_via_dpi`.
- `Papers.arxiv_2410_02342.prcLengthTruncatedChannel`,
  `Papers.arxiv_2410_02342.prcBlockMutualInfo_ge_lengthTruncated`,
  `Papers.arxiv_2410_02342.prcBlockMutualInfo_le_lengthTruncated`,
  `Papers.arxiv_2410_02342.prcAuxCapacity_ge_lengthTruncated`,
  `Papers.arxiv_2410_02342.prcAuxCapacity_le_lengthTruncated_at_input`,
  `Papers.arxiv_2410_02342.prcAuxCapacity_le_lengthTruncated`,
  `Papers.arxiv_2410_02342.prcCapacity_le_lengthTruncated`.

## Source correspondence

In `Mohammad_ISIT_2023_v13.tex` (`arXiv:2410.02342v1`):
- Section III.A, Lemma 1 (`\label{lemma1}`, Eqs. `\eqref{eq10b}`, `\eqref{eq10}`, lines 177–227):
  `sum_mul_logb_div_const`, `tsum_mul_logb_div_const`, `restrictedChannel`,
  `countableChannelMutualInfo_eq_tsum_partition`,
  `countableChannelMutualInfo_eq_sum_partition`,
  `noiselessBinary_partition_counterexample`.
- Section III.A, Eqs. `\eqref{I_bound1}`–`\eqref{cap_ineq}` (lines 229–260):
  `restrictedChannel_mutualInfo_lower_bound`,
  `restrictedChannel_mutualInfo_upper_bound_fin_bool`,
  `prcBlockMutualInfo_ge_lengthTruncated`, `prcBlockMutualInfo_le_lengthTruncated`,
  `prcAuxCapacity_ge_lengthTruncated`, `prcAuxCapacity_le_lengthTruncated_at_input`,
  `prcAuxCapacity_le_lengthTruncated`.
- Section III.B, Fig. `\ref{fig0b}` (lines 270–306):
  `countableChannelMutualInfo_bind_le`, `countableChannelMutualInfo_map_le`, `pruneMergeMap`,
  `countableChannelMutualInfo_map_pruneMergeMap`, `upperStageOneChannel`, `upperStageTwoChannel`,
  `upperStageOneChannel_bind_upperStageTwoChannel`,
  `countableChannelMutualInfo_upperStageOneChannel`,
  `restrictedChannel_mutualInfo_lower_bound_via_dpi`,
  `restrictedChannel_mutualInfo_upper_bound_via_dpi`.
- Section III.C, Eq. `\eqref{eq9}` (lines 307–322):
  `prcLengthTruncatedChannel`, `prcCapacity_le_lengthTruncated`.

## Formalization notes

In Section III.A, Lemma 1 (`\label{lemma1}`, Eq. `\eqref{eq10b}`), the statement omits the
hypothesis that for each output partition block $\mathcal{B}_k$, the conditional probability
$\sum_{y \in \mathcal{B}_k} W(y \mid x)$ of falling into $\mathcal{B}_k$ is equal to
$P(\mathcal{B}_k)$ independently of the channel input $x$ (a condition that is used in lines
213–225 of the proof to normalize the transition probabilities of $Ch(L, \mathcal{B}_k)$ by
$P(\mathcal{B}_k)$ and holds automatically for the Poisson-repeat channel $Ch_\lambda(L)$ whenever
$\mathcal{B}_k$ is defined by an output-length condition such as $|y| \le R_m$). Without this
input-independence condition, `noiselessBinary_partition_counterexample` proves on the noiseless
binary channel (`L = 1`) with $\mathcal{B}_0 = \{0\}, \mathcal{B}_1 = \{1\}$ and uniform input that
$I(X; Y) = 1$ whereas $\sum_k P(\mathcal{B}_k) R(Ch(1, \mathcal{B}_k), P(X)) = 0$. See
`Papers/arxiv_2410_02342/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Nat Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2410_02342

/-! ### Section III.A: Entropy scaling identity and output-restricted normalized DMCs -/

/-- Pointwise base-$2$ logarithm scaling identity: for any $p \in \mathbb{R}$ and $c \ne 0$,
$p \log_2 p = c \left(\frac{p}{c} \log_2 \frac{p}{c}\right) + (\log_2 c) p$. -/
theorem mul_logb_eq_mul_div_logb_add {p c : ℝ} (hc : c ≠ 0) :
    p * Real.logb 2 p = c * ((p / c) * Real.logb 2 (p / c)) + Real.logb 2 c * p := by
  by_cases hp : p = 0
  · simp [hp]
  · have hpc : p / c ≠ 0 := div_ne_zero hp hc
    have hlog : Real.logb 2 p = Real.logb 2 (p / c) + Real.logb 2 c := by
      conv_lhs => rw [show p = (p / c) * c by field_simp [hc]]
      exact Real.logb_mul hpc hc
    rw [hlog]
    field_simp [hc]

/-- **Section III.A scaling identity (line 198, finite sum)**: for any $c \ne 0$,
$\sum_{i \in s} p_i \log_2 p_i = c \sum_{i \in s} \frac{p_i}{c} \log_2\left(\frac{p_i}{c}\right) +
\log_2 c \sum_{i \in s} p_i$. -/
theorem sum_mul_logb_div_const {ι : Type*} (s : Finset ι) (p : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (∑ i ∈ s, p i * Real.logb 2 (p i)) =
      c * (∑ i ∈ s, (p i / c) * Real.logb 2 (p i / c)) + Real.logb 2 c * ∑ i ∈ s, p i := by
  simp_rw [mul_logb_eq_mul_div_logb_add (p := p _) hc, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Section III.A scaling identity (line 198, countable series)**: for any $c \ne 0$ and summable
series $p_i$ and $p_i \log_2 p_i$,
$\sum_i p_i \log_2 p_i = c \sum_i \frac{p_i}{c} \log_2\left(\frac{p_i}{c}\right) +
\log_2 c \sum_i p_i$. -/
theorem tsum_mul_logb_div_const {ι : Type*} (p : ι → ℝ) {c : ℝ} (hc : c ≠ 0)
    (hp : Summable p) (hplog : Summable fun i ↦ p i * Real.logb 2 (p i)) :
    (∑' i : ι, p i * Real.logb 2 (p i)) =
      c * (∑' i : ι, (p i / c) * Real.logb 2 (p i / c)) + Real.logb 2 c * ∑' i : ι, p i := by
  have hdiv : (fun i : ι ↦ (p i / c) * Real.logb 2 (p i / c)) =
      fun i : ι ↦ c⁻¹ * (p i * Real.logb 2 (p i) - Real.logb 2 c * p i) := by
    funext i
    rw [mul_logb_eq_mul_div_logb_add (p := p i) hc, add_sub_cancel_right,
      inv_mul_cancel_left₀ hc]
  have hsum_div : Summable fun i : ι ↦ (p i / c) * Real.logb 2 (p i / c) := by
    rw [hdiv]
    exact (hplog.sub (hp.mul_left _)).mul_left _
  have hpoint : (fun i : ι ↦ p i * Real.logb 2 (p i)) =
      fun i : ι ↦ c * ((p i / c) * Real.logb 2 (p i / c)) + Real.logb 2 c * p i :=
    funext fun i ↦ mul_logb_eq_mul_div_logb_add hc
  rw [hpoint, (hsum_div.mul_left c).tsum_add (hp.mul_left _), tsum_mul_left, tsum_mul_left]

private lemma hasSum_ofReal_of_nonneg {α : Type*} {f : α → ℝ} {s : ℝ}
    (hf : ∀ a, 0 ≤ f a) (h : HasSum f s) :
    HasSum (fun a ↦ ENNReal.ofReal (f a)) (ENNReal.ofReal s) := by
  have hs : 0 ≤ s := h.nonneg hf
  have hnn : HasSum (fun a ↦ (⟨f a, hf a⟩ : ℝ≥0)) ⟨s, hs⟩ := NNReal.hasSum_coe.mp h
  have hcoe := ENNReal.hasSum_coe.mpr hnn
  convert hcoe using 1
  · ext a; exact ENNReal.ofReal_eq_coe_nnreal (hf a)
  · exact ENNReal.ofReal_eq_coe_nnreal hs

section RestrictedChannel

variable {X Y : Type*}

/-- Normalized conditional `PMF B` restricting `μ : PMF Y` to a subset `B : Set Y` of positive mass
`q > 0` satisfying `HasSum (fun y : B ↦ (μ y.1).toReal) q`. -/
def restrictedPMF (μ : PMF Y) (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hB : HasSum (fun y : B ↦ (μ y.1).toReal) q) : PMF B :=
  ⟨fun y : B ↦ ENNReal.ofReal ((μ y.1).toReal / q), by
    have hdiv : HasSum (fun y : B ↦ (μ y.1).toReal / q) 1 := by
      simpa only [div_self hq.ne'] using hB.div_const q
    rw [← ENNReal.ofReal_one]
    exact hasSum_ofReal_of_nonneg (fun _ ↦ div_nonneg ENNReal.toReal_nonneg hq.le) hdiv⟩

/-- Definitional unfolding of `restrictedPMF`. -/
lemma restrictedPMF_def (μ : PMF Y) (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hB : HasSum (fun y : B ↦ (μ y.1).toReal) q) :
    (restrictedPMF μ B hq hB : B → ℝ≥0∞) =
      fun y : B ↦ ENNReal.ofReal ((μ y.1).toReal / q) := rfl

/-- Real-valued pointwise evaluation of `restrictedPMF μ B hq hB` at `y : B`. -/
@[simp, grind =]
theorem toReal_restrictedPMF_apply (μ : PMF Y) (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hB : HasSum (fun y : B ↦ (μ y.1).toReal) q) (y : B) :
    (restrictedPMF μ B hq hB y).toReal = (μ y.1).toReal / q := by
  change (ENNReal.ofReal ((μ y.1).toReal / q)).toReal = _
  exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hq.le)

/-- The output-restricted discrete memoryless channel $Ch(L, \mathcal{B}_k)$ (`restrictedChannel`)
obtained by limiting the outputs of `W : DiscreteChannel X Y` to a subset `B : Set Y` with uniform
input-independent row mass `q > 0` (`∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q`) and
normalizing the transition probabilities by `q` (Section III.A, Lemma 1). -/
def restrictedChannel (W : DiscreteChannel X Y) (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) : DiscreteChannel X B :=
  fun x ↦ restrictedPMF (W x) B hq (hrow x)

/-- Definitional unfolding of `restrictedChannel`. -/
lemma restrictedChannel_def (W : DiscreteChannel X Y) (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    restrictedChannel W B hq hrow = fun x ↦ restrictedPMF (W x) B hq (hrow x) := rfl

/-- Real-valued transition probability of `restrictedChannel W B hq hrow` at `(x, y)`. -/
@[simp, grind =]
theorem toReal_restrictedChannel_apply (W : DiscreteChannel X Y) (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) (x : X) (y : B) :
    (restrictedChannel W B hq hrow x y).toReal = (W x y.1).toReal / q :=
  toReal_restrictedPMF_apply (W x) B hq (hrow x) y

/-- If every row `W x` assigns probability mass `q` to `B : Set Y`, then for any input distribution
`p : PMF X`, the marginal output distribution `channelOutputPMF p W` also assigns probability mass
`q` to `B`. -/
theorem hasSum_channelOutputPMF_of_uniform_row [Finite X] (p : PMF X) (W : DiscreteChannel X Y)
    (B : Set Y) {q : ℝ} (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    HasSum (fun y : B ↦ (channelOutputPMF p W y.1).toReal) q := by
  cases nonempty_fintype X
  simp_rw [toReal_channelOutputPMF_apply]
  have hsum := hasSum_sum fun x (_ : x ∈ Finset.univ) ↦ (hrow x).mul_left (p x).toReal
  simpa only [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul] using hsum

/-- Output probability of `restrictedChannel W B hq hrow` at `y : B` equals
`(channelOutputPMF p W y.1).toReal / q`. -/
@[simp, grind =]
theorem toReal_channelOutputPMF_restrictedChannel_apply [Finite X] (p : PMF X)
    (W : DiscreteChannel X Y) (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) (y : B) :
    (channelOutputPMF p (restrictedChannel W B hq hrow) y).toReal =
      (channelOutputPMF p W y.1).toReal / q := by
  cases nonempty_fintype X
  rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toReal_restrictedChannel_apply, mul_div_assoc]

variable [Fintype X]

/-- Pointwise scaling of `outputInfoTerm` on a uniform-mass output subset `B : Set Y`: for every
`y : B`, `outputInfoTerm p W y.1 = q * outputInfoTerm p (restrictedChannel W B hq hrow) y`. -/
theorem outputInfoTerm_restrictedChannel (p : PMF X) (W : DiscreteChannel X Y) (B : Set Y)
    {q : ℝ} (hq : 0 < q) (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) (y : B) :
    outputInfoTerm p W y.1 = q * outputInfoTerm p (restrictedChannel W B hq hrow) y := by
  rw [outputInfoTerm_eq_sum_logb, outputInfoTerm_eq_sum_logb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toReal_restrictedChannel_apply, toReal_channelOutputPMF_restrictedChannel_apply,
    div_div_div_cancel_right₀ hq.ne']
  have hq0 : q ≠ 0 := hq.ne'
  field_simp [hq0]

/-- Summing `outputInfoTerm p W` over a uniform-mass output block `B : Set Y` yields
`q * countableChannelMutualInfo p (restrictedChannel W B hq hrow)`. -/
theorem tsum_outputInfoTerm_eq_mul_restrictedChannel (p : PMF X) (W : DiscreteChannel X Y)
    (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    (∑' y : B, outputInfoTerm p W y.1) =
      q * countableChannelMutualInfo p (restrictedChannel W B hq hrow) := by
  simp_rw [outputInfoTerm_restrictedChannel p W B hq hrow]
  rw [tsum_mul_left, countableChannelMutualInfo_def]

end RestrictedChannel

/-! ### Section III.A: Lemma 1 (DMC output partitioning) and necessity counterexample -/

section OutputPartitioning

variable {X Y K : Type*} [Fintype X]

/-- **Section III.A, Lemma 1 (`\label{lemma1}`, Eqs. `\eqref{eq10b}` and `\eqref{eq10}`, countable
partition)**: if `partOf : Y → K` partitions the outputs of `W : DiscreteChannel X Y` into
non-overlapping blocks $\mathcal{B}_k = \{y \in Y : \mathrm{partOf}(y) = k\}$ with uniform
input-independent row probabilities $P(\mathcal{B}_k) = q(k) > 0$, then for any input distribution
`p : PMF X`,
$$I(X^L; Y^{L'}) = \sum_k P(\mathcal{B}_k)\, R(Ch(L, \mathcal{B}_k), P(X^L)).$$ -/
theorem countableChannelMutualInfo_eq_tsum_partition (p : PMF X) (W : DiscreteChannel X Y)
    (partOf : Y → K) (q : K → ℝ) (hq : ∀ k : K, 0 < q k)
    (hrow : ∀ (k : K) (x : X),
      HasSum (fun y : {y : Y | partOf y = k} ↦ (W x y.1).toReal) (q k)) :
    countableChannelMutualInfo p W =
      ∑' k : K, q k *
        countableChannelMutualInfo p
          (restrictedChannel W {y : Y | partOf y = k} (hq k) (hrow k)) := by
  rw [countableChannelMutualInfo_def]
  let e : (Σ k : K, {y : Y // partOf y = k}) ≃ Y := Equiv.sigmaFiberEquiv partOf
  have hsum_sigma : Summable (fun ky : Σ k : K, {y : Y // partOf y = k} ↦
      outputInfoTerm p W (e ky)) :=
    (summable_outputInfoTerm p W).comp_injective e.injective
  rw [← e.tsum_eq, hsum_sigma.tsum_sigma]
  refine tsum_congr fun k ↦ ?_
  exact tsum_outputInfoTerm_eq_mul_restrictedChannel p W {y : Y | partOf y = k} (hq k) (hrow k)

/-- **Section III.A, Lemma 1 (`\label{lemma1}`, Eqs. `\eqref{eq10b}` and `\eqref{eq10}`, finite
partition)**: finite-sum form of Lemma 1 over a finite partition index type `[Fintype K]`. -/
theorem countableChannelMutualInfo_eq_sum_partition [Fintype K] (p : PMF X)
    (W : DiscreteChannel X Y) (partOf : Y → K) (q : K → ℝ) (hq : ∀ k : K, 0 < q k)
    (hrow : ∀ (k : K) (x : X),
      HasSum (fun y : {y : Y | partOf y = k} ↦ (W x y.1).toReal) (q k)) :
    countableChannelMutualInfo p W =
      ∑ k : K, q k *
        countableChannelMutualInfo p
          (restrictedChannel W {y : Y | partOf y = k} (hq k) (hrow k)) := by
  rw [countableChannelMutualInfo_eq_tsum_partition p W partOf q hq hrow, tsum_fintype]

/-- **Necessity of input-independent partition mass in Lemma 1 (counterexample)**:
on the noiseless binary channel $W = \mathrm{PMF.pure} : \mathrm{Bool} \to
\mathrm{PMF}\,\mathrm{Bool}$ ($L = 1$) under the uniform input distribution
$p = \mathrm{PMF.uniformFintype}\,\mathrm{Bool}$, partitioning the output alphabet $\mathrm{Bool}$
into the two singletons $\mathcal{B}_{\mathrm{false}} = \{\mathrm{false}\}$ and
$\mathcal{B}_{\mathrm{true}} = \{\mathrm{true}\}$ gives $I(X; Y) = 1$, whereas every output-limited
channel $W_k : \mathrm{DiscreteChannel}\,\mathrm{Bool}\,\{y : \mathrm{Bool} // y = k\}$ has a
$1$-element output alphabet and therefore zero mutual information $R(W_k, p) = 0$, so
$\sum_{k \in \mathrm{Bool}} P(\mathcal{B}_k) R(W_k, p) = 0 \ne 1 = I(X; Y)$. -/
theorem noiselessBinary_partition_counterexample :
    let W : DiscreteChannel Bool Bool := PMF.pure
    let p : PMF Bool := PMF.uniformFintype Bool
    channelMutualInfo p W = 1 ∧
      ∀ (W_false : DiscreteChannel Bool {y : Bool // y = false})
        (W_true : DiscreteChannel Bool {y : Bool // y = true}),
        (channelOutputPMF p W false).toReal * channelMutualInfo p W_false +
          (channelOutputPMF p W true).toReal * channelMutualInfo p W_true = 0 ∧
        channelMutualInfo p W ≠
          (channelOutputPMF p W false).toReal * channelMutualInfo p W_false +
            (channelOutputPMF p W true).toReal * channelMutualInfo p W_true := by
  dsimp only
  have hmi : channelMutualInfo (PMF.uniformFintype Bool) (PMF.pure : DiscreteChannel Bool Bool) =
      1 := by
    have h0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := ⟨le_rfl, zero_le_one⟩
    have hbsc : binarySymmetricChannel 0 h0.1 h0.2 = (PMF.pure : DiscreteChannel Bool Bool) := by
      funext x; ext y
      apply (ENNReal.toReal_eq_toReal_iff' ((binarySymmetricChannel 0 h0.1 h0.2 x).apply_ne_top y)
        ((PMF.pure x).apply_ne_top y)).mp
      rw [toReal_binarySymmetricChannel_apply, PMF.pure_apply]
      by_cases hxy : y = x <;> simp [hxy]
    rw [← hbsc, channelMutualInfo_uniformFintype_binarySymmetricChannel]
    simp
  refine ⟨hmi, fun W_false W_true ↦ ?_⟩
  have hsub_false : Subsingleton {y : Bool // y = false} :=
    ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ Subtype.ext (h1.trans h2.symm)⟩
  have hsub_true : Subsingleton {y : Bool // y = true} :=
    ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ Subtype.ext (h1.trans h2.symm)⟩
  have h0_false : channelMutualInfo (PMF.uniformFintype Bool) W_false = 0 :=
    channelMutualInfo_eq_zero_of_subsingleton_right _ _
  have h0_true : channelMutualInfo (PMF.uniformFintype Bool) W_true = 0 :=
    channelMutualInfo_eq_zero_of_subsingleton_right _ _
  rw [h0_false, h0_true, mul_zero, mul_zero, add_zero, hmi]
  exact ⟨rfl, one_ne_zero⟩

/-! ### Section III.A: Pruning lower and upper bounds (`\eqref{I_bound1}`, `\eqref{I_bound2}`) -/

private lemma tsum_sum_eq {β₁ β₂ : Type*} {g : β₁ ⊕ β₂ → ℝ} (hg : Summable g) :
    (∑' z : β₁ ⊕ β₂, g z) = (∑' b₁ : β₁, g (Sum.inl b₁)) + (∑' b₂ : β₂, g (Sum.inr b₂)) :=
  (Summable.tsum_sum (f := g) (hg.comp_injective Sum.inl_injective)
    (hg.comp_injective Sum.inr_injective))

private lemma tsum_subtype_add_tsum_compl {α : Type*} {f : α → ℝ} (hf : Summable f) (s : Set α) :
    (∑' x : s, f x.1) + (∑' x : ↑sᶜ, f x.1) = ∑' x : α, f x := by
  classical
  let e : s ⊕ ↑sᶜ ≃ α := Equiv.Set.sumCompl s
  have h1 := tsum_sum_eq (g := fun z ↦ f (e z)) (hf.comp_injective e.injective)
  exact h1.symm.trans (e.tsum_eq f)

/-- **Section III.A, Eq. `\eqref{I_bound1}` (general alphabet)**: for any desired output subset
`B : Set Y` with uniform row probability `q > 0`,
$$I(X^L; Y^{L'}) \ge P(\mathcal{B}_1)\, R(Ch(L, \mathcal{B}_1), P(X^L)).$$ -/
theorem restrictedChannel_mutualInfo_lower_bound (p : PMF X) (W : DiscreteChannel X Y)
    (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    q * countableChannelMutualInfo p (restrictedChannel W B hq hrow) ≤
      countableChannelMutualInfo p W := by
  rw [← tsum_outputInfoTerm_eq_mul_restrictedChannel p W B hq hrow,
    countableChannelMutualInfo_def,
    ← tsum_subtype_add_tsum_compl (summable_outputInfoTerm p W) B]
  exact le_add_of_nonneg_right (tsum_nonneg fun y : ↑Bᶜ ↦ outputInfoTerm_nonneg p W y.1)

/-- If `μ : PMF Y` assigns mass `q` to `B : Set Y`, then `μ` assigns mass `1 - q` to `Bᶜ`. -/
lemma hasSum_compl_toReal_pmf (μ : PMF Y) (B : Set Y) {q : ℝ}
    (hB : HasSum (fun y : B ↦ (μ y.1).toReal) q) :
    HasSum (fun y : ↑Bᶜ ↦ (μ y.1).toReal) (1 - q) := by
  have hsum : Summable fun y : Y ↦ (μ y).toReal :=
    ENNReal.summable_toReal (f := fun y : Y ↦ μ y) (by simp [μ.tsum_coe])
  have htot : (∑' y : Y, (μ y).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun y ↦ μ.apply_ne_top y), μ.tsum_coe, ENNReal.toReal_one]
  have hcompl : Summable fun y : ↑Bᶜ ↦ (μ y.1).toReal :=
    hsum.comp_injective Subtype.val_injective
  have hadd := tsum_subtype_add_tsum_compl hsum B
  rw [hB.tsum_eq, htot] at hadd
  have htsum : (∑' y : ↑Bᶜ, (μ y.1).toReal) = 1 - q := by linarith
  exact htsum ▸ hcompl.hasSum

/-- **Tightened entropy form of Section III.A, Eq. `\eqref{I_bound2}`**: for any desired output
subset `B : Set Y` with uniform row probability `q > 0`,
$$I(X^L; Y^{L'}) \le P(\mathcal{B}_1)\, R(Ch(L, \mathcal{B}_1), P(X^L)) +
  (1 - P(\mathcal{B}_1))\, H_2(P(X^L)).$$ -/
theorem restrictedChannel_mutualInfo_upper_bound_entropy (p : PMF X) (W : DiscreteChannel X Y)
    (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    countableChannelMutualInfo p W ≤
      q * countableChannelMutualInfo p (restrictedChannel W B hq hrow) +
        (1 - q) * pmfEntropyBase 2 p := by
  rw [← tsum_outputInfoTerm_eq_mul_restrictedChannel p W B hq hrow,
    countableChannelMutualInfo_def,
    ← tsum_subtype_add_tsum_compl (summable_outputInfoTerm p W) B]
  refine add_le_add le_rfl ?_
  have hcompl_row : ∀ x : X, Summable fun y : ↑Bᶜ ↦ (W x y.1).toReal :=
    fun x ↦ (hasSum_compl_toReal_pmf (W x) B (hrow x)).summable
  have hdom : Summable fun y : ↑Bᶜ ↦
      ∑ x : X, (W x y.1).toReal * (Real.negMulLog (p x).toReal / Real.log 2) :=
    summable_sum fun x _ ↦ (hcompl_row x).mul_right _
  calc (∑' y : ↑Bᶜ, outputInfoTerm p W y.1)
      ≤ ∑' y : ↑Bᶜ, ∑ x : X, (W x y.1).toReal * (Real.negMulLog (p x).toReal / Real.log 2) :=
        ((summable_outputInfoTerm p W).comp_injective Subtype.val_injective).tsum_le_tsum
          (fun y ↦ outputInfoTerm_le_sum_input p W y.1) hdom
    _ = ∑ x : X, (∑' y : ↑Bᶜ, (W x y.1).toReal) * (Real.negMulLog (p x).toReal / Real.log 2) := by
        rw [Summable.tsum_finsetSum fun x _ ↦ (hcompl_row x).mul_right _]
        exact Finset.sum_congr rfl fun x _ ↦ tsum_mul_right
    _ = (1 - q) * pmfEntropyBase 2 p := by
        simp_rw [fun x ↦ (hasSum_compl_toReal_pmf (W x) B (hrow x)).tsum_eq,
          ← Finset.mul_sum, ← Finset.sum_div]
        rw [pmfEntropyBase_def, Nat.cast_ofNat]

/-- **Section III.A, Eq. `\eqref{I_bound2}` (general alphabet)**:
$$I(X^L; Y^{L'}) \le P(\mathcal{B}_1)\, R(Ch(L, \mathcal{B}_1), P(X^L)) +
  (1 - P(\mathcal{B}_1))\, \log_2 |X|.$$ -/
theorem restrictedChannel_mutualInfo_upper_bound (p : PMF X) (W : DiscreteChannel X Y)
    (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    countableChannelMutualInfo p W ≤
      q * countableChannelMutualInfo p (restrictedChannel W B hq hrow) +
        (1 - q) * Real.logb 2 (Fintype.card X) := by
  have hq_le : q ≤ 1 := by
    obtain ⟨x₀, _⟩ := p.support_nonempty
    have h1 := hasSum_compl_toReal_pmf (W x₀) B (hrow x₀)
    have hnn : 0 ≤ 1 - q := h1.nonneg fun _ ↦ ENNReal.toReal_nonneg
    linarith
  have hent : pmfEntropyBase 2 p ≤ Real.logb 2 (Fintype.card X) := by
    rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, Real.logb]
    exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p)
      (Real.log_pos (by norm_num)).le
  exact (restrictedChannel_mutualInfo_upper_bound_entropy p W B hq hrow).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hent (sub_nonneg.mpr hq_le)))

/-- **Section III.A, Eq. `\eqref{I_bound2}` ($L$-bit input block)**: for $X = (\mathrm{Fin}\,L \to
\mathrm{Bool})$,
$$I(X^L; Y^{L'}) \le P(\mathcal{B}_1)\, R(Ch(L, \mathcal{B}_1), P(X^L)) +
  (1 - P(\mathcal{B}_1))\, L.$$ -/
theorem restrictedChannel_mutualInfo_upper_bound_fin_bool (L : ℕ) (p : PMF (Fin L → Bool))
    (W : DiscreteChannel (Fin L → Bool) Y) (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hrow : ∀ x : Fin L → Bool, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    countableChannelMutualInfo p W ≤
      q * countableChannelMutualInfo p (restrictedChannel W B hq hrow) + (1 - q) * (L : ℝ) := by
  refine (restrictedChannel_mutualInfo_upper_bound p W B hq hrow).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

end OutputPartitioning

/-! ### Section III.B: Alternative explanation via channel concatenation and Data Processing -/

section AlternativeExplanationDPI

variable {X Y Z : Type*}

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma summable_toReal_pmf {α : Type*} (q : PMF α) :
    Summable fun a : α ↦ (q a).toReal :=
  ENNReal.summable_toReal (f := fun a : α ↦ q a) (by simp [q.tsum_coe])

private lemma toReal_bind_apply {α β : Type*} (μ : PMF α) (K : α → PMF β) (b : β) :
    (μ.bind K b).toReal = ∑' a : α, (μ a).toReal * (K a b).toReal := by
  rw [PMF.bind_apply,
    ENNReal.tsum_toReal_eq fun a ↦ ENNReal.mul_ne_top (μ.apply_ne_top a) ((K a).apply_ne_top b)]
  exact tsum_congr fun a ↦ ENNReal.toReal_mul

private lemma summable_toReal_mul_bind {α β : Type*} (μ : PMF α) (K : α → PMF β) (b : β) :
    Summable fun a : α ↦ (μ a).toReal * (K a b).toReal := by
  simpa only [ENNReal.toReal_mul] using
    ENNReal.summable_toReal (f := fun a : α ↦ μ a * K a b) (by
      rw [← PMF.bind_apply]; exact (μ.bind K).apply_ne_top b)

private lemma channelOutputPMF_bind (p : PMF X) (W : DiscreteChannel X Y)
    (K : DiscreteChannel Y Z) :
    channelOutputPMF p (fun x ↦ (W x).bind K) = (channelOutputPMF p W).bind K := by
  rw [channelOutputPMF_def, channelOutputPMF_def, PMF.bind_bind]

private lemma tsum_comm_nonneg {ι κ : Type*} {f : ι → κ → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (h₁ : ∀ i, Summable (f i)) (h_outer : Summable (fun i : ι ↦ ∑' j : κ, f i j)) :
    Summable (fun j : κ ↦ ∑' i : ι, f i j) ∧
      (∑' i : ι, ∑' j : κ, f i j) = ∑' j : κ, ∑' i : ι, f i j := by
  let swapSigma : (Σ _ : κ, ι) ≃ (Σ _ : ι, κ) :=
    ⟨fun z ↦ ⟨z.2, z.1⟩, fun z ↦ ⟨z.2, z.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsigma : Summable (fun z : Σ _ : ι, κ ↦ f z.1 z.2) :=
    (summable_sigma_of_nonneg (β := fun _ : ι ↦ κ) fun z ↦ hf z.1 z.2).mpr ⟨h₁, h_outer⟩
  have hsigma' : Summable (fun z : Σ _ : κ, ι ↦ f z.2 z.1) :=
    swapSigma.summable_iff.mpr hsigma
  have h₂ := (summable_sigma_of_nonneg (β := fun _ : κ ↦ ι) fun z ↦ hf z.2 z.1).mp hsigma'
  refine ⟨h₂.2, ?_⟩
  rw [← hsigma.tsum_sigma' h₁, ← hsigma'.tsum_sigma' h₂.1, ← swapSigma.tsum_eq]
  rfl

private lemma tsum_option_eq {β : Type*} {g : Option β → ℝ} (hg : Summable g) :
    (∑' z : Option β, g z) = g none + ∑' b : β, g (some b) := by
  let e : β ⊕ PUnit.{1} ≃ Option β := (Equiv.optionEquivSumPUnit β).symm
  have h1 := (e.tsum_eq g).symm.trans
    (tsum_sum_eq (g := fun z ↦ g (e z)) (hg.comp_injective e.injective))
  have h2 : (∑' u : PUnit.{1}, g (e (Sum.inr u))) = g none := by
    rw [tsum_fintype, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    rfl
  rw [h1, h2, add_comm]
  rfl

variable [Fintype X]

/-- Pointwise data-processing domination: for each output `z : Z` of the cascaded channel
`fun x ↦ (W x).bind K`,
`outputInfoTerm p (fun x ↦ (W x).bind K) z ≤ ∑' y : Y, (K y z).toReal * outputInfoTerm p W y`. -/
theorem outputInfoTerm_bind_le (p : PMF X) (W : DiscreteChannel X Y) (K : DiscreteChannel Y Z)
    (z : Z) :
    outputInfoTerm p (fun x ↦ (W x).bind K) z ≤
      ∑' y : Y, (K y z).toReal * outputInfoTerm p W y := by
  set W' : DiscreteChannel X Z := fun x ↦ (W x).bind K
  set q := channelOutputPMF p W
  set q' := channelOutputPMF p W'
  by_cases hq'z : (q' z).toReal = 0
  · have h0 : outputInfoTerm p W' z = 0 := by
      rw [outputInfoTerm_eq_sum_logb]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hle : (p x).toReal * (W' x z).toReal ≤ (q' z).toReal := by
        dsimp [q']; rw [toReal_channelOutputPMF_apply]
        exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W' x' z).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
      have hpxw : (p x).toReal * (W' x z).toReal = 0 :=
        le_antisymm (hle.trans_eq hq'z) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      rw [hpxw, zero_mul]
    rw [h0]
    exact tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (outputInfoTerm_nonneg p W y)
  have hq'z_pos : 0 < (q' z).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq'z)
  have hpoint : ∀ y : Y,
      (∑ x : X, (p x).toReal * ((W x y).toReal * (K y z).toReal) *
        Real.logb 2 ((W' x z).toReal / (q' z).toReal)) ≤
        (K y z).toReal * outputInfoTerm p W y := fun y ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := K y z)) with hky0 | hky_pos
    · simp [← hky0]
    rw [outputInfoTerm_eq_sum_logb, Finset.mul_sum]
    have hdiff : ∀ x : X,
        (p x).toReal * ((W x y).toReal * (K y z).toReal) *
            Real.logb 2 ((W' x z).toReal / (q' z).toReal) -
          (K y z).toReal *
            ((p x).toReal * (W x y).toReal * Real.logb 2 ((W x y).toReal / (q y).toReal)) ≤
        (K y z).toReal *
          ((p x).toReal * (q y).toReal * ((W' x z).toReal / (q' z).toReal) -
            (p x).toReal * (W x y).toReal) / Real.log 2 := fun x ↦ by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hp0 | hp_pos
      · simp [← hp0]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W x y)) with hwy0 | hwy_pos
      · rw [← hwy0]; simp only [zero_mul, mul_zero, sub_zero]
        exact div_nonneg (mul_nonneg hky_pos.le (mul_nonneg
          (mul_nonneg hp_pos.le ENNReal.toReal_nonneg)
          (div_nonneg ENNReal.toReal_nonneg hq'z_pos.le))) log_two_pos.le
      have hqy_pos : 0 < (q y).toReal := by
        dsimp [q]; rw [toReal_channelOutputPMF_apply]
        exact lt_of_lt_of_le (mul_pos hp_pos hwy_pos)
          (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))
      have hw'xz_pos : 0 < (W' x z).toReal := by
        change 0 < ((W x).bind K z).toReal
        rw [toReal_bind_apply]
        exact lt_of_lt_of_le (mul_pos hwy_pos hky_pos)
          ((summable_toReal_mul_bind (W x) K z).le_tsum y
            (fun y' _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      set r_w := (W' x z).toReal / (q' z).toReal
      set r_y := (W x y).toReal / (q y).toReal
      have hr_w : 0 < r_w := div_pos hw'xz_pos hq'z_pos
      have hr_y : 0 < r_y := div_pos hwy_pos hqy_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hr_w hr_y)
      rw [Real.log_div hr_w.ne' hr_y.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog
        (mul_nonneg (mul_nonneg hky_pos.le hp_pos.le) hwy_pos.le)
      have hid : (K y z).toReal * (p x).toReal * (W x y).toReal * (r_w / r_y - 1) =
          (K y z).toReal *
            ((p x).toReal * (q y).toReal * r_w - (p x).toReal * (W x y).toReal) := by
        dsimp [r_y]
        field_simp [hwy_pos.ne', hqy_pos.ne']
      rw [Real.logb, Real.logb, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le
    have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hdiff x
    rw [Finset.sum_sub_distrib] at hsum_le
    have hrhs : (∑ x : X, (K y z).toReal *
        ((p x).toReal * (q y).toReal * ((W' x z).toReal / (q' z).toReal) -
          (p x).toReal * (W x y).toReal) / Real.log 2) = 0 := by
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have h1 : (∑ x : X, (p x).toReal * (q y).toReal * ((W' x z).toReal / (q' z).toReal)) =
          (q y).toReal * ((∑ x : X, (p x).toReal * (W' x z).toReal) / (q' z).toReal) := by
        rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      have h2 : (∑ x : X, (p x).toReal * (W' x z).toReal) = (q' z).toReal :=
        (toReal_channelOutputPMF_apply p W' z).symm
      have h3 : (∑ x : X, (p x).toReal * (W x y).toReal) = (q y).toReal :=
        (toReal_channelOutputPMF_apply p W y).symm
      rw [h1, h2, h3, div_self hq'z_pos.ne', mul_one, sub_self, mul_zero, zero_div]
    linarith
  have hsum_lhs : Summable fun y : Y ↦
      ∑ x : X, (p x).toReal * ((W x y).toReal * (K y z).toReal) *
        Real.logb 2 ((W' x z).toReal / (q' z).toReal) :=
    summable_sum fun x _ ↦ ((summable_toReal_mul_bind (W x) K z).mul_left _).mul_right _
  have hsum_rhs : Summable fun y : Y ↦ (K y z).toReal * outputInfoTerm p W y :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (outputInfoTerm_nonneg p W y))
      (fun y ↦ by
        have h1 : (K y z).toReal ≤ 1 :=
          ENNReal.toReal_mono ENNReal.one_ne_top ((K y).coe_le_one z)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (outputInfoTerm_nonneg p W y))
      (summable_outputInfoTerm p W)
  have htsum_le := hsum_lhs.tsum_le_tsum hpoint hsum_rhs
  refine le_trans ?_ htsum_le
  rw [outputInfoTerm_eq_sum_logb,
    Summable.tsum_finsetSum fun x _ ↦
      ((summable_toReal_mul_bind (W x) K z).mul_left _).mul_right _]
  refine le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [tsum_mul_right, tsum_mul_left, ← toReal_bind_apply (W x) K z]

/-- **Countable-output Data Processing Inequality for Markov channel cascades**: for any discrete
channel `W : DiscreteChannel X Y` and post-processing channel `K : DiscreteChannel Y Z`,
$$I(p, W \gg= K) \le I(p, W).$$ -/
theorem countableChannelMutualInfo_bind_le (p : PMF X) (W : DiscreteChannel X Y)
    (K : DiscreteChannel Y Z) :
    countableChannelMutualInfo p (fun x ↦ (W x).bind K) ≤ countableChannelMutualInfo p W := by
  rw [countableChannelMutualInfo_def, countableChannelMutualInfo_def]
  have hrow_sum : ∀ y : Y,
      (∑' z : Z, (K y z).toReal * outputInfoTerm p W y) = outputInfoTerm p W y := fun y ↦ by
    rw [tsum_mul_right]
    have h1 : (∑' z : Z, (K y z).toReal) = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun z ↦ (K y).apply_ne_top z), (K y).tsum_coe,
        ENNReal.toReal_one]
    rw [h1, one_mul]
  have hcomm := tsum_comm_nonneg
    (f := fun y z ↦ (K y z).toReal * outputInfoTerm p W y)
    (fun y z ↦ mul_nonneg ENNReal.toReal_nonneg (outputInfoTerm_nonneg p W y))
    (fun y ↦ (summable_toReal_pmf (K y)).mul_right _)
    (by simpa only [hrow_sum] using summable_outputInfoTerm p W)
  calc (∑' z : Z, outputInfoTerm p (fun x ↦ (W x).bind K) z)
      ≤ ∑' z : Z, ∑' y : Y, (K y z).toReal * outputInfoTerm p W y :=
        (summable_outputInfoTerm p (fun x ↦ (W x).bind K)).tsum_le_tsum
          (outputInfoTerm_bind_le p W K) hcomm.1
    _ = ∑' y : Y, ∑' z : Z, (K y z).toReal * outputInfoTerm p W y := hcomm.2.symm
    _ = ∑' y : Y, outputInfoTerm p W y := tsum_congr hrow_sum

/-- **Countable-output Data Processing Inequality for deterministic post-processing**:
for any deterministic map `g : Y → Z`,
$$I(p, g_\# W) \le I(p, W).$$ -/
theorem countableChannelMutualInfo_map_le (p : PMF X) (W : DiscreteChannel X Y) (g : Y → Z) :
    countableChannelMutualInfo p (fun x ↦ (W x).map g) ≤ countableChannelMutualInfo p W := by
  have hmap : (fun x : X ↦ (W x).map g) = fun x : X ↦ (W x).bind (fun y ↦ PMF.pure (g y)) := by
    funext x; ext z; simp [PMF.map_apply, PMF.bind_apply, PMF.pure_apply]
  rw [hmap]
  exact countableChannelMutualInfo_bind_le p W (fun y ↦ PMF.pure (g y))

/-- **Section III.B lower-bound output-merging map (Fig. 2, `\ref{fig0b}`, line 279)**:
passes desired outputs $y \in \mathcal{B}_1$ unchanged as `some ⟨y, hy⟩` and merges all remaining
outputs $y \notin \mathcal{B}_1$ into the single symbol `none`. -/
def pruneMergeMap (B : Set Y) [DecidablePred (· ∈ B)] (y : Y) : Option B :=
  if h : y ∈ B then some ⟨y, h⟩ else none

/-- Definitional unfolding of `pruneMergeMap`. -/
lemma pruneMergeMap_def (B : Set Y) [DecidablePred (· ∈ B)] (y : Y) :
    pruneMergeMap B y = if h : y ∈ B then some ⟨y, h⟩ else none := rfl

private lemma toReal_map_pruneMergeMap_some (μ : PMF Y) (B : Set Y) [DecidablePred (· ∈ B)]
    (y : B) : ((μ.map (pruneMergeMap B)) (some y)).toReal = (μ y.1).toReal := by
  have h1 : μ.map (pruneMergeMap B) (some y) = μ y.1 := by
    classical
    rw [PMF.map_apply, tsum_eq_single y.1]
    · simp [pruneMergeMap, y.2]
    · intro y' hy'
      by_cases h' : y' ∈ B
      · have hne : (⟨y', h'⟩ : B) ≠ y := fun hEq ↦ hy' (congrArg Subtype.val hEq)
        simp [pruneMergeMap, h', Ne.symm hne]
      · simp [pruneMergeMap, h']
  rw [h1]

private lemma toReal_map_pruneMergeMap_none (μ : PMF Y) (B : Set Y) [DecidablePred (· ∈ B)]
    {q : ℝ} (hB : HasSum (fun y : B ↦ (μ y.1).toReal) q) :
    ((μ.map (pruneMergeMap B)) none).toReal = 1 - q := by
  have hcompl := hasSum_compl_toReal_pmf μ B hB
  have h1 : μ.map (pruneMergeMap B) none = ∑' y : ↑Bᶜ, μ y.1 := by
    classical
    rw [PMF.map_apply, tsum_subtype (s := Bᶜ) μ]
    refine tsum_congr fun y ↦ ?_
    by_cases hy : y ∈ B <;> [simp [pruneMergeMap, Set.indicator, hy];
      simp [pruneMergeMap, Set.indicator, hy]]
  rw [h1, ENNReal.tsum_toReal_eq (f := fun y : ↑Bᶜ ↦ μ y.1) (fun y ↦ μ.apply_ne_top y.1),
    hcompl.tsum_eq]

/-- **Section III.B lower-bound channel identity (Fig. 2, line 279)**: the mutual information of the
concatenated channel `fun x ↦ (W x).map (pruneMergeMap B)` equals
$P(\mathcal{B}_1)\, R(Ch(L, \mathcal{B}_1), P(X^L))$, so the Data Processing Inequality
`countableChannelMutualInfo_map_le` immediately recovers Eq. `\eqref{I_bound1}`. -/
theorem countableChannelMutualInfo_map_pruneMergeMap (p : PMF X) (W : DiscreteChannel X Y)
    (B : Set Y) [DecidablePred (· ∈ B)] {q : ℝ} (hq : 0 < q)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    countableChannelMutualInfo p (fun x ↦ (W x).map (pruneMergeMap B)) =
      q * countableChannelMutualInfo p (restrictedChannel W B hq hrow) := by
  set W_m : DiscreteChannel X (Option B) := fun x ↦ (W x).map (pruneMergeMap B)
  have hout_m : channelOutputPMF p W_m = (channelOutputPMF p W).map (pruneMergeMap B) := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
  have hnone : outputInfoTerm p W_m none = 0 := by
    rw [outputInfoTerm_eq_sum_logb]
    have hq_none : (channelOutputPMF p W_m none).toReal = 1 - q := by
      rw [hout_m]
      exact toReal_map_pruneMergeMap_none (channelOutputPMF p W) B
        (hasSum_channelOutputPMF_of_uniform_row p W B hrow)
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hw_none : (W_m x none).toReal = 1 - q :=
      toReal_map_pruneMergeMap_none (W x) B (hrow x)
    rw [hw_none, hq_none]
    by_cases h1q : 1 - q = 0
    · simp [h1q]
    · rw [div_self h1q, Real.logb_one, mul_zero]
  have hsome : ∀ y : B, outputInfoTerm p W_m (some y) = outputInfoTerm p W y.1 := fun y ↦ by
    rw [outputInfoTerm_def, outputInfoTerm_def, hout_m,
      toReal_map_pruneMergeMap_some (channelOutputPMF p W) B y]
    congr 2
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [toReal_map_pruneMergeMap_some (W x) B y]
  rw [countableChannelMutualInfo_def,
    tsum_option_eq (summable_outputInfoTerm p W_m),
    hnone, zero_add]
  simp_rw [hsome]
  exact tsum_outputInfoTerm_eq_mul_restrictedChannel p W B hq hrow

omit [Fintype X]

/-- **Section III.B upper-bound first-stage channel $\left[P_V^{des} \mid P_{out} I_{|X|}\right]$
(line 282)**: sends input `x : X` to `Sum.inl y` (`y : B`) with probability `W x y.1` and to
`Sum.inr x` with probability $P_{out} = 1 - q$. -/
def upperStageOneChannel [DecidableEq X] (W : DiscreteChannel X Y) (B : Set Y) {q : ℝ}
    (hq1 : q ≤ 1) (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    DiscreteChannel X (B ⊕ X) := fun x ↦
  let f : B ⊕ X → ℝ≥0∞ := fun z ↦ match z with
    | Sum.inl y => W x y.1
    | Sum.inr x' => if x' = x then ENNReal.ofReal (1 - q) else 0
  ⟨f, by
    have h1 : HasSum (f ∘ Sum.inl) (ENNReal.ofReal q) := by
      have h := hasSum_ofReal_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (hrow x)
      simpa only [f, Function.comp_def, ENNReal.ofReal_toReal ((W x).apply_ne_top _)] using h
    have h2 : HasSum (f ∘ Sum.inr) (ENNReal.ofReal (1 - q)) :=
      hasSum_ite_eq x (ENNReal.ofReal (1 - q))
    have hq_nn : 0 ≤ q := (hrow x).nonneg fun _ ↦ ENNReal.toReal_nonneg
    have hsum := h1.sum h2
    rwa [← ENNReal.ofReal_add hq_nn (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]
      at hsum⟩

/-- Pointwise evaluation of `upperStageOneChannel` on `Sum.inl y`. -/
@[simp, grind =]
theorem upperStageOneChannel_apply_inl [DecidableEq X] (W : DiscreteChannel X Y) (B : Set Y)
    {q : ℝ} (hq1 : q ≤ 1) (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q)
    (x : X) (y : B) :
    upperStageOneChannel W B hq1 hrow x (Sum.inl y) = W x y.1 := rfl

/-- Pointwise evaluation of `upperStageOneChannel` on `Sum.inr x'`. -/
@[simp, grind =]
theorem upperStageOneChannel_apply_inr [DecidableEq X] (W : DiscreteChannel X Y) (B : Set Y)
    {q : ℝ} (hq1 : q ≤ 1) (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q)
    (x x' : X) :
    upperStageOneChannel W B hq1 hrow x (Sum.inr x') =
      if x' = x then ENNReal.ofReal (1 - q) else 0 := rfl

/-- **Section III.B upper-bound second-stage channel
$\begin{bmatrix} I_{|\mathcal{B}_1|} & \mathbf{0} \\ \mathbf{0} & P_{out}^{-1} P_V^{out}
\end{bmatrix}$ (lines 287–291)**: passes `Sum.inl y` (`y : B`) deterministically to `y.1` and
maps `Sum.inr x` to the normalized complement distribution $P_{out}^{-1} \mathbf{1}_{y \notin B}
W(y \mid x)$ when $q < 1$. -/
def upperStageTwoChannel (W : DiscreteChannel X Y) (B : Set Y) {q : ℝ}
    (hq1 : q < 1) (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    DiscreteChannel (B ⊕ X) Y := fun z ↦
  match z with
  | Sum.inl y => PMF.pure y.1
  | Sum.inr x =>
    (restrictedPMF (W x) Bᶜ (sub_pos.mpr hq1)
      (hasSum_compl_toReal_pmf (W x) B (hrow x))).map Subtype.val

/-- **Section III.B matrix factorization identity (lines 281–304)**: cascading
`upperStageOneChannel` with `upperStageTwoChannel` recovers the original channel `W`
(`(W^{(1)} x).bind W^{(2)} = W x`). -/
theorem upperStageOneChannel_bind_upperStageTwoChannel [DecidableEq X] (W : DiscreteChannel X Y)
    (B : Set Y) {q : ℝ} (hq1 : q < 1)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) (x : X) :
    (upperStageOneChannel W B hq1.le hrow x).bind (upperStageTwoChannel W B hq1 hrow) = W x := by
  classical
  ext y
  have hpout : 0 < 1 - q := sub_pos.mpr hq1
  apply (ENNReal.toReal_eq_toReal_iff'
    (((upperStageOneChannel W B hq1.le hrow x).bind
      (upperStageTwoChannel W B hq1 hrow)).apply_ne_top y)
    ((W x).apply_ne_top y)).mp
  rw [toReal_bind_apply]
  have hsum_z : Summable fun z : B ⊕ X ↦
      (upperStageOneChannel W B hq1.le hrow x z).toReal *
        (upperStageTwoChannel W B hq1 hrow z y).toReal :=
    summable_toReal_mul_bind _ _ y
  rw [tsum_sum_eq hsum_z]
  by_cases hy : y ∈ B
  · have hinl : (∑' b : B, (upperStageOneChannel W B hq1.le hrow x (Sum.inl b)).toReal *
        (upperStageTwoChannel W B hq1 hrow (Sum.inl b) y).toReal) = (W x y).toReal := by
      rw [tsum_eq_single (⟨y, hy⟩ : B)]
      · simp [upperStageTwoChannel, PMF.pure_apply]
      · intro b hb
        have hne : y ≠ b.1 := fun hEq ↦ hb (Subtype.ext hEq.symm)
        simp [upperStageTwoChannel, PMF.pure_apply, hne]
    have hinr : (∑' x' : X, (upperStageOneChannel W B hq1.le hrow x (Sum.inr x')).toReal *
        (upperStageTwoChannel W B hq1 hrow (Sum.inr x') y).toReal) = 0 := by
      have h0 : ∀ x' : X, upperStageTwoChannel W B hq1 hrow (Sum.inr x') y = 0 := fun x' ↦ by
        dsimp [upperStageTwoChannel]
        rw [PMF.map_apply]
        have hterm : (fun b : ↑Bᶜ ↦
            if y = b.1 then
              restrictedPMF (W x') Bᶜ hpout (hasSum_compl_toReal_pmf (W x') B (hrow x')) b
            else 0) = 0 := by
          funext b
          have hne : y ≠ b.1 := fun hEq ↦ b.2 (hEq ▸ hy)
          simp [hne]
        simp [hterm]
      simp [h0]
    rw [hinl, hinr, add_zero]
  · have hinl : (∑' b : B, (upperStageOneChannel W B hq1.le hrow x (Sum.inl b)).toReal *
        (upperStageTwoChannel W B hq1 hrow (Sum.inl b) y).toReal) = 0 := by
      have h0 : ∀ b : B, upperStageTwoChannel W B hq1 hrow (Sum.inl b) y = 0 := fun b ↦ by
        have hne : y ≠ b.1 := fun hEq ↦ hy (hEq ▸ b.2)
        simp [upperStageTwoChannel, PMF.pure_apply, hne]
      simp [h0]
    have hinr : (∑' x' : X, (upperStageOneChannel W B hq1.le hrow x (Sum.inr x')).toReal *
        (upperStageTwoChannel W B hq1 hrow (Sum.inr x') y).toReal) = (W x y).toReal := by
      rw [tsum_eq_single x]
      · have hmap : ((restrictedPMF (W x) Bᶜ hpout
            (hasSum_compl_toReal_pmf (W x) B (hrow x))).map Subtype.val y) =
            restrictedPMF (W x) Bᶜ hpout (hasSum_compl_toReal_pmf (W x) B (hrow x)) ⟨y, hy⟩ := by
          rw [PMF.map_apply, tsum_eq_single (⟨y, hy⟩ : ↑Bᶜ)]
          · simp
          · intro b hb
            have hne : y ≠ b.1 := fun hEq ↦ hb (Subtype.ext hEq.symm)
            simp [hne]
        change (upperStageOneChannel W B hq1.le hrow x (Sum.inr x)).toReal *
          (((restrictedPMF (W x) Bᶜ hpout
            (hasSum_compl_toReal_pmf (W x) B (hrow x))).map Subtype.val y).toReal) = _
        simp only [upperStageOneChannel_apply_inr, ↓reduceIte]
        rw [ENNReal.toReal_ofReal hpout.le, hmap,
          toReal_restrictedPMF_apply, mul_div_cancel₀ _ hpout.ne']
      · intro x' hx'
        simp [hx']
    rw [hinl, hinr, zero_add]

/-- **Section III.B mutual information of the first-stage channel $\left[P_V^{des} \mid P_{out}
I_{|X|}\right]$ (lines 303–305)**:
$$I(p, W^{(1)}) = P(\mathcal{B}_1)\, R(Ch(L, \mathcal{B}_1), p) +
  (1 - P(\mathcal{B}_1))\, H_2(p).$$ -/
theorem countableChannelMutualInfo_upperStageOneChannel [Fintype X] [DecidableEq X] (p : PMF X)
    (W : DiscreteChannel X Y) (B : Set Y) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    countableChannelMutualInfo p (upperStageOneChannel W B hq1 hrow) =
      q * countableChannelMutualInfo p (restrictedChannel W B hq hrow) +
        (1 - q) * pmfEntropyBase 2 p := by
  set W1 := upperStageOneChannel W B hq1 hrow
  rw [countableChannelMutualInfo_def, tsum_sum_eq (summable_outputInfoTerm p W1)]
  have hinl : ∀ y : B, outputInfoTerm p W1 (Sum.inl y) = outputInfoTerm p W y.1 := fun y ↦ by
    have hout_inl : (channelOutputPMF p W1 (Sum.inl y)).toReal =
        (channelOutputPMF p W y.1).toReal := by
      rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply]
      rfl
    rw [outputInfoTerm_def, outputInfoTerm_def, hout_inl]; rfl
  have hinr : (∑' x' : X, outputInfoTerm p W1 (Sum.inr x')) = (1 - q) * pmfEntropyBase 2 p := by
    rw [tsum_fintype, pmfEntropyBase_def, Nat.cast_ofNat, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    have hout_inr : (channelOutputPMF p W1 (Sum.inr x')).toReal = (1 - q) * (p x').toReal := by
      rw [toReal_channelOutputPMF_apply, Finset.sum_eq_single x']
      · simp only [W1, upperStageOneChannel_apply_inr, ↓reduceIte]
        rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hq1), mul_comm]
      · intro x _ hx; simp [W1, hx.symm]
      · intro h; exact False.elim (h (Finset.mem_univ x'))
    rw [outputInfoTerm_eq_sum_logb, Finset.sum_eq_single x']
    · simp only [W1, upperStageOneChannel_apply_inr, ↓reduceIte]
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hq1), hout_inr]
      rcases eq_or_lt_of_le (sub_nonneg.mpr hq1) with h1q0 | h1q_pos
      · simp [← h1q0]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x')) with hp0 | hp_pos
      · simp [← hp0]
      rw [div_mul_cancel_left₀ h1q_pos.ne', Real.logb, Real.log_inv, Real.negMulLog_def]; ring
    · intro x _ hx; simp [W1, hx.symm]
    · intro h; exact False.elim (h (Finset.mem_univ x'))
  simp_rw [hinl]
  rw [tsum_outputInfoTerm_eq_mul_restrictedChannel p W B hq hrow, hinr]

/-- **Section III.B DPI derivation of Eq. `\eqref{I_bound1}` (Fig. 2, line 279)**: applying
the Data Processing Inequality `countableChannelMutualInfo_map_le` to the output-merging channel
`fun x ↦ (W x).map (pruneMergeMap B)` recovers
$$P(\mathcal{B}_1)\, R(Ch(L, \mathcal{B}_1), P(X^L)) \le I(X^L; Y^{L'}).$$ -/
theorem restrictedChannel_mutualInfo_lower_bound_via_dpi [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (B : Set Y) {q : ℝ} (hq : 0 < q)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    q * countableChannelMutualInfo p (restrictedChannel W B hq hrow) ≤
      countableChannelMutualInfo p W := by
  classical
  rw [← countableChannelMutualInfo_map_pruneMergeMap p W B hq hrow]
  exact countableChannelMutualInfo_map_le p W (pruneMergeMap B)

/-- **Section III.B DPI derivation of Eq. `\eqref{I_bound2}` (lines 281–305)**: factoring `W` as
`upperStageOneChannel` followed by `upperStageTwoChannel` and applying the Data Processing
Inequality `countableChannelMutualInfo_bind_le` gives
$$I(X^L; Y^{L'}) \le P(\mathcal{B}_1)\, R(Ch(L, \mathcal{B}_1), P(X^L)) +
  (1 - P(\mathcal{B}_1))\, H_2(P(X^L)).$$ -/
theorem restrictedChannel_mutualInfo_upper_bound_via_dpi [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (B : Set Y) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hrow : ∀ x : X, HasSum (fun y : B ↦ (W x y.1).toReal) q) :
    countableChannelMutualInfo p W ≤
      q * countableChannelMutualInfo p (restrictedChannel W B hq hrow) +
        (1 - q) * pmfEntropyBase 2 p := by
  classical
  rw [← countableChannelMutualInfo_upperStageOneChannel p W B hq hq1 hrow]
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt
  · have hbind : W = fun x ↦
        (upperStageOneChannel W B le_rfl hrow x).bind fun z ↦
          match z with
          | Sum.inl y => PMF.pure y.1
          | Sum.inr x' => W x' := by
      funext x; ext y
      have hW_compl : ∀ y' : Y, y' ∉ B → W x y' = 0 := fun y' hy' ↦ by
        have hcompl := hasSum_compl_toReal_pmf (W x) B (hrow x)
        rw [sub_self] at hcompl
        have hle : (W x y').toReal ≤ 0 := by
          have := hcompl.summable.le_tsum (⟨y', hy'⟩ : ↑Bᶜ) (fun _ _ ↦ ENNReal.toReal_nonneg)
          rwa [hcompl.tsum_eq] at this
        have h0 : (W x y').toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
        exact (ENNReal.toReal_eq_zero_iff (W x y')).mp h0 |>.resolve_right ((W x).apply_ne_top y')
      rw [PMF.bind_apply,
        Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
      have hinr : (∑' x' : X,
          upperStageOneChannel W B le_rfl hrow x (Sum.inr x') * W x' y) = 0 := by
        simp [upperStageOneChannel_apply_inr]
      rw [hinr, add_zero]
      by_cases hy : y ∈ B
      · rw [tsum_eq_single (⟨y, hy⟩ : B)]
        · simp [PMF.pure_apply]
        · intro b hb
          have hne : y ≠ b.1 := fun hEq ↦ hb (Subtype.ext hEq.symm)
          simp [PMF.pure_apply, hne]
      · rw [hW_compl y hy]
        refine (tsum_eq_zero_iff.mpr fun b ↦ ?_).symm
        have hne : y ≠ b.1 := fun hEq ↦ hy (hEq ▸ b.2)
        simp [PMF.pure_apply, hne]
    conv_lhs => rw [hbind]
    exact countableChannelMutualInfo_bind_le p (upperStageOneChannel W B le_rfl hrow) _
  · have hbind : W = fun x ↦
        (upperStageOneChannel W B hq_lt.le hrow x).bind (upperStageTwoChannel W B hq_lt hrow) := by
      funext x
      exact (upperStageOneChannel_bind_upperStageTwoChannel W B hq_lt hrow x).symm
    conv_lhs => rw [hbind]
    exact countableChannelMutualInfo_bind_le p (upperStageOneChannel W B hq_lt.le hrow)
      (upperStageTwoChannel W B hq_lt hrow)

end AlternativeExplanationDPI

/-! ### Section III.C: Length-truncated PRC $Ch_\lambda(L, R \le R_m)$ and Eq. `\eqref{eq9}` -/

section LengthTruncatedPRC

/-- Every row `prcBlockChannel lam L x` assigns probability mass `poissonCDF R_m (L * lam)` to
the bounded-length output subset `{y : List Bool | y.length ≤ R_m}`. -/
lemma hasSum_boundedBitWord_prcBlockChannel (lam : ℝ≥0) (L R_m : ℕ) (x : Fin L → Bool) :
    HasSum (fun y : {y : List Bool | y.length ≤ R_m} ↦ (prcBlockChannel lam L x y.1).toReal)
      (poissonCDF R_m ((L : ℝ≥0) * lam)) := by
  change HasSum (fun y : BoundedBitWord R_m ↦ (prcBlockChannel lam L x y.1).toReal) _
  rw [← prcBlockChannel_prob_length_le lam L R_m x]
  exact hasSum_fintype _

/-- The length-truncated discrete memoryless channel $Ch_\lambda(L, R \le R_m)$ (Section III.C)
with finite input alphabet `Fin L → Bool` ($2^L$ inputs) and finite output alphabet
`BoundedBitWord R_m` ($\mathcal{B}_1 = \{y \in \{0, 1\}^* : |y| \le R_m\}$), obtained by
restricting `prcBlockChannel lam L` to `{y : List Bool | y.length ≤ R_m}` and normalizing by
`poissonCDF R_m (L * lam)`. -/
def prcLengthTruncatedChannel (lam : ℝ≥0) (L R_m : ℕ) :
    DiscreteChannel (Fin L → Bool) (BoundedBitWord R_m) :=
  restrictedChannel (prcBlockChannel lam L) {y : List Bool | y.length ≤ R_m}
    (poissonCDF_pos R_m ((L : ℝ≥0) * lam)) (hasSum_boundedBitWord_prcBlockChannel lam L R_m)

/-- Definitional unfolding of `prcLengthTruncatedChannel`. -/
lemma prcLengthTruncatedChannel_def (lam : ℝ≥0) (L R_m : ℕ) :
    prcLengthTruncatedChannel lam L R_m =
      restrictedChannel (prcBlockChannel lam L) {y : List Bool | y.length ≤ R_m}
        (poissonCDF_pos R_m ((L : ℝ≥0) * lam))
        (hasSum_boundedBitWord_prcBlockChannel lam L R_m) := rfl

/-- Real-valued transition probability of `prcLengthTruncatedChannel lam L R_m`:
$W_{L, R_m}(y \mid x) = W_L(y \mid x) / F(R_m; L \lambda)$. -/
@[simp, grind =]
theorem toReal_prcLengthTruncatedChannel_apply (lam : ℝ≥0) (L R_m : ℕ) (x : Fin L → Bool)
    (y : BoundedBitWord R_m) :
    (prcLengthTruncatedChannel lam L R_m x y).toReal =
      (prcBlockChannel lam L x y.1).toReal / poissonCDF R_m ((L : ℝ≥0) * lam) :=
  toReal_restrictedChannel_apply (prcBlockChannel lam L) {y : List Bool | y.length ≤ R_m}
    (poissonCDF_pos R_m ((L : ℝ≥0) * lam)) (hasSum_boundedBitWord_prcBlockChannel lam L R_m) x y

/-- **Section III.A, Eq. `\eqref{I_bound1}` specialized to $Ch_\lambda(L, R \le R_m)$**:
for any input distribution `p : PMF (Fin L → Bool)`,
$$I(X^L; Y^{L'}) \ge F(R_m; L \lambda)\, R(Ch_\lambda(L, R \le R_m), P(X^L)).$$ -/
theorem prcBlockMutualInfo_ge_lengthTruncated (lam : ℝ≥0) (L R_m : ℕ)
    (p : PMF (Fin L → Bool)) :
    poissonCDF R_m ((L : ℝ≥0) * lam) *
        channelMutualInfo p (prcLengthTruncatedChannel lam L R_m) ≤
      countableChannelMutualInfo p (prcBlockChannel lam L) := by
  rw [← countableChannelMutualInfo_eq_channelMutualInfo, prcLengthTruncatedChannel_def]
  exact restrictedChannel_mutualInfo_lower_bound p (prcBlockChannel lam L)
    {y : List Bool | y.length ≤ R_m} (poissonCDF_pos R_m ((L : ℝ≥0) * lam))
    (hasSum_boundedBitWord_prcBlockChannel lam L R_m)

/-- **Section III.A, Eq. `\eqref{I_bound2}` specialized to $Ch_\lambda(L, R \le R_m)$**:
for any input distribution `p : PMF (Fin L → Bool)`,
$$I(X^L; Y^{L'}) \le F(R_m; L \lambda)\, R(Ch_\lambda(L, R \le R_m), P(X^L)) +
  (1 - F(R_m; L \lambda))\, L.$$ -/
theorem prcBlockMutualInfo_le_lengthTruncated (lam : ℝ≥0) (L R_m : ℕ)
    (p : PMF (Fin L → Bool)) :
    countableChannelMutualInfo p (prcBlockChannel lam L) ≤
      poissonCDF R_m ((L : ℝ≥0) * lam) *
        channelMutualInfo p (prcLengthTruncatedChannel lam L R_m) +
        (1 - poissonCDF R_m ((L : ℝ≥0) * lam)) * (L : ℝ) := by
  rw [← countableChannelMutualInfo_eq_channelMutualInfo, prcLengthTruncatedChannel_def]
  exact restrictedChannel_mutualInfo_upper_bound_fin_bool L p (prcBlockChannel lam L)
    {y : List Bool | y.length ≤ R_m} (poissonCDF_pos R_m ((L : ℝ≥0) * lam))
    (hasSum_boundedBitWord_prcBlockChannel lam L R_m)

/-- **Section III.A, Eq. `\eqref{cap_ineq1}`**: for any positive block length `0 < L` and maximum
output length `R_m : ℕ`, the auxiliary channel capacity $C_V$ is lower bounded by
$$C_V \ge \frac{1}{L} P(\mathcal{B}_1)\, f(Ch_\lambda(L, \mathcal{B}_1)).$$ -/
theorem prcAuxCapacity_ge_lengthTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (R_m : ℕ) :
    (poissonCDF R_m ((L : ℝ≥0) * lam) *
        infoCapacity (prcLengthTruncatedChannel lam L R_m)) / (L : ℝ) ≤
      prcAuxCapacity lam L := by
  obtain ⟨p₀, hp₀⟩ :=
    (isGreatest_range_channelMutualInfo (prcLengthTruncatedChannel lam L R_m)).1
  rw [← hp₀]
  exact (div_le_div_of_nonneg_right (prcBlockMutualInfo_ge_lengthTruncated lam L R_m p₀)
    (Nat.cast_pos.mpr hL).le).trans (div_le_prcAuxCapacity lam hL p₀)

/-- **Section III.A, Eq. `\eqref{new5}`**: for any input distribution $P'(X^L)$ maximizing
$I(X^L; Y^{L'})$ (or within $\varepsilon = 0$ of $L \cdot C_V$),
$$C_V \le \frac{1}{L} P(\mathcal{B}_1)\, R(Ch_\lambda(L, \mathcal{B}_1), P'(X^L)) +
  1 - P(\mathcal{B}_1).$$ -/
theorem prcAuxCapacity_le_lengthTruncated_at_input (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (R_m : ℕ)
    {p' : PMF (Fin L → Bool)}
    (hp' : prcAuxBlockCapacity lam L ≤
      countableChannelMutualInfo p' (prcBlockChannel lam L)) :
    prcAuxCapacity lam L ≤
      (poissonCDF R_m ((L : ℝ≥0) * lam) *
          channelMutualInfo p' (prcLengthTruncatedChannel lam L R_m)) / (L : ℝ) +
        1 - poissonCDF R_m ((L : ℝ≥0) * lam) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [prcAuxCapacity_def]
  have hle := hp'.trans (prcBlockMutualInfo_le_lengthTruncated lam L R_m p')
  have hdiv := div_le_div_of_nonneg_right hle hL_pos.le
  rw [add_div, mul_div_cancel_right₀ _ hL_pos.ne'] at hdiv
  linarith

/-- **Section III.A, Eq. `\eqref{cap_ineq}`**: for any positive block length `0 < L` and maximum
output length `R_m : ℕ`, the auxiliary channel capacity $C_V$ is upper bounded by
$$C_V \le \frac{1}{L} P(\mathcal{B}_1)\, f(Ch_\lambda(L, \mathcal{B}_1)) + 1 - P(\mathcal{B}_1).$$
-/
theorem prcAuxCapacity_le_lengthTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (R_m : ℕ) :
    prcAuxCapacity lam L ≤
      (poissonCDF R_m ((L : ℝ≥0) * lam) *
          infoCapacity (prcLengthTruncatedChannel lam L R_m)) / (L : ℝ) +
        1 - poissonCDF R_m ((L : ℝ≥0) * lam) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [prcAuxCapacity_def, div_le_iff₀ hL_pos]
  have h1 : ((poissonCDF R_m ((L : ℝ≥0) * lam) *
      infoCapacity (prcLengthTruncatedChannel lam L R_m)) / (L : ℝ) +
      1 - poissonCDF R_m ((L : ℝ≥0) * lam)) * (L : ℝ) =
      poissonCDF R_m ((L : ℝ≥0) * lam) *
        infoCapacity (prcLengthTruncatedChannel lam L R_m) +
        (1 - poissonCDF R_m ((L : ℝ≥0) * lam)) * (L : ℝ) := by
    field_simp [hL_pos.ne']
    ring
  rw [h1, prcAuxBlockCapacity_def]
  refine csSup_le ⟨countableChannelMutualInfo (PMF.uniformFintype (Fin L → Bool))
    (prcBlockChannel lam L), ⟨PMF.uniformFintype (Fin L → Bool), rfl⟩⟩ ?_
  rintro _ ⟨p, rfl⟩
  refine (prcBlockMutualInfo_le_lengthTruncated lam L R_m p).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left
    (channelMutualInfo_le_infoCapacity p (prcLengthTruncatedChannel lam L R_m))
    (poissonCDF_pos R_m ((L : ℝ≥0) * lam)).le) le_rfl

/-- **Section III.C, Eq. `\eqref{eq9}` (Main genie-aided upper bound on the PRC capacity)**:
for any positive block length `0 < L` and maximum output length `R_m : ℕ`,
$$C_\lambda \le C_V \le
  \frac{1}{L} F(R_m; L \lambda)\, f(Ch_\lambda(L, R \le R_m)) + 1 - F(R_m; L \lambda).$$ -/
theorem prcCapacity_le_lengthTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (R_m : ℕ) :
    prcCapacity lam ≤
      (poissonCDF R_m ((L : ℝ≥0) * lam) *
          infoCapacity (prcLengthTruncatedChannel lam L R_m)) / (L : ℝ) +
        1 - poissonCDF R_m ((L : ℝ≥0) * lam) :=
  (prcCapacity_le_prcAuxCapacity lam hL).trans (prcAuxCapacity_le_lengthTruncated lam hL R_m)

end LengthTruncatedPRC

end Papers.arxiv_2410_02342
