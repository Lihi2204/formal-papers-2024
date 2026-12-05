module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Homa Nikbakht, Michèle Wigger, Shlomo Shamai (Shitz), and H. Vincent Poor, "Integrated Sensing and
Communication in the Finite Blocklength Regime", arXiv:2401.15752 (v1),
https://arxiv.org/abs/2401.15752, published in 2024 IEEE International Symposium on Information
Theory (ISIT), https://doi.org/10.1109/ISIT57864.2024.10619685. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2401_15752.MainResults

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Time-Sharing Baselines and Binary Multiplicative-State ISAC Channel

Formalizes Section V ("Comparisons and Examples", pp. 2–4) from Homa Nikbakht, Michèle Wigger,
Shlomo Shamai (Shitz), and H. Vincent Poor, *"Integrated Sensing and Communication in the Finite
Blocklength Regime"* (`arXiv:2401.15752v1`):

- **Section V-A (Time-Sharing Schemes)**:
  - Basic resource-sharing rate $\mathsf{R} = (1 - \gamma) \mathsf{R}_{\max}$ and distortion
    $\mathsf{D} = \gamma \mathsf{D}_{\min} + (1 - \gamma) \mathsf{D}_{\textnormal{trivial}}$,
    where $\mathsf{D}_{\textnormal{trivial}} = \min_{s' \in \hat{\mathcal{S}}} \sum_{s \in
    \mathcal{S}} P_S(s) d(s, s')$.
  - Universal upper bound $\mathbb{E}_{P_X}[c(X)] \le \mathsf{D}_{\textnormal{trivial}}$ for every
    input distribution $P_X$ (`expectedSymbolwiseDistortion_le_optimalTrivialDistortion`).
  - Improved resource-sharing rate $\mathsf{R} = \gamma \mathsf{R}_{\textnormal{sense}} +
    (1 - \gamma) \mathsf{R}_{\max}$ and distortion $\mathsf{D} = \gamma \mathsf{D}_{\min} +
    (1 - \gamma) \mathsf{D}_{\textnormal{comm}}$, and dominance of the improved scheme over the
    basic scheme (`basicTimeSharingRate_le_improvedTimeSharingRate`,
    `improvedTimeSharingDistortion_le_basicTimeSharingDistortion`).
  - Discrepancy analysis for `\eqref{eq:Dmin}` and eq. (24), where the displayed summation
    omits $d(s, \cdot)$ around $\hat{s}^*(x, z)$
    (`verbatimExpectedEstimatorVal_ne_expectedSymbolwiseDistortion`).
- **Section V-B (Binary Channel with Multiplicative Bernoulli State $Y = S X$, $Z = Y$)**:
  - Concrete ISAC channel `mulStateISACTransition` on `Bool` with Bernoulli-$q$ state
    `bernoulliBoolPMF q`, perfect feedback $Z = Y = S \wedge X$, and Hamming distortion
    `hammingDistortion`.
  - Equivalence of the forward channel `isacForwardChannel P_S mulStateISACTransition` to the
    Z-channel (`toReal_isacForwardChannel_mulState_false`,
    `toReal_isacForwardChannel_mulState_true`, `toReal_channelOutputPMF_mulState`).
  - Closed-form mutual information $I(X; Y) = H_b(q\alpha) - \alpha H_b(q)$
    (`isacMutualInfo_mulStateISACTransition`), channel dispersion $\mathsf{V}_\alpha > 0$
    (`isacInfoVariance_mulStateISACTransition`, `isacInfoVariance_mulStateISACTransition_pos`), and
    third central moment $\mathsf{T}_\alpha$ (`isacInfoThirdMoment_mulStateISACTransition`),
    together with the discrepancy analysis for eq. (26c) where the factor
    $\alpha$ is omitted from the second term (`mulStateInfoThirdMomentVerbatim_sub_eq`,
    `mulStateInfoThirdMomentVerbatim_ne_isacInfoThirdMoment`).
  - Explicit optimal symbolwise state estimator `mulStateEstimator`, single-letter expected
    distortion $(1 - \alpha) \min(q, 1 - q)$
    (`expectedSymbolwiseDistortion_mulStateISACTransition`), and the distortion-feasible parameter
    interval $\alpha \in [\max(0, 1 - \mathsf{D} / \min(q, 1 - q)), 1]$
    (`mem_mulStateFeasibleAlphaSet_iff`), together with the discrepancy analysis for the
    verbatim $\min(0, \dots)$ lower endpoint below `\eqref{eq:R_conv}`
    (`not_valid_prob_or_distortion_of_mem_verbatimAlphaInterval`).
  - Z-channel capacity $\mathsf{C} = \log_2(1 + q(1 - q)^{(1-q)/q})$ and capacity-achieving input
    probability $\alpha^\star = \frac{1}{q(1 + 2^{H_b(q)/q})}$, including proof that
    $\alpha^\star \in (0, 1)$ achieves $I(X; Y) = \mathsf{C}$ and maximizes $I(X; Y)$ over all
    $\alpha \in (0, 1)$ (`zChannelOptimalAlpha_mem_Ioo`,
    `isacMutualInfo_mulStateISACTransition_at_zChannelOptimalAlpha`,
    `isacMutualInfo_mulStateISACTransition_le_zChannelCapacity`).

## Main declarations

- `Papers.arxiv_2401_15752.basicTimeSharingRate`,
  `Papers.arxiv_2401_15752.basicTimeSharingDistortion`,
  `Papers.arxiv_2401_15752.trivialActionDistortion`,
  `Papers.arxiv_2401_15752.optimalTrivialDistortion`,
  `Papers.arxiv_2401_15752.expectedSymbolwiseDistortion_le_optimalTrivialDistortion`,
  `Papers.arxiv_2401_15752.improvedTimeSharingRate`,
  `Papers.arxiv_2401_15752.improvedTimeSharingDistortion`,
  `Papers.arxiv_2401_15752.basicTimeSharingRate_le_improvedTimeSharingRate`,
  `Papers.arxiv_2401_15752.improvedTimeSharingDistortion_le_basicTimeSharingDistortion`,
  `Papers.arxiv_2401_15752.verbatimExpectedEstimatorVal`,
  `Papers.arxiv_2401_15752.verbatimExpectedEstimatorVal_ne_expectedSymbolwiseDistortion`
- `Papers.arxiv_2401_15752.boolBit`, `Papers.arxiv_2401_15752.hammingDistortion`,
  `Papers.arxiv_2401_15752.bernoulliBoolPMF`,
  `Papers.arxiv_2401_15752.mulStateISACTransition`,
  `Papers.arxiv_2401_15752.binaryEntropyLog2`,
  `Papers.arxiv_2401_15752.isacMutualInfo_mulStateISACTransition`,
  `Papers.arxiv_2401_15752.mulStateInfoVarianceFormula`,
  `Papers.arxiv_2401_15752.isacInfoVariance_mulStateISACTransition`,
  `Papers.arxiv_2401_15752.isacInfoVariance_mulStateISACTransition_pos`,
  `Papers.arxiv_2401_15752.mulStateInfoThirdMomentFormula`,
  `Papers.arxiv_2401_15752.isacInfoThirdMoment_mulStateISACTransition`,
  `Papers.arxiv_2401_15752.mulStateInfoThirdMomentVerbatim`,
  `Papers.arxiv_2401_15752.mulStateInfoThirdMomentVerbatim_ne_isacInfoThirdMoment`
- `Papers.arxiv_2401_15752.mulStateEstimator`,
  `Papers.arxiv_2401_15752.expectedSymbolwiseDistortion_mulStateISACTransition`,
  `Papers.arxiv_2401_15752.expectedSymbolwiseDistortion_mulStateISACTransition_le_iff`,
  `Papers.arxiv_2401_15752.mulStateFeasibleAlphaSet`,
  `Papers.arxiv_2401_15752.mem_mulStateFeasibleAlphaSet_iff`,
  `Papers.arxiv_2401_15752.not_valid_prob_or_distortion_of_mem_verbatimAlphaInterval`,
  `Papers.arxiv_2401_15752.zChannelCapacity`,
  `Papers.arxiv_2401_15752.zChannelOptimalAlpha`,
  `Papers.arxiv_2401_15752.zChannelCommDistortion`,
  `Papers.arxiv_2401_15752.zChannelOptimalAlpha_mem_Ioo`,
  `Papers.arxiv_2401_15752.isacMutualInfo_mulStateISACTransition_at_zChannelOptimalAlpha`,
  `Papers.arxiv_2401_15752.isacMutualInfo_mulStateISACTransition_le_zChannelCapacity`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory Real Set

namespace Papers.arxiv_2401_15752

/-! ### Section V-A: Basic and improved time-sharing schemes -/

section TimeSharing

variable {X S Y Z S_hat : Type*}

/-- Rate $\mathsf{R} = (1 - \gamma) \mathsf{R}_{\max}$ achieved by the basic resource-sharing
scheme with time-sharing fraction $\gamma \in [0, 1]$ (Section V-A1, eq. (17)). -/
def basicTimeSharingRate (γ R_max : ℝ) : ℝ :=
  (1 - γ) * R_max

/-- Definitional unfolding of `basicTimeSharingRate`. -/
lemma basicTimeSharingRate_def (γ R_max : ℝ) :
    basicTimeSharingRate γ R_max = (1 - γ) * R_max := by rfl

/-- Distortion $\mathsf{D} = \gamma \mathsf{D}_{\min} + (1 - \gamma)
\mathsf{D}_{\textnormal{trivial}}$ achieved by the basic resource-sharing scheme with time-sharing
fraction $\gamma \in [0, 1]$ (Section V-A1, eq. (18)). -/
def basicTimeSharingDistortion (γ D_min D_trivial : ℝ) : ℝ :=
  γ * D_min + (1 - γ) * D_trivial

/-- Definitional unfolding of `basicTimeSharingDistortion`. -/
lemma basicTimeSharingDistortion_def (γ D_min D_trivial : ℝ) :
    basicTimeSharingDistortion γ D_min D_trivial = γ * D_min + (1 - γ) * D_trivial := by rfl

/-- Expected distortion $\sum_{s \in \mathcal{S}} P_S(s) d(s, s')$ of a constant (feedback-free)
state estimate $s' \in \hat{\mathcal{S}}$ under prior `P_S` (Section V-A1, eq. (21)). -/
def trivialActionDistortion [Fintype S] (P_S : PMF S) (d : S → S_hat → ℝ) (s_hat : S_hat) : ℝ :=
  ∑ s : S, (P_S s).toReal * d s s_hat

/-- Definitional unfolding of `trivialActionDistortion`. -/
lemma trivialActionDistortion_def [Fintype S] (P_S : PMF S) (d : S → S_hat → ℝ)
    (s_hat : S_hat) :
    trivialActionDistortion P_S d s_hat = ∑ s : S, (P_S s).toReal * d s s_hat := by rfl

/-- Optimal trivial estimator action $\arg\min_{s' \in \hat{\mathcal{S}}} \sum_{s \in \mathcal{S}}
P_S(s) d(s, s')$ that does not exploit feedback. -/
def optimalTrivialAction [Fintype S] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (d : S → S_hat → ℝ) : S_hat :=
  Classical.choose <|
    Finset.exists_min_image Finset.univ (trivialActionDistortion P_S d) Finset.univ_nonempty

/-- Optimal trivial distortion $\mathsf{D}_{\textnormal{trivial}} := \min_{s' \in \hat{\mathcal{S}}}
\sum_{s \in \mathcal{S}} P_S(s) d(s, s')$ achieved without feedback (Section V-A1, eq. (21)). -/
def optimalTrivialDistortion [Fintype S] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (d : S → S_hat → ℝ) : ℝ :=
  trivialActionDistortion P_S d (optimalTrivialAction P_S d)

/-- Definitional unfolding of `optimalTrivialDistortion`. -/
lemma optimalTrivialDistortion_def [Fintype S] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (d : S → S_hat → ℝ) :
    optimalTrivialDistortion P_S d =
      trivialActionDistortion P_S d (optimalTrivialAction P_S d) := by rfl

/-- `optimalTrivialDistortion` is a lower bound on the feedback-free distortion of every constant
estimate $s' \in \hat{\mathcal{S}}$. -/
theorem optimalTrivialDistortion_le [Fintype S] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (d : S → S_hat → ℝ) (s_hat : S_hat) :
    optimalTrivialDistortion P_S d ≤ trivialActionDistortion P_S d s_hat :=
  (Classical.choose_spec <|
    Finset.exists_min_image Finset.univ (trivialActionDistortion P_S d) Finset.univ_nonempty).2
    s_hat (Finset.mem_univ s_hat)

/-- For any input symbol `x` and constant estimate `s_hat`, the symbolwise distortion cost
`symbolDistortionCost P_S W d x` under the optimal Bayes estimator is at most the feedback-free
distortion `trivialActionDistortion P_S d s_hat`. -/
theorem symbolDistortionCost_le_trivialActionDistortion [Fintype S] [Fintype Z]
    [Fintype S_hat] [Nonempty S_hat] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (x : X) (s_hat : S_hat) :
    symbolDistortionCost P_S W d x ≤ trivialActionDistortion P_S d s_hat := by
  rw [symbolDistortionCost_eq_sum_symbolwiseJointRisk]
  refine (Finset.sum_le_sum fun z _ ↦
    symbolwiseJointRisk_optimalSymbolwiseEstimator_le P_S W d x z s_hat).trans_eq ?_
  simp_rw [symbolwiseJointRisk_def]
  rw [Finset.sum_comm, trivialActionDistortion_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsum : (∑ z : Z, (P_S s).toReal * (isacFeedbackKernel W x s z).toReal * d s s_hat) =
      (P_S s).toReal * d s s_hat * ∑ z : Z, (isacFeedbackKernel W x s z).toReal := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hsum, (isacFeedbackKernel W x s).sum_toReal_eq_one, mul_one]

/-- **Feedback sensing never underperforms trivial estimation**:
For every input distribution `P_X`, the single-letter expected state estimation distortion
`expectedSymbolwiseDistortion P_S W d P_X` is at most `optimalTrivialDistortion P_S d`. -/
theorem expectedSymbolwiseDistortion_le_optimalTrivialDistortion [Fintype X] [Fintype S]
    [Fintype Z] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) (P_X : PMF X) :
    expectedSymbolwiseDistortion P_S W d P_X ≤ optimalTrivialDistortion P_S d := by
  rw [expectedSymbolwiseDistortion_eq_sum_symbolDistortionCost, optimalTrivialDistortion_def]
  refine (Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left
      (symbolDistortionCost_le_trivialActionDistortion P_S W d x (optimalTrivialAction P_S d))
      ENNReal.toReal_nonneg).trans_eq ?_
  rw [← Finset.sum_mul, P_X.sum_toReal_eq_one, one_mul]

/-- Rate $\mathsf{R} = \gamma \mathsf{R}_{\textnormal{sense}} + (1 - \gamma) \mathsf{R}_{\max}$
achieved by the improved resource-sharing scheme with time-sharing fraction $\gamma \in [0, 1]$
(Section V-A2, eq. (22)). -/
def improvedTimeSharingRate (γ R_sense R_max : ℝ) : ℝ :=
  γ * R_sense + (1 - γ) * R_max

/-- Definitional unfolding of `improvedTimeSharingRate`. -/
lemma improvedTimeSharingRate_def (γ R_sense R_max : ℝ) :
    improvedTimeSharingRate γ R_sense R_max = γ * R_sense + (1 - γ) * R_max := by rfl

/-- Distortion $\mathsf{D} = \gamma \mathsf{D}_{\min} + (1 - \gamma)
\mathsf{D}_{\textnormal{comm}}$ achieved by the improved resource-sharing scheme with time-sharing
fraction $\gamma \in [0, 1]$ (Section V-A2, eq. (23)). -/
def improvedTimeSharingDistortion (γ D_min D_comm : ℝ) : ℝ :=
  γ * D_min + (1 - γ) * D_comm

/-- Definitional unfolding of `improvedTimeSharingDistortion`. -/
lemma improvedTimeSharingDistortion_def (γ D_min D_comm : ℝ) :
    improvedTimeSharingDistortion γ D_min D_comm = γ * D_min + (1 - γ) * D_comm := by rfl

/-- When $0 \le \gamma$ and $0 \le \mathsf{R}_{\textnormal{sense}}$, the improved resource-sharing
scheme achieves rate at least as large as the basic resource-sharing scheme. -/
theorem basicTimeSharingRate_le_improvedTimeSharingRate {γ R_sense R_max : ℝ}
    (hγ0 : 0 ≤ γ) (hR : 0 ≤ R_sense) :
    basicTimeSharingRate γ R_max ≤ improvedTimeSharingRate γ R_sense R_max := by
  rw [basicTimeSharingRate_def, improvedTimeSharingRate_def]
  have : 0 ≤ γ * R_sense := mul_nonneg hγ0 hR
  linarith

/-- For any $\gamma \le 1$ and any communication-optimal input distribution $P_X^\star$, the
improved resource-sharing scheme achieves expected distortion
$\gamma \mathsf{D}_{\min} + (1 - \gamma) \mathsf{D}_{\textnormal{comm}}$ no larger than the basic
resource-sharing scheme's distortion
$\gamma \mathsf{D}_{\min} + (1 - \gamma) \mathsf{D}_{\textnormal{trivial}}$. -/
theorem improvedTimeSharingDistortion_le_basicTimeSharingDistortion [Fintype X] [Fintype S]
    [Fintype Z] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) (P_X_star : PMF X)
    {γ D_min : ℝ} (hγ1 : γ ≤ 1) :
    improvedTimeSharingDistortion γ D_min (expectedSymbolwiseDistortion P_S W d P_X_star) ≤
      basicTimeSharingDistortion γ D_min (optimalTrivialDistortion P_S d) := by
  rw [improvedTimeSharingDistortion_def, basicTimeSharingDistortion_def]
  have hle := expectedSymbolwiseDistortion_le_optimalTrivialDistortion P_S W d P_X_star
  exact add_le_add_right (mul_le_mul_of_nonneg_left hle (by linarith)) _

/-- Verbatim sum $\sum_{x \in \mathcal{X}} \sum_{s \in \mathcal{S}} \sum_{z \in \mathcal{Z}}
P_X(x) P_S(s) P_{Z \mid SX}(z \mid s, x)\, \hat{s}^*(x, z)$ printed in `\eqref{eq:Dmin}` (eq. (20))
and eq. (24) (`\mathsf{D}_{\textnormal{comm}}`), where $d(s, \cdot)$ was omitted around the
numerical estimate $\hat{s}^*(x, z) \in \mathbb{R}$. -/
def verbatimExpectedEstimatorVal [Fintype X] [Fintype S] [Fintype Z] [Fintype S_hat]
    [Nonempty S_hat] (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (val : S_hat → ℝ) (P_X : PMF X) : ℝ :=
  ∑ x : X, ∑ s : S, ∑ z : Z,
    (P_X x).toReal * (P_S s).toReal * (isacFeedbackKernel W x s z).toReal *
      val (optimalSymbolwiseEstimator P_S W d x z)

end TimeSharing

/-! ### Section V-B: Binary channel with multiplicative Bernoulli state $Y = S X$ -/

section MultiplicativeBinaryChannel

/-- Numerical value `{0, 1} ⊂ ℝ` of a Boolean symbol (`false ↦ 0`, `true ↦ 1`). -/
def boolBit (b : Bool) : ℝ :=
  if b then 1 else 0

@[simp] lemma boolBit_false : boolBit false = 0 := by rfl
@[simp] lemma boolBit_true : boolBit true = 1 := by rfl

/-- Hamming distortion $d(s, \hat{s}) = s \oplus \hat{s}$ on `Bool` (Section V-B, p. 3). -/
def hammingDistortion (s s_hat : Bool) : ℝ :=
  if s = s_hat then 0 else 1

@[simp] lemma hammingDistortion_self (b : Bool) : hammingDistortion b b = 0 := by
  simp [hammingDistortion]

@[simp] lemma hammingDistortion_true_false : hammingDistortion true false = 1 := by rfl
@[simp] lemma hammingDistortion_false_true : hammingDistortion false true = 1 := by rfl

lemma hammingDistortion_comm (s s_hat : Bool) :
    hammingDistortion s s_hat = hammingDistortion s_hat s := by
  cases s <;> cases s_hat <;> rfl

/-- Bernoulli-$p$ probability mass function on `Bool` with $\Pr[\text{true}] = p$ and
$\Pr[\text{false}] = 1 - p$ for $p \in [0, 1]$. -/
def bernoulliBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) <| by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

@[simp] theorem bernoulliBoolPMF_apply_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBoolPMF p hp0 hp1 true = ENNReal.ofReal p := by rfl

@[simp] theorem bernoulliBoolPMF_apply_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBoolPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := by rfl

theorem toReal_bernoulliBoolPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBoolPMF p hp0 hp1 true).toReal = p :=
  ENNReal.toReal_ofReal hp0

theorem toReal_bernoulliBoolPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBoolPMF p hp0 hp1 false).toReal = 1 - p :=
  ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)

/-- Binary ISAC transition kernel for the multiplicative state channel $Y = S X$ with perfect
feedback $Z = Y$ (`\label{eq:channel}`, Section V-B, eq. (25)). -/
def mulStateISACTransition : ISACTransition Bool Bool Bool Bool :=
  fun x s ↦ PMF.pure (s && x, s && x)

/-- Under `mulStateISACTransition`, the state-conditioned output kernel is deterministic at
$Y = S \wedge X$. -/
@[simp] theorem isacStateOutputKernel_mulState (x s : Bool) :
    isacStateOutputKernel mulStateISACTransition x s = PMF.pure (s && x) := by
  rw [isacStateOutputKernel_def, mulStateISACTransition, PMF.pure_map]

/-- Under `mulStateISACTransition`, the feedback kernel is deterministic at $Z = S \wedge X$. -/
@[simp] theorem isacFeedbackKernel_mulState (x s : Bool) :
    isacFeedbackKernel mulStateISACTransition x s = PMF.pure (s && x) := by
  rw [isacFeedbackKernel_def, mulStateISACTransition, PMF.pure_map]

theorem toReal_isacFeedbackKernel_mulState (x s z : Bool) :
    (isacFeedbackKernel mulStateISACTransition x s z).toReal = if z = (s && x) then 1 else 0 := by
  rw [isacFeedbackKernel_mulState, PMF.pure_apply]
  split_ifs <;> simp

/-- **Z-channel equivalence at input $X = 0$ (Section V-B, p. 3)**:
For the multiplicative binary channel $Y = S X$, input `false` ($0$) always produces output `false`
($0$) with probability $1$ and output `true` ($1$) with probability $0$. -/
@[simp] theorem toReal_isacForwardChannel_mulState_false (P_S : PMF Bool) (y : Bool) :
    (isacForwardChannel P_S mulStateISACTransition false y).toReal =
      if y = false then 1 else 0 := by
  rw [toReal_isacForwardChannel_apply, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have h1 := P_S.sum_toReal_eq_one
  rw [Fintype.sum_bool] at h1
  cases y <;> simp [mulStateISACTransition, PMF.pure_apply, h1]

/-- **Z-channel equivalence at input $X = 1$ (Section V-B, p. 3)**:
For the multiplicative binary channel $Y = S X$ with Bernoulli-$q$ state, input `true` ($1$)
produces output `true` ($1$) with probability $q$ and output `false` ($0$) with probability
$1 - q$. -/
@[simp] theorem toReal_isacForwardChannel_mulState_true {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (isacForwardChannel (bernoulliBoolPMF q hq0 hq1) mulStateISACTransition true true).toReal = q ∧
      (isacForwardChannel (bernoulliBoolPMF q hq0 hq1)
        mulStateISACTransition true false).toReal = 1 - q := by
  constructor <;>
  · rw [toReal_isacForwardChannel_apply, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp [mulStateISACTransition, PMF.pure_apply, hq0, hq1]

/-- Under Bernoulli-$q$ state and Bernoulli-$\alpha$ input ($\alpha = \Pr[X = 1]$), the output
marginal $P_Y$ of `mulStateISACTransition` has $P_Y(1) = q\alpha$ and $P_Y(0) = 1 - q\alpha$. -/
theorem toReal_channelOutputPMF_mulState {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let P_S := bernoulliBoolPMF q hq0 hq1
    let P_X := bernoulliBoolPMF α hα0 hα1
    (channelOutputPMF P_X (isacForwardChannel P_S mulStateISACTransition) true).toReal = q * α ∧
      (channelOutputPMF P_X (isacForwardChannel P_S mulStateISACTransition) false).toReal =
        1 - q * α := by
  intro P_S P_X
  obtain ⟨h11, h10⟩ := toReal_isacForwardChannel_mulState_true hq0 hq1
  constructor
  · rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
    dsimp only [P_X, P_S]
    rw [toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false, h11,
      toReal_isacForwardChannel_mulState_false]
    simp; ring
  · rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
    dsimp only [P_X, P_S]
    rw [toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false, h10,
      toReal_isacForwardChannel_mulState_false]
    simp; ring

/-- Base-2 binary entropy function $H_b(x) = -x \log_2 x - (1 - x) \log_2 (1 - x)$
(Section V-B, p. 3). -/
def binaryEntropyLog2 (x : ℝ) : ℝ :=
  -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

/-- Definitional unfolding of `binaryEntropyLog2`. -/
lemma binaryEntropyLog2_def (x : ℝ) :
    binaryEntropyLog2 x = -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) := by rfl

@[simp] theorem binaryEntropyLog2_zero : binaryEntropyLog2 0 = 0 := by
  simp [binaryEntropyLog2]

@[simp] theorem binaryEntropyLog2_one : binaryEntropyLog2 1 = 0 := by
  simp [binaryEntropyLog2]

theorem binaryEntropyLog2_one_sub (x : ℝ) :
    binaryEntropyLog2 (1 - x) = binaryEntropyLog2 x := by
  rw [binaryEntropyLog2_def, binaryEntropyLog2_def, sub_sub_cancel]; ring

theorem binaryEntropyLog2_half : binaryEntropyLog2 (1 / 2) = 1 := by
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb, div_self (Real.log_pos one_lt_two).ne']
  rw [binaryEntropyLog2_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hlog]
  ring

/-- Pointwise values of `isacInfoDensity` on the four input-output pairs $(x, y) \in \{0, 1\}^2$
for the multiplicative binary channel $Y = S X$ with $q, \alpha \in (0, 1)$. -/
theorem isacInfoDensity_mulStateISACTransition {q α : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    let P_S := bernoulliBoolPMF q hq.1.le hq.2.le
    let P_X := bernoulliBoolPMF α hα.1.le hα.2.le
    isacInfoDensity P_S mulStateISACTransition P_X true true = Real.logb 2 (1 / α) ∧
      isacInfoDensity P_S mulStateISACTransition P_X true false =
        Real.logb 2 ((1 - q) / (1 - q * α)) ∧
      isacInfoDensity P_S mulStateISACTransition P_X false true = 0 ∧
      isacInfoDensity P_S mulStateISACTransition P_X false false =
        Real.logb 2 (1 / (1 - q * α)) := by
  intro P_S P_X
  obtain ⟨h11, h10⟩ := toReal_isacForwardChannel_mulState_true hq.1.le hq.2.le
  obtain ⟨hY1, hY0⟩ := toReal_channelOutputPMF_mulState hq.1.le hq.2.le hα.1.le hα.2.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isacInfoDensity_def, channelInfoDensity_def]
    dsimp only [P_S, P_X]; rw [h11, hY1, div_mul_cancel_left₀ hq.1.ne', one_div]
  · rw [isacInfoDensity_def, channelInfoDensity_def]
    dsimp only [P_S, P_X]; rw [h10, hY0]
  · rw [isacInfoDensity_def, channelInfoDensity_def]
    dsimp only [P_S, P_X]; rw [toReal_isacForwardChannel_mulState_false]; simp
  · rw [isacInfoDensity_def, channelInfoDensity_def]
    dsimp only [P_S, P_X]; rw [toReal_isacForwardChannel_mulState_false, hY0]; simp

/-- **Closed-form mutual information for the multiplicative binary ISAC channel
(Section V-B, eq. (26a))**:
For $q, \alpha \in (0, 1)$,
$$I(X; Y) = H_b(q \alpha) - \alpha H_b(q).$$ -/
theorem isacMutualInfo_mulStateISACTransition {q α : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    let P_S := bernoulliBoolPMF q hq.1.le hq.2.le
    let P_X := bernoulliBoolPMF α hα.1.le hα.2.le
    isacMutualInfo P_S mulStateISACTransition P_X =
      binaryEntropyLog2 (q * α) - α * binaryEntropyLog2 q := by
  intro P_S P_X
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hqa_lt1 : q * α < 1 := by nlinarith [hq.1, hq.2, hα.1, hα.2]
  have h1qa : 0 < 1 - q * α := sub_pos.mpr hqa_lt1
  obtain ⟨h11, h10⟩ := toReal_isacForwardChannel_mulState_true hq.1.le hq.2.le
  obtain ⟨hi11, hi10, hi01, hi00⟩ := isacInfoDensity_mulStateISACTransition hq hα
  rw [← sum_isacInfoDensity_eq_isacMutualInfo, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  dsimp only [P_S, P_X]
  rw [toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false, h11, h10,
    toReal_isacForwardChannel_mulState_false, toReal_isacForwardChannel_mulState_false,
    hi11, hi10, hi01, hi00]
  simp only [↓reduceIte, Bool.true_eq_false, mul_zero, mul_one]
  rw [one_div, Real.logb_inv, one_div, Real.logb_inv, Real.logb_div h1q.ne' h1qa.ne',
    binaryEntropyLog2_def, binaryEntropyLog2_def,
    Real.logb_mul hq.1.ne' hα.1.ne']
  ring

/-- Closed-form channel dispersion formula $\mathsf{V}_\alpha$ for the multiplicative binary ISAC
channel (Section V-B, eq. (26b)):
$$\mathsf{V}_\alpha = \alpha \left(q \log_2^2 \frac{1}{\alpha} +
(1 - q) \log_2^2 \frac{1 - q}{1 - q\alpha}\right) +
(1 - \alpha) \log_2^2 \frac{1}{1 - q\alpha} - I(X; Y)^2.$$ -/
def mulStateInfoVarianceFormula (q α : ℝ) : ℝ :=
  let I := binaryEntropyLog2 (q * α) - α * binaryEntropyLog2 q
  α * (q * (Real.logb 2 (1 / α)) ^ 2 + (1 - q) * (Real.logb 2 ((1 - q) / (1 - q * α))) ^ 2) +
    (1 - α) * (Real.logb 2 (1 / (1 - q * α))) ^ 2 - I ^ 2

/-- **Closed-form information density variance for the multiplicative binary ISAC channel
(Section V-B, eq. (26b))**:
For $q, \alpha \in (0, 1)$, `isacInfoVariance` equals `mulStateInfoVarianceFormula q α`. -/
theorem isacInfoVariance_mulStateISACTransition {q α : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    let P_S := bernoulliBoolPMF q hq.1.le hq.2.le
    let P_X := bernoulliBoolPMF α hα.1.le hα.2.le
    isacInfoVariance P_S mulStateISACTransition P_X = mulStateInfoVarianceFormula q α := by
  intro P_S P_X
  obtain ⟨h11, h10⟩ := toReal_isacForwardChannel_mulState_true hq.1.le hq.2.le
  obtain ⟨hi11, hi10, hi01, hi00⟩ := isacInfoDensity_mulStateISACTransition hq hα
  have hfold : ∀ x y : Bool,
      Real.logb 2 ((isacForwardChannel P_S mulStateISACTransition x y).toReal /
        (channelOutputPMF P_X (isacForwardChannel P_S mulStateISACTransition) y).toReal) =
      isacInfoDensity P_S mulStateISACTransition P_X x y := fun _ _ ↦ rfl
  rw [isacInfoVariance_eq_sum_sq_sub_sq]
  simp_rw [hfold]
  rw [isacMutualInfo_mulStateISACTransition hq hα,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, mulStateInfoVarianceFormula]
  dsimp only [P_S, P_X] at hi11 hi10 hi01 hi00 ⊢
  rw [toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false, h11, h10,
    toReal_isacForwardChannel_mulState_false, toReal_isacForwardChannel_mulState_false,
    hi11, hi10, hi01, hi00]
  simp only [↓reduceIte, Bool.true_eq_false]
  ring

/-- For every $q \in (0, 1)$ and $\alpha \in (0, 1)$, the channel dispersion
`isacInfoVariance P_S mulStateISACTransition P_X` is strictly positive. -/
theorem isacInfoVariance_mulStateISACTransition_pos {q α : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) :
    let P_S := bernoulliBoolPMF q hq.1.le hq.2.le
    let P_X := bernoulliBoolPMF α hα.1.le hα.2.le
    0 < isacInfoVariance P_S mulStateISACTransition P_X := by
  intro P_S P_X
  let Wf := isacForwardChannel P_S mulStateISACTransition
  let J := channelJointPMF P_X Wf
  let μ := channelMutualInfo P_X Wf
  let ι := channelInfoDensity P_X Wf
  rw [isacInfoVariance_def, channelInfoVariance_def, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  obtain ⟨h11, h10⟩ := toReal_isacForwardChannel_mulState_true hq.1.le hq.2.le
  obtain ⟨hi11, hi10, _, _⟩ := isacInfoDensity_mulStateISACTransition hq hα
  have hJ11 : 0 < (J (true, true)).toReal := by
    dsimp [J, Wf, P_S, P_X]
    rw [channelJointPMF_apply, ENNReal.toReal_mul, toReal_bernoulliBoolPMF_true, h11]
    exact mul_pos hα.1 hq.1
  have hJ10 : 0 < (J (true, false)).toReal := by
    dsimp [J, Wf, P_S, P_X]
    rw [channelJointPMF_apply, ENNReal.toReal_mul, toReal_bernoulliBoolPMF_true, h10]
    exact mul_pos hα.1 (sub_pos.mpr hq.2)
  have hi11_pos : 0 < ι (true, true) := by
    change 0 < isacInfoDensity P_S mulStateISACTransition P_X true true
    dsimp only [P_S, P_X] at hi11 ⊢
    rw [hi11, one_div, Real.logb_inv, neg_pos]
    exact Real.logb_neg one_lt_two hα.1 hα.2
  have hi10_neg : ι (true, false) < 0 := by
    change isacInfoDensity P_S mulStateISACTransition P_X true false < 0
    dsimp only [P_S, P_X] at hi10 ⊢
    rw [hi10]
    have h1q : 0 < 1 - q := sub_pos.mpr hq.2
    have h1qa : 1 - q < 1 - q * α := by nlinarith [hq.1, hα.2]
    exact Real.logb_neg one_lt_two (div_pos h1q (by linarith))
      ((div_lt_one (by linarith)).mpr h1qa)
  have hsq_pos : 0 < (ι (true, true) - μ) ^ 2 + (ι (true, false) - μ) ^ 2 := by
    by_cases hμ : μ ≤ 0
    · have h1 : 0 < ι (true, true) - μ := by linarith
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h1) (sq_nonneg _)
    · have h1 : ι (true, false) - μ < 0 := by linarith
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_neg h1)
  have h0_nn : 0 ≤ (J (false, true)).toReal * (ι (false, true) - μ) ^ 2 +
      (J (false, false)).toReal * (ι (false, false) - μ) ^ 2 :=
    add_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have h1_pos : 0 < (J (true, true)).toReal * (ι (true, true) - μ) ^ 2 +
      (J (true, false)).toReal * (ι (true, false) - μ) ^ 2 := by
    rcases lt_or_eq_of_le (sq_nonneg (ι (true, true) - μ)) with hsq1 | hsq1
    · exact add_pos_of_pos_of_nonneg (mul_pos hJ11 hsq1)
        (mul_nonneg hJ10.le (sq_nonneg _))
    · have hsq2 : 0 < (ι (true, false) - μ) ^ 2 := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hJ11.le (sq_nonneg _))
        (mul_pos hJ10 hsq2)
  linarith

/-- Repaired closed-form third central moment formula $\mathsf{T}_\alpha$ for the multiplicative
binary ISAC channel (Section V-B, eq. (26c) with the joint probability weight $\alpha (1 - q)$ on
the $(X, Y) = (1, 0)$ term):
$$\mathsf{T}_\alpha = \alpha q \left|\log_2 \frac{1}{\alpha} - I(X; Y)\right|^3 +
\alpha (1 - q) \left|\log_2 \frac{1 - q}{1 - q\alpha} - I(X; Y)\right|^3 +
(1 - \alpha) \left|\log_2 \frac{1}{1 - q\alpha} - I(X; Y)\right|^3.$$ -/
def mulStateInfoThirdMomentFormula (q α : ℝ) : ℝ :=
  let I := binaryEntropyLog2 (q * α) - α * binaryEntropyLog2 q
  α * q * |Real.logb 2 (1 / α) - I| ^ 3 +
    α * (1 - q) * |Real.logb 2 ((1 - q) / (1 - q * α)) - I| ^ 3 +
    (1 - α) * |Real.logb 2 (1 / (1 - q * α)) - I| ^ 3

/-- **Closed-form third central moment for the multiplicative binary ISAC channel
(Section V-B, repaired eq. (26c))**:
For $q, \alpha \in (0, 1)$, `isacInfoThirdMoment` equals `mulStateInfoThirdMomentFormula q α`. -/
theorem isacInfoThirdMoment_mulStateISACTransition {q α : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    let P_S := bernoulliBoolPMF q hq.1.le hq.2.le
    let P_X := bernoulliBoolPMF α hα.1.le hα.2.le
    isacInfoThirdMoment P_S mulStateISACTransition P_X =
      mulStateInfoThirdMomentFormula q α := by
  intro P_S P_X
  obtain ⟨h11, h10⟩ := toReal_isacForwardChannel_mulState_true hq.1.le hq.2.le
  obtain ⟨hi11, hi10, hi01, hi00⟩ := isacInfoDensity_mulStateISACTransition hq hα
  rw [isacInfoThirdMoment_def, isacMutualInfo_mulStateISACTransition hq hα,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, mulStateInfoThirdMomentFormula]
  dsimp only [P_S, P_X]
  rw [toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false, h11, h10,
    toReal_isacForwardChannel_mulState_false, toReal_isacForwardChannel_mulState_false,
    hi11, hi10, hi01, hi00]
  simp only [↓reduceIte, Bool.true_eq_false]
  ring

/-- Verbatim third central moment expression printed in Section V-B eq. (26c),
where the factor $\alpha$ is omitted from the $(1 - q)$ term. -/
def mulStateInfoThirdMomentVerbatim (q α : ℝ) : ℝ :=
  let I := binaryEntropyLog2 (q * α) - α * binaryEntropyLog2 q
  α * q * |Real.logb 2 (1 / α) - I| ^ 3 +
    (1 - q) * |Real.logb 2 ((1 - q) / (1 - q * α)) - I| ^ 3 +
    (1 - α) * |Real.logb 2 (1 / (1 - q * α)) - I| ^ 3

/-- The verbatim formula `mulStateInfoThirdMomentVerbatim q α` in eq. (26c) differs from the true
third central moment `isacInfoThirdMoment` by
$(1 - \alpha) (1 - q) \left|\log_2 \frac{1 - q}{1 - q\alpha} - I(X; Y)\right|^3$. -/
theorem mulStateInfoThirdMomentVerbatim_sub_eq {q α : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    let P_S := bernoulliBoolPMF q hq.1.le hq.2.le
    let P_X := bernoulliBoolPMF α hα.1.le hα.2.le
    let I := binaryEntropyLog2 (q * α) - α * binaryEntropyLog2 q
    mulStateInfoThirdMomentVerbatim q α - isacInfoThirdMoment P_S mulStateISACTransition P_X =
      (1 - α) * (1 - q) * |Real.logb 2 ((1 - q) / (1 - q * α)) - I| ^ 3 := by
  intro P_S P_X I
  rw [isacInfoThirdMoment_mulStateISACTransition hq hα, mulStateInfoThirdMomentVerbatim,
    mulStateInfoThirdMomentFormula]
  ring

/-- **Counterexample to the verbatim eq. (26c) formula**:
At $q = 1 / 2 \in (0, 1)$ and $\alpha = 1 / 2 \in (0, 1)$, the verbatim formula
`mulStateInfoThirdMomentVerbatim (1 / 2) (1 / 2)` strictly disagrees with the true third central
moment `isacInfoThirdMoment`. -/
theorem mulStateInfoThirdMomentVerbatim_ne_isacInfoThirdMoment :
    let hhalf0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let P_half := bernoulliBoolPMF (1 / 2) hhalf0 hhalf1
    mulStateInfoThirdMomentVerbatim (1 / 2) (1 / 2) ≠
      isacInfoThirdMoment P_half mulStateISACTransition P_half := by
  intro hhalf0 hhalf1 P_half h_eq
  have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsub := mulStateInfoThirdMomentVerbatim_sub_eq hmem hmem
  dsimp only [P_half] at h_eq hsub
  rw [h_eq, sub_self] at hsub
  have hI_nonneg : 0 ≤ binaryEntropyLog2 (1 / 2 * (1 / 2)) - 1 / 2 * binaryEntropyLog2 (1 / 2) := by
    have hlog_quarter : Real.logb 2 (1 / 4 : ℝ) = -2 := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, Real.logb,
        Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
    have hlog3_ge : Real.logb 2 (3 / 4 : ℝ) ≤ -(1 / 3 : ℝ) := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
      have h1 : (3 / 4 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      have h2 := Real.log_lt_log (by norm_num) h1
      rw [Real.log_pow, Real.log_rpow zero_lt_two] at h2
      push_cast at h2; linarith
    rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by ring, binaryEntropyLog2_half,
      binaryEntropyLog2_def, hlog_quarter, show (1 : ℝ) - 1 / 4 = 3 / 4 by ring]
    linarith
  have hlog_neg : Real.logb 2 ((1 - 1 / 2) / (1 - 1 / 2 * (1 / 2))) < 0 := by
    rw [show ((1 : ℝ) - 1 / 2) / (1 - 1 / 2 * (1 / 2)) = 2 / 3 by ring]
    exact Real.logb_neg one_lt_two (by norm_num) (by norm_num)
  have hdiff_neg : Real.logb 2 ((1 - 1 / 2) / (1 - 1 / 2 * (1 / 2))) -
      (binaryEntropyLog2 (1 / 2 * (1 / 2)) - 1 / 2 * binaryEntropyLog2 (1 / 2)) < 0 := by
    linarith
  have hrhs_pos : 0 < (1 - (1 / 2 : ℝ)) * (1 - 1 / 2) *
      |Real.logb 2 ((1 - 1 / 2) / (1 - 1 / 2 * (1 / 2))) -
        (binaryEntropyLog2 (1 / 2 * (1 / 2)) - 1 / 2 * binaryEntropyLog2 (1 / 2))| ^ 3 :=
    mul_pos (by norm_num) (pow_pos (abs_pos.mpr hdiff_neg.ne) 3)
  linarith

/-! ### Optimal symbolwise estimator, distortion constraint, and Z-channel capacity -/

/-- Explicit symbolwise state estimator for the multiplicative binary channel $Y = S X$, $Z = Y$:
when $X = 1$, $\hat{s}(1, z) = z = s$; when $X = 0$, $\hat{s}(0, z)$ chooses the most likely state
symbol ($\hat{s} = 0$ if $q < 1 / 2$ and $\hat{s} = 1$ if $q \ge 1 / 2$, Section V-B, p. 3). -/
def mulStateEstimator (q : ℝ) (x z : Bool) : Bool :=
  if x then z else decide (1 / 2 ≤ q)

/-- Joint risk `symbolwiseJointRisk` on `mulStateISACTransition` for any candidate estimate
`s_hat : Bool`. -/
theorem symbolwiseJointRisk_mulState {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x z s_hat : Bool) :
    let P_S := bernoulliBoolPMF q hq0 hq1
    symbolwiseJointRisk P_S mulStateISACTransition hammingDistortion x z s_hat =
      if x then
        (if z then q * hammingDistortion true s_hat else (1 - q) * hammingDistortion false s_hat)
      else
        (if z then 0 else (1 - q) * hammingDistortion false s_hat +
          q * hammingDistortion true s_hat) := by
  intro P_S
  rw [symbolwiseJointRisk_def, Fintype.sum_bool]
  dsimp only [P_S]
  rw [toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false,
    toReal_isacFeedbackKernel_mulState, toReal_isacFeedbackKernel_mulState]
  cases x <;> cases z <;> simp; ring

/-- `mulStateEstimator q x z` achieves the minimum `symbolwiseJointRisk` among all `s_hat : Bool`
on `mulStateISACTransition`. -/
theorem symbolwiseJointRisk_mulStateEstimator_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x z s_hat : Bool) :
    let P_S := bernoulliBoolPMF q hq0 hq1
    symbolwiseJointRisk P_S mulStateISACTransition hammingDistortion x z
      (mulStateEstimator q x z) ≤
      symbolwiseJointRisk P_S mulStateISACTransition hammingDistortion x z s_hat := by
  intro P_S
  rw [symbolwiseJointRisk_mulState hq0 hq1, symbolwiseJointRisk_mulState hq0 hq1]
  cases x
  · cases z
    · dsimp only [mulStateEstimator]
      by_cases hq : (1 / 2 : ℝ) ≤ q
      · simp only [decide_eq_true hq]
        cases s_hat <;> simp [hammingDistortion]; linarith
      · simp only [decide_eq_false hq]
        cases s_hat <;> simp [hammingDistortion]; linarith
    · simp
  · cases z <;> cases s_hat <;> simp [mulStateEstimator, hammingDistortion] <;> linarith

/-- The minimum joint risk attained by `optimalSymbolwiseEstimator` on `mulStateISACTransition`
equals the joint risk of `mulStateEstimator q`. -/
theorem symbolwiseJointRisk_optimalSymbolwiseEstimator_mulState {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x z : Bool) :
    let P_S := bernoulliBoolPMF q hq0 hq1
    symbolwiseJointRisk P_S mulStateISACTransition hammingDistortion x z
      (optimalSymbolwiseEstimator P_S mulStateISACTransition hammingDistortion x z) =
      symbolwiseJointRisk P_S mulStateISACTransition hammingDistortion x z
        (mulStateEstimator q x z) := by
  intro P_S
  exact le_antisymm
    (symbolwiseJointRisk_optimalSymbolwiseEstimator_le P_S mulStateISACTransition
      hammingDistortion x z (mulStateEstimator q x z))
    (symbolwiseJointRisk_mulStateEstimator_le hq0 hq1 x z
      (optimalSymbolwiseEstimator P_S mulStateISACTransition hammingDistortion x z))

/-- When input $X = 1$ (`true`) is transmitted over `mulStateISACTransition`, $Z = Y = S$ reveals
the state perfectly and the per-symbol expected distortion cost is `0` (Section V-B, p. 3). -/
@[simp] theorem symbolDistortionCost_mulState_true {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    symbolDistortionCost (bernoulliBoolPMF q hq0 hq1) mulStateISACTransition
      hammingDistortion true = 0 := by
  rw [symbolDistortionCost_eq_sum_symbolwiseJointRisk, Fintype.sum_bool,
    symbolwiseJointRisk_optimalSymbolwiseEstimator_mulState hq0 hq1,
    symbolwiseJointRisk_optimalSymbolwiseEstimator_mulState hq0 hq1,
    symbolwiseJointRisk_mulState hq0 hq1, symbolwiseJointRisk_mulState hq0 hq1]
  simp [mulStateEstimator]

/-- When input $X = 0$ (`false`) is transmitted over `mulStateISACTransition`, $Z = Y = 0$ reveals
no state information and the per-symbol expected distortion cost equals $\min(q, 1 - q)$
(Section V-B, eqs. (27a)–(27c)). -/
@[simp] theorem symbolDistortionCost_mulState_false {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    symbolDistortionCost (bernoulliBoolPMF q hq0 hq1) mulStateISACTransition
      hammingDistortion false = min q (1 - q) := by
  rw [symbolDistortionCost_eq_sum_symbolwiseJointRisk, Fintype.sum_bool,
    symbolwiseJointRisk_optimalSymbolwiseEstimator_mulState hq0 hq1,
    symbolwiseJointRisk_optimalSymbolwiseEstimator_mulState hq0 hq1,
    symbolwiseJointRisk_mulState hq0 hq1, symbolwiseJointRisk_mulState hq0 hq1]
  dsimp [mulStateEstimator]
  by_cases hq : (1 / 2 : ℝ) ≤ q
  · simp only [decide_eq_true hq, hammingDistortion_false_true,
      hammingDistortion_self, mul_one, mul_zero, add_zero, zero_add]
    exact (min_eq_right (by linarith)).symm
  · simp only [decide_eq_false hq, hammingDistortion_self,
      hammingDistortion_true_false, mul_zero, mul_one, zero_add]
    exact (min_eq_left (by linarith)).symm

/-- **Closed-form expected distortion for the multiplicative binary ISAC channel
(Section V-B, eq. (27c))**:
For any $q, \alpha \in [0, 1]$,
$$\mathrm{expectedSymbolwiseDistortion}\ P_S\ \mathrm{mulStateISACTransition}\
\mathrm{hammingDistortion}\ P_X = (1 - \alpha) \min(q, 1 - q).$$ -/
theorem expectedSymbolwiseDistortion_mulStateISACTransition {q α : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    expectedSymbolwiseDistortion (bernoulliBoolPMF q hq0 hq1) mulStateISACTransition
      hammingDistortion (bernoulliBoolPMF α hα0 hα1) = (1 - α) * min q (1 - q) := by
  rw [expectedSymbolwiseDistortion_eq_sum_symbolDistortionCost, Fintype.sum_bool,
    toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false,
    symbolDistortionCost_mulState_true, symbolDistortionCost_mulState_false, mul_zero, zero_add]

/-- **Counterexample to the verbatim `\eqref{eq:Dmin}` / eq. (24) formula omitting $d(s, \cdot)$**:
On the multiplicative binary channel $Y = S X$ with $q = 1 / 2$ and $\alpha = 1$, the true expected
distortion `expectedSymbolwiseDistortion` is `0` (since $X = 1$ always reveals $Z = S$ perfectly),
whereas the verbatim formula `verbatimExpectedEstimatorVal` omitting $d(s, \cdot)$ equals
$\mathbb{E}[\hat{S}] = 1 / 2 \ne 0$. -/
theorem verbatimExpectedEstimatorVal_ne_expectedSymbolwiseDistortion :
    let hhalf0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let P_S := bernoulliBoolPMF (1 / 2) hhalf0 hhalf1
    let P_X := bernoulliBoolPMF 1 zero_le_one le_rfl
    verbatimExpectedEstimatorVal P_S mulStateISACTransition hammingDistortion boolBit P_X ≠
      expectedSymbolwiseDistortion P_S mulStateISACTransition hammingDistortion P_X := by
  intro hhalf0 hhalf1 P_S P_X
  have htrue :
      expectedSymbolwiseDistortion P_S mulStateISACTransition hammingDistortion P_X = 0 := by
    dsimp only [P_S, P_X]
    rw [expectedSymbolwiseDistortion_mulStateISACTransition hhalf0 hhalf1 zero_le_one le_rfl]
    ring
  have hest_tt : optimalSymbolwiseEstimator P_S mulStateISACTransition
      hammingDistortion true true = true := by
    have h := symbolwiseJointRisk_optimalSymbolwiseEstimator_mulState hhalf0 hhalf1 true true
    dsimp only [P_S] at h
    rw [symbolwiseJointRisk_mulState hhalf0 hhalf1,
      symbolwiseJointRisk_mulState hhalf0 hhalf1] at h
    cases hopt : optimalSymbolwiseEstimator P_S mulStateISACTransition
      hammingDistortion true true
    · dsimp only [P_S] at hopt
      rw [hopt] at h
      simp [mulStateEstimator, hammingDistortion] at h
    · rfl
  have hest_tf : optimalSymbolwiseEstimator P_S mulStateISACTransition
      hammingDistortion true false = false := by
    have h := symbolwiseJointRisk_optimalSymbolwiseEstimator_mulState hhalf0 hhalf1 true false
    dsimp only [P_S] at h
    rw [symbolwiseJointRisk_mulState hhalf0 hhalf1,
      symbolwiseJointRisk_mulState hhalf0 hhalf1] at h
    cases hopt : optimalSymbolwiseEstimator P_S mulStateISACTransition
      hammingDistortion true false
    · rfl
    · dsimp only [P_S] at hopt
      rw [hopt] at h
      simp [mulStateEstimator, hammingDistortion] at h
      norm_num at h
  have hver : verbatimExpectedEstimatorVal P_S mulStateISACTransition
      hammingDistortion boolBit P_X = 1 / 2 := by
    rw [verbatimExpectedEstimatorVal, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    dsimp only [P_S, P_X] at hest_tt hest_tf ⊢
    rw [toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false,
      toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false,
      hest_tt, hest_tf]
    simp
  rw [hver, htrue]
  norm_num

/-- **Distortion constraint equivalence on $\alpha$ (Section V-B, eq. (27d))**:
For $q \in (0, 1)$ and $\alpha \in [0, 1]$, the distortion constraint
$(1 - \alpha) \min(q, 1 - q) \le \mathsf{D}$ holds if and only if
$1 - \frac{\mathsf{D}}{\min(q, 1 - q)} \le \alpha$. -/
theorem expectedSymbolwiseDistortion_mulStateISACTransition_le_iff {q α : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (D : ℝ) :
    expectedSymbolwiseDistortion (bernoulliBoolPMF q hq.1.le hq.2.le) mulStateISACTransition
      hammingDistortion (bernoulliBoolPMF α hα0 hα1) ≤ D ↔
      1 - D / min q (1 - q) ≤ α := by
  have hmin_pos : 0 < min q (1 - q) := lt_min hq.1 (sub_pos.mpr hq.2)
  rw [expectedSymbolwiseDistortion_mulStateISACTransition hq.1.le hq.2.le hα0 hα1,
    ← le_div_iff₀ hmin_pos]
  constructor <;> intro h <;> linarith

/-- Set of distortion-feasible input probabilities $\alpha \in [0, 1]$ satisfying
$(1 - \alpha) \min(q, 1 - q) \le \mathsf{D}$ (Section V-B, eqs. (27d)–(28)). -/
def mulStateFeasibleAlphaSet (q D : ℝ) : Set ℝ :=
  {α : ℝ | α ∈ Icc (0 : ℝ) 1 ∧ (1 - α) * min q (1 - q) ≤ D}

/-- **Characterization of the distortion-feasible interval for $\alpha$ (Section V-B, p. 3)**:
For $q \in (0, 1)$, $\alpha \in \mathrm{mulStateFeasibleAlphaSet}\ q\ \mathsf{D}$ if and only if
$$\alpha \in \left[\max\left(0, 1 - \frac{\mathsf{D}}{\min(q, 1 - q)}\right), 1\right].$$ -/
theorem mem_mulStateFeasibleAlphaSet_iff {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (D α : ℝ) :
    α ∈ mulStateFeasibleAlphaSet q D ↔
      α ∈ Icc (max 0 (1 - D / min q (1 - q))) 1 := by
  have hmin_pos : 0 < min q (1 - q) := lt_min hq.1 (sub_pos.mpr hq.2)
  simp only [mulStateFeasibleAlphaSet, mem_Icc, max_le_iff,
    ← le_div_iff₀ hmin_pos]
  constructor
  · rintro ⟨⟨h0, h1⟩, hD⟩
    exact ⟨⟨h0, by linarith⟩, h1⟩
  · rintro ⟨⟨h0, hD⟩, h1⟩
    exact ⟨⟨h0, h1⟩, by linarith⟩

/-- **Counterexample to the verbatim $\min(0, 1 - \mathsf{D} / \min(q, 1 - q))$ lower endpoint
below `\eqref{eq:R_conv}` (Section V-B, p. 3, line 679)**:
Whenever $0 < \mathsf{D} < \min(q, 1 - q)$ (`q ∈ (0, 1)`), the midpoint
$\alpha = \frac{1}{2}\left(1 - \frac{\mathsf{D}}{\min(q, 1 - q)}\right) \in (0, 1)$ lies in the
verbatim interval $\left[\min\left(0, 1 - \frac{\mathsf{D}}{\min(q, 1 - q)}\right), 1\right]$ but
strictly violates the distortion constraint $(1 - \alpha) \min(q, 1 - q) \le \mathsf{D}$. -/
theorem not_valid_prob_or_distortion_of_mem_verbatimAlphaInterval {q D : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hD0 : 0 < D) (hD1 : D < min q (1 - q)) :
    ∃ α ∈ Icc (min 0 (1 - D / min q (1 - q))) 1,
      α ∈ Icc (0 : ℝ) 1 ∧ α ∉ mulStateFeasibleAlphaSet q D := by
  have hmin_pos : 0 < min q (1 - q) := lt_min hq.1 (sub_pos.mpr hq.2)
  have hdiv_pos : 0 < D / min q (1 - q) := div_pos hD0 hmin_pos
  have hdiv_lt1 : D / min q (1 - q) < 1 := (div_lt_one hmin_pos).mpr hD1
  let α : ℝ := (1 - D / min q (1 - q)) / 2
  refine ⟨α, ⟨(min_le_left 0 _).trans (by dsimp [α]; linarith), by dsimp [α]; linarith⟩,
    ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩, ?_⟩
  rw [mem_mulStateFeasibleAlphaSet_iff hq]
  simp only [mem_Icc, max_le_iff, not_and]
  intro hleft
  have := hleft.2
  dsimp [α] at this
  linarith

/-- Capacity $\mathsf{C} = \log_2\left(1 + q (1 - q)^{(1-q)/q}\right)$ of the binary multiplicative
state channel / Z-channel (Section V-B, eq. (29); \cite{Tallini2002}). -/
def zChannelCapacity (q : ℝ) : ℝ :=
  Real.logb 2 (1 + q * (1 - q) ^ ((1 - q) / q))

/-- Definitional unfolding of `zChannelCapacity`. -/
lemma zChannelCapacity_def (q : ℝ) :
    zChannelCapacity q = Real.logb 2 (1 + q * (1 - q) ^ ((1 - q) / q)) := by rfl

/-- Capacity-achieving input probability
$\alpha^\star = P_X^\star(1) = \frac{1}{q\left(1 + 2^{H_b(q)/q}\right)}$ of the binary
multiplicative state channel / Z-channel (Section V-B, eq. (30)). -/
def zChannelOptimalAlpha (q : ℝ) : ℝ :=
  1 / (q * (1 + (2 : ℝ) ^ (binaryEntropyLog2 q / q)))

/-- Definitional unfolding of `zChannelOptimalAlpha`. -/
lemma zChannelOptimalAlpha_def (q : ℝ) :
    zChannelOptimalAlpha q = 1 / (q * (1 + (2 : ℝ) ^ (binaryEntropyLog2 q / q))) := by rfl

/-- Distortion $\mathsf{D}_{\textnormal{comm}} = (1 - \alpha^\star) \min(q, 1 - q)$ achieved at the
capacity-achieving input probability $\alpha^\star$ (Section V-B, p. 3, line 689). -/
def zChannelCommDistortion (q : ℝ) : ℝ :=
  (1 - zChannelOptimalAlpha q) * min q (1 - q)

/-- For $q \in (0, 1)$, $2^{-H_b(q)/q} = q (1 - q)^{(1-q)/q}$. -/
theorem two_rpow_neg_binaryEntropyLog2_div {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    (2 : ℝ) ^ (-(binaryEntropyLog2 q / q)) = q * (1 - q) ^ ((1 - q) / q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have h2_pos : (0 : ℝ) < 2 := zero_lt_two
  have h2_ne : (2 : ℝ) ≠ 1 := by norm_num
  have hexp : -(binaryEntropyLog2 q / q) =
      Real.logb 2 q + Real.logb 2 (1 - q) * ((1 - q) / q) := by
    rw [binaryEntropyLog2_def]
    field_simp [hq.1.ne']
    ring
  rw [hexp, Real.rpow_add h2_pos, Real.rpow_logb h2_pos h2_ne hq.1,
    Real.rpow_mul zero_le_two, Real.rpow_logb h2_pos h2_ne h1q]

/-- For $q \in (0, 1)$, $2^{H_b(q)/q} = \left(q (1 - q)^{(1-q)/q}\right)^{-1}$. -/
theorem two_rpow_binaryEntropyLog2_div {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    (2 : ℝ) ^ (binaryEntropyLog2 q / q) = (q * (1 - q) ^ ((1 - q) / q))⁻¹ := by
  rw [← two_rpow_neg_binaryEntropyLog2_div hq, ← Real.rpow_neg zero_le_two, neg_neg]

/-- Algebraic simplification $\alpha^\star = \frac{(1 - q)^{(1-q)/q}}{1 + q (1 - q)^{(1-q)/q}}$ for
$q \in (0, 1)$. -/
theorem zChannelOptimalAlpha_eq {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    zChannelOptimalAlpha q =
      (1 - q) ^ ((1 - q) / q) / (1 + q * (1 - q) ^ ((1 - q) / q)) := by
  have h1q_rpow : 0 < (1 - q) ^ ((1 - q) / q) := Real.rpow_pos_of_pos (sub_pos.mpr hq.2) _
  have hprod_pos : 0 < q * (1 - q) ^ ((1 - q) / q) := mul_pos hq.1 h1q_rpow
  rw [zChannelOptimalAlpha_def, two_rpow_binaryEntropyLog2_div hq]
  field_simp [hq.1.ne', h1q_rpow.ne', ( by linarith : 1 + q * (1 - q) ^ ((1 - q) / q) ≠ 0)]
  ring

/-- For $q \in (0, 1)$, the capacity-achieving input parameter $\alpha^\star$ satisfies
$\alpha^\star \in (0, 1)$. -/
theorem zChannelOptimalAlpha_mem_Ioo {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    zChannelOptimalAlpha q ∈ Ioo (0 : ℝ) 1 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have h1q_le1 : 1 - q ≤ 1 := by linarith [hq.1]
  have hexp_pos : 0 < (1 - q) / q := div_pos h1q hq.1
  have hrpow_pos : 0 < (1 - q) ^ ((1 - q) / q) := Real.rpow_pos_of_pos h1q _
  have hrpow_le1 : (1 - q) ^ ((1 - q) / q) ≤ 1 := Real.rpow_le_one h1q.le h1q_le1 hexp_pos.le
  have hprod_pos : 0 < q * (1 - q) ^ ((1 - q) / q) := mul_pos hq.1 hrpow_pos
  rw [zChannelOptimalAlpha_eq hq]
  exact ⟨div_pos hrpow_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- **Attainment of the Z-channel capacity at $\alpha^\star$ (Section V-B, eqs. (29)–(30))**:
For $q \in (0, 1)$, the mutual information $I(X; Y)$ of `mulStateISACTransition` under
$\alpha^\star = \mathrm{zChannelOptimalAlpha}\ q$ equals `zChannelCapacity q`. -/
theorem isacMutualInfo_mulStateISACTransition_at_zChannelOptimalAlpha {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    let hα_star := zChannelOptimalAlpha_mem_Ioo hq
    let P_S := bernoulliBoolPMF q hq.1.le hq.2.le
    let P_X_star := bernoulliBoolPMF (zChannelOptimalAlpha q) hα_star.1.le hα_star.2.le
    isacMutualInfo P_S mulStateISACTransition P_X_star = zChannelCapacity q := by
  intro hα_star P_S P_X_star
  dsimp only [P_S, P_X_star]
  rw [isacMutualInfo_mulStateISACTransition hq hα_star]
  set r : ℝ := (2 : ℝ) ^ (binaryEntropyLog2 q / q)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have h1r_pos : 0 < 1 + r := by linarith
  have hqa : q * zChannelOptimalAlpha q = 1 / (1 + r) := by
    rw [zChannelOptimalAlpha_def]
    dsimp [r]
    field_simp [hq.1.ne', h1r_pos.ne']
  have h1_sub_qa : 1 - q * zChannelOptimalAlpha q = r / (1 + r) := by
    rw [hqa]
    field_simp [h1r_pos.ne']
    ring
  have hlog_r : Real.logb 2 r = binaryEntropyLog2 q / q := by
    dsimp [r]
    rw [Real.logb, Real.log_rpow zero_lt_two,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hcap_eq : zChannelCapacity q = Real.logb 2 ((1 + r) / r) := by
    rw [zChannelCapacity_def, ← two_rpow_neg_binaryEntropyLog2_div hq,
      Real.rpow_neg zero_le_two]
    dsimp [r]
    congr 1
    field_simp [hr_pos.ne']
    ring
  rw [binaryEntropyLog2_def (q * zChannelOptimalAlpha q), h1_sub_qa, hqa,
    one_div, Real.logb_inv, Real.logb_div hr_pos.ne' h1r_pos.ne', hcap_eq,
    Real.logb_div h1r_pos.ne' hr_pos.ne', zChannelOptimalAlpha_def]
  dsimp [r] at hlog_r ⊢
  rw [hlog_r]
  field_simp [hq.1.ne', h1r_pos.ne']
  ring

/-- **Optimality of the Z-channel capacity $\mathsf{C}$ over all $\alpha \in (0, 1)$
(Section V-B, eq. (29); \cite{Tallini2002})**:
For every $q \in (0, 1)$ and $\alpha \in (0, 1)$,
$$I(X; Y) = H_b(q\alpha) - \alpha H_b(q) \le \log_2\left(1 + q (1 - q)^{(1-q)/q}\right).$$ -/
theorem isacMutualInfo_mulStateISACTransition_le_zChannelCapacity {q α : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) :
    isacMutualInfo (bernoulliBoolPMF q hq.1.le hq.2.le) mulStateISACTransition
      (bernoulliBoolPMF α hα.1.le hα.2.le) ≤ zChannelCapacity q := by
  rw [isacMutualInfo_mulStateISACTransition hq hα]
  set r : ℝ := (2 : ℝ) ^ (binaryEntropyLog2 q / q)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have h1r_pos : 0 < 1 + r := by linarith
  set p : ℝ := q * α
  have hp_pos : 0 < p := mul_pos hq.1 hα.1
  have hp_lt1 : p < 1 := by dsimp [p]; nlinarith [hq.1, hq.2, hα.1, hα.2]
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  set p_star : ℝ := 1 / (1 + r)
  have hp_star_pos : 0 < p_star := one_div_pos.mpr h1r_pos
  have h1p_star_eq : 1 - p_star = r / (1 + r) := by
    dsimp [p_star]; field_simp [h1r_pos.ne']; ring
  have h1p_star_pos : 0 < 1 - p_star := h1p_star_eq ▸ div_pos hr_pos h1r_pos
  have hlog_r : Real.logb 2 r = binaryEntropyLog2 q / q := by
    dsimp [r]
    rw [Real.logb, Real.log_rpow zero_lt_two,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hcap_eq : zChannelCapacity q = -Real.logb 2 (1 - p_star) := by
    rw [zChannelCapacity_def, ← two_rpow_neg_binaryEntropyLog2_div hq,
      Real.rpow_neg zero_le_two, h1p_star_eq, Real.logb_div hr_pos.ne' h1r_pos.ne']
    change Real.logb 2 (1 + r⁻¹) = -(Real.logb 2 r - Real.logb 2 (1 + r))
    have h1 : 1 + r⁻¹ = (1 + r) / r := by field_simp [hr_pos.ne']; ring
    rw [h1, Real.logb_div h1r_pos.ne' hr_pos.ne']; ring
  have hlog_ratio : Real.logb 2 (1 - p_star) - Real.logb 2 p_star = binaryEntropyLog2 q / q := by
    rw [h1p_star_eq, Real.logb_div hr_pos.ne' h1r_pos.ne',
      show p_star = (1 + r)⁻¹ from one_div (1 + r), Real.logb_inv, hlog_r]
    ring
  have hHb_q : α * binaryEntropyLog2 q = p * (Real.logb 2 (1 - p_star) - Real.logb 2 p_star) := by
    rw [hlog_ratio]; dsimp [p]; field_simp [hq.1.ne']
  have hdiff : binaryEntropyLog2 p - α * binaryEntropyLog2 q - zChannelCapacity q =
      (p * Real.log (p_star / p) + (1 - p) * Real.log ((1 - p_star) / (1 - p))) /
        Real.log 2 := by
    rw [binaryEntropyLog2_def p, hHb_q, hcap_eq,
      Real.log_div hp_star_pos.ne' hp_pos.ne', Real.log_div h1p_star_pos.ne' h1p_pos.ne']
    simp only [Real.logb]
    ring
  have hkl_le : p * Real.log (p_star / p) + (1 - p) * Real.log ((1 - p_star) / (1 - p)) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp_star_pos hp_pos)) hp_pos.le
    have h2 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos h1p_star_pos h1p_pos)) h1p_pos.le
    have hsum : p * (p_star / p - 1) + (1 - p) * ((1 - p_star) / (1 - p) - 1) = 0 := by
      field_simp [hp_pos.ne', h1p_pos.ne']
      ring
    linarith
  have hdiv_le : (binaryEntropyLog2 p - α * binaryEntropyLog2 q - zChannelCapacity q) ≤ 0 := by
    rw [hdiff]
    exact div_nonpos_of_nonpos_of_nonneg hkl_le (Real.log_pos one_lt_two).le
  linarith

end MultiplicativeBinaryChannel

end Papers.arxiv_2401_15752

end
