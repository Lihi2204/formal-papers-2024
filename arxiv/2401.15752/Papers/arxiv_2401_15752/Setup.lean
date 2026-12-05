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

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Problem Setup, Optimal Symbolwise State Estimator, and Information-Density Preliminaries

Formalizes Sections II, III, and the foundational definitions of Section IV from Homa Nikbakht,
Michèle Wigger, Shlomo Shamai (Shitz), and H. Vincent Poor, *"Integrated Sensing and Communication
in the Finite Blocklength Regime"* (`arXiv:2401.15752v1`):

- **Section II**: State-dependent discrete memoryless channels with
  generalized feedback $W(y, z \mid x, s)$, output and feedback marginals, the $n$-fold memoryless
  transition law $P_{Y^n Z^n \mid X^n S^n}(y^n, z^n \mid x^n, s^n) = \prod_{i=1}^n W(y_i, z_i \mid
  x_i, s_i)$, causal feedback encoders $X_i = f_i^{(n)}(M, Z^{i-1})$, non-adaptive block codes,
  block state estimators $\hat{S}^n = h^{(n)}(Z^n, X^n)$, decoders $\hat{M} = g^{(n)}(Y^n)$,
  expected average per-block distortion $\Delta^{(n)}$, decoding error probability
  $\epsilon^{(n)} = \Pr[\hat{M} \neq M]$, and Definition 1 achievability of rate-distortion-error
  triples $(\mathsf{R}, \mathsf{D}, \epsilon)$.
- **Section III**: Posterior state law $P_{S \mid XZ}(s \mid x, z)$, optimal
  symbolwise Bayes estimator $\hat{s}^*(x, z) \in \mathrm{arg\,min}_{s' \in \hat{\mathcal{S}}}
  \sum_{s \in \mathcal{S}} P_{S \mid XZ}(s \mid x, z)\, d(s, s')$, symbolwise block estimator
  $\hat{S}^n = (\hat{s}^*(X_1, Z_1), \dots, \hat{s}^*(X_n, Z_n))$, proof of optimality of the
  symbolwise estimator over arbitrary block estimators $h^{(n)}(Z^n, X^n)$ for any causal feedback
  encoder, and single-letter expected distortion.
- **Section IV preliminaries**: Information density
  $i(X; Y)$, mutual information $I(X; Y)$, channel dispersion $\mathsf{V}$, third absolute central
  moment $\mathsf{T}$, standard Gaussian tail $\mathbb{Q}$ and inverse $\mathbb{Q}^{-1}$ with
  strict differentiability and symmetry $\mathbb{Q}^{-1}(1 - u) = -\mathbb{Q}^{-1}(u)$, and the
  finite-blocklength rate bounds.

## Main declarations

- `Papers.arxiv_2401_15752.ISACTransition`, `Papers.arxiv_2401_15752.isacStateOutputKernel`,
  `Papers.arxiv_2401_15752.isacFeedbackKernel`, `Papers.arxiv_2401_15752.isacForwardChannel`,
  `Papers.arxiv_2401_15752.isacFeedbackMarginalPMF`, `Papers.arxiv_2401_15752.isacExtend`
- `Papers.arxiv_2401_15752.ISACCausalEncoder`, `Papers.arxiv_2401_15752.causalTransmitSeq`,
  `Papers.arxiv_2401_15752.ISACFeedbackCode`, `Papers.arxiv_2401_15752.ISACBlockCode`,
  `Papers.arxiv_2401_15752.blockDistortion`, `Papers.arxiv_2401_15752.isacFeedbackDistortion`,
  `Papers.arxiv_2401_15752.isacFeedbackErrorProb`,
  `Papers.arxiv_2401_15752.IsAchievableISACFeedback`,
  `Papers.arxiv_2401_15752.IsAchievableISACBlock`
- `Papers.arxiv_2401_15752.isacStatePosterior`, `Papers.arxiv_2401_15752.symbolwiseJointRisk`,
  `Papers.arxiv_2401_15752.symbolwisePosteriorRisk`,
  `Papers.arxiv_2401_15752.optimalSymbolwiseEstimator`,
  `Papers.arxiv_2401_15752.symbolwiseBlockEstimator`,
  `Papers.arxiv_2401_15752.isacFeedbackDistortion_withSymbolwiseEstimator_le`,
  `Papers.arxiv_2401_15752.isAchievableISACFeedback_iff_exists_withSymbolwiseEstimator`,
  `Papers.arxiv_2401_15752.symbolDistortionCost`,
  `Papers.arxiv_2401_15752.expectedSymbolwiseDistortion`
- `Papers.arxiv_2401_15752.isacInfoDensity`, `Papers.arxiv_2401_15752.isacMutualInfo`,
  `Papers.arxiv_2401_15752.isacInfoVariance`, `Papers.arxiv_2401_15752.isacInfoThirdMoment`,
  `Papers.arxiv_2401_15752.gaussianQ`, `Papers.arxiv_2401_15752.gaussianQInv`,
  `Papers.arxiv_2401_15752.betaUpper`, `Papers.arxiv_2401_15752.betaLower`,
  `Papers.arxiv_2401_15752.achievabilityRateBound`, `Papers.arxiv_2401_15752.converseRateBound`

## Source correspondence

- Section II (`\label{sec:setup}`, Definition 1
  `\label{eq:epsilon}`): `ISACTransition`, `isacExtend`, `ISACCausalEncoder`,
  `causalTransmitSeq`, `ISACFeedbackCode`, `ISACBlockCode`, `isacFeedbackDistortion`,
  `isacFeedbackErrorProb`, `IsAchievableISACFeedback`, `IsAchievableISACBlock`
- Section III: `isacStatePosterior`, `symbolwisePosteriorRisk`,
  `optimalSymbolwiseEstimator`, `symbolwiseBlockEstimator`,
  `isacFeedbackDistortion_withSymbolwiseEstimator_le`,
  `isAchievableISACFeedback_iff_exists_withSymbolwiseEstimator`
- Section IV: `isacInfoDensity`, `isacMutualInfo`,
  `isacInfoVariance`, `isacInfoThirdMoment`, `gaussianQ`, `gaussianQInv`, `betaUpper`,
  `betaLower`, `achievabilityRateBound`, `expectedSymbolwiseDistortion`, `converseRateBound`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2401_15752

/-! ### Section II: State-dependent DMC with generalized feedback -/

section ChannelModel

variable {X S Y Z S_hat : Type*}

/-- State-dependent discrete memoryless channel transition kernel $W(y, z \mid x, s)$ mapping an
input symbol `x : X` and channel state `s : S` to a joint probability mass function on the receiver
output and transmitter feedback pair `Y × Z`. -/
abbrev ISACTransition (X S Y Z : Type*) : Type _ := X → S → PMF (Y × Z)

/-- Conditional receiver-output distribution $P_{Y \mid XS}(y \mid x, s) = \sum_{z \in \mathcal{Z}}
W(y, z \mid x, s)$ given input `x` and state `s`. -/
@[expose]
def isacStateOutputKernel (W : ISACTransition X S Y Z) (x : X) (s : S) : PMF Y :=
  (W x s).map Prod.fst

/-- Definitional unfolding of `isacStateOutputKernel`. -/
lemma isacStateOutputKernel_def (W : ISACTransition X S Y Z) (x : X) (s : S) :
    isacStateOutputKernel W x s = (W x s).map Prod.fst := rfl

/-- Finite-sum formula for `isacStateOutputKernel W x s y`. -/
theorem isacStateOutputKernel_apply_fintype [Fintype Z] (W : ISACTransition X S Y Z) (x : X)
    (s : S) (y : Y) :
    isacStateOutputKernel W x s y = ∑ z : Z, W x s (y, z) := by
  classical
  rw [isacStateOutputKernel_def, PMF.map_apply, tsum_prod', tsum_eq_single y]
  · simp [tsum_fintype]
  · intro y' hy'
    rw [tsum_eq_zero_iff.mpr]
    intro z
    simp [hy'.symm]

/-- Real-valued finite-sum formula for `(isacStateOutputKernel W x s y).toReal`. -/
theorem toReal_isacStateOutputKernel_apply [Fintype Z] (W : ISACTransition X S Y Z) (x : X)
    (s : S) (y : Y) :
    (isacStateOutputKernel W x s y).toReal = ∑ z : Z, (W x s (y, z)).toReal := by
  rw [isacStateOutputKernel_apply_fintype,
    ENNReal.toReal_sum fun z _ ↦ (W x s).apply_ne_top (y, z)]

/-- Conditional generalized-feedback distribution $P_{Z \mid SX}(z \mid s, x) =
\sum_{y \in \mathcal{Y}} W(y, z \mid x, s)$ given input `x` and state `s`. -/
@[expose]
def isacFeedbackKernel (W : ISACTransition X S Y Z) (x : X) (s : S) : PMF Z :=
  (W x s).map Prod.snd

/-- Definitional unfolding of `isacFeedbackKernel`. -/
lemma isacFeedbackKernel_def (W : ISACTransition X S Y Z) (x : X) (s : S) :
    isacFeedbackKernel W x s = (W x s).map Prod.snd := rfl

/-- Finite-sum formula for `isacFeedbackKernel W x s z`. -/
theorem isacFeedbackKernel_apply_fintype [Fintype Y] (W : ISACTransition X S Y Z) (x : X)
    (s : S) (z : Z) :
    isacFeedbackKernel W x s z = ∑ y : Y, W x s (y, z) := by
  classical
  rw [isacFeedbackKernel_def, PMF.map_apply, tsum_prod', tsum_comm, tsum_eq_single z]
  · simp [tsum_fintype]
  · intro z' hz'
    rw [tsum_eq_zero_iff.mpr]
    intro y
    simp [hz'.symm]

/-- Real-valued finite-sum formula for `(isacFeedbackKernel W x s z).toReal`. -/
theorem toReal_isacFeedbackKernel_apply [Fintype Y] (W : ISACTransition X S Y Z) (x : X)
    (s : S) (z : Z) :
    (isacFeedbackKernel W x s z).toReal = ∑ y : Y, (W x s (y, z)).toReal := by
  rw [isacFeedbackKernel_apply_fintype,
    ENNReal.toReal_sum fun y _ ↦ (W x s).apply_ne_top (y, z)]

/-- Effective memoryless forward communication channel $P_{Y \mid X}(y \mid x) =
\sum_{s \in \mathcal{S}} P_S(s)\, P_{Y \mid XS}(y \mid x, s)$ from transmitter to receiver when the
receiver has no state information. -/
@[expose]
def isacForwardChannel (P_S : PMF S) (W : ISACTransition X S Y Z) : DiscreteChannel X Y :=
  fun x ↦ P_S.bind (fun s ↦ isacStateOutputKernel W x s)

/-- Definitional unfolding of `isacForwardChannel`. -/
lemma isacForwardChannel_def (P_S : PMF S) (W : ISACTransition X S Y Z) :
    isacForwardChannel P_S W = fun x ↦ P_S.bind (fun s ↦ isacStateOutputKernel W x s) := rfl

/-- Finite-sum formula for `isacForwardChannel P_S W x y`. -/
theorem isacForwardChannel_apply_fintype [Fintype S] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (x : X) (y : Y) :
    isacForwardChannel P_S W x y = ∑ s : S, P_S s * isacStateOutputKernel W x s y := by
  rw [isacForwardChannel_def, PMF.bind_apply, tsum_fintype]

/-- Real-valued double-sum formula for `(isacForwardChannel P_S W x y).toReal`. -/
theorem toReal_isacForwardChannel_apply [Fintype S] [Fintype Z] (P_S : PMF S)
    (W : ISACTransition X S Y Z) (x : X) (y : Y) :
    (isacForwardChannel P_S W x y).toReal =
      ∑ s : S, ∑ z : Z, (P_S s).toReal * (W x s (y, z)).toReal := by
  rw [isacForwardChannel_apply_fintype,
    ENNReal.toReal_sum fun s _ ↦
      ENNReal.mul_ne_top (P_S.apply_ne_top s) ((isacStateOutputKernel W x s).apply_ne_top y)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ENNReal.toReal_mul, toReal_isacStateOutputKernel_apply, Finset.mul_sum]

/-- Marginal feedback distribution $P_{Z \mid X}(z \mid x) = \sum_{s \in \mathcal{S}} P_S(s)\,
P_{Z \mid SX}(z \mid s, x)$ given input `x`. -/
@[expose]
def isacFeedbackMarginalPMF (P_S : PMF S) (W : ISACTransition X S Y Z) (x : X) : PMF Z :=
  P_S.bind (fun s ↦ isacFeedbackKernel W x s)

/-- Definitional unfolding of `isacFeedbackMarginalPMF`. -/
lemma isacFeedbackMarginalPMF_def (P_S : PMF S) (W : ISACTransition X S Y Z) (x : X) :
    isacFeedbackMarginalPMF P_S W x = P_S.bind (fun s ↦ isacFeedbackKernel W x s) := rfl

/-- Finite-sum formula for `isacFeedbackMarginalPMF P_S W x z`. -/
theorem isacFeedbackMarginalPMF_apply_fintype [Fintype S] (P_S : PMF S)
    (W : ISACTransition X S Y Z) (x : X) (z : Z) :
    isacFeedbackMarginalPMF P_S W x z = ∑ s : S, P_S s * isacFeedbackKernel W x s z := by
  rw [isacFeedbackMarginalPMF_def, PMF.bind_apply, tsum_fintype]

/-- Real-valued finite-sum formula for `(isacFeedbackMarginalPMF P_S W x z).toReal`. -/
theorem toReal_isacFeedbackMarginalPMF_apply [Fintype S] (P_S : PMF S)
    (W : ISACTransition X S Y Z) (x : X) (z : Z) :
    (isacFeedbackMarginalPMF P_S W x z).toReal =
      ∑ s : S, (P_S s).toReal * (isacFeedbackKernel W x s z).toReal := by
  rw [isacFeedbackMarginalPMF_apply_fintype,
    ENNReal.toReal_sum fun s _ ↦
      ENNReal.mul_ne_top (P_S.apply_ne_top s) ((isacFeedbackKernel W x s).apply_ne_top z)]
  exact Finset.sum_congr rfl fun s _ ↦ ENNReal.toReal_mul

/-- $n$-fold discrete memoryless state-dependent channel transition law
$P_{Y^n Z^n \mid X^n S^n}(y^n, z^n \mid x^n, s^n) = \prod_{i=1}^n W(y_i, z_i \mid x_i, s_i)$. -/
def isacExtend (n : ℕ) (W : ISACTransition X S Y Z) (x : Fin n → X) (s : Fin n → S) :
    PMF ((Fin n → Y) × (Fin n → Z)) :=
  (PMF.pi fun i : Fin n ↦ W (x i) (s i)).map fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)

/-- Definitional unfolding of `isacExtend`. -/
lemma isacExtend_def (n : ℕ) (W : ISACTransition X S Y Z) (x : Fin n → X) (s : Fin n → S) :
    isacExtend n W x s =
      ((PMF.pi fun i : Fin n ↦ W (x i) (s i)).map fun w ↦
        (fun i ↦ (w i).1, fun i ↦ (w i).2)) := by rfl

/-- Pointwise product factorization of `isacExtend n W x s (y, z)`. -/
@[simp, grind =]
theorem isacExtend_apply (n : ℕ) (W : ISACTransition X S Y Z) (x : Fin n → X) (s : Fin n → S)
    (y : Fin n → Y) (z : Fin n → Z) :
    isacExtend n W x s (y, z) = ∏ i : Fin n, W (x i) (s i) (y i, z i) := by
  classical
  rw [isacExtend_def, PMF.map_apply, tsum_eq_single (fun i : Fin n ↦ (y i, z i))]
  · simp [PMF.pi_apply]
  · intro w hw
    have hne : (y, z) ≠ (fun i : Fin n ↦ (w i).1, fun i : Fin n ↦ (w i).2) := by
      intro h
      apply hw
      funext i
      exact Prod.ext (congrFun (Prod.mk.inj h).1 i).symm (congrFun (Prod.mk.inj h).2 i).symm
    simp [hne]

/-- Real-valued product factorization of `(isacExtend n W x s (y, z)).toReal`. -/
theorem toReal_isacExtend_apply (n : ℕ) (W : ISACTransition X S Y Z) (x : Fin n → X)
    (s : Fin n → S) (y : Fin n → Y) (z : Fin n → Z) :
    (isacExtend n W x s (y, z)).toReal = ∏ i : Fin n, (W (x i) (s i) (y i, z i)).toReal := by
  rw [isacExtend_apply, ENNReal.toReal_prod]

/-- Marginalizing `isacExtend n W x s (y, z)` over all output sequences `y : Fin n → Y` yields
the product feedback law $\prod_{i=1}^n P_{Z \mid SX}(z_i \mid s_i, x_i)$. -/
theorem sum_fst_toReal_isacExtend_apply [Fintype Y] (n : ℕ) (W : ISACTransition X S Y Z)
    (x : Fin n → X) (s : Fin n → S) (z : Fin n → Z) :
    (∑ y : Fin n → Y, (isacExtend n W x s (y, z)).toReal) =
      ∏ i : Fin n, (isacFeedbackKernel W (x i) (s i) (z i)).toReal := by
  simp_rw [toReal_isacExtend_apply, toReal_isacFeedbackKernel_apply]
  exact (Fintype.prod_sum fun (i : Fin n) (y_i : Y) ↦ (W (x i) (s i) (y_i, z i)).toReal).symm

/-- Marginalizing `isacExtend n W x s (y, z)` over the i.i.d.\ state sequence `s : Fin n → S` and
feedback sequence `z : Fin n → Z` yields the $n$-fold memoryless forward channel law
`dmcExtend n (isacForwardChannel P_S W) x y`. -/
theorem sum_state_snd_toReal_isacExtend_apply [Fintype S] [Fintype Z] (n : ℕ) (P_S : PMF S)
    (W : ISACTransition X S Y Z) (x : Fin n → X) (y : Fin n → Y) :
    (∑ s : Fin n → S, ∑ z : Fin n → Z,
      (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal * (isacExtend n W x s (y, z)).toReal) =
      (dmcExtend n (isacForwardChannel P_S W) x y).toReal := by
  have hinner : ∀ s : Fin n → S,
      (∑ z : Fin n → Z,
        (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal * (isacExtend n W x s (y, z)).toReal) =
        ∏ i : Fin n, ((P_S (s i)).toReal * (isacStateOutputKernel W (x i) (s i) (y i)).toReal) :=
    fun s ↦ by
      rw [← Finset.mul_sum]
      simp_rw [toReal_isacExtend_apply, toReal_isacStateOutputKernel_apply]
      rw [← Fintype.prod_sum fun (i : Fin n) (z_i : Z) ↦ (W (x i) (s i) (y i, z_i)).toReal,
        PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [hinner]
  rw [← Fintype.prod_sum fun (i : Fin n) (s_i : S) ↦
    (P_S s_i).toReal * (isacStateOutputKernel W (x i) s_i (y i)).toReal]
  rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toReal_isacForwardChannel_apply]
  refine Finset.sum_congr rfl fun s_i _ ↦ ?_
  rw [toReal_isacStateOutputKernel_apply, Finset.mul_sum]

end ChannelModel

/-! ### Section II: Causal feedback ISAC codes, non-adaptive block codes, and Definition 1 -/

section CodesAndAchievability

variable {X S Y Z S_hat : Type*}

/-- Causal feedback encoding family $\{f_i^{(n)}\}_{i=1}^n$: at channel use `i : Fin n`, the
encoder maps the message `m : Fin M` and strict feedback prefix `Z^{i-1} : Fin i.1 → Z` to an
input symbol `X_i : X`. -/
abbrev ISACCausalEncoder (X Z : Type*) (n M : ℕ) : Type _ :=
  (i : Fin n) → Fin M → (Fin i.1 → Z) → X

/-- Transmitted codeword sequence $X^n = (f_1^{(n)}(m), f_2^{(n)}(m, Z_1), \dots,
f_n^{(n)}(m, Z^{n-1}))$ induced by a causal encoder `f`, message `m`, and feedback sequence `z`. -/
@[expose]
def causalTransmitSeq {n M : ℕ} (f : ISACCausalEncoder X Z n M) (m : Fin M) (z : Fin n → Z) :
    Fin n → X :=
  fun i ↦ f i m (fun j : Fin i.1 ↦ z ⟨j.1, j.2.trans i.2⟩)

/-- Definitional unfolding of `causalTransmitSeq`. -/
lemma causalTransmitSeq_def {n M : ℕ} (f : ISACCausalEncoder X Z n M) (m : Fin M)
    (z : Fin n → Z) :
    causalTransmitSeq f m z =
      fun i ↦ f i m (fun j : Fin i.1 ↦ z ⟨j.1, j.2.trans i.2⟩) := rfl

/-- Coordinate evaluation of `causalTransmitSeq`. -/
@[grind =]
theorem causalTransmitSeq_apply {n M : ℕ} (f : ISACCausalEncoder X Z n M) (m : Fin M)
    (z : Fin n → Z) (i : Fin n) :
    causalTransmitSeq f m z i = f i m (fun j : Fin i.1 ↦ z ⟨j.1, j.2.trans i.2⟩) := rfl

/-- Strict causality of `causalTransmitSeq`: the transmitted symbol at time `i` depends only on the
feedback symbols at times `j < i`. -/
theorem causalTransmitSeq_congr_prefix {n M : ℕ} (f : ISACCausalEncoder X Z n M) (m : Fin M)
    {z₁ z₂ : Fin n → Z} (i : Fin n)
    (hpref : ∀ (j : Fin n), j.1 < i.1 → z₁ j = z₂ j) :
    causalTransmitSeq f m z₁ i = causalTransmitSeq f m z₂ i := by
  simp only [causalTransmitSeq_apply]
  congr 1
  funext j
  exact hpref ⟨j.1, j.2.trans i.2⟩ j.2

/-- An $(n, \mathsf{M})$ integrated sensing and communication (ISAC) code with causal feedback
encoding functions $f_i^{(n)}(m, Z^{i-1})$, receiver decoding function $g^{(n)}(Y^n)$, and
transmitter block state estimation function $h^{(n)}(Z^n, X^n)$. -/
@[ext]
structure ISACFeedbackCode (X Y Z S_hat : Type*) (n M : ℕ) where
  /-- Causal feedback encoding functions $f_i^{(n)}(m, Z^{i-1})$ for $i \in \{1, \dots, n\}$. -/
  encoder : ISACCausalEncoder X Z n M
  /-- Receiver message decoding function $g^{(n)} : \mathcal{Y}^n \to \{1, \dots, \mathsf{M}\}$. -/
  decoder : (Fin n → Y) → Fin M
  /-- Transmitter block state estimator $h^{(n)} : \mathcal{Z}^n \times \mathcal{X}^n \to
  \hat{\mathcal{S}}^n$. -/
  estimator : (Fin n → Z) → (Fin n → X) → (Fin n → S_hat)

/-- A non-adaptive $(n, \mathsf{M})$ ISAC block code whose encoder $f^{(n)} : \{1, \dots,
\mathsf{M}\} \to \mathcal{X}^n$ does not depend on the feedback sequence, paired with a receiver
decoder $g^{(n)}(Y^n)$ and a transmitter state estimator $h^{(n)}(Z^n, X^n)$. -/
@[ext]
structure ISACBlockCode (X Y Z S_hat : Type*) (n M : ℕ) where
  /-- Non-adaptive block encoder $f^{(n)} : \{1, \dots, \mathsf{M}\} \to \mathcal{X}^n$. -/
  encoder : Fin M → (Fin n → X)
  /-- Receiver message decoding function $g^{(n)} : \mathcal{Y}^n \to \{1, \dots, \mathsf{M}\}$. -/
  decoder : (Fin n → Y) → Fin M
  /-- Transmitter block state estimator $h^{(n)} : \mathcal{Z}^n \times \mathcal{X}^n \to
  \hat{\mathcal{S}}^n$. -/
  estimator : (Fin n → Z) → (Fin n → X) → (Fin n → S_hat)

/-- Underlying communication block code `ChannelBlockCode X Y n M` of an `ISACBlockCode`. -/
@[expose]
def ISACBlockCode.toChannelBlockCode {n M : ℕ} (C : ISACBlockCode X Y Z S_hat n M) :
    ChannelBlockCode X Y n M where
  encoder := C.encoder
  decoder := C.decoder

/-- Definitional unfolding of `ISACBlockCode.toChannelBlockCode`. -/
lemma ISACBlockCode.toChannelBlockCode_def {n M : ℕ} (C : ISACBlockCode X Y Z S_hat n M) :
    C.toChannelBlockCode = ⟨C.encoder, C.decoder⟩ := by rfl

/-- Canonical embedding of a non-adaptive `ISACBlockCode` into `ISACFeedbackCode`. -/
@[expose]
def ISACBlockCode.toFeedbackCode {n M : ℕ} (C : ISACBlockCode X Y Z S_hat n M) :
    ISACFeedbackCode X Y Z S_hat n M where
  encoder i m _ := C.encoder m i
  decoder := C.decoder
  estimator := C.estimator

/-- Definitional unfolding of `ISACBlockCode.toFeedbackCode`. -/
lemma ISACBlockCode.toFeedbackCode_def {n M : ℕ} (C : ISACBlockCode X Y Z S_hat n M) :
    C.toFeedbackCode = ⟨fun i m _ ↦ C.encoder m i, C.decoder, C.estimator⟩ := by rfl

/-- For a non-adaptive `ISACBlockCode`, `causalTransmitSeq` returns `C.encoder m` regardless of the
feedback sequence `z`. -/
@[simp, grind =]
theorem causalTransmitSeq_toFeedbackCode {n M : ℕ} (C : ISACBlockCode X Y Z S_hat n M)
    (m : Fin M) (z : Fin n → Z) :
    causalTransmitSeq C.toFeedbackCode.encoder m z = C.encoder m := by rfl

/-- Per-block average distortion $d(s^n, \hat{s}^n) = \frac{1}{n} \sum_{i=1}^n d(s_i, \hat{s}_i)$
for a per-symbol distortion function $d : \mathcal{S} \times \hat{\mathcal{S}} \to \mathbb{R}$. -/
def blockDistortion {n : ℕ} (d : S → S_hat → ℝ) (s : Fin n → S) (s_hat : Fin n → S_hat) : ℝ :=
  (∑ i : Fin n, d (s i) (s_hat i)) / (n : ℝ)

/-- Definitional unfolding of `blockDistortion`. -/
lemma blockDistortion_def {n : ℕ} (d : S → S_hat → ℝ) (s : Fin n → S)
    (s_hat : Fin n → S_hat) :
    blockDistortion d s s_hat = (∑ i : Fin n, d (s i) (s_hat i)) / (n : ℝ) := by rfl

/-- Nonnegativity of `blockDistortion` when the per-symbol distortion `d` is nonnegative. -/
theorem blockDistortion_nonneg {n : ℕ} {d : S → S_hat → ℝ} (hd : ∀ s s_hat, 0 ≤ d s s_hat)
    (s : Fin n → S) (s_hat : Fin n → S_hat) :
    0 ≤ blockDistortion d s s_hat :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ hd (s i) (s_hat i)) (Nat.cast_nonneg n)

/-- Expected average per-block state estimation distortion $\Delta^{(n)} =
\mathbb{E}[d(S^n, \hat{S}^n)] = \frac{1}{n} \sum_{i=1}^n \mathbb{E}[d(S_i, \hat{S}_i)]$ of a
causal feedback ISAC code under uniform message $M \in \{1, \dots, \mathsf{M}\}$ and i.i.d.\ state
$S^n \sim P_S^{\otimes n}$. -/
def isacFeedbackDistortion [Fintype S] [Fintype Y] [Fintype Z] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (C : ISACFeedbackCode X Y Z S_hat n M) : ℝ :=
  (∑ m : Fin M, ∑ s : Fin n → S, ∑ y : Fin n → Y, ∑ z : Fin n → Z,
    (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
      (isacExtend n W (causalTransmitSeq C.encoder m z) s (y, z)).toReal *
      blockDistortion d s (C.estimator z (causalTransmitSeq C.encoder m z))) / (M : ℝ)

/-- Definitional unfolding of `isacFeedbackDistortion`. -/
lemma isacFeedbackDistortion_def [Fintype S] [Fintype Y] [Fintype Z] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (C : ISACFeedbackCode X Y Z S_hat n M) :
    isacFeedbackDistortion P_S W d C =
      (∑ m : Fin M, ∑ s : Fin n → S, ∑ y : Fin n → Y, ∑ z : Fin n → Z,
        (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
          (isacExtend n W (causalTransmitSeq C.encoder m z) s (y, z)).toReal *
          blockDistortion d s (C.estimator z (causalTransmitSeq C.encoder m z))) / (M : ℝ) := by rfl

/-- Nonnegativity of `isacFeedbackDistortion` when the per-symbol distortion `d` is nonnegative. -/
theorem isacFeedbackDistortion_nonneg [Fintype S] [Fintype Y] [Fintype Z] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z) {d : S → S_hat → ℝ}
    (hd : ∀ s s_hat, 0 ≤ d s s_hat) (C : ISACFeedbackCode X Y Z S_hat n M) :
    0 ≤ isacFeedbackDistortion P_S W d C := by
  rw [isacFeedbackDistortion_def]
  refine div_nonneg (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun s _ ↦
    Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun z _ ↦ ?_) (Nat.cast_nonneg M)
  exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (blockDistortion_nonneg hd _ _)

/-- Feedback-marginal representation of `isacFeedbackDistortion` after summing out the receiver
output sequence `Y^n`. -/
theorem isacFeedbackDistortion_eq_sum_feedbackKernel [Fintype S] [Fintype Y] [Fintype Z] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (C : ISACFeedbackCode X Y Z S_hat n M) :
    isacFeedbackDistortion P_S W d C =
      (∑ m : Fin M, ∑ z : Fin n → Z, ∑ s : Fin n → S,
        (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
          (∏ i : Fin n, (isacFeedbackKernel W (causalTransmitSeq C.encoder m z i) (s i)
            (z i)).toReal) *
          blockDistortion d s (C.estimator z (causalTransmitSeq C.encoder m z))) / (M : ℝ) := by
  rw [isacFeedbackDistortion_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hfac :
      (∑ y : Fin n → Y,
        (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
          (isacExtend n W (causalTransmitSeq C.encoder m z) s (y, z)).toReal *
          blockDistortion d s (C.estimator z (causalTransmitSeq C.encoder m z))) =
      (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
        (∑ y : Fin n → Y, (isacExtend n W (causalTransmitSeq C.encoder m z) s (y, z)).toReal) *
        blockDistortion d s (C.estimator z (causalTransmitSeq C.encoder m z)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hfac, sum_fst_toReal_isacExtend_apply]

/-- Coordinatewise average representation $\Delta^{(n)} = \frac{1}{n} \sum_{i=1}^n
\mathbb{E}[d(S_i, \hat{S}_i)]$ of `isacFeedbackDistortion` (Section II,
`\label{eq:estimation}`–`\label{eq:6}`, `ISAC-FBL-Homa-V15-long-arXiv.tex:319-321`). -/
theorem isacFeedbackDistortion_eq_avg_coord [Fintype S] [Fintype Y] [Fintype Z] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (C : ISACFeedbackCode X Y Z S_hat n M) :
    isacFeedbackDistortion P_S W d C =
      (∑ i : Fin n,
        (∑ m : Fin M, ∑ z : Fin n → Z, ∑ s : Fin n → S,
          (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
            (∏ j : Fin n, (isacFeedbackKernel W (causalTransmitSeq C.encoder m z j) (s j)
              (z j)).toReal) *
            d (s i) (C.estimator z (causalTransmitSeq C.encoder m z) i)) / (M : ℝ)) / (n : ℝ) := by
  rw [isacFeedbackDistortion_eq_sum_feedbackKernel, ← Finset.sum_div, div_right_comm]
  congr 1
  have hterm : ∀ (m : Fin M) (z : Fin n → Z) (s : Fin n → S),
      (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
        (∏ i : Fin n, (isacFeedbackKernel W (causalTransmitSeq C.encoder m z i) (s i)
          (z i)).toReal) *
        blockDistortion d s (C.estimator z (causalTransmitSeq C.encoder m z)) =
      (∑ i : Fin n,
        (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
          (∏ j : Fin n, (isacFeedbackKernel W (causalTransmitSeq C.encoder m z j) (s j)
            (z j)).toReal) *
          d (s i) (C.estimator z (causalTransmitSeq C.encoder m z) i)) / (n : ℝ) :=
    fun m z s ↦ by
      rw [blockDistortion_def, mul_div_assoc', Finset.mul_sum]
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  trans (∑ m : Fin M, ∑ z : Fin n → Z, ∑ i : Fin n, ∑ s : Fin n → S,
    (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
      (∏ j : Fin n, (isacFeedbackKernel W (causalTransmitSeq C.encoder m z j) (s j)
        (z j)).toReal) *
      d (s i) (C.estimator z (causalTransmitSeq C.encoder m z) i))
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm
  trans (∑ m : Fin M, ∑ i : Fin n, ∑ z : Fin n → Z, ∑ s : Fin n → S,
    (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
      (∏ j : Fin n, (isacFeedbackKernel W (causalTransmitSeq C.encoder m z j) (s j)
        (z j)).toReal) *
      d (s i) (C.estimator z (causalTransmitSeq C.encoder m z) i))
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  exact Finset.sum_comm

/-- Decoding error probability $\epsilon^{(n)} = \Pr[\hat{M} \neq M]$ of a causal feedback ISAC
code under uniform message $M \in \{1, \dots, \mathsf{M}\}$ and i.i.d.\ state $S^n \sim
P_S^{\otimes n}$ (Section II, `ISAC-FBL-Homa-V15-long-arXiv.tex:325`). -/
def isacFeedbackErrorProb [Fintype S] [Fintype Y] [Fintype Z] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z)
    (C : ISACFeedbackCode X Y Z S_hat n M) : ℝ :=
  (∑ m : Fin M, ∑ s : Fin n → S, ∑ y : Fin n → Y, ∑ z : Fin n → Z,
    if C.decoder y ≠ m then
      (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
        (isacExtend n W (causalTransmitSeq C.encoder m z) s (y, z)).toReal
    else 0) / (M : ℝ)

/-- Definitional unfolding of `isacFeedbackErrorProb`. -/
lemma isacFeedbackErrorProb_def [Fintype S] [Fintype Y] [Fintype Z] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z)
    (C : ISACFeedbackCode X Y Z S_hat n M) :
    isacFeedbackErrorProb P_S W C =
      (∑ m : Fin M, ∑ s : Fin n → S, ∑ y : Fin n → Y, ∑ z : Fin n → Z,
        if C.decoder y ≠ m then
          (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
            (isacExtend n W (causalTransmitSeq C.encoder m z) s (y, z)).toReal
        else 0) / (M : ℝ) := by rfl

/-- Nonnegativity of `isacFeedbackErrorProb`. -/
theorem isacFeedbackErrorProb_nonneg [Fintype S] [Fintype Y] [Fintype Z] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z)
    (C : ISACFeedbackCode X Y Z S_hat n M) :
    0 ≤ isacFeedbackErrorProb P_S W C := by
  rw [isacFeedbackErrorProb_def]
  refine div_nonneg (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun s _ ↦
    Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun z _ ↦ ?_) (Nat.cast_nonneg M)
  split_ifs
  · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact le_rfl

/-- For a non-adaptive `ISACBlockCode`, the ISAC decoding error probability `isacFeedbackErrorProb`
coincides with the average block decoding error `avgBlockError` over the effective forward channel
`isacForwardChannel P_S W`. -/
theorem isacFeedbackErrorProb_toFeedbackCode [Fintype S] [Fintype Y] [Fintype Z] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z)
    (C : ISACBlockCode X Y Z S_hat n M) :
    isacFeedbackErrorProb P_S W C.toFeedbackCode =
      avgBlockError (isacForwardChannel P_S W) C.toChannelBlockCode := by
  rw [isacFeedbackErrorProb_def, avgBlockError_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [codeWordError_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change (∑ s : Fin n → S, ∑ z : Fin n → Z,
      if C.decoder y ≠ m then
        (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
          (isacExtend n W (C.encoder m) s (y, z)).toReal
      else 0) =
    if C.decoder y ≠ m then
      (dmcExtend n (isacForwardChannel P_S W) (C.encoder m) y).toReal
    else 0
  split_ifs with hdec
  · exact sum_state_snd_toReal_isacExtend_apply n P_S W (C.encoder m) y
  · simp

/-- **Definition 1 (Achievable rate-distortion-error triple with causal feedback)**:
Given a blocklength $n$, a triple $(\mathsf{R}, \mathsf{D}, \epsilon)$ is achievable if there exist
a message set size $\mathsf{M} \ge 1$ and causal feedback encoding, decoding, and state estimation
functions $(f^{(n)}, g^{(n)}, h^{(n)})$ satisfying $\frac{1}{n} \log_2 \mathsf{M} \ge \mathsf{R}$,
$\epsilon^{(n)} \le \epsilon$, and $\Delta^{(n)} \le \mathsf{D}$. -/
@[expose]
def IsAchievableISACFeedback [Fintype S] [Fintype Y] [Fintype Z]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (n : ℕ) (R D ε : ℝ) : Prop :=
  ∃ (M : ℕ) (C : ISACFeedbackCode X Y Z S_hat n M),
    1 ≤ M ∧ R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
      isacFeedbackErrorProb P_S W C ≤ ε ∧
      isacFeedbackDistortion P_S W d C ≤ D

/-- Definitional unfolding of `IsAchievableISACFeedback`. -/
lemma isAchievableISACFeedback_def [Fintype S] [Fintype Y] [Fintype Z]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (n : ℕ) (R D ε : ℝ) :
    IsAchievableISACFeedback P_S W d n R D ε =
      (∃ (M : ℕ) (C : ISACFeedbackCode X Y Z S_hat n M),
        1 ≤ M ∧ R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
          isacFeedbackErrorProb P_S W C ≤ ε ∧
          isacFeedbackDistortion P_S W d C ≤ D) := rfl

/-- Equivalence characterization of `IsAchievableISACFeedback`. -/
@[grind =]
theorem isAchievableISACFeedback_iff [Fintype S] [Fintype Y] [Fintype Z]
    {P_S : PMF S} {W : ISACTransition X S Y Z} {d : S → S_hat → ℝ}
    {n : ℕ} {R D ε : ℝ} :
    IsAchievableISACFeedback P_S W d n R D ε ↔
      ∃ (M : ℕ) (C : ISACFeedbackCode X Y Z S_hat n M),
        1 ≤ M ∧ R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
          isacFeedbackErrorProb P_S W C ≤ ε ∧
          isacFeedbackDistortion P_S W d C ≤ D := Iff.rfl

/-- Achievability of a rate-distortion-error triple $(\mathsf{R}, \mathsf{D}, \epsilon)$ at
blocklength $n$ by a non-adaptive ISAC block code (`ISACBlockCode`). -/
@[expose]
def IsAchievableISACBlock [Fintype S] [Fintype Y] [Fintype Z]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (n : ℕ) (R D ε : ℝ) : Prop :=
  ∃ (M : ℕ) (C : ISACBlockCode X Y Z S_hat n M),
    1 ≤ M ∧ R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
      isacFeedbackErrorProb P_S W C.toFeedbackCode ≤ ε ∧
      isacFeedbackDistortion P_S W d C.toFeedbackCode ≤ D

/-- Definitional unfolding of `IsAchievableISACBlock`. -/
lemma isAchievableISACBlock_def [Fintype S] [Fintype Y] [Fintype Z]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (n : ℕ) (R D ε : ℝ) :
    IsAchievableISACBlock P_S W d n R D ε =
      (∃ (M : ℕ) (C : ISACBlockCode X Y Z S_hat n M),
        1 ≤ M ∧ R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
          isacFeedbackErrorProb P_S W C.toFeedbackCode ≤ ε ∧
          isacFeedbackDistortion P_S W d C.toFeedbackCode ≤ D) := rfl

/-- Every rate-distortion-error triple achievable by a non-adaptive ISAC block code is achievable
in the causal feedback ISAC model of Definition 1. -/
theorem IsAchievableISACBlock.isAchievableISACFeedback [Fintype S] [Fintype Y] [Fintype Z]
    {P_S : PMF S} {W : ISACTransition X S Y Z} {d : S → S_hat → ℝ}
    {n : ℕ} {R D ε : ℝ} (h : IsAchievableISACBlock P_S W d n R D ε) :
    IsAchievableISACFeedback P_S W d n R D ε := by
  obtain ⟨M, C, hM, hR, herr, hdist⟩ := h
  exact ⟨M, C.toFeedbackCode, hM, hR, herr, hdist⟩

end CodesAndAchievability

/-! ### Section III: Optimal symbolwise state estimator and optimality proof -/

section OptimalEstimator

variable {X S Y Z S_hat : Type*}

/-- Posterior state probability $P_{S \mid XZ}(s \mid x, z) =
\frac{P_S(s)\, P_{Z \mid SX}(z \mid s, x)}{\sum_{\tilde{s} \in \mathcal{S}} P_S(\tilde{s})\,
P_{Z \mid SX}(z \mid \tilde{s}, x)}$ given input symbol `x` and feedback symbol `z`
(Section III, `ISAC-FBL-Homa-V15-long-arXiv.tex:494`). -/
def isacStatePosterior [Fintype S] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (x : X) (z : Z) (s : S) : ℝ :=
  ((P_S s).toReal * (isacFeedbackKernel W x s z).toReal) /
    ∑ s' : S, (P_S s').toReal * (isacFeedbackKernel W x s' z).toReal

/-- Definitional unfolding of `isacStatePosterior`. -/
lemma isacStatePosterior_def [Fintype S] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (x : X) (z : Z) (s : S) :
    isacStatePosterior P_S W x z s =
      ((P_S s).toReal * (isacFeedbackKernel W x s z).toReal) /
        ∑ s' : S, (P_S s').toReal * (isacFeedbackKernel W x s' z).toReal := by rfl

/-- Unnormalized symbolwise joint state-feedback distortion risk
$\sum_{s \in \mathcal{S}} P_S(s)\, P_{Z \mid SX}(z \mid s, x)\, d(s, s')$ for input `x`, feedback
`z`, and state estimate `s'`. -/
def symbolwiseJointRisk [Fintype S] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (x : X) (z : Z) (s_hat : S_hat) : ℝ :=
  ∑ s : S, (P_S s).toReal * (isacFeedbackKernel W x s z).toReal * d s s_hat

/-- Definitional unfolding of `symbolwiseJointRisk`. -/
lemma symbolwiseJointRisk_def [Fintype S] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (x : X) (z : Z) (s_hat : S_hat) :
    symbolwiseJointRisk P_S W d x z s_hat =
      ∑ s : S, (P_S s).toReal * (isacFeedbackKernel W x s z).toReal * d s s_hat := by rfl

/-- Normalized posterior distortion risk $\sum_{s \in \mathcal{S}} P_{S \mid XZ}(s \mid x, z)\,
d(s, s')$ minimized by the symbolwise Bayes estimator $\hat{s}^*(x, z)$
(Section III, `ISAC-FBL-Homa-V15-long-arXiv.tex:490`). -/
def symbolwisePosteriorRisk [Fintype S] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (x : X) (z : Z) (s_hat : S_hat) : ℝ :=
  ∑ s : S, isacStatePosterior P_S W x z s * d s s_hat

/-- Definitional unfolding of `symbolwisePosteriorRisk`. -/
lemma symbolwisePosteriorRisk_def [Fintype S] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (x : X) (z : Z) (s_hat : S_hat) :
    symbolwisePosteriorRisk P_S W d x z s_hat =
      ∑ s : S, isacStatePosterior P_S W x z s * d s s_hat := by rfl

/-- `symbolwisePosteriorRisk` is `symbolwiseJointRisk` divided by the marginal feedback mass
$P_{Z \mid X}(z \mid x) = \sum_{\tilde{s} \in \mathcal{S}} P_S(\tilde{s})\,
P_{Z \mid SX}(z \mid \tilde{s}, x)$. -/
theorem symbolwisePosteriorRisk_eq_div [Fintype S] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (x : X) (z : Z) (s_hat : S_hat) :
    symbolwisePosteriorRisk P_S W d x z s_hat =
      symbolwiseJointRisk P_S W d x z s_hat /
        (isacFeedbackMarginalPMF P_S W x z).toReal := by
  rw [symbolwisePosteriorRisk_def, symbolwiseJointRisk_def,
    toReal_isacFeedbackMarginalPMF_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [isacStatePosterior_def, div_mul_eq_mul_div]

/-- Optimal symbolwise Bayes state estimator
$\hat{s}^*(x, z) \in \mathrm{arg\,min}_{s' \in \hat{\mathcal{S}}} \sum_{s \in \mathcal{S}}
P_{S \mid XZ}(s \mid x, z)\, d(s, s')$ (Section III, `ISAC-FBL-Homa-V15-long-arXiv.tex:490`). -/
def optimalSymbolwiseEstimator [Fintype S] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) (x : X) (z : Z) : S_hat :=
  (Finset.exists_min_image Finset.univ (symbolwiseJointRisk P_S W d x z)
    Finset.univ_nonempty).choose

/-- `optimalSymbolwiseEstimator` minimizes `symbolwiseJointRisk` over all `s' : S_hat`. -/
theorem symbolwiseJointRisk_optimalSymbolwiseEstimator_le [Fintype S] [Fintype S_hat]
    [Nonempty S_hat] (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (x : X) (z : Z) (s' : S_hat) :
    symbolwiseJointRisk P_S W d x z (optimalSymbolwiseEstimator P_S W d x z) ≤
      symbolwiseJointRisk P_S W d x z s' :=
  (Finset.exists_min_image Finset.univ (symbolwiseJointRisk P_S W d x z)
    Finset.univ_nonempty).choose_spec.2 s' (Finset.mem_univ s')

/-- `optimalSymbolwiseEstimator` minimizes the posterior expected distortion
$\sum_{s \in \mathcal{S}} P_{S \mid XZ}(s \mid x, z)\, d(s, s')$ over all `s' : S_hat`
(Section III, `ISAC-FBL-Homa-V15-long-arXiv.tex:490`). -/
theorem symbolwisePosteriorRisk_optimalSymbolwiseEstimator_le [Fintype S] [Fintype S_hat]
    [Nonempty S_hat] (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (x : X) (z : Z) (s' : S_hat) :
    symbolwisePosteriorRisk P_S W d x z (optimalSymbolwiseEstimator P_S W d x z) ≤
      symbolwisePosteriorRisk P_S W d x z s' := by
  rw [symbolwisePosteriorRisk_eq_div, symbolwisePosteriorRisk_eq_div]
  exact div_le_div_of_nonneg_right
    (symbolwiseJointRisk_optimalSymbolwiseEstimator_le P_S W d x z s')
    ENNReal.toReal_nonneg

/-- Symbolwise block state estimator $\hat{S}^n = (\hat{s}^*(X_1, Z_1), \dots,
\hat{s}^*(X_n, Z_n))$ (Section III, `ISAC-FBL-Homa-V15-long-arXiv.tex:486`). -/
def symbolwiseBlockEstimator [Fintype S] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    {n : ℕ} (z : Fin n → Z) (x : Fin n → X) : Fin n → S_hat :=
  fun i ↦ optimalSymbolwiseEstimator P_S W d (x i) (z i)

/-- Definitional unfolding of `symbolwiseBlockEstimator`. -/
lemma symbolwiseBlockEstimator_def [Fintype S] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    {n : ℕ} (z : Fin n → Z) (x : Fin n → X) :
    symbolwiseBlockEstimator P_S W d z x =
      fun i ↦ optimalSymbolwiseEstimator P_S W d (x i) (z i) := by rfl

/-- Coordinate evaluation of `symbolwiseBlockEstimator`. -/
@[grind =]
theorem symbolwiseBlockEstimator_apply [Fintype S] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    {n : ℕ} (z : Fin n → Z) (x : Fin n → X) (i : Fin n) :
    symbolwiseBlockEstimator P_S W d z x i =
      optimalSymbolwiseEstimator P_S W d (x i) (z i) := by rfl

/-- Replaces the block state estimator of a causal feedback ISAC code with the optimal symbolwise
estimator `symbolwiseBlockEstimator P_S W d` while keeping the encoder and decoder intact. -/
@[expose]
def ISACFeedbackCode.withSymbolwiseEstimator [Fintype S] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    {n M : ℕ} (C : ISACFeedbackCode X Y Z S_hat n M) :
    ISACFeedbackCode X Y Z S_hat n M where
  encoder := C.encoder
  decoder := C.decoder
  estimator := symbolwiseBlockEstimator P_S W d

/-- Definitional unfolding of `ISACFeedbackCode.withSymbolwiseEstimator`. -/
lemma ISACFeedbackCode.withSymbolwiseEstimator_def [Fintype S] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    {n M : ℕ} (C : ISACFeedbackCode X Y Z S_hat n M) :
    C.withSymbolwiseEstimator P_S W d =
      ⟨C.encoder, C.decoder, symbolwiseBlockEstimator P_S W d⟩ := by rfl

/-- Replacing the state estimator with `symbolwiseBlockEstimator` leaves the decoding error
probability unchanged. -/
@[simp, grind =]
theorem isacFeedbackErrorProb_withSymbolwiseEstimator [Fintype S] [Fintype Y] [Fintype Z]
    [Fintype S_hat] [Nonempty S_hat] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (C : ISACFeedbackCode X Y Z S_hat n M) :
    isacFeedbackErrorProb P_S W (C.withSymbolwiseEstimator P_S W d) =
      isacFeedbackErrorProb P_S W C := by rfl

/-- Marginalizing the product state-feedback weight over `s : Fin n → S` at time coordinate `i`
factors into `symbolwiseJointRisk` at `i` times the product of `isacFeedbackMarginalPMF` over
`j ≠ i`. -/
lemma sum_state_coord_distortion_eq [Fintype S] {n : ℕ} (P_S : PMF S)
    (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (x : Fin n → X) (z : Fin n → Z) (i : Fin n) (s_hat_i : S_hat) :
    (∑ s : Fin n → S,
      (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
        (∏ j : Fin n, (isacFeedbackKernel W (x j) (s j) (z j)).toReal) *
        d (s i) s_hat_i) =
      (∏ j ∈ Finset.univ.erase i, (isacFeedbackMarginalPMF P_S W (x j) (z j)).toReal) *
        symbolwiseJointRisk P_S W d (x i) (z i) s_hat_i := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ S)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (s_i : S) (rest : {j : Fin n // j ≠ i} → S),
      (PMF.pi (fun _ : Fin n ↦ P_S) (eqv (s_i, rest))).toReal *
        (∏ j : Fin n, (isacFeedbackKernel W (x j) (eqv (s_i, rest) j) (z j)).toReal) *
        d (eqv (s_i, rest) i) s_hat_i =
      (∏ j ∈ Finset.univ.erase i,
        ((P_S (eqv (s_i, rest) j)).toReal *
          (isacFeedbackKernel W (x j) (eqv (s_i, rest) j) (z j)).toReal)) *
        ((P_S s_i).toReal * (isacFeedbackKernel W (x i) s_i (z i)).toReal * d s_i s_hat_i) :=
    fun s_i rest ↦ by
      rw [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi : eqv (s_i, rest) i = s_i := by simp [eqv]
      rw [hi]
      ring
  simp_rw [hterm]
  let esub : ↥(Finset.univ.erase i) ≃ {j : Fin n // j ≠ i} :=
    { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hprod_rest : ∀ (s_i : S) (rest : {j : Fin n // j ≠ i} → S),
      (∏ j ∈ Finset.univ.erase i,
        ((P_S (eqv (s_i, rest) j)).toReal *
          (isacFeedbackKernel W (x j) (eqv (s_i, rest) j) (z j)).toReal)) =
      ∏ j : {j : Fin n // j ≠ i},
        ((P_S (rest j)).toReal * (isacFeedbackKernel W (x j.1) (rest j) (z j.1)).toReal) :=
    fun s_i rest ↦ by
      rw [← Finset.prod_coe_sort (Finset.univ.erase i), ← esub.symm.prod_comp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : eqv (s_i, rest) j.1 = rest j := by simp [eqv, j.2]
      change (P_S (eqv (s_i, rest) j.1)).toReal *
          (isacFeedbackKernel W (x j.1) (eqv (s_i, rest) j.1) (z j.1)).toReal = _
      rw [hj]
  simp_rw [hprod_rest, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← Fintype.prod_sum fun (j : {j : Fin n // j ≠ i}) (s_j : S) ↦
    (P_S s_j).toReal * (isacFeedbackKernel W (x j.1) s_j (z j.1)).toReal]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i), ← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (toReal_isacFeedbackMarginalPMF_apply P_S W (x j.1) (z j.1)).symm

/-- **Optimality of the symbolwise state estimator (Section III)**:
Because the state sequence and channel are memoryless and the encoder is causal
($X_i = f_i^{(n)}(M, Z^{i-1})$), $(X^{i-1}, X_{i+1}^n, Z^{i-1}, Z_{i+1}^n) - (X_i, Z_i) - S_i$
forms a Markov chain at each time $i$, and the symbolwise Bayes estimator
$\hat{S}^n = (\hat{s}^*(X_1, Z_1), \dots, \hat{s}^*(X_n, Z_n))$ achieves expected per-block
distortion less than or equal to that of any block state estimator $h^{(n)}(Z^n, X^n)$. -/
theorem isacFeedbackDistortion_withSymbolwiseEstimator_le [Fintype S] [Fintype Y] [Fintype Z]
    [Fintype S_hat] [Nonempty S_hat] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (C : ISACFeedbackCode X Y Z S_hat n M) :
    isacFeedbackDistortion P_S W d (C.withSymbolwiseEstimator P_S W d) ≤
      isacFeedbackDistortion P_S W d C := by
  rw [isacFeedbackDistortion_eq_avg_coord, isacFeedbackDistortion_eq_avg_coord]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg n)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun z _ ↦ ?_)
    (Nat.cast_nonneg M)
  change (∑ s : Fin n → S,
      (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
        (∏ j : Fin n, (isacFeedbackKernel W (causalTransmitSeq C.encoder m z j) (s j)
          (z j)).toReal) *
        d (s i) (optimalSymbolwiseEstimator P_S W d (causalTransmitSeq C.encoder m z i) (z i))) ≤
    ∑ s : Fin n → S,
      (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
        (∏ j : Fin n, (isacFeedbackKernel W (causalTransmitSeq C.encoder m z j) (s j)
          (z j)).toReal) *
        d (s i) (C.estimator z (causalTransmitSeq C.encoder m z) i)
  rw [sum_state_coord_distortion_eq, sum_state_coord_distortion_eq]
  exact mul_le_mul_of_nonneg_left
    (symbolwiseJointRisk_optimalSymbolwiseEstimator_le P_S W d
      (causalTransmitSeq C.encoder m z i) (z i)
      (C.estimator z (causalTransmitSeq C.encoder m z) i))
    (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- **Reduction of Definition 1 achievability to the optimal symbolwise state estimator
(Section III)**:
A rate-distortion-error triple $(\mathsf{R}, \mathsf{D}, \epsilon)$ is achievable by a causal
feedback ISAC code if and only if it is achievable by a causal feedback ISAC code whose state
estimator is `symbolwiseBlockEstimator P_S W d`. -/
theorem isAchievableISACFeedback_iff_exists_withSymbolwiseEstimator [Fintype S] [Fintype Y]
    [Fintype Z] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (n : ℕ) (R D ε : ℝ) :
    IsAchievableISACFeedback P_S W d n R D ε ↔
      ∃ (M : ℕ) (C : ISACFeedbackCode X Y Z S_hat n M),
        C.estimator = symbolwiseBlockEstimator P_S W d ∧
          1 ≤ M ∧ R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
          isacFeedbackErrorProb P_S W C ≤ ε ∧
          isacFeedbackDistortion P_S W d C ≤ D := by
  constructor
  · rintro ⟨M, C, hM, hR, herr, hdist⟩
    refine ⟨M, C.withSymbolwiseEstimator P_S W d, rfl, hM, hR, ?_, ?_⟩
    · rwa [isacFeedbackErrorProb_withSymbolwiseEstimator]
    · exact (isacFeedbackDistortion_withSymbolwiseEstimator_le P_S W d C).trans hdist
  · rintro ⟨M, C, _, hM, hR, herr, hdist⟩
    exact ⟨M, C, hM, hR, herr, hdist⟩

/-- Per-symbol expected distortion cost
$c(x) = \sum_{s \in \mathcal{S}} \sum_{z \in \mathcal{Z}} d(s, \hat{s}^*(x, z))\, P_S(s)\,
P_{Z \mid XS}(z \mid x, s)$ under the optimal symbolwise estimator when input symbol `x` is
transmitted. -/
@[expose]
def symbolDistortionCost [Fintype S] [Fintype Z] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) (x : X) : ℝ :=
  ∑ s : S, ∑ z : Z,
    d s (optimalSymbolwiseEstimator P_S W d x z) *
      (P_S s).toReal * (isacFeedbackKernel W x s z).toReal

/-- Definitional unfolding of `symbolDistortionCost`. -/
lemma symbolDistortionCost_def [Fintype S] [Fintype Z] [Fintype S_hat] [Nonempty S_hat]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) (x : X) :
    symbolDistortionCost P_S W d x =
      ∑ s : S, ∑ z : Z,
        d s (optimalSymbolwiseEstimator P_S W d x z) *
          (P_S s).toReal * (isacFeedbackKernel W x s z).toReal := rfl

/-- `symbolDistortionCost` equals the sum of `symbolwiseJointRisk` at `optimalSymbolwiseEstimator`
over all feedback symbols `z : Z`. -/
theorem symbolDistortionCost_eq_sum_symbolwiseJointRisk [Fintype S] [Fintype Z] [Fintype S_hat]
    [Nonempty S_hat] (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) (x : X) :
    symbolDistortionCost P_S W d x =
      ∑ z : Z, symbolwiseJointRisk P_S W d x z (optimalSymbolwiseEstimator P_S W d x z) := by
  rw [symbolDistortionCost_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [symbolwiseJointRisk_def]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Single-letter expected state estimation distortion
$\sum_{x \in \mathcal{X}} \sum_{s \in \mathcal{S}} \sum_{z \in \mathcal{Z}}
d(s, \hat{s}^*(x, z))\, P_X(x)\, P_S(s)\, P_{Z \mid XS}(z \mid x, s)$ under input distribution
`P_X` and the optimal symbolwise estimator $\hat{s}^*$ (Section IV,
`ISAC-FBL-Homa-V15-long-arXiv.tex:528`, and Section VI-F,
`ISAC-FBL-Homa-V15-long-arXiv.tex:819`). -/
def expectedSymbolwiseDistortion [Fintype X] [Fintype S] [Fintype Z] [Fintype S_hat]
    [Nonempty S_hat] (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (P_X : PMF X) : ℝ :=
  ∑ x : X, ∑ s : S, ∑ z : Z,
    d s (optimalSymbolwiseEstimator P_S W d x z) *
      (P_X x).toReal * (P_S s).toReal * (isacFeedbackKernel W x s z).toReal

/-- Definitional unfolding of `expectedSymbolwiseDistortion`. -/
lemma expectedSymbolwiseDistortion_def [Fintype X] [Fintype S] [Fintype Z] [Fintype S_hat]
    [Nonempty S_hat] (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (P_X : PMF X) :
    expectedSymbolwiseDistortion P_S W d P_X =
      ∑ x : X, ∑ s : S, ∑ z : Z,
        d s (optimalSymbolwiseEstimator P_S W d x z) *
          (P_X x).toReal * (P_S s).toReal * (isacFeedbackKernel W x s z).toReal := by rfl

/-- `expectedSymbolwiseDistortion` is the expectation of `symbolDistortionCost` under `P_X`. -/
theorem expectedSymbolwiseDistortion_eq_sum_symbolDistortionCost [Fintype X] [Fintype S]
    [Fintype Z] [Fintype S_hat] [Nonempty S_hat] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (P_X : PMF X) :
    expectedSymbolwiseDistortion P_S W d P_X =
      ∑ x : X, (P_X x).toReal * symbolDistortionCost P_S W d x := by
  rw [expectedSymbolwiseDistortion_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [symbolDistortionCost_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- For any non-adaptive block code `C` equipped with `symbolwiseBlockEstimator`, the expected
per-block distortion `isacFeedbackDistortion` decomposes into the empirical average of
`symbolDistortionCost` across all codewords and time coordinates. -/
theorem isacFeedbackDistortion_toFeedbackCode_withSymbolwiseEstimator [Fintype S] [Fintype Y]
    [Fintype Z] [Fintype S_hat] [Nonempty S_hat] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (C : ISACBlockCode X Y Z S_hat n M) :
    isacFeedbackDistortion P_S W d (C.toFeedbackCode.withSymbolwiseEstimator P_S W d) =
      (∑ i : Fin n, (∑ m : Fin M, symbolDistortionCost P_S W d (C.encoder m i)) / (M : ℝ)) /
        (n : ℝ) := by
  rw [isacFeedbackDistortion_eq_avg_coord]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcoord : ∀ z : Fin n → Z,
      (∑ s : Fin n → S,
        (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
          (∏ j : Fin n, (isacFeedbackKernel W (C.encoder m j) (s j) (z j)).toReal) *
          d (s i) (optimalSymbolwiseEstimator P_S W d (C.encoder m i) (z i))) =
      (∏ j ∈ Finset.univ.erase i, (isacFeedbackMarginalPMF P_S W (C.encoder m j) (z j)).toReal) *
        symbolwiseJointRisk P_S W d (C.encoder m i) (z i)
          (optimalSymbolwiseEstimator P_S W d (C.encoder m i) (z i)) :=
    fun z ↦ sum_state_coord_distortion_eq P_S W d (C.encoder m) z i
      (optimalSymbolwiseEstimator P_S W d (C.encoder m i) (z i))
  change (∑ z : Fin n → Z, ∑ s : Fin n → S,
      (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
        (∏ j : Fin n, (isacFeedbackKernel W (C.encoder m j) (s j) (z j)).toReal) *
        d (s i) (optimalSymbolwiseEstimator P_S W d (C.encoder m i) (z i))) =
    symbolDistortionCost P_S W d (C.encoder m i)
  simp_rw [hcoord]
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ Z)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  let esub : ↥(Finset.univ.erase i) ≃ {j : Fin n // j ≠ i} :=
    { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsplit : ∀ (z_i : Z) (rest : {j : Fin n // j ≠ i} → Z),
      (∏ j ∈ Finset.univ.erase i,
        (isacFeedbackMarginalPMF P_S W (C.encoder m j) (eqv (z_i, rest) j)).toReal) *
        symbolwiseJointRisk P_S W d (C.encoder m i) (eqv (z_i, rest) i)
          (optimalSymbolwiseEstimator P_S W d (C.encoder m i) (eqv (z_i, rest) i)) =
      symbolwiseJointRisk P_S W d (C.encoder m i) z_i
        (optimalSymbolwiseEstimator P_S W d (C.encoder m i) z_i) *
        (PMF.pi (fun j : {j : Fin n // j ≠ i} ↦
          isacFeedbackMarginalPMF P_S W (C.encoder m j.1)) rest).toReal :=
    fun z_i rest ↦ by
      have hi : eqv (z_i, rest) i = z_i := by simp [eqv]
      rw [hi, mul_comm]
      congr 1
      rw [PMF.pi_apply, ENNReal.toReal_prod,
        ← Finset.prod_coe_sort (Finset.univ.erase i), ← esub.symm.prod_comp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : eqv (z_i, rest) j.1 = rest j := by simp [eqv, j.2]
      change (isacFeedbackMarginalPMF P_S W (C.encoder m j.1) (eqv (z_i, rest) j.1)).toReal = _
      rw [hj]
  simp_rw [hsplit, ← Finset.mul_sum,
    (PMF.pi (fun j : {j : Fin n // j ≠ i} ↦
      isacFeedbackMarginalPMF P_S W (C.encoder m j.1))).sum_toReal_eq_one,
    mul_one, symbolDistortionCost_eq_sum_symbolwiseJointRisk]

end OptimalEstimator

/-! ### Section IV Preliminaries: Information-density moments and Gaussian tail -/

section InfoDensityAndGaussianTail

variable {X S Y Z S_hat : Type*}

/-- Single-letter base-$2$ information density
$i(x; y) = \log_2 \frac{P_{Y \mid X}(y \mid x)}{P_Y(y)}$
of the ISAC forward communication channel under input distribution `P_X`
(Section IV, `ISAC-FBL-Homa-V15-long-arXiv.tex:509`). -/
@[expose]
def isacInfoDensity (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X) (x : X) (y : Y) : ℝ :=
  channelInfoDensity P_X (isacForwardChannel P_S W) (x, y)

/-- Definitional unfolding of `isacInfoDensity`. -/
lemma isacInfoDensity_def (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X)
    (x : X) (y : Y) :
    isacInfoDensity P_S W P_X x y =
      channelInfoDensity P_X (isacForwardChannel P_S W) (x, y) := rfl

/-- Mutual information $I(X; Y) = \mathbb{E}[i(X; Y)]$ of the ISAC forward channel under input
distribution `P_X`. -/
@[expose]
def isacMutualInfo [Fintype X] [Fintype Y] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) : ℝ :=
  channelMutualInfo P_X (isacForwardChannel P_S W)

/-- Definitional unfolding of `isacMutualInfo`. -/
lemma isacMutualInfo_def [Fintype X] [Fintype Y] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) :
    isacMutualInfo P_S W P_X = channelMutualInfo P_X (isacForwardChannel P_S W) := rfl

/-- The expectation of `isacInfoDensity` under $P_{XY}(x, y) = P_X(x) P_{Y \mid X}(y \mid x)$
equals `isacMutualInfo`. -/
theorem sum_isacInfoDensity_eq_isacMutualInfo [Fintype X] [Fintype Y] (P_S : PMF S)
    (W : ISACTransition X S Y Z) (P_X : PMF X) :
    (∑ x : X, ∑ y : Y,
      (P_X x).toReal * (isacForwardChannel P_S W x y).toReal *
        isacInfoDensity P_S W P_X x y) =
      isacMutualInfo P_S W P_X := by
  rw [isacMutualInfo_def, ← sum_channelJointPMF_mul_channelInfoDensity, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul, isacInfoDensity_def]

/-- Channel dispersion (variance of the information density)
$\mathsf{V} = \mathrm{Var}[i(X; Y)] = \mathbb{E}[(i(X; Y) - I(X; Y))^2]$ (Section IV,
`ISAC-FBL-Homa-V15-long-arXiv.tex:516-517`). -/
@[expose]
def isacInfoVariance [Fintype X] [Fintype Y] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) : ℝ :=
  channelInfoVariance P_X (isacForwardChannel P_S W)

/-- Definitional unfolding of `isacInfoVariance`. -/
lemma isacInfoVariance_def [Fintype X] [Fintype Y] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) :
    isacInfoVariance P_S W P_X = channelInfoVariance P_X (isacForwardChannel P_S W) := rfl

/-- Nonnegativity of `isacInfoVariance`. -/
theorem isacInfoVariance_nonneg [Fintype X] [Fintype Y] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) : 0 ≤ isacInfoVariance P_S W P_X :=
  channelInfoVariance_nonneg P_X (isacForwardChannel P_S W)

/-- Expanded second-moment minus squared-mean formula for `isacInfoVariance`:
$\mathsf{V} = \sum_{x, y} P_X(x) P_{Y \mid X}(y \mid x)
\log_2^2 \frac{P_{Y \mid X}(y \mid x)}{P_Y(y)} - I(X; Y)^2$
(Section IV, `ISAC-FBL-Homa-V15-long-arXiv.tex:516-517`). -/
theorem isacInfoVariance_eq_sum_sq_sub_sq [Fintype X] [Fintype Y] (P_S : PMF S)
    (W : ISACTransition X S Y Z) (P_X : PMF X) :
    isacInfoVariance P_S W P_X =
      (∑ x : X, ∑ y : Y,
        (P_X x).toReal * (isacForwardChannel P_S W x y).toReal *
          (Real.logb 2 ((isacForwardChannel P_S W x y).toReal /
            (channelOutputPMF P_X (isacForwardChannel P_S W) y).toReal)) ^ 2) -
        (isacMutualInfo P_S W P_X) ^ 2 := by
  let J := channelJointPMF P_X (isacForwardChannel P_S W)
  let μ := channelMutualInfo P_X (isacForwardChannel P_S W)
  let ι := channelInfoDensity P_X (isacForwardChannel P_S W)
  rw [isacInfoVariance_def, channelInfoVariance_def, isacMutualInfo_def]
  have hexp :
      (∑ z : X × Y, (J z).toReal * (ι z - μ) ^ 2) =
        (∑ z : X × Y, (J z).toReal * (ι z) ^ 2) -
          2 * μ * (∑ z : X × Y, (J z).toReal * ι z) +
          μ ^ 2 * (∑ z : X × Y, (J z).toReal) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have hmean : (∑ z : X × Y, (J z).toReal * ι z) = μ :=
    sum_channelJointPMF_mul_channelInfoDensity P_X (isacForwardChannel P_S W)
  have hsum1 : (∑ z : X × Y, (J z).toReal) = 1 := J.sum_toReal_eq_one
  rw [hexp, hmean, hsum1]
  have hsq :
      (∑ z : X × Y, (J z).toReal * (ι z) ^ 2) =
        ∑ x : X, ∑ y : Y,
          (P_X x).toReal * (isacForwardChannel P_S W x y).toReal *
            (Real.logb 2 ((isacForwardChannel P_S W x y).toReal /
              (channelOutputPMF P_X (isacForwardChannel P_S W) y).toReal)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [J, ι]
    rw [channelJointPMF_apply, ENNReal.toReal_mul, channelInfoDensity_def]
  rw [hsq]
  ring

/-- Third absolute central moment of the information density
$\mathsf{T} = \mathbb{E}[|i(X; Y) - I(X; Y)|^3] = \sum_{x, y} P_X(x) P_{Y \mid X}(y \mid x)
\left|\log_2 \frac{P_{Y \mid X}(y \mid x)}{P_Y(y)} - I(X; Y)\right|^3$
(Section IV, `ISAC-FBL-Homa-V15-long-arXiv.tex:518-519`). -/
def isacInfoThirdMoment [Fintype X] [Fintype Y] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) : ℝ :=
  ∑ x : X, ∑ y : Y,
    (P_X x).toReal * (isacForwardChannel P_S W x y).toReal *
      |isacInfoDensity P_S W P_X x y - isacMutualInfo P_S W P_X| ^ 3

/-- Definitional unfolding of `isacInfoThirdMoment`. -/
lemma isacInfoThirdMoment_def [Fintype X] [Fintype Y] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) :
    isacInfoThirdMoment P_S W P_X =
      ∑ x : X, ∑ y : Y,
        (P_X x).toReal * (isacForwardChannel P_S W x y).toReal *
          |isacInfoDensity P_S W P_X x y - isacMutualInfo P_S W P_X| ^ 3 := by rfl

/-- Nonnegativity of `isacInfoThirdMoment`. -/
theorem isacInfoThirdMoment_nonneg [Fintype X] [Fintype Y] (P_S : PMF S)
    (W : ISACTransition X S Y Z) (P_X : PMF X) :
    0 ≤ isacInfoThirdMoment P_S W P_X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (pow_nonneg (abs_nonneg _) 3)

/-- Standard Gaussian upper tail function (Q-function)
$\mathbb{Q}(x) = \int_x^\infty \frac{1}{\sqrt{2\pi}} e^{-t^2/2}\,\mathrm{d}t = 1 - \Phi(x)$. -/
def gaussianQ (x : ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1) x

/-- Definitional unfolding of `gaussianQ`. -/
lemma gaussianQ_def (x : ℝ) : gaussianQ x = 1 - cdf (gaussianReal 0 1) x := by rfl

/-- Symmetry identity $\mathbb{Q}(x) = \Phi(-x)$ in terms of the standard Gaussian CDF. -/
theorem gaussianQ_eq_cdf_neg (x : ℝ) :
    gaussianQ x = cdf (gaussianReal 0 1) (-x) := by
  rw [gaussianQ_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- Representation of `gaussianQ` in terms of `TauCeti.Real.erf`:
$\mathbb{Q}(x) = (1 - \mathrm{erf}(x / \sqrt{2})) / 2$. -/
theorem gaussianQ_eq_one_sub_erf_div_two (x : ℝ) :
    gaussianQ x = (1 - TauCeti.Real.erf (x / √2)) / 2 := by
  rw [gaussianQ_def, TauCeti.Probability.cdf_gaussianReal_zero_one]
  ring

/-- Representation of `gaussianQ` in terms of `TauCeti.Real.erfc`:
$\mathbb{Q}(x) = \mathrm{erfc}(x / \sqrt{2}) / 2$. -/
theorem gaussianQ_eq_erfc_div_two (x : ℝ) :
    gaussianQ x = TauCeti.Real.erfc (x / √2) / 2 := by
  rw [gaussianQ_eq_one_sub_erf_div_two, TauCeti.Real.erfc_def]

/-- `gaussianQ 0 = 1 / 2`. -/
@[simp, grind =]
theorem gaussianQ_zero : gaussianQ 0 = 1 / 2 := by
  rw [gaussianQ_eq_one_sub_erf_div_two, zero_div, TauCeti.Real.erf_zero, sub_zero]

/-- Reflection identity $\mathbb{Q}(-x) = 1 - \mathbb{Q}(x)$. -/
theorem gaussianQ_neg (x : ℝ) : gaussianQ (-x) = 1 - gaussianQ x := by
  rw [gaussianQ_eq_one_sub_erf_div_two, gaussianQ_eq_one_sub_erf_div_two, neg_div,
    TauCeti.Real.erf_neg]
  ring

/-- `gaussianQ x` is strictly positive for all `x : ℝ`. -/
theorem gaussianQ_pos (x : ℝ) : 0 < gaussianQ x := by
  rw [gaussianQ_eq_erfc_div_two]
  exact half_pos (TauCeti.Real.erfc_pos _)

/-- `gaussianQ x < 1` for all `x : ℝ`. -/
theorem gaussianQ_lt_one (x : ℝ) : gaussianQ x < 1 := by
  rw [gaussianQ_eq_erfc_div_two]
  linarith [TauCeti.Real.erfc_lt_two (x / √2)]

/-- `gaussianQ x ∈ Ioo 0 1` for every `x : ℝ`. -/
theorem gaussianQ_mem_Ioo (x : ℝ) : gaussianQ x ∈ Ioo (0 : ℝ) 1 :=
  ⟨gaussianQ_pos x, gaussianQ_lt_one x⟩

/-- `gaussianQ` is strictly decreasing on `ℝ`. -/
theorem strictAnti_gaussianQ : StrictAnti gaussianQ := by
  intro a b hab
  rw [gaussianQ_eq_one_sub_erf_div_two, gaussianQ_eq_one_sub_erf_div_two]
  have hdiv : a / √2 < b / √2 := div_lt_div_of_pos_right hab (Real.sqrt_pos.mpr zero_lt_two)
  linarith [TauCeti.Real.strictMono_erf hdiv]

/-- Inverse standard Gaussian tail function
$\mathbb{Q}^{-1}(u) = \sqrt{2}\, \mathrm{erfInv}(1 - 2u)$
for $u \in (0, 1)$ (totalized to $0$ outside $(0, 1)$ via `Real.erfInv`). -/
def gaussianQInv (u : ℝ) : ℝ :=
  √2 * Real.erfInv (1 - 2 * u)

/-- Definitional unfolding of `gaussianQInv`. -/
lemma gaussianQInv_def (u : ℝ) : gaussianQInv u = √2 * Real.erfInv (1 - 2 * u) := by rfl

/-- On `(0, 1)`, `gaussianQInv u` is the negative of the standard Gaussian quantile
`-(gaussianReal 0 1).quantile u`. -/
theorem gaussianQInv_eq_neg_quantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    gaussianQInv u = -(gaussianReal 0 1).quantile u := by
  rw [gaussianQInv_def, TauCeti.Probability.quantile_gaussianReal_zero_one hu,
    show 1 - 2 * u = -(2 * u - 1) by ring, Real.erfInv_neg]
  ring

/-- `gaussianQInv 2⁻¹ = 0`. -/
@[simp, grind =]
theorem gaussianQInv_inv_two : gaussianQInv 2⁻¹ = 0 := by
  rw [gaussianQInv_def, show (1 : ℝ) - 2 * 2⁻¹ = 0 by ring, Real.erfInv_zero, mul_zero]

/-- `gaussianQInv (1 / 2) = 0`. -/
@[grind =]
theorem gaussianQInv_half : gaussianQInv (1 / 2) = 0 := by
  rw [one_div, gaussianQInv_inv_two]

/-- Reflection symmetry $\mathbb{Q}^{-1}(1 - u) = -\mathbb{Q}^{-1}(u)$ (used in Appendix A,
`ISAC-FBL-Homa-V15-long-arXiv.tex:885`). -/
@[simp, grind =]
theorem gaussianQInv_one_sub (u : ℝ) : gaussianQInv (1 - u) = -gaussianQInv u := by
  rw [gaussianQInv_def, gaussianQInv_def, show 1 - 2 * (1 - u) = -(1 - 2 * u) by ring,
    Real.erfInv_neg, mul_neg]

/-- Right-inverse identity $\mathbb{Q}(\mathbb{Q}^{-1}(u)) = u$ for $u \in (0, 1)$. -/
@[simp, grind =]
theorem gaussianQ_gaussianQInv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    gaussianQ (gaussianQInv u) = u := by
  have hy : 1 - 2 * u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hsqrt2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [gaussianQ_eq_one_sub_erf_div_two, gaussianQInv_def, mul_div_cancel_left₀ _ hsqrt2,
    Real.erf_erfInv hy]
  ring

/-- Left-inverse identity $\mathbb{Q}^{-1}(\mathbb{Q}(x)) = x$ for all $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem gaussianQInv_gaussianQ (x : ℝ) : gaussianQInv (gaussianQ x) = x := by
  have hsqrt2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [gaussianQ_eq_one_sub_erf_div_two, gaussianQInv_def,
    show 1 - 2 * ((1 - TauCeti.Real.erf (x / √2)) / 2) = TauCeti.Real.erf (x / √2) by ring,
    Real.erfInv_erf, mul_div_cancel₀ _ hsqrt2]

/-- `gaussianQInv` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_gaussianQInv : StrictAntiOn gaussianQInv (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [gaussianQInv_def, gaussianQInv_def]
  have ha' : 1 - 2 * a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : 1 - 2 * b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  exact mul_lt_mul_of_pos_left
    (Real.strictMonoOn_erfInv hb' ha' (by linarith))
    (Real.sqrt_pos.mpr zero_lt_two)

/-- Order inversion equivalence: for $u \in (0, 1)$, $\mathbb{Q}(x) \le u \iff
\mathbb{Q}^{-1}(u) \le x$. -/
theorem gaussianQ_le_iff_le_gaussianQInv {x u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    gaussianQ x ≤ u ↔ gaussianQInv u ≤ x := by
  conv_lhs => rw [← gaussianQ_gaussianQInv hu]
  exact strictAnti_gaussianQ.le_iff_ge

/-- Dual order inversion equivalence: for $u \in (0, 1)$, $u \le \mathbb{Q}(x) \iff
x \le \mathbb{Q}^{-1}(u)$. -/
theorem le_gaussianQ_iff_gaussianQInv_le {x u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    u ≤ gaussianQ x ↔ x ≤ gaussianQInv u := by
  conv_lhs => rw [← gaussianQ_gaussianQInv hu]
  exact strictAnti_gaussianQ.le_iff_ge

/-- Strict differentiability of $\mathbb{Q}^{-1}$ at every $u \in (0, 1)$ with derivative
$-\sqrt{2\pi}\, \exp(\mathbb{Q}^{-1}(u)^2 / 2)$ (used in Proposition 1). -/
theorem hasStrictDerivAt_gaussianQInv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasStrictDerivAt gaussianQInv
      (-(√(2 * Real.pi) * Real.exp (gaussianQInv u ^ 2 / 2))) u := by
  have hy : 1 - 2 * u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hlin : HasStrictDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) u := by
    simpa using ((hasStrictDerivAt_id u).const_mul (2 : ℝ)).const_sub (1 : ℝ)
  have hcomp := ((Real.hasStrictDerivAt_erfInv hy).comp u hlin).const_mul √2
  refine hcomp.congr_deriv ?_
  have hsq : gaussianQInv u ^ 2 / 2 = Real.erfInv (1 - 2 * u) ^ 2 := by
    rw [gaussianQInv_def, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [hsq, Real.sqrt_mul zero_le_two]
  ring

/-- Upper Berry–Esseen remainder term
$\beta_u := \frac{1}{n^{\mathsf{K}}} + \frac{0.7975\, \mathsf{T}}{\sqrt{n \mathsf{V}^3}}$
in Theorem 1 (Section IV, `ISAC-FBL-Homa-V15-long-arXiv.tex:532`). -/
def betaUpper (n : ℕ) (K V T : ℝ) : ℝ :=
  1 / (n : ℝ) ^ K + 0.7975 * T / √((n : ℝ) * V ^ 3)

/-- Definitional unfolding of `betaUpper`. -/
lemma betaUpper_def (n : ℕ) (K V T : ℝ) :
    betaUpper n K V T = 1 / (n : ℝ) ^ K + 0.7975 * T / √((n : ℝ) * V ^ 3) := by rfl

/-- Lower Berry–Esseen remainder term
$\beta_l := \frac{0.7975\, \mathsf{T}}{\sqrt{n \mathsf{V}^3}} + \frac{\delta}{\sqrt{n}}$
in Theorem 2 (Section IV, `ISAC-FBL-Homa-V15-long-arXiv.tex:548`). -/
def betaLower (n : ℕ) (δ V T : ℝ) : ℝ :=
  0.7975 * T / √((n : ℝ) * V ^ 3) + δ / √(n : ℝ)

/-- Definitional unfolding of `betaLower`. -/
lemma betaLower_def (n : ℕ) (δ V T : ℝ) :
    betaLower n δ V T = 0.7975 * T / √((n : ℝ) * V ^ 3) + δ / √(n : ℝ) := by rfl

/-- Finite-blocklength achievability rate formula
$I(X; Y) - \sqrt{\frac{\mathsf{V}}{n}}\, \mathbb{Q}^{-1}(\epsilon - \beta_u) -
\mathsf{K} \frac{\log_2(n)}{n}$ from Theorem 1 (Section IV,
`ISAC-FBL-Homa-V15-long-arXiv.tex:527`). -/
@[expose]
def achievabilityRateBound [Fintype X] [Fintype Y] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) (n : ℕ) (ε K : ℝ) : ℝ :=
  let I := isacMutualInfo P_S W P_X
  let V := isacInfoVariance P_S W P_X
  let T := isacInfoThirdMoment P_S W P_X
  I - √(V / (n : ℝ)) * gaussianQInv (ε - betaUpper n K V T) -
    K * (Real.logb 2 (n : ℝ) / (n : ℝ))

/-- Definitional unfolding of `achievabilityRateBound`. -/
lemma achievabilityRateBound_def [Fintype X] [Fintype Y] (P_S : PMF S)
    (W : ISACTransition X S Y Z) (P_X : PMF X) (n : ℕ) (ε K : ℝ) :
    achievabilityRateBound P_S W P_X n ε K =
      isacMutualInfo P_S W P_X -
        √(isacInfoVariance P_S W P_X / (n : ℝ)) *
          gaussianQInv (ε - betaUpper n K (isacInfoVariance P_S W P_X)
            (isacInfoThirdMoment P_S W P_X)) -
        K * (Real.logb 2 (n : ℝ) / (n : ℝ)) := by rfl

/-- Finite-blocklength converse rate formula
$I(X; Y) - \sqrt{\frac{\mathsf{V}}{n}}\, \mathbb{Q}^{-1}(\epsilon + \beta_l) +
\frac{\log_2(n)}{2n} - \frac{\log_2 \delta}{n}$ from Theorem 2 (Section IV,
`ISAC-FBL-Homa-V15-long-arXiv.tex:544`). -/
def converseRateBound [Fintype X] [Fintype Y] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) (n : ℕ) (ε δ : ℝ) : ℝ :=
  let I := isacMutualInfo P_S W P_X
  let V := isacInfoVariance P_S W P_X
  let T := isacInfoThirdMoment P_S W P_X
  I - √(V / (n : ℝ)) * gaussianQInv (ε + betaLower n δ V T) +
    Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) - Real.logb 2 δ / (n : ℝ)

/-- Definitional unfolding of `converseRateBound`. -/
lemma converseRateBound_def [Fintype X] [Fintype Y] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) (n : ℕ) (ε δ : ℝ) :
    converseRateBound P_S W P_X n ε δ =
      isacMutualInfo P_S W P_X -
        √(isacInfoVariance P_S W P_X / (n : ℝ)) *
          gaussianQInv (ε + betaLower n δ (isacInfoVariance P_S W P_X)
            (isacInfoThirdMoment P_S W P_X)) +
        Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) - Real.logb 2 δ / (n : ℝ) := by rfl

end InfoDensityAndGaussianTail

end Papers.arxiv_2401_15752

end
