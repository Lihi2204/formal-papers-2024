module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Yue Wu, Cunqing Hua, "DoF Analysis
   for (M, N)-Channels through a Number-Filling Puzzle", arXiv:2402.02189 (v1),
   https://arxiv.org/abs/2402.02189. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02189.MonomialMatrix
public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Tactic

/-!
# Operational $(\mathbf{M}, \mathbf{N})$-Channel Model, Capacity Region, and Sum-DoF

This module formalizes Section II (`\label{sec:channel_model}`, lines 215–253) of
`arXiv:2402.02189v1` completely operationally:

1. **Channel fading and additive Gaussian noise**:
   - `complexFadingMeasure`: complex channel coefficient $H_{p, q}(t)$ with i.i.d. real and
     imaginary parts distributed according to `μ_re : Measure ℝ` supported on
     $[-\mathsf{H}_{\max}, \mathsf{H}_{\max}]$.
   - `blockFadingMeasure`, `blockNoiseMeasure`: i.i.d. fading coefficients and i.i.d. standard
     circularly symmetric complex Gaussian noise $Z_p(t) \sim \mathcal{CN}(0, 1)$.
   - `channelOutput` (Section II, `\label{eq:gen}`, line 219).
2. **Messages, encoders, decoders, block power, error probability, capacity region, and Sum-DoF**:
   - `msgCard`, `MsgTuple`, `uniformMsgMeasure`, `ChannelSample`, `jointChannelMeasure`.
   - `NetworkBlockCode` (per-Tx measurable encoders using outgoing messages and global channel
     knowledge; per-Rx measurable decoders using own received block and global channel knowledge).
   - `satisfiesNetworkBlockPower` (Section II, `\label{eq:power}`, line 231),
     `networkErrorEvent` / `networkErrorProb` (Section II, `\label{eq:error_prob}`, line 242).
   - `capacityRegion` ($\mathcal{C}(\mathsf{P})$), `normalizedSumRate`, and `sumDoF`
     (Section II, line 251).

## Main declarations

- `Papers.«arxiv-2402.02189».complexFadingMeasure`,
  `Papers.«arxiv-2402.02189».blockFadingMeasure`,
  `Papers.«arxiv-2402.02189».blockNoiseMeasure`,
  `Papers.«arxiv-2402.02189».channelOutput`
- `Papers.«arxiv-2402.02189».msgCard`, `Papers.«arxiv-2402.02189».uniformMsgMeasure`,
  `Papers.«arxiv-2402.02189».jointChannelMeasure`, `Papers.«arxiv-2402.02189».NetworkBlockCode`,
  `Papers.«arxiv-2402.02189».satisfiesNetworkBlockPower`,
  `Papers.«arxiv-2402.02189».networkErrorEvent`, `Papers.«arxiv-2402.02189».networkErrorProb`
- `Papers.«arxiv-2402.02189».capacityRegion`, `Papers.«arxiv-2402.02189».normalizedSumRate`,
  `Papers.«arxiv-2402.02189».sumDoF`, `Papers.«arxiv-2402.02189».zero_mem_capacityRegion`

## Source correspondence

In `conference_isit_sudoku_verlong.tex` (`arXiv:2402.02189v1`):
- Section II, `\label{eq:gen}` (lines 218–222): `channelOutput`, `complexFadingMeasure`,
  `blockFadingMeasure`, `blockNoiseMeasure`
- Section II, `\label{eq:power}` (lines 224–232): `msgCard`, `uniformMsgMeasure`,
  `NetworkBlockCode`, `satisfiesNetworkBlockPower`
- Section II, `\label{eq:error_prob}` (lines 235–244): `networkErrorEvent`, `networkErrorProb`,
  `capacityRegion`
- Section II, $\mathrm{Sum\text{-}DoF}$ display (lines 250–252): `normalizedSumRate`, `sumDoF`
-/

public section

namespace Papers.arxiv_2402_02189

open MeasureTheory Filter ProbabilityTheory InformationTheory
open scoped BigOperators Topology ENNReal

/-! ### 1. Section II Channel Fading, Noise, and Input-Output Relation -/

section ChannelDistributions

/-- Map `(a, b) ↦ a + b * I` identifying `ℝ × ℝ` with `ℂ`. -/
def realPairToComplex (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

/-- Definitional unfolding of `realPairToComplex`. -/
lemma realPairToComplex_def (p : ℝ × ℝ) :
    realPairToComplex p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  rfl

/-- `realPairToComplex` is continuous. -/
theorem continuous_realPairToComplex : Continuous realPairToComplex := by
  unfold realPairToComplex; fun_prop

/-- `realPairToComplex` is measurable. -/
theorem measurable_realPairToComplex : Measurable realPairToComplex :=
  continuous_realPairToComplex.measurable

/-- `realPairToComplex` is injective. -/
theorem injective_realPairToComplex : Function.Injective realPairToComplex := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [realPairToComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add] at hre him
  exact Prod.ext hre him

/-- Squared norm of `realPairToComplex (a, b)` equals `a^2 + b^2`. -/
theorem norm_sq_realPairToComplex (p : ℝ × ℝ) :
    ‖realPairToComplex p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [realPairToComplex, sq]

/-- Distribution of a single complex fading coefficient $H_{p, q}(t)$ whose real and imaginary
parts are i.i.d. according to `μ_re : Measure ℝ` (Section II, line 222). -/
noncomputable def complexFadingMeasure (μ_re : Measure ℝ) : Measure ℂ :=
  (μ_re.prod μ_re).map realPairToComplex

/-- Definitional unfolding of `complexFadingMeasure`. -/
lemma complexFadingMeasure_def (μ_re : Measure ℝ) :
    complexFadingMeasure μ_re = (μ_re.prod μ_re).map realPairToComplex := by
  rfl

/-- `complexFadingMeasure μ_re` is a probability measure whenever `μ_re` is. -/
instance instIsProbabilityMeasureComplexFadingMeasure (μ_re : Measure ℝ)
    [IsProbabilityMeasure μ_re] : IsProbabilityMeasure (complexFadingMeasure μ_re) :=
  (Measure.isProbabilityMeasure_map_iff measurable_realPairToComplex.aemeasurable).mpr
    inferInstance

/-- `complexFadingMeasure μ_re` is atomless (`NullSingletonClass`) whenever `μ_re` is a
probability measure with `NullSingletonClass`. -/
instance instNullSingletonClassComplexFadingMeasure (μ_re : Measure ℝ)
    [IsProbabilityMeasure μ_re] [NullSingletonClass μ_re] :
    NullSingletonClass (complexFadingMeasure μ_re) := by
  refine ⟨fun z ↦ ?_⟩
  rw [complexFadingMeasure_def,
    Measure.map_apply measurable_realPairToComplex (measurableSet_singleton z)]
  have hpre : realPairToComplex ⁻¹' {z} = {(z.re, z.im)} := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [realPairToComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add] at hre him
      exact ⟨hre, him⟩
    · rintro ⟨rfl, rfl⟩
      exact Complex.re_add_im z
  rw [hpre, ← Set.singleton_prod_singleton, Measure.prod_prod, measure_singleton, zero_mul]

/-- If `μ_re` is supported on `[-H_max, H_max]` a.e., then `complexFadingMeasure μ_re` is
supported on `{z : ‖z‖^2 ≤ 2 * H_max^2}` a.e. -/
theorem ae_norm_sq_le_complexFadingMeasure {μ_re : Measure ℝ}
    {H_max : ℝ} (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) :
    ∀ᵐ z ∂(complexFadingMeasure μ_re), ‖z‖ ^ 2 ≤ 2 * H_max ^ 2 := by
  have hmeas_set : MeasurableSet {z : ℂ | ‖z‖ ^ 2 ≤ 2 * H_max ^ 2} :=
    (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet
  rw [complexFadingMeasure_def,
    ae_map_iff measurable_realPairToComplex.aemeasurable hmeas_set]
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ_re.prod μ_re), |p.1| ≤ H_max :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hsupp
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(μ_re.prod μ_re), |p.2| ≤ H_max :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hsupp
  filter_upwards [h1, h2] with p hp1 hp2
  rw [norm_sq_realPairToComplex]
  have h1sq : p.1 ^ 2 ≤ H_max ^ 2 := by
    rw [← sq_abs p.1]
    exact sq_le_sq' (by linarith [abs_nonneg p.1]) hp1
  have h2sq : p.2 ^ 2 ≤ H_max ^ 2 := by
    rw [← sq_abs p.2]
    exact sq_le_sq' (by linarith [abs_nonneg p.2]) hp2
  linarith

/-- I.i.d. fading measure over `T` time slots and all `K × K` links (Section II, lines 221–222). -/
noncomputable def blockFadingMeasure (K T : ℕ) (μ_re : Measure ℝ) :
    Measure (Fin T → Fin K → Fin K → ℂ) :=
  Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin K ↦
    complexFadingMeasure μ_re

/-- Definitional unfolding of `blockFadingMeasure`. -/
lemma blockFadingMeasure_def (K T : ℕ) (μ_re : Measure ℝ) :
    blockFadingMeasure K T μ_re =
      Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin K ↦
        complexFadingMeasure μ_re := by
  rfl

/-- `blockFadingMeasure K T μ_re` is a probability measure whenever `μ_re` is. -/
instance instIsProbabilityMeasureBlockFadingMeasure (K T : ℕ) (μ_re : Measure ℝ)
    [IsProbabilityMeasure μ_re] : IsProbabilityMeasure (blockFadingMeasure K T μ_re) := by
  rw [blockFadingMeasure_def]; infer_instance

/-- Under `blockFadingMeasure K T μ_re`, all fading entries satisfy `‖H t p q‖^2 ≤ 2 * H_max^2`
almost surely. -/
theorem ae_norm_sq_le_blockFadingMeasure (K T : ℕ) {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re]
    {H_max : ℝ} (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) :
    ∀ᵐ H ∂(blockFadingMeasure K T μ_re), ∀ t p q, ‖H t p q‖ ^ 2 ≤ 2 * H_max ^ 2 := by
  have hz := ae_norm_sq_le_complexFadingMeasure hsupp
  rw [eventually_all]; intro t
  rw [eventually_all]; intro p
  rw [eventually_all]; intro q
  have hqmp : QuasiMeasurePreserving (fun H : Fin T → Fin K → Fin K → ℂ ↦ H t p q)
      (blockFadingMeasure K T μ_re) (complexFadingMeasure μ_re) := by
    have h1 := (MeasureTheory.measurePreserving_eval
      (fun _ : Fin T ↦ Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin K ↦
        complexFadingMeasure μ_re) t).quasiMeasurePreserving
    have h2 := (MeasureTheory.measurePreserving_eval
      (fun _ : Fin K ↦ Measure.pi fun _ : Fin K ↦
        complexFadingMeasure μ_re) p).quasiMeasurePreserving
    have h3 := (MeasureTheory.measurePreserving_eval
      (fun _ : Fin K ↦ complexFadingMeasure μ_re) q).quasiMeasurePreserving
    exact h3.comp (h2.comp h1)
  exact hqmp.ae hz

/-- I.i.d. standard circularly symmetric complex Gaussian noise $\mathcal{CN}(0, 1)$ over `T` time
slots and `K` receivers (Section II, line 221). -/
noncomputable def blockNoiseMeasure (K T : ℕ) : Measure (Fin T → Fin K → ℂ) :=
  Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin K ↦ InformationTheory.complexGaussian1D 0 1

/-- Definitional unfolding of `blockNoiseMeasure`. -/
lemma blockNoiseMeasure_def (K T : ℕ) :
    blockNoiseMeasure K T =
      Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin K ↦
        InformationTheory.complexGaussian1D 0 1 := by
  rfl

/-- `blockNoiseMeasure K T` is a probability measure. -/
instance instIsProbabilityMeasureBlockNoiseMeasure (K T : ℕ) :
    IsProbabilityMeasure (blockNoiseMeasure K T) := by
  rw [blockNoiseMeasure_def]; infer_instance

/-- **Section II (`\label{eq:gen}`, line 219)**: The slot-$t$ received signal at receiver $p$:
$Y_p(t) = \sum_{\{q : \mathbf{N}[p, q] = 1\}} H_{p, q}(t) X_q(t) + Z_p(t)$. -/
def channelOutput {K T : ℕ} (N : Matrix (Fin K) (Fin K) ℕ)
    (H : Fin K → Fin K → Fin T → ℂ) (X Z : Fin K → Fin T → ℂ) (p : Fin K) (t : Fin T) : ℂ :=
  (∑ q ∈ Finset.univ.filter (fun q ↦ N p q = 1), H p q t * X q t) + Z p t

/-- Definitional unfolding of `channelOutput`. -/
lemma channelOutput_def {K T : ℕ} (N : Matrix (Fin K) (Fin K) ℕ)
    (H : Fin K → Fin K → Fin T → ℂ) (X Z : Fin K → Fin T → ℂ) (p : Fin K) (t : Fin T) :
    channelOutput N H X Z p t =
      (∑ q ∈ Finset.univ.filter (fun q ↦ N p q = 1), H p q t * X q t) + Z p t := by
  rfl

/-- Block-vector form of `channelOutput` in terms of $\mathbf{H}_{p, q}$ (line 532). -/
theorem channelOutput_eq_diagH_mulVec {K T Γ S : ℕ} (N : Matrix (Fin K) (Fin K) ℕ)
    (X_var : Fin T → IAVar K Γ S → ℂ) (X Z : Fin K → Fin T → ℂ) (p : Fin K) :
    channelOutput N (fun r q t ↦ X_var t (.inl (r, q))) X Z p =
      (∑ q ∈ Finset.univ.filter (fun q ↦ N p q = 1), (diagH X_var p q).mulVec (X q)) + Z p := by
  ext t
  have hmul : ∀ q, (diagH X_var p q).mulVec (X q) t = X_var t (.inl (p, q)) * X q t :=
    fun q ↦ Matrix.mulVec_diagonal (fun t ↦ X_var t (.inl (p, q))) (X q) t
  simp [channelOutput, hmul]

end ChannelDistributions

/-! ### 2. Section II Operational Block Codes, Capacity Region, and Sum-DoF -/

section OperationalModel

variable {K T : ℕ}

/-- Message set cardinality $\lceil 2^{\mathsf{T} \mathsf{R}_{p, q}} \rceil$ for active message
pairs $\mathbf{M}[p, q] = 1$, and $1$ (trivial message) otherwise (Section II, line 224). -/
noncomputable def msgCard (M : Matrix (Fin K) (Fin K) ℕ) (R : Matrix (Fin K) (Fin K) ℝ)
    (T : ℕ) (p q : Fin K) : ℕ :=
  if M p q = 1 then Nat.ceil ((2 : ℝ) ^ ((T : ℝ) * R p q)) else 1

/-- Definitional unfolding of `msgCard`. -/
lemma msgCard_def (M : Matrix (Fin K) (Fin K) ℕ) (R : Matrix (Fin K) (Fin K) ℝ)
    (T : ℕ) (p q : Fin K) :
    msgCard M R T p q = if M p q = 1 then Nat.ceil ((2 : ℝ) ^ ((T : ℝ) * R p q)) else 1 := by
  rfl

/-- `msgCard M R T p q` is always at least `1`. -/
theorem one_le_msgCard (M : Matrix (Fin K) (Fin K) ℕ) (R : Matrix (Fin K) (Fin K) ℝ)
    (T : ℕ) (p q : Fin K) : 1 ≤ msgCard M R T p q := by
  rw [msgCard_def]
  split_ifs
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
  · exact le_rfl

/-- `NeZero` instance for `msgCard M R T p q`. -/
instance instNeZeroMsgCard (M : Matrix (Fin K) (Fin K) ℕ) (R : Matrix (Fin K) (Fin K) ℝ)
    (T : ℕ) (p q : Fin K) : NeZero (msgCard M R T p q) :=
  ⟨Nat.ne_of_gt (one_le_msgCard M R T p q)⟩

/-- For active pairs `M p q = 1`, `T * R p q ≤ log₂(msgCard M R T p q)`. -/
theorem mul_rate_le_logb_msgCard {M : Matrix (Fin K) (Fin K) ℕ} {R : Matrix (Fin K) (Fin K) ℝ}
    {T : ℕ} {p q : Fin K} (hM : M p q = 1) :
    (T : ℝ) * R p q ≤ Real.logb 2 (msgCard M R T p q : ℝ) := by
  rw [msgCard_def, ite_eq_left hM]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((T : ℝ) * R p q) := Real.rpow_pos_of_pos two_pos _
  have hle : (2 : ℝ) ^ ((T : ℝ) * R p q) ≤ (Nat.ceil ((2 : ℝ) ^ ((T : ℝ) * R p q)) : ℝ) :=
    Nat.le_ceil _
  calc
    (T : ℝ) * R p q = Real.logb 2 ((2 : ℝ) ^ ((T : ℝ) * R p q)) :=
      (Real.logb_rpow two_pos (by norm_num)).symm
    _ ≤ Real.logb 2 (Nat.ceil ((2 : ℝ) ^ ((T : ℝ) * R p q)) : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two hpos hle

/-- Full message tuple across all transmitter-receiver pairs. -/
abbrev MsgTuple (K : ℕ) (mc : Fin K → Fin K → ℕ) : Type :=
  ∀ p q : Fin K, Fin (mc p q)

/-- Independent uniform distribution over all message tuples (Section II, line 224). -/
noncomputable def uniformMsgMeasure (K : ℕ) (mc : Fin K → Fin K → ℕ) [∀ p q, NeZero (mc p q)] :
    Measure (MsgTuple K mc) :=
  Measure.pi fun p : Fin K ↦ Measure.pi fun q : Fin K ↦
    (PMF.uniformFintype (Fin (mc p q))).toMeasure

/-- Definitional unfolding of `uniformMsgMeasure`. -/
lemma uniformMsgMeasure_def (K : ℕ) (mc : Fin K → Fin K → ℕ) [∀ p q, NeZero (mc p q)] :
    uniformMsgMeasure K mc =
      Measure.pi fun p : Fin K ↦ Measure.pi fun q : Fin K ↦
        (PMF.uniformFintype (Fin (mc p q))).toMeasure := by
  rfl

/-- `uniformMsgMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniformMsgMeasure (K : ℕ) (mc : Fin K → Fin K → ℕ)
    [∀ p q, NeZero (mc p q)] : IsProbabilityMeasure (uniformMsgMeasure K mc) := by
  rw [uniformMsgMeasure_def]; infer_instance

/-- Joint sample space `(a, H, Z)` of messages, fading coefficients, and Gaussian noise. -/
abbrev ChannelSample (K T : ℕ) (mc : Fin K → Fin K → ℕ) : Type :=
  MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) × (Fin T → Fin K → ℂ)

/-- Joint independent probability measure over messages, fading coefficients, and Gaussian noise
(Section II, lines 221–224). -/
noncomputable def jointChannelMeasure (K T : ℕ) (mc : Fin K → Fin K → ℕ)
    [∀ p q, NeZero (mc p q)] (μ_re : Measure ℝ) : Measure (ChannelSample K T mc) :=
  (uniformMsgMeasure K mc).prod ((blockFadingMeasure K T μ_re).prod (blockNoiseMeasure K T))

/-- Definitional unfolding of `jointChannelMeasure`. -/
lemma jointChannelMeasure_def (K T : ℕ) (mc : Fin K → Fin K → ℕ)
    [∀ p q, NeZero (mc p q)] (μ_re : Measure ℝ) :
    jointChannelMeasure K T mc μ_re =
      (uniformMsgMeasure K mc).prod
        ((blockFadingMeasure K T μ_re).prod (blockNoiseMeasure K T)) := by
  rfl

/-- `jointChannelMeasure` is a probability measure whenever `μ_re` is. -/
instance instIsProbabilityMeasureJointChannelMeasure (K T : ℕ) (mc : Fin K → Fin K → ℕ)
    [∀ p q, NeZero (mc p q)] (μ_re : Measure ℝ) [IsProbabilityMeasure μ_re] :
    IsProbabilityMeasure (jointChannelMeasure K T mc μ_re) := by
  rw [jointChannelMeasure_def]; infer_instance

/-- A blocklength-$T$ operational coding scheme for a $K$-user $(\mathbf{M}, \mathbf{N})$-channel
with global channel state information (Section II, lines 222–240): each encoder $f_q^{(T)}$ depends
only on transmitter $q$'s outgoing messages $\{a_{p, q} : \mathbf{M}[p, q] = 1\}$ and the channel
coefficients $\mathbf{H}$; each decoder $g_{p, q}^{(T)}$ depends only on receiver $p$'s channel
output $\mathbf{Y}_p$ and $\mathbf{H}$. -/
structure NetworkBlockCode (K T : ℕ) (M : Matrix (Fin K) (Fin K) ℕ)
    (mc : Fin K → Fin K → ℕ) where
  /-- Transmitter $q$'s block encoder $f_q^{(T)}$. -/
  enc : ∀ q : Fin K,
    (Fin T → Fin K → Fin K → ℂ) → (∀ p : Fin K, M p q = 1 → Fin (mc p q)) → (Fin T → ℂ)
  /-- Measurability of $f_q^{(T)}$ in the channel realization $\mathbf{H}$. -/
  enc_measurable : ∀ (q : Fin K) (a_q : ∀ p : Fin K, M p q = 1 → Fin (mc p q)),
    Measurable (fun H ↦ enc q H a_q)
  /-- Receiver $p$'s block decoder $g_{p, q}^{(T)}$ for message $a_{p, q}$. -/
  dec : ∀ p q : Fin K, (Fin T → Fin K → Fin K → ℂ) → (Fin T → ℂ) → Fin (mc p q)
  /-- Measurability of $g_{p, q}^{(T)}$ in $(\mathbf{H}, \mathbf{Y}_p)$. -/
  dec_measurable : ∀ p q : Fin K,
    Measurable (fun HY : (Fin T → Fin K → Fin K → ℂ) × (Fin T → ℂ) ↦ dec p q HY.1 HY.2)

/-- Transmitter $q$'s encoded block $\mathbf{X}_q = f_q^{(T)}(\{a_{p, q}\}, \mathbf{H})$. -/
def codeTxSignal {M : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    (C : NetworkBlockCode K T M mc) (a : MsgTuple K mc)
    (H : Fin T → Fin K → Fin K → ℂ) (q : Fin K) : Fin T → ℂ :=
  C.enc q H (fun p _ ↦ a p q)

/-- Definitional unfolding of `codeTxSignal`. -/
lemma codeTxSignal_def {M : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    (C : NetworkBlockCode K T M mc) (a : MsgTuple K mc)
    (H : Fin T → Fin K → Fin K → ℂ) (q : Fin K) :
    codeTxSignal C a H q = C.enc q H (fun p _ ↦ a p q) := by
  rfl

/-- Received noiseless linear combination $\sum_{\{q : \mathbf{N}[p, q] = 1\}} H_{p, q}(t) X_q(t)$
at receiver $p$ and time slot $t$. -/
def codeRxSignal {M : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    (N : Matrix (Fin K) (Fin K) ℕ) (C : NetworkBlockCode K T M mc)
    (a : MsgTuple K mc) (H : Fin T → Fin K → Fin K → ℂ) (p : Fin K) (t : Fin T) : ℂ :=
  ∑ q ∈ Finset.univ.filter (fun q ↦ N p q = 1), H t p q * codeTxSignal C a H q t

/-- Definitional unfolding of `codeRxSignal`. -/
lemma codeRxSignal_def {M : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    (N : Matrix (Fin K) (Fin K) ℕ) (C : NetworkBlockCode K T M mc)
    (a : MsgTuple K mc) (H : Fin T → Fin K → Fin K → ℂ) (p : Fin K) (t : Fin T) :
    codeRxSignal N C a H p t =
      ∑ q ∈ Finset.univ.filter (fun q ↦ N p q = 1), H t p q * codeTxSignal C a H q t := by
  rfl

/-- Received noisy output vector $\mathbf{Y}_p$ at receiver $p$ (Section II, `\label{eq:gen}`,
line 219). -/
def codeRxOutput {M : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    (N : Matrix (Fin K) (Fin K) ℕ) (C : NetworkBlockCode K T M mc)
    (a : MsgTuple K mc) (H : Fin T → Fin K → Fin K → ℂ) (Z : Fin T → Fin K → ℂ)
    (p : Fin K) (t : Fin T) : ℂ :=
  codeRxSignal N C a H p t + Z t p

/-- Definitional unfolding of `codeRxOutput`. -/
lemma codeRxOutput_def {M : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    (N : Matrix (Fin K) (Fin K) ℕ) (C : NetworkBlockCode K T M mc)
    (a : MsgTuple K mc) (H : Fin T → Fin K → Fin K → ℂ) (Z : Fin T → Fin K → ℂ)
    (p : Fin K) (t : Fin T) :
    codeRxOutput N C a H Z p t = codeRxSignal N C a H p t + Z t p := by
  rfl

/-- `codeRxOutput` agrees pointwise with `channelOutput`. -/
theorem codeRxOutput_eq_channelOutput {M : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    (N : Matrix (Fin K) (Fin K) ℕ) (C : NetworkBlockCode K T M mc)
    (a : MsgTuple K mc) (H : Fin T → Fin K → Fin K → ℂ) (Z : Fin T → Fin K → ℂ)
    (p : Fin K) (t : Fin T) :
    codeRxOutput N C a H Z p t =
      channelOutput N (fun r q s ↦ H s r q) (codeTxSignal C a H) (fun r s ↦ Z s r) p t := by
  rfl

/-- Joint measurability of `codeTxSignal C` in `(a, H)`. -/
theorem measurable_codeTxSignal {M : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    (C : NetworkBlockCode K T M mc) (q : Fin K) :
    Measurable (fun aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) ↦
      codeTxSignal C aH.1 aH.2 q) :=
  measurable_from_prod_countable_right fun a ↦ C.enc_measurable q (fun p _ ↦ a p q)

/-- Joint measurability of `codeRxSignal N C` in `(a, H)`. -/
theorem measurable_codeRxSignal {M : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    (N : Matrix (Fin K) (Fin K) ℕ) (C : NetworkBlockCode K T M mc) (p : Fin K) :
    Measurable (fun aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) ↦
      codeRxSignal N C aH.1 aH.2 p) := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  refine Finset.measurable_sum _ fun q _ ↦ ?_
  have hH : Measurable (fun aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) ↦ aH.2 t p q) := by
    have h1 : Measurable (fun aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) ↦ aH.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    have h2 : Measurable (fun aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) ↦ aH.2 t p) :=
      (measurable_pi_apply p).comp h1
    exact (measurable_pi_apply q).comp h2
  have hX : Measurable (fun aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) ↦
      codeTxSignal C aH.1 aH.2 q t) :=
    (measurable_pi_apply t).comp (measurable_codeTxSignal C q)
  exact hH.mul hX

/-- **Section II (`\label{eq:power}`, line 231)**: Average block-power constraint
$\frac{1}{\mathsf{T}} \sum_{t=1}^{\mathsf{T}} \mathbb{E}[|X_q(t)|^2] \le \mathsf{P}$ for every
transmitter $q \in [\mathsf{K}]$, together with integrability of $|X_q(t)|^2$ (guarding against
totalization of the Bochner integral). -/
def satisfiesNetworkBlockPower {M : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    [∀ p q, NeZero (mc p q)] (μ_re : Measure ℝ) (P : ℝ)
    (C : NetworkBlockCode K T M mc) : Prop :=
  ∀ q : Fin K,
    (∀ t : Fin T, Integrable
      (fun aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) ↦
        ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2)
      ((uniformMsgMeasure K mc).prod (blockFadingMeasure K T μ_re))) ∧
    (1 / (T : ℝ)) * ∑ t : Fin T,
      ∫ aH, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2
        ∂((uniformMsgMeasure K mc).prod (blockFadingMeasure K T μ_re)) ≤ P

/-- Definitional unfolding of `satisfiesNetworkBlockPower`. -/
lemma satisfiesNetworkBlockPower_def {M : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    [∀ p q, NeZero (mc p q)] (μ_re : Measure ℝ) (P : ℝ) (C : NetworkBlockCode K T M mc) :
    satisfiesNetworkBlockPower μ_re P C =
      ∀ q : Fin K,
        (∀ t : Fin T, Integrable
          (fun aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) ↦
            ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2)
          ((uniformMsgMeasure K mc).prod (blockFadingMeasure K T μ_re))) ∧
        (1 / (T : ℝ)) * ∑ t : Fin T,
          ∫ aH, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2
            ∂((uniformMsgMeasure K mc).prod (blockFadingMeasure K T μ_re)) ≤ P := by
  rfl

/-- **Section II (`\label{eq:error_prob}`, line 242)**: The block decoding error event
$\bigcup_{p \in [\mathsf{K}]} \bigcup_{\{q : \mathbf{M}[p, q] = 1\}}
  \{\hat{a}_{p, q} \neq a_{p, q}\}$. -/
def networkErrorEvent {mc : Fin K → Fin K → ℕ} (M N : Matrix (Fin K) (Fin K) ℕ)
    (C : NetworkBlockCode K T M mc) (ω : ChannelSample K T mc) : Prop :=
  ∃ p q : Fin K, M p q = 1 ∧
    C.dec p q ω.2.1 (codeRxOutput N C ω.1 ω.2.1 ω.2.2 p) ≠ ω.1 p q

/-- Definitional unfolding of `networkErrorEvent`. -/
lemma networkErrorEvent_def {mc : Fin K → Fin K → ℕ} (M N : Matrix (Fin K) (Fin K) ℕ)
    (C : NetworkBlockCode K T M mc) (ω : ChannelSample K T mc) :
    networkErrorEvent M N C ω =
      ∃ p q : Fin K, M p q = 1 ∧
        C.dec p q ω.2.1 (codeRxOutput N C ω.1 ω.2.1 ω.2.2 p) ≠ ω.1 p q := by
  rfl

/-- **Section II (`\label{eq:error_prob}`, line 242)**: Block decoding error probability
$p^{(T)}(\mathrm{error})$ under the joint independent message-fading-noise probability measure. -/
noncomputable def networkErrorProb {mc : Fin K → Fin K → ℕ} [∀ p q, NeZero (mc p q)]
    (M N : Matrix (Fin K) (Fin K) ℕ) (μ_re : Measure ℝ)
    (C : NetworkBlockCode K T M mc) : ℝ :=
  (jointChannelMeasure K T mc μ_re).real {ω | networkErrorEvent M N C ω}

/-- Definitional unfolding of `networkErrorProb`. -/
lemma networkErrorProb_def {mc : Fin K → Fin K → ℕ} [∀ p q, NeZero (mc p q)]
    (M N : Matrix (Fin K) (Fin K) ℕ) (μ_re : Measure ℝ) (C : NetworkBlockCode K T M mc) :
    networkErrorProb M N μ_re C =
      (jointChannelMeasure K T mc μ_re).real {ω | networkErrorEvent M N C ω} := by
  rfl

/-- `networkErrorProb` is always nonnegative. -/
theorem networkErrorProb_nonneg {mc : Fin K → Fin K → ℕ} [∀ p q, NeZero (mc p q)]
    (M N : Matrix (Fin K) (Fin K) ℕ) (μ_re : Measure ℝ) (C : NetworkBlockCode K T M mc) :
    0 ≤ networkErrorProb M N μ_re C := measureReal_nonneg

/-- Under any probability measure `μ_re`, `networkErrorProb ≤ 1`. -/
theorem networkErrorProb_le_one {mc : Fin K → Fin K → ℕ} [∀ p q, NeZero (mc p q)]
    (M N : Matrix (Fin K) (Fin K) ℕ) (μ_re : Measure ℝ) [IsProbabilityMeasure μ_re]
    (C : NetworkBlockCode K T M mc) : networkErrorProb M N μ_re C ≤ 1 := measureReal_le_one

/-- **Section II Operational Capacity Region $\mathcal{C}(\mathsf{P})$ (lines 235–244)**:
The set of nonnegative rate matrices $\mathbf{R}$ (supported on $\{(p, q) : \mathbf{M}[p, q] = 1\}$)
for which there exists a sequence of operational blocklength-$T$ coding schemes `C T` satisfying
the block-power constraint $\mathsf{P}$ for all $T \ge 1$ and achieving vanishing joint error
probability $p^{(T)}(\mathrm{error}) \to 0$ as $T \to \infty$. -/
def capacityRegion (M N : Matrix (Fin K) (Fin K) ℕ) (μ_re : Measure ℝ) (P : ℝ) :
    Set (Matrix (Fin K) (Fin K) ℝ) :=
  {R | (∀ p q, 0 ≤ R p q) ∧ (∀ p q, M p q = 0 → R p q = 0) ∧
    ∃ C : ∀ T : ℕ, NetworkBlockCode K T M (msgCard M R T),
      (∀ T : ℕ, 1 ≤ T → satisfiesNetworkBlockPower μ_re P (C T)) ∧
      Tendsto (fun T : ℕ ↦ networkErrorProb M N μ_re (C T)) atTop (nhds 0)}

/-- Definitional unfolding of `capacityRegion`. -/
lemma capacityRegion_def (M N : Matrix (Fin K) (Fin K) ℕ) (μ_re : Measure ℝ) (P : ℝ) :
    capacityRegion M N μ_re P =
      {R | (∀ p q, 0 ≤ R p q) ∧ (∀ p q, M p q = 0 → R p q = 0) ∧
        ∃ C : ∀ T : ℕ, NetworkBlockCode K T M (msgCard M R T),
          (∀ T : ℕ, 1 ≤ T → satisfiesNetworkBlockPower μ_re P (C T)) ∧
          Tendsto (fun T : ℕ ↦ networkErrorProb M N μ_re (C T)) atTop (nhds 0)} := by
  rfl

/-- Membership characterization for `capacityRegion`. -/
theorem mem_capacityRegion_iff {M N : Matrix (Fin K) (Fin K) ℕ} {μ_re : Measure ℝ} {P : ℝ}
    {R : Matrix (Fin K) (Fin K) ℝ} :
    R ∈ capacityRegion M N μ_re P ↔
      (∀ p q, 0 ≤ R p q) ∧ (∀ p q, M p q = 0 → R p q = 0) ∧
        ∃ C : ∀ T : ℕ, NetworkBlockCode K T M (msgCard M R T),
          (∀ T : ℕ, 1 ≤ T → satisfiesNetworkBlockPower μ_re P (C T)) ∧
          Tendsto (fun T : ℕ ↦ networkErrorProb M N μ_re (C T)) atTop (nhds 0) := by
  rfl

/-- Normalized active sum-rate $\sum_{(p, q) : \mathbf{M}[p, q] = 1} R_{p, q} / \log_2 \mathsf{P}$
(Section II, line 251). -/
noncomputable def normalizedSumRate (M : Matrix (Fin K) (Fin K) ℕ) (P : ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  ∑ p : Fin K, ∑ q ∈ Finset.univ.filter (fun q ↦ M p q = 1), R p q / Real.logb 2 P

/-- Definitional unfolding of `normalizedSumRate`. -/
lemma normalizedSumRate_def (M : Matrix (Fin K) (Fin K) ℕ) (P : ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) :
    normalizedSumRate M P R =
      ∑ p : Fin K, ∑ q ∈ Finset.univ.filter (fun q ↦ M p q = 1), R p q / Real.logb 2 P := by
  rfl

/-- **Section II (line 251)**: The operational sum degrees of freedom $\mathrm{Sum\text{-}DoF}$
of an $(\mathbf{M}, \mathbf{N})$-channel with fading component distribution `μ_re`:
$$\mathrm{Sum\text{-}DoF} \triangleq \varlimsup_{\mathsf{P} \to \infty}
  \sup_{\mathbf{R} \in \mathcal{C}(\mathsf{P})}
    \sum_{(p, q) : \mathbf{M}[p, q] = 1} \frac{R_{p, q}}{\log_2 \mathsf{P}}.$$ -/
noncomputable def sumDoF (M N : Matrix (Fin K) (Fin K) ℕ) (μ_re : Measure ℝ) : ℝ :=
  limsup (fun P : ℝ ↦ sSup (normalizedSumRate M P '' capacityRegion M N μ_re P)) atTop

/-- Definitional unfolding of `sumDoF`. -/
lemma sumDoF_def (M N : Matrix (Fin K) (Fin K) ℕ) (μ_re : Measure ℝ) :
    sumDoF M N μ_re =
      limsup (fun P : ℝ ↦ sSup (normalizedSumRate M P '' capacityRegion M N μ_re P)) atTop := by
  rfl

/-- The zero rate matrix belongs to `capacityRegion M N μ_re P` for every `0 ≤ P`. -/
theorem zero_mem_capacityRegion (M N : Matrix (Fin K) (Fin K) ℕ) (μ_re : Measure ℝ)
    [IsProbabilityMeasure μ_re] {P : ℝ} (hP : 0 ≤ P) :
    (0 : Matrix (Fin K) (Fin K) ℝ) ∈ capacityRegion M N μ_re P := by
  rw [mem_capacityRegion_iff]
  refine ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, ?_⟩
  have hcard1 (T : ℕ) (p q : Fin K) : msgCard M (0 : Matrix (Fin K) (Fin K) ℝ) T p q = 1 := by
    simp [msgCard_def]
  let C : ∀ T : ℕ, NetworkBlockCode K T M (msgCard M (0 : Matrix (Fin K) (Fin K) ℝ) T) :=
    fun T ↦
      { enc := fun _ _ _ ↦ 0
        enc_measurable := fun _ _ ↦ measurable_const
        dec := fun p q _ _ ↦ ⟨0, one_le_msgCard M 0 T p q⟩
        dec_measurable := fun _ _ ↦ measurable_const }
  refine ⟨C, fun T _ q ↦ ⟨fun t ↦ ?_, ?_⟩, ?_⟩
  · change Integrable (fun _ ↦ ‖(0 : ℂ)‖ ^ 2) _
    exact integrable_const _
  · simp [codeTxSignal, C, hP]
  · have herr0 : ∀ T : ℕ, networkErrorProb M N μ_re (C T) = 0 := fun T ↦ by
      rw [networkErrorProb_def]
      have hempty :
          {ω : ChannelSample K T (msgCard M 0 T) | networkErrorEvent M N (C T) ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, networkErrorEvent,
          not_exists, not_and]
        intro p q _ hne
        apply hne
        have h1 : msgCard M 0 T p q = 1 := hcard1 T p q
        exact Fin.ext (by
          have hlt : (ω.1 p q).1 < msgCard M 0 T p q := (ω.1 p q).2
          dsimp [C]; omega)
      rw [hempty, measureReal_empty]
    simp_rw [herr0]
    exact tendsto_const_nhds

end OperationalModel

end Papers.arxiv_2402_02189
