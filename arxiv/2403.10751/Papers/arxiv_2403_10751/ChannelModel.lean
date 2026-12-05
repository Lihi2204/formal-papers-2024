module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravan Kumar Ankireddy, Krishna Narayanan,
   Hyeji Kim, "LightCode: Light Analytical and Neural Codes for Channels with Feedback",
   arXiv:2403.10751 (v1), https://arxiv.org/abs/2403.10751v1, DOI:
   https://doi.org/10.1109/JSAC.2025.3531411. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FeedbackChannel.GaussianFeedback
public import PaperLib.InformationTheory.FeedbackChannel.PamConstellation
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# AWGN Feedback Channel System Model and Schalkwijk–Kailath Coding Scheme

Formalization of the AWGN feedback channel system model (Section II, `sysmodel.tex`, Eqs. (1)–(5))
and the classical Schalkwijk–Kailath (SK) linear feedback coding scheme (Section III-A,
`analytical.tex`, Eqs. (6)–(8) and Algorithm 1) from Ankireddy, Narayanan, and Kim, *LightCode:
Light Analytical and Neural Codes for Channels with Feedback* (`arXiv:2403.10751v1`).

## Main declarations

- **Binary message blocks and $2^K$-PAM modulation**: `bitsToPamIndex`,
  `bitsToPamIndex_symm_apply`, `bitsToPamIndex_apply_symm`, `pamMessageSymbol`,
  `pamMessageSymbol_def`, `avg_pamMessageSymbol_sq_eq_one`.
- **AWGN feedback channel system model**: `codingRate`, `codingRate_def`, `awgnNoiseMeasure`,
  `awgnNoiseMeasure_def`, `instIsProbabilityMeasureAwgnNoiseMeasure`, `NoisyAwgnFeedbackChannel`,
  `forwardRx`, `forwardRx_def`, `feedbackRx`, `feedbackRx_def`, `feedbackRx_sub_tx_eq_cumNoise`,
  `CausalNoiselessFeedbackCode`, `CausalNoiselessFeedbackCode.runNoiselessChannel`,
  `CausalNoiselessFeedbackCode.runNoiselessChannel_apply`,
  `CausalNoiselessFeedbackCode.runNoiselessChannel_eq_of_eq`,
  `CausalNoiselessFeedbackCode.tx`, `CausalNoiselessFeedbackCode.satisfiesSumPowerConstraint`,
  `CausalNoiselessFeedbackCode.blockErrorProb`.
- **Gaussian linear combination laws on `awgnNoiseMeasure`**: `gaussianReal_pi_linear`,
  `integrable_pi_linear_sq`, `integral_pi_linear_sq`.
- **Schalkwijk–Kailath (SK) $D$-round coding scheme**: `linearFeedbackVarLMMSE_nonneg`,
  `linearFeedbackVarMVUE_nonneg`, `skNoiseCoeff`, `skNoiseCoeff_def`, `skMvueNoiseCoeff`,
  `skMvueNoiseCoeff_def`, `skMvueEstimate`, `skMvueEstimate_def`, `skMvue_estimate_law`,
  `skMvue_error_prob_eq`, `skLmmseRoundEstimate`, `skLmmseRoundEstimate_def`, `skLmmseEstimate`,
  `skLmmseEstimate_def`, `skLmmseRescaledEstimate`, `skLmmseRescaledEstimate_def`, `skLmmseTx`,
  `skLmmseTx_def`, `skLmmseRx`, `skLmmseRx_def`, `skMvueRoundEstimate`, `skMvueRoundEstimate_def`,
  `skMvueTx`, `skMvueTx_def`, `skMvueRx`, `skMvueRx_def`, `skLmmseRxEst`, `skLmmseEncodeRound`,
  `skLmmseCode`, `skMvueRxEst`, `skMvueEncodeRound`, `skMvueCode`, `skLmmse_round_power_eq`,
  `skLmmse_sum_power_eq`, `skLmmse_satisfiesSumPowerConstraint`, `skMvueCode_blockErrorProb_eq`,
  `skLmmse_rescaled_error_prob_eq`, `skLmmse_rescaled_error_prob_lt_skMvue`, `canonicalSkProtocol`,
  `canonicalSkProtocol_rate`, `canonicalSkProtocol_power`, `canonicalNoisyChannel`.

## Source correspondence

- Section II (`sysmodel.tex`, Eqs. (1)–(5), Fig. 1): `codingRate`, `awgnNoiseMeasure`,
  `NoisyAwgnFeedbackChannel`, `forwardRx`, `feedbackRx`, `feedbackRx_sub_tx_eq_cumNoise`,
  `CausalNoiselessFeedbackCode`, `CausalNoiselessFeedbackCode.runNoiselessChannel`,
  `CausalNoiselessFeedbackCode.satisfiesSumPowerConstraint`.
- Section III-A (`analytical.tex`, Eq. (6)): `bitsToPamIndex`, `pamMessageSymbol`,
  `avg_pamMessageSymbol_sq_eq_one`.
- Section III-A (`analytical.tex`, Eqs. (7)–(8) & Algorithm 1): `skNoiseCoeff`, `skMvueNoiseCoeff`,
  `skLmmseCode`, `skMvueCode`, `skMvue_estimate_law`, `skMvue_error_prob_eq`,
  `skLmmse_round_power_eq`, `skLmmse_sum_power_eq`, `skLmmse_rescaled_error_prob_eq`,
  `skLmmse_rescaled_error_prob_lt_skMvue`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2403_10751

/-! ### Binary message blocks and 2^K-PAM constellation mapping -/

/-- Canonical bijection between `K`-bit binary message blocks `Fin K → Fin 2` and `2 ^ K`-ary
PAM constellation indices `Fin (2 ^ K)`. -/
def bitsToPamIndex : (K : ℕ) → (Fin K → Fin 2) ≃ Fin (2 ^ K)
  | 0 => Equiv.ofUnique (Fin 0 → Fin 2) (Fin 1)
  | K + 1 =>
    (Fin.succFunEquiv (Fin 2) K).trans
      ((Equiv.prodCongr (bitsToPamIndex K) (Equiv.refl (Fin 2))).trans finProdFinEquiv)

/-- Left inverse simplification for `bitsToPamIndex`. -/
theorem bitsToPamIndex_symm_apply (K : ℕ) (u : Fin K → Fin 2) :
    (bitsToPamIndex K).symm (bitsToPamIndex K u) = u :=
  (bitsToPamIndex K).symm_apply_apply u

/-- Right inverse simplification for `bitsToPamIndex`. -/
theorem bitsToPamIndex_apply_symm (K : ℕ) (m : Fin (2 ^ K)) :
    bitsToPamIndex K ((bitsToPamIndex K).symm m) = m :=
  (bitsToPamIndex K).apply_symm_apply m

/-- Real-valued unit-average-power `2 ^ K`-ary PAM constellation symbol associated to a `K`-bit
message vector `u : Fin K → Fin 2`. -/
noncomputable def pamMessageSymbol (K : ℕ) (u : Fin K → Fin 2) : ℝ :=
  InformationTheory.pamBinaryPoint K (bitsToPamIndex K u)

/-- Definitional unfolding of `pamMessageSymbol`. -/
theorem pamMessageSymbol_def (K : ℕ) (u : Fin K → Fin 2) :
    pamMessageSymbol K u = InformationTheory.pamBinaryPoint K (bitsToPamIndex K u) := rfl

/-- Uniform average transmit power of the `K`-bit PAM constellation mapping equals `1` for all
`1 ≤ K`. -/
theorem avg_pamMessageSymbol_sq_eq_one {K : ℕ} (hK : 1 ≤ K) :
    (∑ u : Fin K → Fin 2, pamMessageSymbol K u ^ 2) / 2 ^ K = 1 := by
  simp_rw [pamMessageSymbol_def]
  rw [Equiv.sum_comp (bitsToPamIndex K)
    (fun m : Fin (2 ^ K) ↦ InformationTheory.pamBinaryPoint K m ^ 2)]
  exact InformationTheory.avg_pamBinaryPoint_sq_eq_one hK

/-! ### AWGN feedback channel system model -/

/-- Overall coding rate `K / D` (in bits per real channel use) for transmitting `K` message bits
over `D` channel uses. -/
noncomputable def codingRate (K D : ℕ) : ℝ :=
  (K : ℝ) / D

/-- Definitional unfolding of `codingRate`. -/
theorem codingRate_def (K D : ℕ) :
    codingRate K D = (K : ℝ) / D := rfl

/-- Product i.i.d. AWGN noise measure `𝒩(0, vff)^⊗D` across `D` channel uses. -/
noncomputable def awgnNoiseMeasure (D : ℕ) (vff : ℝ≥0) : Measure (Fin D → ℝ) :=
  Measure.pi (fun _ : Fin D ↦ ProbabilityTheory.gaussianReal 0 vff)

/-- Definitional unfolding of `awgnNoiseMeasure`. -/
@[simp]
theorem awgnNoiseMeasure_def (D : ℕ) (vff : ℝ≥0) :
    awgnNoiseMeasure D vff =
      Measure.pi (fun _ : Fin D ↦ ProbabilityTheory.gaussianReal 0 vff) := rfl

instance instIsProbabilityMeasureAwgnNoiseMeasure (D : ℕ) (vff : ℝ≥0) :
    IsProbabilityMeasure (awgnNoiseMeasure D vff) := by
  rw [awgnNoiseMeasure_def]
  infer_instance

/-- Two-way AWGN channel with passive noisy feedback parameterized by forward noise variance
`vff > 0` and feedback noise variance `vfb ≥ 0`. -/
@[ext]
structure NoisyAwgnFeedbackChannel where
  /-- Forward AWGN noise variance `σ_ff^2`. -/
  vff : ℝ≥0
  /-- Feedback AWGN noise variance `σ_fb^2`. -/
  vfb : ℝ≥0
  /-- Strict positivity of the forward channel noise variance. -/
  hvff : 0 < vff

/-- Forward AWGN channel transition `y = x + n`. -/
def forwardRx (x n : ℝ) : ℝ :=
  x + n

/-- Definitional unfolding of `forwardRx`. -/
theorem forwardRx_def (x n : ℝ) :
    forwardRx x n = x + n := rfl

/-- Passive feedback AWGN channel transition `ỹ = y + ñ`. -/
def feedbackRx (y ntilde : ℝ) : ℝ :=
  y + ntilde

/-- Definitional unfolding of `feedbackRx`. -/
theorem feedbackRx_def (y ntilde : ℝ) :
    feedbackRx y ntilde = y + ntilde := rfl

/-- Exact recovery of cumulative forward and feedback noise `n + ñ` by subtracting the
transmitted symbol `x` from the passive feedback observation `ỹ`. -/
theorem feedbackRx_sub_tx_eq_cumNoise (x n ntilde : ℝ) :
    feedbackRx (forwardRx x n) ntilde - x = n + ntilde := by
  rw [feedbackRx_def, forwardRx_def]
  ring

/-- Causal symbol-by-symbol feedback coding scheme transmitting `K` message bits over `D` rounds
with noiseless feedback (`ỹ_j = y_j`). -/
structure CausalNoiselessFeedbackCode (K D : ℕ) where
  /-- Per-round real encoder mapping round index `i`, message index `m`, and channel output
  sequence `y` to transmitted symbol `x_i`. -/
  encodeRound : Fin D → Fin (2 ^ K) → (Fin D → ℝ) → ℝ
  /-- Causality: round `i` depends only on channel outputs `y j` from strictly earlier rounds
  `j.val < i.val`. -/
  causal : ∀ i m y y', (∀ j : Fin D, j.val < i.val → y j = y' j) →
    encodeRound i m y = encodeRound i m y'
  /-- Terminal decoder mapping all `D` received symbols to a decoded message index in
  `Fin (2 ^ K)`. -/
  decode : (Fin D → ℝ) → Fin (2 ^ K)

/-- Inductive `k`-round prefix of the noiseless-feedback channel output trajectory. -/
def CausalNoiselessFeedbackCode.runNoiselessPrefix {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    ℕ → Fin D → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => fun j ↦
      if _h : j.val = k then
        code.encodeRound j m (code.runNoiselessPrefix m ω k) + ω j
      else
        code.runNoiselessPrefix m ω k j

private lemma runNoiselessPrefix_eq_of_lt {K D : ℕ} (code : CausalNoiselessFeedbackCode K D)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) (j : Fin D) :
    ∀ k : ℕ, j.val < k →
      code.runNoiselessPrefix m ω k j =
        code.encodeRound j m (code.runNoiselessPrefix m ω j.val) + ω j
  | 0, h => False.elim (Nat.not_lt_zero _ h)
  | k + 1, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · have hne : j.val ≠ k := Nat.ne_of_lt hlt
        simp only [CausalNoiselessFeedbackCode.runNoiselessPrefix, hne, ↓reduceDIte]
        exact runNoiselessPrefix_eq_of_lt code m ω j k hlt
      · simp only [CausalNoiselessFeedbackCode.runNoiselessPrefix, heq, ↓reduceDIte]

/-- Inductively generated channel output trajectory `y : Fin D → ℝ` satisfying
`y i = code.encodeRound i m y + ω i` for every round `i : Fin D`. -/
def CausalNoiselessFeedbackCode.runNoiselessChannel {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) : Fin D → ℝ :=
  code.runNoiselessPrefix m ω D

/-- Definitional unfolding of `CausalNoiselessFeedbackCode.runNoiselessChannel`. -/
theorem CausalNoiselessFeedbackCode.runNoiselessChannel_def {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    code.runNoiselessChannel m ω = code.runNoiselessPrefix m ω D := rfl

/-- Fixed-point channel transition equation `y i = code.encodeRound i m y + ω i` for
`CausalNoiselessFeedbackCode.runNoiselessChannel`. -/
theorem CausalNoiselessFeedbackCode.runNoiselessChannel_apply {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) (i : Fin D) :
    code.runNoiselessChannel m ω i =
      code.encodeRound i m (code.runNoiselessChannel m ω) + ω i := by
  rw [CausalNoiselessFeedbackCode.runNoiselessChannel_def,
    runNoiselessPrefix_eq_of_lt code m ω i D i.isLt]
  congr 1
  refine code.causal i m (code.runNoiselessPrefix m ω i.val)
    (code.runNoiselessPrefix m ω D) fun j hj ↦ ?_
  rw [runNoiselessPrefix_eq_of_lt code m ω j i.val hj,
    runNoiselessPrefix_eq_of_lt code m ω j D j.isLt]

/-- Uniqueness of the causal channel output trajectory satisfying
`y i = code.encodeRound i m y + ω i` for all `i : Fin D`. -/
theorem CausalNoiselessFeedbackCode.runNoiselessChannel_eq_of_eq {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (m : Fin (2 ^ K)) (ω y : Fin D → ℝ)
    (hy : ∀ i : Fin D, y i = code.encodeRound i m y + ω i) :
    code.runNoiselessChannel m ω = y := by
  ext i
  obtain ⟨k, hk⟩ : ∃ k : ℕ, i.val = k := ⟨i.val, rfl⟩
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    subst hk
    rw [code.runNoiselessChannel_apply, hy i]
    congr 1
    refine code.causal i m (code.runNoiselessChannel m ω) y fun j hj ↦ ih j.val hj j rfl

/-- Transmitted symbol `x_i(m, ω)` at round `i : Fin D` under noiseless feedback. -/
def CausalNoiselessFeedbackCode.tx {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (i : Fin D) (m : Fin (2 ^ K))
    (ω : Fin D → ℝ) : ℝ :=
  code.encodeRound i m (code.runNoiselessChannel m ω)

/-- Definitional unfolding of `CausalNoiselessFeedbackCode.tx`. -/
theorem CausalNoiselessFeedbackCode.tx_def {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (i : Fin D) (m : Fin (2 ^ K))
    (ω : Fin D → ℝ) :
    code.tx i m ω = code.encodeRound i m (code.runNoiselessChannel m ω) := rfl

/-- Sum power constraint `∑_{i=0}^{D-1} E[x_i^2] ≤ D * P` (with finite per-round second moments)
averaged uniformly over all `2 ^ K` messages and over `awgnNoiseMeasure D vff`. -/
noncomputable def CausalNoiselessFeedbackCode.satisfiesSumPowerConstraint {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (vff : ℝ≥0) (P : ℝ) : Prop :=
  (∀ (i : Fin D) (m : Fin (2 ^ K)),
    Integrable (fun ω ↦ (code.tx i m ω) ^ 2) (awgnNoiseMeasure D vff)) ∧
    (∑ i : Fin D, (∑ m : Fin (2 ^ K),
      ∫ ω, (code.tx i m ω) ^ 2 ∂awgnNoiseMeasure D vff) / 2 ^ K) ≤ D * P

/-- Definitional unfolding of `CausalNoiselessFeedbackCode.satisfiesSumPowerConstraint`. -/
theorem CausalNoiselessFeedbackCode.satisfiesSumPowerConstraint_def {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (vff : ℝ≥0) (P : ℝ) :
    code.satisfiesSumPowerConstraint vff P ↔
      (∀ (i : Fin D) (m : Fin (2 ^ K)),
        Integrable (fun ω ↦ (code.tx i m ω) ^ 2) (awgnNoiseMeasure D vff)) ∧
        (∑ i : Fin D, (∑ m : Fin (2 ^ K),
          ∫ ω, (code.tx i m ω) ^ 2 ∂awgnNoiseMeasure D vff) / 2 ^ K) ≤ D * P :=
  Iff.rfl

/-- Average block error probability `(1 / 2^K) ∑_m P(decode(y(m, ω)) ≠ m)` under
`awgnNoiseMeasure D vff`. -/
noncomputable def CausalNoiselessFeedbackCode.blockErrorProb {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (vff : ℝ≥0) : ℝ :=
  (∑ m : Fin (2 ^ K),
    (awgnNoiseMeasure D vff).real {ω | code.decode (code.runNoiselessChannel m ω) ≠ m}) / 2 ^ K

/-- Definitional unfolding of `CausalNoiselessFeedbackCode.blockErrorProb`. -/
theorem CausalNoiselessFeedbackCode.blockErrorProb_def {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (vff : ℝ≥0) :
    code.blockErrorProb vff =
      (∑ m : Fin (2 ^ K),
        (awgnNoiseMeasure D vff).real {ω | code.decode (code.runNoiselessChannel m ω) ≠ m}) /
        2 ^ K :=
  rfl

/-! ### Gaussian linear combination pushforward and second moment on `awgnNoiseMeasure` -/

private lemma measurable_pi_linear (n : ℕ) (μ : ℝ) (c : Fin n → ℝ) :
    Measurable (fun ω : Fin n → ℝ ↦ μ + ∑ i : Fin n, c i * ω i) :=
  measurable_const.add
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))

/-- Pushforward law of an affine linear combination `μ + ∑ i, c i * ω i` under
`awgnNoiseMeasure n v` is `gaussianReal μ ((∑ i, c i ^ 2) * v)`. -/
theorem gaussianReal_pi_linear (n : ℕ) (v : ℝ≥0) (μ : ℝ) (c : Fin n → ℝ) :
    (awgnNoiseMeasure n v).map (fun ω ↦ μ + ∑ i : Fin n, c i * ω i) =
      ProbabilityTheory.gaussianReal μ
        (NNReal.mk ((∑ i : Fin n, c i ^ 2) * v)
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) v.coe_nonneg)) := by
  induction n generalizing μ with
  | zero =>
    have hfun : (fun ω : Fin 0 → ℝ ↦ μ + ∑ i : Fin 0, c i * ω i) = fun _ ↦ μ := by
      ext ω
      simp
    have hzero : NNReal.mk ((∑ i : Fin 0, c i ^ 2) * v)
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) v.coe_nonneg) = 0 := by
      ext
      simp
    rw [hfun, hzero, ProbabilityTheory.gaussianReal_zero_var, Measure.map_const,
      measure_univ, one_smul]
  | succ n ih =>
    let μ_fac : Fin (n + 1) → Measure ℝ := fun _ ↦ ProbabilityTheory.gaussianReal 0 v
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove μ_fac (Fin.last n)).symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
    have hpi : awgnNoiseMeasure (n + 1) v =
        ((ProbabilityTheory.gaussianReal 0 v).prod (awgnNoiseMeasure n v)).map e :=
      hmp.map_eq.symm
    have hcomp : ((fun ω : Fin (n + 1) → ℝ ↦ μ + ∑ i : Fin (n + 1), c i * ω i) ∘ e) =
        fun p : ℝ × (Fin n → ℝ) ↦
          (0 + c (Fin.last n) * p.1) + (μ + ∑ i : Fin n, c i.castSucc * p.2 i) := by
      ext ⟨x, ω'⟩
      change μ + ∑ i : Fin (n + 1),
        c i * Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last n) x ω' i = _
      simp only [Fin.sum_univ_castSucc, Fin.insertNth_apply_same, ← Fin.succAbove_last,
        Fin.insertNth_apply_succAbove]
      ring
    have hmeas2 : Measurable (fun ω' : Fin n → ℝ ↦ μ + ∑ i : Fin n, c i.castSucc * ω' i) :=
      measurable_pi_linear n μ (fun i ↦ c i.castSucc)
    have hconv : ((ProbabilityTheory.gaussianReal 0 v).prod (awgnNoiseMeasure n v)).map
        (fun p : ℝ × (Fin n → ℝ) ↦
          (0 + c (Fin.last n) * p.1) + (μ + ∑ i : Fin n, c i.castSucc * p.2 i)) =
        ((ProbabilityTheory.gaussianReal 0 v).map (fun x : ℝ ↦ 0 + c (Fin.last n) * x)) ∗
          ((awgnNoiseMeasure n v).map (fun ω' : Fin n → ℝ ↦
            μ + ∑ i : Fin n, c i.castSucc * ω' i)) := by
      rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) hmeas2,
        Measure.map_map (by fun_prop) ((by fun_prop : Measurable _).prodMap hmeas2)]
      rfl
    have hmeas1 : Measurable (fun ω : Fin (n + 1) → ℝ ↦ μ + ∑ i : Fin (n + 1), c i * ω i) :=
      measurable_pi_linear (n + 1) μ c
    rw [hpi, Measure.map_map hmeas1 e.measurable, hcomp, hconv,
      TauCeti.Probability.gaussianReal_map_const_add_const_mul, ih μ (fun i ↦ c i.castSucc),
      ProbabilityTheory.gaussianReal_conv_gaussianReal]
    congr 1
    · ring
    · ext
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Fin.sum_univ_castSucc]
      ring

/-- Square-integrability of an affine linear combination `μ + ∑ i, c i * ω i` under
`awgnNoiseMeasure n v`. -/
theorem integrable_pi_linear_sq (n : ℕ) (v : ℝ≥0) (μ : ℝ) (c : Fin n → ℝ) :
    Integrable (fun ω ↦ (μ + ∑ i : Fin n, c i * ω i) ^ 2) (awgnNoiseMeasure n v) := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2)
      ((awgnNoiseMeasure n v).map (fun ω ↦ μ + ∑ i : Fin n, c i * ω i)) := by
    rw [gaussianReal_pi_linear]
    exact (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  exact hsq.comp_measurable (measurable_pi_linear n μ c)

/-- Exact second moment of an affine linear combination `μ + ∑ i, c i * ω i` under
`awgnNoiseMeasure n v`. -/
theorem integral_pi_linear_sq (n : ℕ) (v : ℝ≥0) (μ : ℝ) (c : Fin n → ℝ) :
    ∫ ω, (μ + ∑ i : Fin n, c i * ω i) ^ 2 ∂awgnNoiseMeasure n v =
      (∑ i : Fin n, c i ^ 2) * v + μ ^ 2 := by
  have hmap : ∫ ω, (μ + ∑ i : Fin n, c i * ω i) ^ 2 ∂awgnNoiseMeasure n v =
      ∫ x : ℝ, x ^ 2 ∂((awgnNoiseMeasure n v).map (fun ω ↦ μ + ∑ i : Fin n, c i * ω i)) := by
    rw [integral_map (measurable_pi_linear n μ c).aemeasurable (by fun_prop)]
  rw [hmap, gaussianReal_pi_linear, TauCeti.Probability.integral_sq_gaussianReal]
  rfl

/-! ### Schalkwijk–Kailath (SK) D-round coding scheme -/

/-- Nonnegativity of `InformationTheory.linearFeedbackVarLMMSE S r` for `0 < S`. -/
theorem linearFeedbackVarLMMSE_nonneg {S : ℝ} (hS : 0 < S) (r : ℕ) :
    0 ≤ InformationTheory.linearFeedbackVarLMMSE S r := by
  rw [InformationTheory.linearFeedbackVarLMMSE_eq]
  positivity

/-- Nonnegativity of `InformationTheory.linearFeedbackVarMVUE S r` for `0 < S`. -/
theorem linearFeedbackVarMVUE_nonneg {S : ℝ} (hS : 0 < S) (r : ℕ) :
    0 ≤ InformationTheory.linearFeedbackVarMVUE S r := by
  cases r with
  | zero =>
    rw [InformationTheory.linearFeedbackVarMVUE_zero]
    exact zero_le_one
  | succ r =>
    rw [InformationTheory.linearFeedbackVarMVUE_eq_succ]
    positivity

/-- Closed-form coefficient of round-`j` channel noise in the `r`-th round LMMSE estimate. -/
noncomputable def skNoiseCoeff (P vff : ℝ) (r j : ℕ) : ℝ :=
  if r < j then 0
  else if j = 0 then (√P / (P + vff)) * (1 + P / vff)⁻¹ ^ r
  else -(√P / (P + vff) * √(InformationTheory.linearFeedbackVarLMMSE (P / vff) j) *
    (1 + P / vff)⁻¹ ^ (r - j))

/-- Definitional unfolding of `skNoiseCoeff`. -/
theorem skNoiseCoeff_def (P vff : ℝ) (r j : ℕ) :
    skNoiseCoeff P vff r j =
      if r < j then 0
      else if j = 0 then (√P / (P + vff)) * (1 + P / vff)⁻¹ ^ r
      else -(√P / (P + vff) * √(InformationTheory.linearFeedbackVarLMMSE (P / vff) j) *
        (1 + P / vff)⁻¹ ^ (r - j)) := rfl

/-- Closed-form coefficient of round-`j` channel noise in the `r`-th round MVUE-initialized
estimate. -/
noncomputable def skMvueNoiseCoeff (P vff : ℝ) (r j : ℕ) : ℝ :=
  if r < j then 0
  else if j = 0 then (1 / √P) * (1 + P / vff)⁻¹ ^ r
  else -(√P / (P + vff) * √(InformationTheory.linearFeedbackVarMVUE (P / vff) j) *
    (1 + P / vff)⁻¹ ^ (r - j))

/-- Definitional unfolding of `skMvueNoiseCoeff`. -/
theorem skMvueNoiseCoeff_def (P vff : ℝ) (r j : ℕ) :
    skMvueNoiseCoeff P vff r j =
      if r < j then 0
      else if j = 0 then (1 / √P) * (1 + P / vff)⁻¹ ^ r
      else -(√P / (P + vff) * √(InformationTheory.linearFeedbackVarMVUE (P / vff) j) *
        (1 + P / vff)⁻¹ ^ (r - j)) := rfl

private lemma skNoiseCoeff_zero_apply (P vff : ℝ) (j : ℕ) :
    skNoiseCoeff P vff 0 j = if j = 0 then √P / (P + vff) else 0 := by
  cases j with
  | zero => simp [skNoiseCoeff]
  | succ j => simp [skNoiseCoeff]

private lemma skMvueNoiseCoeff_zero_apply (P vff : ℝ) (j : ℕ) :
    skMvueNoiseCoeff P vff 0 j = if j = 0 then 1 / √P else 0 := by
  cases j with
  | zero => simp [skMvueNoiseCoeff]
  | succ j => simp [skMvueNoiseCoeff]

private lemma skNoiseCoeff_succ_apply (P vff : ℝ) (r j : ℕ) :
    skNoiseCoeff P vff (r + 1) j =
      (1 + P / vff)⁻¹ * skNoiseCoeff P vff r j -
        if j = r + 1 then
          √P / (P + vff) * √(InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1))
        else 0 := by
  rcases lt_trichotomy j (r + 1) with hlt | rfl | hgt
  · have hjle : ¬ r < j := by omega
    have hjne : j ≠ r + 1 := by omega
    have hsub : r + 1 - j = (r - j) + 1 := by omega
    simp only [skNoiseCoeff, Nat.not_lt.mpr hlt.le, ↓reduceIte, hjle, hjne, sub_zero]
    split_ifs
    · rw [pow_succ']
      ring
    · rw [hsub, pow_succ']
      ring
  · have hlt : r < r + 1 := Nat.lt_succ_self r
    simp [skNoiseCoeff, hlt]
  · have hlt1 : r + 1 < j := hgt
    have hlt2 : r < j := Nat.lt_trans (Nat.lt_succ_self r) hgt
    have hjne : j ≠ r + 1 := Nat.ne_of_gt hgt
    simp [skNoiseCoeff, hlt1, hlt2, hjne]

private lemma skMvueNoiseCoeff_succ_apply (P vff : ℝ) (r j : ℕ) :
    skMvueNoiseCoeff P vff (r + 1) j =
      (1 + P / vff)⁻¹ * skMvueNoiseCoeff P vff r j -
        if j = r + 1 then
          √P / (P + vff) * √(InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1))
        else 0 := by
  rcases lt_trichotomy j (r + 1) with hlt | rfl | hgt
  · have hjle : ¬ r < j := by omega
    have hjne : j ≠ r + 1 := by omega
    have hsub : r + 1 - j = (r - j) + 1 := by omega
    simp only [skMvueNoiseCoeff, Nat.not_lt.mpr hlt.le, ↓reduceIte, hjle, hjne, sub_zero]
    split_ifs
    · rw [pow_succ']
      ring
    · rw [hsub, pow_succ']
      ring
  · have hlt : r < r + 1 := Nat.lt_succ_self r
    simp [skMvueNoiseCoeff, hlt]
  · have hlt1 : r + 1 < j := hgt
    have hlt2 : r < j := Nat.lt_trans (Nat.lt_succ_self r) hgt
    have hjne : j ≠ r + 1 := Nat.ne_of_gt hgt
    simp [skMvueNoiseCoeff, hlt1, hlt2, hjne]

private lemma skNoiseCoeff_succ_sq (P vff : ℝ) (r j : ℕ) :
    skNoiseCoeff P vff (r + 1) j ^ 2 =
      (1 + P / vff)⁻¹ ^ 2 * skNoiseCoeff P vff r j ^ 2 +
        if j = r + 1 then
          (√P / (P + vff) * √(InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1))) ^ 2
        else 0 := by
  rw [skNoiseCoeff_succ_apply]
  by_cases hj : j = r + 1
  · subst hj
    have h0 : skNoiseCoeff P vff r (r + 1) = 0 := by simp [skNoiseCoeff]
    simp [h0]
  · simp [hj, mul_pow]

private lemma skMvueNoiseCoeff_succ_sq (P vff : ℝ) (r j : ℕ) :
    skMvueNoiseCoeff P vff (r + 1) j ^ 2 =
      (1 + P / vff)⁻¹ ^ 2 * skMvueNoiseCoeff P vff r j ^ 2 +
        if j = r + 1 then
          (√P / (P + vff) * √(InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1))) ^ 2
        else 0 := by
  rw [skMvueNoiseCoeff_succ_apply]
  by_cases hj : j = r + 1
  · subst hj
    have h0 : skMvueNoiseCoeff P vff r (r + 1) = 0 := by simp [skMvueNoiseCoeff]
    simp [h0]
  · simp [hj, mul_pow]

private lemma sum_skNoiseCoeff_sq_mul {D : ℕ} {P vff : ℝ} (hP : 0 < P) (hvff : 0 < vff) :
    ∀ r : ℕ, r < D →
      (∑ j : Fin D, skNoiseCoeff P vff r j.val ^ 2) * vff =
        (1 + P / vff)⁻¹ ^ (r + 1) - (1 + P / vff)⁻¹ ^ (2 * (r + 1))
  | 0, h0 => by
    have hsum : ∑ j : Fin D, skNoiseCoeff P vff 0 j.val ^ 2 = (√P / (P + vff)) ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, h0⟩]
      · simp [skNoiseCoeff]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [skNoiseCoeff_zero_apply, hj0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum, zero_add, pow_one, mul_one, div_pow, Real.sq_sqrt hP.le]
    have hden1 : P + vff ≠ 0 := by positivity
    have hden2 : 1 + P / vff ≠ 0 := by positivity
    field_simp
    ring
  | r + 1, hr1 => by
    have hr : r < D := Nat.lt_of_succ_lt hr1
    have ih := sum_skNoiseCoeff_sq_mul hP hvff r hr
    have hstep : ∑ j : Fin D, skNoiseCoeff P vff (r + 1) j.val ^ 2 =
        (1 + P / vff)⁻¹ ^ 2 * (∑ j : Fin D, skNoiseCoeff P vff r j.val ^ 2) +
          (√P / (P + vff) * √(InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1))) ^ 2 := by
      simp_rw [skNoiseCoeff_succ_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single ⟨r + 1, hr1⟩]
      · simp
      · intro j _ hj
        have hjne : j.val ≠ r + 1 := fun h ↦ hj (Fin.ext h)
        simp [hjne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hvar_nonneg : 0 ≤ InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1) :=
      linearFeedbackVarLMMSE_nonneg (div_pos hP hvff) (r + 1)
    rw [hstep, add_mul, mul_assoc ((1 + P / vff)⁻¹ ^ 2), ih, mul_pow, div_pow,
      Real.sq_sqrt hP.le, Real.sq_sqrt hvar_nonneg,
      InformationTheory.linearFeedbackVarLMMSE_eq]
    set u : ℝ := (1 + P / vff)⁻¹
    have hu : u = vff / (P + vff) := by
      dsimp only [u]
      have h1 : P + vff ≠ 0 := by positivity
      have h2 : 1 + P / vff ≠ 0 := by positivity
      field_simp
      ring
    have hcoeff : P / (P + vff) ^ 2 * vff = u * (1 - u) := by
      rw [hu]
      have h1 : P + vff ≠ 0 := by positivity
      field_simp
      ring
    rw [mul_assoc (P / (P + vff) ^ 2), mul_comm (u ^ (r + 1)) vff, ← mul_assoc, hcoeff]
    have hexp1 : 2 * (r + 1) = (r + 1) + (r + 1) := by ring
    have hexp2 : r + 1 + 1 = r + 2 := by ring
    have hexp3 : 2 * (r + 2) = (r + 2) + (r + 2) := by ring
    rw [hexp1, hexp2, hexp3, pow_add u (r + 1) (r + 1)]
    ring

/-- Weighted sum of squared MVUE-initialized SK noise coefficients equals
`linearFeedbackVarMVUE (P / vff) (r + 1)` for every round `r < D`. -/
theorem sum_skMvueNoiseCoeff_sq_mul {D : ℕ} {P vff : ℝ} (hP : 0 < P) (hvff : 0 < vff) :
    ∀ r : ℕ, r < D →
      (∑ j : Fin D, skMvueNoiseCoeff P vff r j.val ^ 2) * vff =
        InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1)
  | 0, h0 => by
    have hsum : ∑ j : Fin D, skMvueNoiseCoeff P vff 0 j.val ^ 2 = (1 / √P) ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, h0⟩]
      · simp [skMvueNoiseCoeff]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [skMvueNoiseCoeff_zero_apply, hj0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum, zero_add, div_pow, one_pow, Real.sq_sqrt hP.le,
      InformationTheory.linearFeedbackVarMVUE_one, inv_div]
    ring
  | r + 1, hr1 => by
    have hr : r < D := Nat.lt_of_succ_lt hr1
    have ih := sum_skMvueNoiseCoeff_sq_mul hP hvff r hr
    have hstep : ∑ j : Fin D, skMvueNoiseCoeff P vff (r + 1) j.val ^ 2 =
        (1 + P / vff)⁻¹ ^ 2 * (∑ j : Fin D, skMvueNoiseCoeff P vff r j.val ^ 2) +
          (√P / (P + vff) *
            √(InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1))) ^ 2 := by
      simp_rw [skMvueNoiseCoeff_succ_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single ⟨r + 1, hr1⟩]
      · simp
      · intro j _ hj
        have hjne : j.val ≠ r + 1 := fun h ↦ hj (Fin.ext h)
        simp [hjne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hvar_nonneg : 0 ≤ InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1) :=
      linearFeedbackVarMVUE_nonneg (div_pos hP hvff) (r + 1)
    rw [hstep, add_mul, mul_assoc ((1 + P / vff)⁻¹ ^ 2), ih, mul_pow, div_pow,
      Real.sq_sqrt hP.le, Real.sq_sqrt hvar_nonneg,
      InformationTheory.linearFeedbackVarMVUE_succ_succ]
    have hden1 : P + vff ≠ 0 := by positivity
    have hden2 : 1 + P / vff ≠ 0 := by positivity
    field_simp
    ring

/-- Concrete `D`-round MVUE-initialized Schalkwijk–Kailath receiver estimate of the PAM message
symbol as a function of `(m, ω)`. -/
noncomputable def skMvueEstimate {K : ℕ} (P vff : ℝ) (D : ℕ)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) : ℝ :=
  InformationTheory.pamBinaryPoint K m +
    ∑ j : Fin D, skMvueNoiseCoeff P vff (D - 1) j.val * ω j

/-- Definitional unfolding of `skMvueEstimate`. -/
theorem skMvueEstimate_def {K : ℕ} (P vff : ℝ) (D : ℕ)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    skMvueEstimate P vff D m ω =
      InformationTheory.pamBinaryPoint K m +
        ∑ j : Fin D, skMvueNoiseCoeff P vff (D - 1) j.val * ω j := rfl

/-- Exact Gaussian pushforward law of the MVUE-initialized `D`-round SK estimate under
`awgnNoiseMeasure D vff`. -/
theorem skMvue_estimate_law {K D : ℕ} (hD : 1 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (m : Fin (2 ^ K)) :
    (awgnNoiseMeasure D vff).map (fun ω ↦ skMvueEstimate P vff D m ω) =
      ProbabilityTheory.gaussianReal (InformationTheory.pamBinaryPoint K m)
        (NNReal.mk (InformationTheory.linearFeedbackVarMVUE (P / vff) D)
          (linearFeedbackVarMVUE_nonneg (div_pos hP hvff) D)) := by
  simp_rw [skMvueEstimate_def]
  rw [gaussianReal_pi_linear]
  congr 1
  ext
  simp only [NNReal.coe_mk]
  have hr : D - 1 < D := Nat.sub_lt hD zero_lt_one
  have hsum := sum_skMvueNoiseCoeff_sq_mul hP (NNReal.coe_pos.mpr hvff) (D - 1) hr
  rwa [Nat.sub_add_cancel hD] at hsum

/-- Exact average block error probability of MVUE-initialized `D`-round SK with nearest-neighbor
`2 ^ K`-PAM decoding. -/
theorem skMvue_error_prob_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 1 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (∑ m : Fin (2 ^ K),
        (awgnNoiseMeasure D vff).real
          {ω | InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
            (skMvueEstimate P vff D m ω) ≠ m}) / 2 ^ K =
      2 * (1 - (2 : ℝ)⁻¹ ^ K) *
        ProbabilityTheory.gaussianQ
          (√(3 * (P / vff) * (1 + P / vff) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1))) := by
  set S : ℝ := P / vff
  have hS : 0 < S := div_pos hP (NNReal.coe_pos.mpr hvff)
  set v : ℝ≥0 :=
    NNReal.mk (InformationTheory.linearFeedbackVarMVUE S D) (linearFeedbackVarMVUE_nonneg hS D)
  have hv_pos : 0 < v := by
    rw [← NNReal.coe_pos]
    change 0 < InformationTheory.linearFeedbackVarMVUE S D
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hD
    rw [InformationTheory.linearFeedbackVarMVUE_eq_succ]
    positivity
  have hterm : ∀ m : Fin (2 ^ K),
      (awgnNoiseMeasure D vff).real
        {ω | InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
          (skMvueEstimate P vff D m ω) ≠ m} =
        (ProbabilityTheory.gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
          {y | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ m} := by
    intro m
    have hmeas_est : Measurable (fun ω : Fin D → ℝ ↦ skMvueEstimate P vff D m ω) := by
      simp_rw [skMvueEstimate_def]
      exact measurable_pi_linear D (InformationTheory.pamBinaryPoint K m)
        (fun j ↦ skMvueNoiseCoeff P vff (D - 1) j.val)
    rw [← skMvue_estimate_law hD hP hvff m,
      MeasureTheory.map_measureReal_apply hmeas_est
        (InformationTheory.measurableSet_pamNearestIndex_ne (by positivity) m)]
    rfl
  simp_rw [hterm]
  rw [InformationTheory.pamBinarySymbolErrProb_eq_gaussianQ hK hv_pos]
  congr 2
  rw [InformationTheory.pamScale_def, InformationTheory.pamSpacing_def]
  have hv_val : (v : ℝ) = (S * (1 + S) ^ (D - 1))⁻¹ := by
    change InformationTheory.linearFeedbackVarMVUE S D = (S * (1 + S) ^ (D - 1))⁻¹
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hD
    simp [InformationTheory.linearFeedbackVarMVUE_eq_succ]
  have hpow : (((2 ^ K : ℕ) : ℝ) ^ 2 - 1) = (2 : ℝ) ^ (2 * K) - 1 := by
    push_cast
    rw [← pow_mul, mul_comm K 2]
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * K) - 1 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * K) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [hv_val, hpow, Real.sqrt_inv, div_inv_eq_mul, ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Closed-form `r`-th round LMMSE receiver estimate of the PAM message symbol. -/
noncomputable def skLmmseRoundEstimate {K : ℕ} (P vff : ℝ) (D r : ℕ)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) : ℝ :=
  (1 - (1 + P / vff)⁻¹ ^ (r + 1)) * InformationTheory.pamBinaryPoint K m +
    ∑ j : Fin D, skNoiseCoeff P vff r j.val * ω j

/-- Definitional unfolding of `skLmmseRoundEstimate`. -/
theorem skLmmseRoundEstimate_def {K : ℕ} (P vff : ℝ) (D r : ℕ)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    skLmmseRoundEstimate P vff D r m ω =
      (1 - (1 + P / vff)⁻¹ ^ (r + 1)) * InformationTheory.pamBinaryPoint K m +
        ∑ j : Fin D, skNoiseCoeff P vff r j.val * ω j := rfl

/-- Closed-form `D`-round LMMSE receiver estimate of the PAM message symbol. -/
noncomputable def skLmmseEstimate {K : ℕ} (P vff : ℝ) (D : ℕ)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) : ℝ :=
  skLmmseRoundEstimate P vff D (D - 1) m ω

/-- Definitional unfolding of `skLmmseEstimate`. -/
theorem skLmmseEstimate_def {K : ℕ} (P vff : ℝ) (D : ℕ)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    skLmmseEstimate P vff D m ω = skLmmseRoundEstimate P vff D (D - 1) m ω := rfl

/-- Unbiased rescaled `D`-round LMMSE receiver estimate of the PAM message symbol. -/
noncomputable def skLmmseRescaledEstimate {K : ℕ} (P vff : ℝ) (D : ℕ)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) : ℝ :=
  skLmmseEstimate P vff D m ω / (1 - (1 + P / vff)⁻¹ ^ D)

/-- Definitional unfolding of `skLmmseRescaledEstimate`. -/
theorem skLmmseRescaledEstimate_def {K : ℕ} (P vff : ℝ) (D : ℕ)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    skLmmseRescaledEstimate P vff D m ω =
      skLmmseEstimate P vff D m ω / (1 - (1 + P / vff)⁻¹ ^ D) := rfl

/-- Closed-form round-`i` transmitted symbol of the all-LMMSE SK scheme. -/
noncomputable def skLmmseTx {K : ℕ} (P vff : ℝ) (D : ℕ)
    (i : Fin D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) : ℝ :=
  if _h : i.val = 0 then √P * InformationTheory.pamBinaryPoint K m
  else
    let r := i.val - 1
    (√P / √(InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1))) *
      (skLmmseRoundEstimate P vff D r m ω - InformationTheory.pamBinaryPoint K m)

/-- Definitional unfolding of `skLmmseTx`. -/
theorem skLmmseTx_def {K : ℕ} (P vff : ℝ) (D : ℕ)
    (i : Fin D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    skLmmseTx P vff D i m ω =
      if _h : i.val = 0 then √P * InformationTheory.pamBinaryPoint K m
      else
        let r := i.val - 1
        (√P / √(InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1))) *
          (skLmmseRoundEstimate P vff D r m ω - InformationTheory.pamBinaryPoint K m) := rfl

/-- Closed-form round-`i` received symbol of the all-LMMSE SK scheme. -/
noncomputable def skLmmseRx {K : ℕ} (P vff : ℝ) (D : ℕ)
    (i : Fin D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) : ℝ :=
  skLmmseTx P vff D i m ω + ω i

/-- Definitional unfolding of `skLmmseRx`. -/
theorem skLmmseRx_def {K : ℕ} (P vff : ℝ) (D : ℕ)
    (i : Fin D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    skLmmseRx P vff D i m ω = skLmmseTx P vff D i m ω + ω i := rfl

/-- Closed-form `r`-th round MVUE-initialized SK receiver estimate of the PAM message symbol. -/
noncomputable def skMvueRoundEstimate {K : ℕ} (P vff : ℝ) (D r : ℕ)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) : ℝ :=
  InformationTheory.pamBinaryPoint K m +
    ∑ j : Fin D, skMvueNoiseCoeff P vff r j.val * ω j

/-- Definitional unfolding of `skMvueRoundEstimate`. -/
theorem skMvueRoundEstimate_def {K : ℕ} (P vff : ℝ) (D r : ℕ)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    skMvueRoundEstimate P vff D r m ω =
      InformationTheory.pamBinaryPoint K m +
        ∑ j : Fin D, skMvueNoiseCoeff P vff r j.val * ω j := rfl

/-- Closed-form round-`i` transmitted symbol of the MVUE-initialized SK scheme. -/
noncomputable def skMvueTx {K : ℕ} (P vff : ℝ) (D : ℕ)
    (i : Fin D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) : ℝ :=
  if _h : i.val = 0 then √P * InformationTheory.pamBinaryPoint K m
  else
    let r := i.val - 1
    (√P / √(InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1))) *
      (skMvueRoundEstimate P vff D r m ω - InformationTheory.pamBinaryPoint K m)

/-- Definitional unfolding of `skMvueTx`. -/
theorem skMvueTx_def {K : ℕ} (P vff : ℝ) (D : ℕ)
    (i : Fin D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    skMvueTx P vff D i m ω =
      if _h : i.val = 0 then √P * InformationTheory.pamBinaryPoint K m
      else
        let r := i.val - 1
        (√P / √(InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1))) *
          (skMvueRoundEstimate P vff D r m ω - InformationTheory.pamBinaryPoint K m) := rfl

/-- Closed-form round-`i` received symbol of the MVUE-initialized SK scheme. -/
noncomputable def skMvueRx {K : ℕ} (P vff : ℝ) (D : ℕ)
    (i : Fin D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) : ℝ :=
  skMvueTx P vff D i m ω + ω i

/-- Definitional unfolding of `skMvueRx`. -/
theorem skMvueRx_def {K : ℕ} (P vff : ℝ) (D : ℕ)
    (i : Fin D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    skMvueRx P vff D i m ω = skMvueTx P vff D i m ω + ω i := rfl

/-- Sequential receiver LMMSE estimate after observing channel outputs `y 0, ..., y r`. -/
noncomputable def skLmmseRxEst (D : ℕ) (P vff : ℝ) (y : Fin D → ℝ) : ℕ → ℝ
  | 0 => if h0 : 0 < D then (√P / (P + vff)) * y ⟨0, h0⟩ else 0
  | r + 1 =>
    skLmmseRxEst D P vff y r -
      if hr : r + 1 < D then
        (√P * √(InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1)) / (P + vff)) *
          y ⟨r + 1, hr⟩
      else 0

private lemma skLmmseRxEst_causal (D : ℕ) (P vff : ℝ) (y y' : Fin D → ℝ) :
    ∀ r : ℕ, (∀ j : Fin D, j.val ≤ r → y j = y' j) →
      skLmmseRxEst D P vff y r = skLmmseRxEst D P vff y' r
  | 0, h => by
    simp only [skLmmseRxEst]
    split_ifs with h0
    · rw [h ⟨0, h0⟩ (le_refl 0)]
    · rfl
  | r + 1, h => by
    have ih := skLmmseRxEst_causal D P vff y y' r fun j hj ↦ h j (Nat.le_succ_of_le hj)
    simp only [skLmmseRxEst, ih]
    split_ifs with hr
    · rw [h ⟨r + 1, hr⟩ (le_refl (r + 1))]
    · rfl

/-- Round-`i` encoder for the all-LMMSE SK scheme. -/
noncomputable def skLmmseEncodeRound (K D : ℕ) (P vff : ℝ)
    (i : Fin D) (m : Fin (2 ^ K)) (y : Fin D → ℝ) : ℝ :=
  if _h : i.val = 0 then √P * InformationTheory.pamBinaryPoint K m
  else
    let r := i.val - 1
    (√P / √(InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1))) *
      (skLmmseRxEst D P vff y r - InformationTheory.pamBinaryPoint K m)

/-- Definitional unfolding of `skLmmseEncodeRound`. -/
theorem skLmmseEncodeRound_def (K D : ℕ) (P vff : ℝ)
    (i : Fin D) (m : Fin (2 ^ K)) (y : Fin D → ℝ) :
    skLmmseEncodeRound K D P vff i m y =
      if _h : i.val = 0 then √P * InformationTheory.pamBinaryPoint K m
      else
        let r := i.val - 1
        (√P / √(InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1))) *
          (skLmmseRxEst D P vff y r - InformationTheory.pamBinaryPoint K m) := by
  rfl

/-- All-LMMSE Schalkwijk–Kailath feedback coding scheme packaged as a causal noiseless feedback
code with unbiased terminal rescaling and nearest-neighbor PAM decoding. -/
noncomputable def skLmmseCode (K D : ℕ) (P vff : ℝ) : CausalNoiselessFeedbackCode K D where
  encodeRound := skLmmseEncodeRound K D P vff
  causal i m y y' hPast := by
    simp only [skLmmseEncodeRound]
    split_ifs with h0
    · rfl
    · congr 2
      exact skLmmseRxEst_causal D P vff y y' (i.val - 1) fun j hj ↦ hPast j (by omega)
  decode y :=
    InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
      (skLmmseRxEst D P vff y (D - 1) / (1 - (1 + P / vff)⁻¹ ^ D))

/-- Sequential receiver estimate for MVUE-initialized SK after observing `y 0, ..., y r`. -/
noncomputable def skMvueRxEst (D : ℕ) (P vff : ℝ) (y : Fin D → ℝ) : ℕ → ℝ
  | 0 => if h0 : 0 < D then (1 / √P) * y ⟨0, h0⟩ else 0
  | r + 1 =>
    skMvueRxEst D P vff y r -
      if hr : r + 1 < D then
        (√P * √(InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1)) / (P + vff)) *
          y ⟨r + 1, hr⟩
      else 0

private lemma skMvueRxEst_causal (D : ℕ) (P vff : ℝ) (y y' : Fin D → ℝ) :
    ∀ r : ℕ, (∀ j : Fin D, j.val ≤ r → y j = y' j) →
      skMvueRxEst D P vff y r = skMvueRxEst D P vff y' r
  | 0, h => by
    simp only [skMvueRxEst]
    split_ifs with h0
    · rw [h ⟨0, h0⟩ (le_refl 0)]
    · rfl
  | r + 1, h => by
    have ih := skMvueRxEst_causal D P vff y y' r fun j hj ↦ h j (Nat.le_succ_of_le hj)
    simp only [skMvueRxEst, ih]
    split_ifs with hr
    · rw [h ⟨r + 1, hr⟩ (le_refl (r + 1))]
    · rfl

/-- Round-`i` encoder for MVUE-initialized SK. -/
noncomputable def skMvueEncodeRound (K D : ℕ) (P vff : ℝ)
    (i : Fin D) (m : Fin (2 ^ K)) (y : Fin D → ℝ) : ℝ :=
  if _h : i.val = 0 then √P * InformationTheory.pamBinaryPoint K m
  else
    let r := i.val - 1
    (√P / √(InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1))) *
      (skMvueRxEst D P vff y r - InformationTheory.pamBinaryPoint K m)

/-- Definitional unfolding of `skMvueEncodeRound`. -/
theorem skMvueEncodeRound_def (K D : ℕ) (P vff : ℝ)
    (i : Fin D) (m : Fin (2 ^ K)) (y : Fin D → ℝ) :
    skMvueEncodeRound K D P vff i m y =
      if _h : i.val = 0 then √P * InformationTheory.pamBinaryPoint K m
      else
        let r := i.val - 1
        (√P / √(InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1))) *
          (skMvueRxEst D P vff y r - InformationTheory.pamBinaryPoint K m) := by
  rfl

/-- MVUE-initialized Schalkwijk–Kailath feedback coding scheme packaged as a causal noiseless
feedback code with nearest-neighbor PAM decoding. -/
noncomputable def skMvueCode (K D : ℕ) (P vff : ℝ) : CausalNoiselessFeedbackCode K D where
  encodeRound := skMvueEncodeRound K D P vff
  causal i m y y' hPast := by
    simp only [skMvueEncodeRound]
    split_ifs with h0
    · rfl
    · congr 2
      exact skMvueRxEst_causal D P vff y y' (i.val - 1) fun j hj ↦ hPast j (by omega)
  decode y :=
    InformationTheory.pamNearestIndex (2 ^ K) (by positivity) (skMvueRxEst D P vff y (D - 1))

/-- Sequential receiver LMMSE estimate on `skLmmseRx` coincides with `skLmmseRoundEstimate`
for every round `r < D`. -/
theorem skLmmseRxEst_skLmmseRx {K D : ℕ} {P vff : ℝ} (hP : 0 < P) (hvff : 0 < vff)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    ∀ r : ℕ, r < D →
      skLmmseRxEst D P vff (fun i ↦ skLmmseRx P vff D i m ω) r =
        skLmmseRoundEstimate P vff D r m ω := by
  intro r hr
  induction r with
  | zero =>
    rw [skLmmseRxEst, dite_eq_left hr]
    simp only [skLmmseRx, skLmmseTx, ↓reduceDIte, skLmmseRoundEstimate_def, zero_add, pow_one]
    have hsum : ∑ j : Fin D, skNoiseCoeff P vff 0 j.val * ω j =
        (√P / (P + vff)) * ω ⟨0, hr⟩ := by
      rw [Finset.sum_eq_single ⟨0, hr⟩]
      · simp [skNoiseCoeff]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [skNoiseCoeff_zero_apply, hj0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum]
    have hden1 : P + vff ≠ 0 := by positivity
    have hden2 : 1 + P / vff ≠ 0 := by positivity
    have hsq : √P ^ 2 = P := Real.sq_sqrt hP.le
    have hcoeff : P / (P + vff) = 1 - (1 + P / vff)⁻¹ := by
      field_simp
      ring
    calc
      (√P / (P + vff)) * (√P * InformationTheory.pamBinaryPoint K m + ω ⟨0, hr⟩)
        = (√P ^ 2 / (P + vff)) * InformationTheory.pamBinaryPoint K m +
            (√P / (P + vff)) * ω ⟨0, hr⟩ := by ring
      _ = (P / (P + vff)) * InformationTheory.pamBinaryPoint K m +
            (√P / (P + vff)) * ω ⟨0, hr⟩ := by rw [hsq]
      _ = (1 - (1 + P / vff)⁻¹) * InformationTheory.pamBinaryPoint K m +
            (√P / (P + vff)) * ω ⟨0, hr⟩ := by rw [hcoeff]
  | succ r ih =>
    have hr0 : r < D := Nat.lt_of_succ_lt hr
    have ih' := ih hr0
    rw [skLmmseRxEst, dite_eq_left hr, ih']
    simp only [skLmmseRx, skLmmseTx, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel, skLmmseRoundEstimate_def]
    set σ : ℝ := √(InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1))
    have hσ_pos : 0 < σ := by
      dsimp only [σ]
      rw [InformationTheory.linearFeedbackVarLMMSE_eq]
      positivity
    have hsum : ∑ j : Fin D, skNoiseCoeff P vff (r + 1) j.val * ω j =
        (1 + P / vff)⁻¹ * (∑ j : Fin D, skNoiseCoeff P vff r j.val * ω j) -
          (√P * σ / (P + vff)) * ω ⟨r + 1, hr⟩ := by
      simp_rw [skNoiseCoeff_succ_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single ⟨r + 1, hr⟩]
      · simp only [↓reduceIte]
        ring
      · intro j _ hj
        have hjne : j.val ≠ r + 1 := fun h ↦ hj (Fin.ext h)
        simp [hjne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum]
    have hden1 : P + vff ≠ 0 := by positivity
    have hden2 : 1 + P / vff ≠ 0 := by positivity
    have hsq : √P ^ 2 = P := Real.sq_sqrt hP.le
    have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    have hcancel : (√P * σ / (P + vff)) * (√P / σ) = P / (P + vff) := by
      field_simp
      rw [hsq]
    rw [mul_add, ← mul_assoc (√P * σ / (P + vff)), hcancel]
    set θ : ℝ := InformationTheory.pamBinaryPoint K m
    set u : ℝ := (1 + P / vff)⁻¹
    set S_n : ℝ := ∑ j : Fin D, skNoiseCoeff P vff r j.val * ω j
    have hu1 : 1 - P / (P + vff) = u := by
      dsimp only [u]
      field_simp
      ring
    have hu2 : P / (P + vff) = 1 - u := by linarith
    have hexp : r + 1 + 1 = r + 2 := by ring
    rw [hexp, pow_succ u (r + 1)]
    calc
      (1 - u ^ (r + 1)) * θ + S_n -
          (P / (P + vff) * ((1 - u ^ (r + 1)) * θ + S_n - θ) +
            √P * σ / (P + vff) * ω ⟨r + 1, hr⟩)
        = (1 - P / (P + vff)) * ((1 - u ^ (r + 1)) * θ + S_n) +
            (P / (P + vff)) * θ - √P * σ / (P + vff) * ω ⟨r + 1, hr⟩ := by ring
      _ = u * ((1 - u ^ (r + 1)) * θ + S_n) + (1 - u) * θ -
            √P * σ / (P + vff) * ω ⟨r + 1, hr⟩ := by rw [hu1, hu2]
      _ = (1 - u ^ (r + 1) * u) * θ + (u * S_n - √P * σ / (P + vff) * ω ⟨r + 1, hr⟩) := by
          ring

/-- Sequential receiver MVUE-initialized SK estimate on `skMvueRx` coincides with
`skMvueRoundEstimate` for every round `r < D`. -/
theorem skMvueRxEst_skMvueRx {K D : ℕ} {P vff : ℝ} (hP : 0 < P) (hvff : 0 < vff)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    ∀ r : ℕ, r < D →
      skMvueRxEst D P vff (fun i ↦ skMvueRx P vff D i m ω) r =
        skMvueRoundEstimate P vff D r m ω
  | 0, h0 => by
    rw [skMvueRxEst, dite_eq_left h0]
    simp only [skMvueRx, skMvueTx, ↓reduceDIte, skMvueRoundEstimate]
    have hsum : ∑ j : Fin D, skMvueNoiseCoeff P vff 0 j.val * ω j =
        (1 / √P) * ω ⟨0, h0⟩ := by
      rw [Finset.sum_eq_single ⟨0, h0⟩]
      · simp [skMvueNoiseCoeff]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [skMvueNoiseCoeff_zero_apply, hj0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hsP : √P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
    rw [hsum, mul_add, ← mul_assoc, one_div_mul_cancel hsP, one_mul]
  | r + 1, hr1 => by
    have hr : r < D := Nat.lt_of_succ_lt hr1
    have ih := skMvueRxEst_skMvueRx hP hvff m ω r hr
    rw [skMvueRxEst, dite_eq_left hr1, ih]
    simp only [skMvueRx, skMvueTx, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel, skMvueRoundEstimate]
    set σ : ℝ := √(InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1))
    have hσ_pos : 0 < σ := by
      dsimp only [σ]
      rw [InformationTheory.linearFeedbackVarMVUE_eq_succ]
      positivity
    have hsum : ∑ j : Fin D, skMvueNoiseCoeff P vff (r + 1) j.val * ω j =
        (1 + P / vff)⁻¹ * (∑ j : Fin D, skMvueNoiseCoeff P vff r j.val * ω j) -
          (√P * σ / (P + vff)) * ω ⟨r + 1, hr1⟩ := by
      simp_rw [skMvueNoiseCoeff_succ_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single ⟨r + 1, hr1⟩]
      · simp only [↓reduceIte]
        ring
      · intro j _ hj
        have hjne : j.val ≠ r + 1 := fun h ↦ hj (Fin.ext h)
        simp [hjne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum]
    have hden1 : P + vff ≠ 0 := by positivity
    have hden2 : 1 + P / vff ≠ 0 := by positivity
    have hsq : √P ^ 2 = P := Real.sq_sqrt hP.le
    have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    have hcancel : (√P * σ / (P + vff)) * (√P / σ) = P / (P + vff) := by
      field_simp
      rw [hsq]
    have hu1 : 1 - P / (P + vff) = (1 + P / vff)⁻¹ := by
      field_simp
      ring
    set θ : ℝ := InformationTheory.pamBinaryPoint K m
    set S_n : ℝ := ∑ j : Fin D, skMvueNoiseCoeff P vff r j.val * ω j
    rw [add_sub_cancel_left, mul_add, ← mul_assoc (√P * σ / (P + vff)), hcancel]
    calc
      θ + S_n - (P / (P + vff) * S_n + √P * σ / (P + vff) * ω ⟨r + 1, hr1⟩)
        = θ + ((1 - P / (P + vff)) * S_n - √P * σ / (P + vff) * ω ⟨r + 1, hr1⟩) := by ring
      _ = θ + ((1 + P / vff)⁻¹ * S_n - √P * σ / (P + vff) * ω ⟨r + 1, hr1⟩) := by rw [hu1]

/-- Closed-form noiseless-feedback channel output trajectory of `skLmmseCode`. -/
theorem skLmmseCode_runNoiselessChannel {K D : ℕ} {P vff : ℝ}
    (hP : 0 < P) (hvff : 0 < vff) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    (skLmmseCode K D P vff).runNoiselessChannel m ω = fun i ↦ skLmmseRx P vff D i m ω := by
  refine (skLmmseCode K D P vff).runNoiselessChannel_eq_of_eq m ω _ fun i ↦ ?_
  change skLmmseRx P vff D i m ω =
    skLmmseEncodeRound K D P vff i m (fun j ↦ skLmmseRx P vff D j m ω) + ω i
  rw [skLmmseRx]
  congr 1
  simp only [skLmmseEncodeRound, skLmmseTx]
  split_ifs with h0
  · rfl
  · have hr : i.val - 1 < D := by omega
    rw [skLmmseRxEst_skLmmseRx hP hvff m ω (i.val - 1) hr]

/-- Closed-form noiseless-feedback channel output trajectory of `skMvueCode`. -/
theorem skMvueCode_runNoiselessChannel {K D : ℕ} {P vff : ℝ}
    (hP : 0 < P) (hvff : 0 < vff) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    (skMvueCode K D P vff).runNoiselessChannel m ω = fun i ↦ skMvueRx P vff D i m ω := by
  refine (skMvueCode K D P vff).runNoiselessChannel_eq_of_eq m ω _ fun i ↦ ?_
  change skMvueRx P vff D i m ω =
    skMvueEncodeRound K D P vff i m (fun j ↦ skMvueRx P vff D j m ω) + ω i
  rw [skMvueRx]
  congr 1
  simp only [skMvueEncodeRound, skMvueTx]
  split_ifs with h0
  · rfl
  · have hr : i.val - 1 < D := by omega
    rw [skMvueRxEst_skMvueRx hP hvff m ω (i.val - 1) hr]

/-- Closed-form transmitted symbol identity
`(skLmmseCode K D P vff).tx i m ω = skLmmseTx P vff D i m ω`. -/
theorem skLmmseCode_tx_eq {K D : ℕ} {P vff : ℝ} (hP : 0 < P) (hvff : 0 < vff)
    (i : Fin D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    (skLmmseCode K D P vff).tx i m ω = skLmmseTx P vff D i m ω := by
  rw [CausalNoiselessFeedbackCode.tx_def, skLmmseCode_runNoiselessChannel hP hvff m ω]
  change skLmmseEncodeRound K D P vff i m (fun j ↦ skLmmseRx P vff D j m ω) =
    skLmmseTx P vff D i m ω
  simp only [skLmmseEncodeRound, skLmmseTx]
  split_ifs with h0
  · rfl
  · have hr : i.val - 1 < D := by omega
    rw [skLmmseRxEst_skLmmseRx hP hvff m ω (i.val - 1) hr]

/-- Closed-form transmitted symbol identity
`(skMvueCode K D P vff).tx i m ω = skMvueTx P vff D i m ω`. -/
theorem skMvueCode_tx_eq {K D : ℕ} {P vff : ℝ} (hP : 0 < P) (hvff : 0 < vff)
    (i : Fin D) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    (skMvueCode K D P vff).tx i m ω = skMvueTx P vff D i m ω := by
  rw [CausalNoiselessFeedbackCode.tx_def, skMvueCode_runNoiselessChannel hP hvff m ω]
  change skMvueEncodeRound K D P vff i m (fun j ↦ skMvueRx P vff D j m ω) =
    skMvueTx P vff D i m ω
  simp only [skMvueEncodeRound, skMvueTx]
  split_ifs with h0
  · rfl
  · have hr : i.val - 1 < D := by omega
    rw [skMvueRxEst_skMvueRx hP hvff m ω (i.val - 1) hr]

/-- Per-round average transmit power of the all-LMMSE SK protocol equals `P` at every round
`i : Fin D`. -/
theorem skLmmse_round_power_eq {K D : ℕ} (hK : 1 ≤ K) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (i : Fin D) :
    (∑ m : Fin (2 ^ K),
      ∫ ω, ((skLmmseCode K D P vff).tx i m ω) ^ 2 ∂awgnNoiseMeasure D vff) / 2 ^ K = P := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  simp_rw [skLmmseCode_tx_eq hP hvff' i, skLmmseTx]
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte, mul_pow, Real.sq_sqrt hP.le, integral_const,
      MeasureTheory.probReal_univ, smul_eq_mul, one_mul, ← Finset.mul_sum, mul_div_assoc,
      InformationTheory.avg_pamBinaryPoint_sq_eq_one hK, mul_one]
  · simp only [h0, ↓reduceDIte]
    set r : ℕ := i.val - 1
    have hr : r < D := by omega
    set σ : ℝ := √(InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1))
    have hvar_pos : 0 < InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1) := by
      rw [InformationTheory.linearFeedbackVarLMMSE_eq]
      positivity
    have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr hvar_pos).ne'
    have hint : ∀ m : Fin (2 ^ K),
        ∫ ω, ((√P / σ) *
          (skLmmseRoundEstimate P vff D r m ω - InformationTheory.pamBinaryPoint K m)) ^ 2
          ∂awgnNoiseMeasure D vff =
          (P / σ ^ 2) * ((1 + P / vff)⁻¹ ^ (r + 1) - (1 + P / vff)⁻¹ ^ (2 * (r + 1)) +
            (1 + P / vff)⁻¹ ^ (2 * (r + 1)) * InformationTheory.pamBinaryPoint K m ^ 2) := by
      intro m
      have hlin : ∀ ω : Fin D → ℝ,
          (√P / σ) *
            (skLmmseRoundEstimate P (vff : ℝ) D r m ω - InformationTheory.pamBinaryPoint K m) =
            (-(√P / σ) * (1 + P / (vff : ℝ))⁻¹ ^ (r + 1) * InformationTheory.pamBinaryPoint K m) +
              ∑ j : Fin D, ((√P / σ) * skNoiseCoeff P (vff : ℝ) r j.val) * ω j := by
        intro ω
        rw [skLmmseRoundEstimate_def, mul_sub, mul_add, Finset.mul_sum]
        simp_rw [mul_assoc]
        ring
      simp_rw [hlin]
      rw [integral_pi_linear_sq]
      have hcoeff_sum : (∑ j : Fin D, ((√P / σ) * skNoiseCoeff P vff r j.val) ^ 2) * vff =
          (P / σ ^ 2) * ((1 + P / vff)⁻¹ ^ (r + 1) - (1 + P / vff)⁻¹ ^ (2 * (r + 1))) := by
        simp_rw [mul_pow, ← Finset.mul_sum, mul_assoc, sum_skNoiseCoeff_sq_mul hP hvff' r hr,
          div_pow, Real.sq_sqrt hP.le]
      rw [hcoeff_sum]
      have hmu : (-(√P / σ) * (1 + P / vff)⁻¹ ^ (r + 1) *
          InformationTheory.pamBinaryPoint K m) ^ 2 =
          (P / σ ^ 2) * ((1 + P / vff)⁻¹ ^ (2 * (r + 1)) *
            InformationTheory.pamBinaryPoint K m ^ 2) := by
        rw [mul_pow, mul_pow, neg_sq, div_pow, Real.sq_sqrt hP.le, ← pow_mul, mul_comm (r + 1) 2]
        ring
      rw [hmu]
      ring
    simp_rw [hint]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have havg : (∑ m : Fin (2 ^ K), InformationTheory.pamBinaryPoint K m ^ 2) = 2 ^ K := by
      have h1 := InformationTheory.avg_pamBinaryPoint_sq_eq_one hK
      have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
      exact (div_eq_one_iff_eq h2K).mp h1
    rw [havg]
    have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
    have hσ_sq : σ ^ 2 = (1 + P / vff)⁻¹ ^ (r + 1) := by
      dsimp only [σ]
      rw [Real.sq_sqrt hvar_pos.le, InformationTheory.linearFeedbackVarLMMSE_eq]
    rw [hσ_sq]
    have hu_ne : (1 + P / (vff : ℝ))⁻¹ ^ (r + 1) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

/-- Exact sum transmit power across all `D` rounds of the all-LMMSE SK protocol equals `D * P`. -/
theorem skLmmse_sum_power_eq {K D : ℕ} (hK : 1 ≤ K) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) :
    (∑ i : Fin D, (∑ m : Fin (2 ^ K),
      ∫ ω, ((skLmmseCode K D P vff).tx i m ω) ^ 2 ∂awgnNoiseMeasure D vff) / 2 ^ K) =
      D * P := by
  simp_rw [skLmmse_round_power_eq hK hP hvff, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- The all-LMMSE SK protocol satisfies the `D`-round sum power constraint `D * P`. -/
theorem skLmmse_satisfiesSumPowerConstraint {K D : ℕ} (hK : 1 ≤ K) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) :
    (skLmmseCode K D P vff).satisfiesSumPowerConstraint vff P := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  rw [CausalNoiselessFeedbackCode.satisfiesSumPowerConstraint_def]
  refine ⟨fun i m ↦ ?_, le_of_eq (skLmmse_sum_power_eq hK hP hvff)⟩
  simp_rw [skLmmseCode_tx_eq hP hvff' i, skLmmseTx]
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte]
    exact integrable_const _
  · simp only [h0, ↓reduceDIte]
    set r : ℕ := i.val - 1
    set σ : ℝ := √(InformationTheory.linearFeedbackVarLMMSE (P / vff) (r + 1))
    have hlin : (fun ω : Fin D → ℝ ↦
        ((√P / σ) *
          (skLmmseRoundEstimate P (vff : ℝ) D r m ω -
            InformationTheory.pamBinaryPoint K m)) ^ 2) =
        fun ω : Fin D → ℝ ↦
          ((-(√P / σ) * (1 + P / (vff : ℝ))⁻¹ ^ (r + 1) *
            InformationTheory.pamBinaryPoint K m) +
            ∑ j : Fin D, ((√P / σ) * skNoiseCoeff P (vff : ℝ) r j.val) * ω j) ^ 2 := by
      ext ω
      congr 1
      rw [skLmmseRoundEstimate_def, mul_sub, mul_add, Finset.mul_sum]
      simp_rw [mul_assoc]
      ring
    rw [hlin]
    exact integrable_pi_linear_sq D vff _ _

/-- Exact average block error probability of the MVUE-initialized SK `CausalNoiselessFeedbackCode`
over `awgnNoiseMeasure D vff`. -/
theorem skMvueCode_blockErrorProb_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 1 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (skMvueCode K D P vff).blockErrorProb vff =
      2 * (1 - (2 : ℝ)⁻¹ ^ K) *
        ProbabilityTheory.gaussianQ
          (√(3 * (P / vff) * (1 + P / vff) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1))) := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  rw [CausalNoiselessFeedbackCode.blockErrorProb_def]
  have hdec : ∀ m ω,
      (skMvueCode K D P vff).decode ((skMvueCode K D P vff).runNoiselessChannel m ω) =
        InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
          (skMvueEstimate P vff D m ω) := by
    intro m ω
    rw [skMvueCode_runNoiselessChannel hP hvff' m ω]
    change InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
      (skMvueRxEst D P vff (fun i ↦ skMvueRx P vff D i m ω) (D - 1)) = _
    rw [skMvueRxEst_skMvueRx hP hvff' m ω (D - 1) (Nat.sub_lt hD zero_lt_one)]
    rfl
  simp_rw [hdec]
  exact skMvue_error_prob_eq hK hD hP hvff

/-- Measurability of the unbiased rescaled terminal LMMSE estimate `skLmmseRescaledEstimate`. -/
@[fun_prop]
theorem measurable_skLmmseRescaledEstimate {K : ℕ} (P vff : ℝ) (D : ℕ) (m : Fin (2 ^ K)) :
    Measurable (skLmmseRescaledEstimate P vff D m) := by
  have hfun : skLmmseRescaledEstimate P vff D m =
      fun ω : Fin D → ℝ ↦
        ((1 - (1 + P / vff)⁻¹ ^ D) * InformationTheory.pamBinaryPoint K m +
          ∑ j : Fin D, skNoiseCoeff P vff (D - 1) j.val * ω j) /
          (1 - (1 + P / vff)⁻¹ ^ D) := by
    ext ω
    rw [skLmmseRescaledEstimate_def, skLmmseEstimate_def, skLmmseRoundEstimate_def]
    by_cases hD : D = 0
    · subst hD
      simp
    · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hD)]
  rw [hfun]
  exact (measurable_pi_linear D _ _).div_const _

/-- Exact Gaussian pushforward law of the unbiased rescaled `D`-round LMMSE SK estimate under
`awgnNoiseMeasure D vff`: $\mathcal{N}(\Theta_m, ((1 + P/v_{ff})^D - 1)^{-1})$. -/
theorem skLmmse_rescaled_estimate_law {K D : ℕ} (hD : 1 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (m : Fin (2 ^ K)) :
    (awgnNoiseMeasure D vff).map (skLmmseRescaledEstimate P vff D m) =
      ProbabilityTheory.gaussianReal (InformationTheory.pamBinaryPoint K m)
        (NNReal.mk ((1 + P / vff) ^ D - 1)⁻¹ (by
          have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
          have h1 : 1 < (1 + P / vff) ^ D :=
            one_lt_pow₀ (by linarith [div_pos hP hvff']) (by omega)
          exact inv_nonneg.mpr (sub_nonneg.mpr h1.le))) := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  set S : ℝ := P / vff
  have hS : 0 < S := div_pos hP hvff'
  have hpow_gt : 1 < (1 + S) ^ D := one_lt_pow₀ (by linarith) (by omega)
  have hsnr_pos : 0 < (1 + S) ^ D - 1 := sub_pos.mpr hpow_gt
  have hu_lt : (1 + S)⁻¹ ^ D < 1 := by
    rw [inv_pow]
    exact inv_lt_one_of_one_lt₀ hpow_gt
  have hscale_ne : 1 - (1 + S)⁻¹ ^ D ≠ 0 := (sub_pos.mpr hu_lt).ne'
  have hfun_eq : skLmmseRescaledEstimate P vff D m = fun ω : Fin D → ℝ ↦
      InformationTheory.pamBinaryPoint K m +
        ∑ j : Fin D, (skNoiseCoeff P vff (D - 1) j.val / (1 - (1 + S)⁻¹ ^ D)) * ω j := by
    ext ω
    rw [skLmmseRescaledEstimate_def, skLmmseEstimate_def, skLmmseRoundEstimate_def,
      Nat.sub_add_cancel hD, add_div, Finset.sum_div, mul_div_cancel_left₀ _ hscale_ne]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun_eq, gaussianReal_pi_linear]
  congr 1
  ext
  simp only [NNReal.coe_mk, div_pow, ← Finset.sum_div, div_mul_eq_mul_div]
  have hr : D - 1 < D := Nat.sub_lt hD zero_lt_one
  have hsum := sum_skNoiseCoeff_sq_mul hP hvff' (D - 1) hr
  rw [Nat.sub_add_cancel hD] at hsum
  change ((∑ j : Fin D, skNoiseCoeff P vff (D - 1) j.val ^ 2) * vff) /
      (1 - (1 + S)⁻¹ ^ D) ^ 2 = ((1 + S) ^ D - 1)⁻¹
  rw [hsum]
  set u : ℝ := (1 + S)⁻¹
  have huD : (1 + S) ^ D = (u ^ D)⁻¹ := by
    dsimp only [u]
    rw [inv_pow, inv_inv]
  have hu_ne : u ^ D ≠ 0 := by positivity
  have h2D : u ^ (2 * D) = u ^ D * u ^ D := by
    rw [two_mul, pow_add]
  rw [huD, h2D]
  have hden1 : (u ^ D)⁻¹ - 1 ≠ 0 := by
    rw [← huD]
    exact hsnr_pos.ne'
  field_simp

/-- Exact average block error probability of the all-LMMSE SK `CausalNoiselessFeedbackCode`
with unbiased terminal rescaling over `awgnNoiseMeasure D vff`. -/
theorem skLmmse_rescaled_error_prob_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 1 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (skLmmseCode K D P vff).blockErrorProb vff =
      2 * (1 - (2 : ℝ)⁻¹ ^ K) *
        ProbabilityTheory.gaussianQ
          (√(3 * ((1 + P / vff) ^ D - 1) / ((2 : ℝ) ^ (2 * K) - 1))) := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  set S : ℝ := P / vff
  have hS : 0 < S := div_pos hP hvff'
  have h1S : 1 < 1 + S := by linarith
  have hpow_gt : 1 < (1 + S) ^ D := one_lt_pow₀ h1S (by omega)
  have hsnr_pos : 0 < (1 + S) ^ D - 1 := sub_pos.mpr hpow_gt
  set v : ℝ≥0 := NNReal.mk ((1 + S) ^ D - 1)⁻¹ (by positivity)
  have hv_pos : 0 < v := by
    rw [← NNReal.coe_pos]
    exact inv_pos.mpr hsnr_pos
  have hlaw : ∀ m : Fin (2 ^ K),
      (awgnNoiseMeasure D vff).map (skLmmseRescaledEstimate P vff D m) =
        ProbabilityTheory.gaussianReal (InformationTheory.pamBinaryPoint K m) v := fun m ↦ by
    exact skLmmse_rescaled_estimate_law hD hP hvff m
  have hdec : ∀ m ω,
      (skLmmseCode K D P vff).decode ((skLmmseCode K D P vff).runNoiselessChannel m ω) =
        InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
          (skLmmseRescaledEstimate P vff D m ω) := by
    intro m ω
    rw [skLmmseCode_runNoiselessChannel hP hvff' m ω]
    change InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
      (skLmmseRxEst D P vff (fun i ↦ skLmmseRx P vff D i m ω) (D - 1) /
        (1 - (1 + P / vff)⁻¹ ^ D)) = _
    rw [skLmmseRxEst_skLmmseRx hP hvff' m ω (D - 1) (Nat.sub_lt hD zero_lt_one)]
    rfl
  rw [CausalNoiselessFeedbackCode.blockErrorProb_def]
  simp_rw [hdec]
  have hterm : ∀ m : Fin (2 ^ K),
      (awgnNoiseMeasure D vff).real
        {ω | InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
          (skLmmseRescaledEstimate P vff D m ω) ≠ m} =
        (ProbabilityTheory.gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
          {y | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ m} := by
    intro m
    rw [← hlaw m, MeasureTheory.map_measureReal_apply
      (measurable_skLmmseRescaledEstimate P vff D m)
      (InformationTheory.measurableSet_pamNearestIndex_ne (by positivity) m)]
    rfl
  simp_rw [hterm]
  rw [InformationTheory.pamBinarySymbolErrProb_eq_gaussianQ hK hv_pos]
  congr 2
  rw [InformationTheory.pamScale_def, InformationTheory.pamSpacing_def]
  have hpow : (((2 ^ K : ℕ) : ℝ) ^ 2 - 1) = (2 : ℝ) ^ (2 * K) - 1 := by
    push_cast
    rw [← pow_mul, mul_comm K 2]
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * K) - 1 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  change √(3 / (((2 ^ K : ℕ) : ℝ) ^ 2 - 1)) / √((1 + S) ^ D - 1)⁻¹ = _
  rw [hpow, Real.sqrt_inv, div_inv_eq_mul, ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- For `D ≥ 2` rounds and positive SNR `P / vff > 0`, unbiased rescaling of the all-LMMSE SK
scheme achieves strictly lower block error probability than MVUE-initialized SK. -/
theorem skLmmse_rescaled_error_prob_lt_skMvue {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (skLmmseCode K D P vff).blockErrorProb vff < (skMvueCode K D P vff).blockErrorProb vff := by
  have hD1 : 1 ≤ D := le_trans (by decide) hD
  rw [skLmmse_rescaled_error_prob_eq hK hD1 hP hvff, skMvueCode_blockErrorProb_eq hK hD1 hP hvff]
  set S : ℝ := P / vff
  have hS : 0 < S := div_pos hP (NNReal.coe_pos.mpr hvff)
  have hsnr : S * (1 + S) ^ (D - 1) < (1 + S) ^ D - 1 :=
    InformationTheory.effectiveSnrMVUE_lt_effectiveSnrLMMSE hS hD
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * K) - 1 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have harg : 3 * S * (1 + S) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1) <
      3 * ((1 + S) ^ D - 1) / ((2 : ℝ) ^ (2 * K) - 1) := by
    have hmul : 3 * (S * (1 + S) ^ (D - 1)) < 3 * ((1 + S) ^ D - 1) :=
      mul_lt_mul_of_pos_left hsnr (by norm_num)
    simpa [mul_assoc] using div_lt_div_of_pos_right hmul hden_pos
  have hsqrt : √(3 * S * (1 + S) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1)) <
      √(3 * ((1 + S) ^ D - 1) / ((2 : ℝ) ^ (2 * K) - 1)) :=
    Real.sqrt_lt_sqrt (by positivity) harg
  have hq : ProbabilityTheory.gaussianQ (√(3 * ((1 + S) ^ D - 1) / ((2 : ℝ) ^ (2 * K) - 1))) <
      ProbabilityTheory.gaussianQ (√(3 * S * (1 + S) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1))) :=
    ProbabilityTheory.strictAnti_gaussianQ hsqrt
  have hpre : 0 < 2 * (1 - (2 : ℝ)⁻¹ ^ K) := by
    have hpow : (2 : ℝ)⁻¹ ^ K ≤ (2 : ℝ)⁻¹ := by
      calc
        (2 : ℝ)⁻¹ ^ K ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
        _ = (2 : ℝ)⁻¹ := pow_one _
    linarith
  exact mul_lt_mul_of_pos_left hq hpre

/-! ### Canonical rate-3/9 instantiation -/

/-- Canonical rate-`3 / 9` (`K = 3`, `D = 9`, `P = 1`, `vff = 1`) all-LMMSE Schalkwijk–Kailath
feedback coding protocol. -/
noncomputable def canonicalSkProtocol : CausalNoiselessFeedbackCode 3 9 :=
  skLmmseCode 3 9 1 1

/-- Coding rate of `canonicalSkProtocol` equals `1 / 3`. -/
theorem canonicalSkProtocol_rate : codingRate 3 9 = 1 / 3 := by
  rw [codingRate_def]
  norm_num

/-- `canonicalSkProtocol` satisfies the `9`-round unit-power sum constraint. -/
theorem canonicalSkProtocol_power : canonicalSkProtocol.satisfiesSumPowerConstraint 1 1 := by
  have heq : canonicalSkProtocol = skLmmseCode 3 9 1 ((1 : ℝ≥0) : ℝ) := by
    simp [canonicalSkProtocol]
  rw [heq]
  exact skLmmse_satisfiesSumPowerConstraint (by decide) one_pos one_pos

/-- Canonical two-way AWGN feedback channel with unit forward noise variance and `20` dB feedback
channel quality (`vfb = 1 / 100`). -/
noncomputable def canonicalNoisyChannel : NoisyAwgnFeedbackChannel where
  vff := 1
  vfb := 1 / 100
  hvff := one_pos

end Papers.arxiv_2403_10751
