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
public import Papers.arxiv_2403_10751.LightCodeArchitecture
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LightCode Complexity Scaling, Modular Blocklength, and Interpretability Analysis

Formalization of parameter-count reduction across compact, zero-padded, and noisy-feedback
architectures, elementwise gradient clipping, noisy-feedback cumulative noise reconstruction,
modular sub-block error scaling, bit-throughput and decoder-width complexity trade-offs, boundary
versus interior PAM symbol error asymmetry, and $L^2$ linear regression interpretability from
Section VI-B Table I, Section VII-B Eq. (20), Section VIII-C Tables V–VII & Eqs. (21)–(22),
Section VIII-D Figs. 9–11 & Eq. (23), and Appendix A Table VIII of Ankireddy, Narayanan, and Kim,
*LightCode: Light Analytical and Neural Codes for Channels with Feedback* (`arXiv:2403.10751v1`).

## Main declarations

- **Parameter-count reduction, gradient clipping, and noisy-feedback inputs**:
  `figure_lightcode_tenfold_param_reduction` (`7433`),
  `padded_figure_lightcode_tenfold_param_reduction` (`7465`),
  `canonical_lightcode_paramCount_lt`, `canonical_lightcode_tenfold_param_reduction` (`7265`),
  `wide_mlp_lightcode_tenfold_param_reduction` (`7865`),
  `padded_figure_noisy_lightcode_tenfold_param_reduction` (`7753`),
  `figure_compact_noisy_lightcode_tenfold_param_reduction` (`7689`),
  `canonical_noisy_lightcode_tenfold_param_reduction` (`7553`),
  `clipGrad`, `clipGrad_def`, `abs_clipGrad_le`, `clipGrad_eq_self`, `canonical_clipGrad_le`,
  `abs_clipGrad_half_le`, `noisyRoundInput_eq_of_channel`, `noisyRoundInput_eq_of_channel_causal`,
  `noisyCompactRoundInput_eq_of_channel`, and `noisyCompactRoundInput_eq_of_channel_causal`.
- **Moderate blocklength modular scaling**:
  `modularBlockErrProb`, `modularBlockErrProb_def`, `modularBlockErrProb_eq`,
  `modular_subblock_error_prob`, `modular_subblock_decoder_error_prob`,
  `rate39_block51_errProb_bounds`, `rate39_block6_modular_vs_monolithic`,
  `modularBlockErrProb_nonneg`, `modularBlockErrProb_le_one`, `modularBlockErrProb_le_mul`,
  `modularBlockErrProb_mono_left`, `modularBlockErrProb_mono_right`, and
  `tendsto_modularBlockErrProb_atTop_one`.
- **Throughput and decoder-width complexity scaling**:
  `encoderBitThroughput`, `encoderBitThroughput_def`, `decoderBitThroughput`,
  `decoderBitThroughput_def`, `encoderBitThroughput_div`, `decoderBitThroughput_div`,
  `encoderBitThroughput_mono_throughput`, `decoderBitThroughput_mono_throughput`,
  `encoderBitThroughput_strictMono_throughput`, `decoderBitThroughput_strictMono_throughput`,
  `rate39_cpu_dec_throughput_speedup`, `decoderComplexityParamCount`,
  `decoderComplexityParamCount_def`, `decoderComplexityParamCount_eq_any`,
  `decoderComplexityParamCount_even`, `strictMono_decoderComplexityParamCount_dDec`,
  `strictMono_decoderComplexityParamCount_dMlp`, `decoderComplexityParamCount_lt_of_lt_of_le`,
  `strictMono_decoderComplexityParamCount`, `decoderComplexityParamCount_figure_values`,
  `decoderComplexityParamCount_padded_figure_values`, and
  `decoderComplexityParamCount_fixed_mlp8_values`.
- **Boundary PAM asymmetry and $L^2$ linear regression interpretability**:
  `pamSymbolErr`, `pamSymbolErr_def`, `pamSymbolErr_zero_eq`, `pamSymbolErr_last_eq`,
  `pamSymbolErr_interior_eq`, `pamSymbolErr_boundary_lt_interior`,
  `linearRegressionPred`, `linearRegressionPred_def`, `linearRegression_mse_pythagoras`,
  `linearRegression_mse_le`, `linear_encoder_zero_regression_mse`, `reluWitnessEncoder`,
  `reluWitnessEncoder_eval`, `reluWitnessEncoder_eval_const`, `reluWitnessEncoder_not_affine`, and
  `relu_encoder_nonzero_regression_residual`.

## Source correspondence

- Section VI-B Algorithm 3 & Table I, Section VII-C, Section VIII-C Table V, and Appendix B
  Figs. 12–14: `figure_lightcode_tenfold_param_reduction`,
  `padded_figure_lightcode_tenfold_param_reduction`, `canonical_lightcode_tenfold_param_reduction`,
  `wide_mlp_lightcode_tenfold_param_reduction`, noisy parameter-reduction theorems, `clipGrad`,
  `abs_clipGrad_le`, `clipGrad_eq_self`, `canonical_clipGrad_le`,
  `noisyRoundInput_eq_of_channel`, and `noisyCompactRoundInput_eq_of_channel`.
- Section VII-B Eq. (20) and Appendix A Table VIII:
  `modularBlockErrProb`, `modular_subblock_error_prob`, `rate39_block51_errProb_bounds`,
  `rate39_block6_modular_vs_monolithic`, `modularBlockErrProb_le_mul`,
  `modularBlockErrProb_mono_right`, and `tendsto_modularBlockErrProb_atTop_one`.
- Section VIII-C Tables V–VII & Eqs. (21)–(22):
  `encoderBitThroughput`, `decoderBitThroughput`, `decoderBitThroughput_div`,
  `rate39_cpu_dec_throughput_speedup`, `decoderComplexityParamCount`,
  `strictMono_decoderComplexityParamCount`, and exact integer parameter counts for
  `dDec ∈ {32, 16, 12, 8}` under compact `dIn = 11, dMlp = dDec / 2` (`7433, 4665, 4233, 3905`,
  where `4665, 4233, 3905` round to `4.7, 4.2, 3.9 × 10^3`), zero-padded
  `dIn = 12, dMlp = dDec / 2` (`7465, 4697, 4265, 3937`, where `4697, 4265, 3937` round to
  `4.7, 4.3, 3.9 × 10^3`), and fixed `dIn = 12, dMlp = 8` (`7265, 4697, 4295, 3989`).
- Section VIII-D Figs. 9–11 & Eq. (23):
  `pamSymbolErr`, `pamSymbolErr_zero_eq`, `pamSymbolErr_last_eq`, `pamSymbolErr_interior_eq`,
  `pamSymbolErr_boundary_lt_interior`, `linearRegressionPred`, `linearRegression_mse_pythagoras`,
  `linearRegression_mse_le`, `linear_encoder_zero_regression_mse`, and
  `relu_encoder_nonzero_regression_residual`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2403_10751

/-! ### Parameter-count reduction, gradient clipping, and noisy-feedback inputs -/

/-- Compact `11`-input rate-`3/9` LightCode (`7433` parameters) achieves a greater than `10×`
parameter reduction over Robust Coding (`8.6 × 10^4`) and GBAF (`9.1 × 10^4`). -/
theorem figure_lightcode_tenfold_param_reduction :
    10 * (figureNoiselessEncoder.paramCount + figureNoiselessDecoder.paramCount) < 86000 ∧
      10 * (figureNoiselessEncoder.paramCount + figureNoiselessDecoder.paramCount) < 91000 := by
  rw [figure_noiseless_paramCount]
  norm_num

/-- Zero-padded `12`-input rate-`3/9` LightCode with `dMlp = 16` (`7465` parameters) achieves a
greater than `10×` parameter reduction over Robust Coding (`8.6 × 10^4`) and GBAF
(`9.1 × 10^4`). -/
theorem padded_figure_lightcode_tenfold_param_reduction :
    10 * (canonicalNoiselessEncoder.paramCount +
        paddedFigureNoiselessDecoder.paramCount) < 86000 ∧
      10 * (canonicalNoiselessEncoder.paramCount +
        paddedFigureNoiselessDecoder.paramCount) < 91000 := by
  rw [padded_figure_noiseless_paramCount]
  norm_num

/-- Total parameter count of `canonicalNoiselessEncoder` and `canonicalNoiselessDecoder` (`7265`)
is strictly less than `7300`. -/
theorem canonical_lightcode_paramCount_lt :
    canonicalNoiselessEncoder.paramCount + canonicalNoiselessDecoder.paramCount < 7300 := by
  rw [canonical_noiseless_paramCount]
  norm_num

/-- Zero-padded `12`-input rate-`3/9` LightCode with `dMlp = 8` (`7265` parameters) achieves a
greater than `10×` parameter reduction over Robust Coding (`8.6 × 10^4`) and GBAF
(`9.1 × 10^4`). -/
theorem canonical_lightcode_tenfold_param_reduction :
    10 * (canonicalNoiselessEncoder.paramCount +
        canonicalNoiselessDecoder.paramCount) < 86000 ∧
      10 * (canonicalNoiselessEncoder.paramCount +
        canonicalNoiselessDecoder.paramCount) < 91000 := by
  rw [canonical_noiseless_paramCount]
  norm_num

/-- Wide-MLP (`dMlp = 32`) rate-`3/9` LightCode (`7865` parameters) achieves a greater than `10×`
parameter reduction over Robust Coding (`8.6 × 10^4`) and GBAF (`9.1 × 10^4`). -/
theorem wide_mlp_lightcode_tenfold_param_reduction :
    10 * (canonicalNoiselessEncoder.paramCount + wideMlpNoiselessDecoder.paramCount) < 86000 ∧
      10 * (canonicalNoiselessEncoder.paramCount + wideMlpNoiselessDecoder.paramCount) < 91000 := by
  rw [wide_mlp_noiseless_paramCount]
  norm_num

/-- Zero-padded `21`-input noisy-feedback rate-`3/9` LightCode with `dMlp = 16` (`7753`
parameters) achieves a greater than `10×` parameter reduction over Robust Coding (`8.6 × 10^4`)
and GBAF (`9.1 × 10^4`). -/
theorem padded_figure_noisy_lightcode_tenfold_param_reduction :
    canonicalNoisyEncoder.paramCount + paddedFigureNoiselessDecoder.paramCount = 7753 ∧
      10 * (canonicalNoisyEncoder.paramCount +
        paddedFigureNoiselessDecoder.paramCount) < 86000 ∧
      10 * (canonicalNoisyEncoder.paramCount +
        paddedFigureNoiselessDecoder.paramCount) < 91000 := by
  rw [canonicalNoisyEncoder_paramCount, paddedFigureNoiselessDecoder_paramCount]
  norm_num

/-- Compact `19`-input noisy-feedback rate-`3/9` LightCode with `dMlp = 16` (`7689` parameters)
achieves a greater than `10×` parameter reduction over Robust Coding (`8.6 × 10^4`) and GBAF
(`9.1 × 10^4`). -/
theorem figure_compact_noisy_lightcode_tenfold_param_reduction :
    figureCompactNoisyEncoder.paramCount + figureNoiselessDecoder.paramCount = 7689 ∧
      10 * (figureCompactNoisyEncoder.paramCount + figureNoiselessDecoder.paramCount) < 86000 ∧
      10 * (figureCompactNoisyEncoder.paramCount + figureNoiselessDecoder.paramCount) < 91000 := by
  rw [figureCompactNoisyEncoder_paramCount, figureNoiselessDecoder_paramCount]
  norm_num

/-- Zero-padded `21`-input noisy-feedback rate-`3/9` LightCode with `dMlp = 8` (`7553` parameters)
achieves a greater than `10×` parameter reduction over Robust Coding (`8.6 × 10^4`) and GBAF
(`9.1 × 10^4`). -/
theorem canonical_noisy_lightcode_tenfold_param_reduction :
    canonicalNoisyEncoder.paramCount + canonicalNoiselessDecoder.paramCount = 7553 ∧
      10 * (canonicalNoisyEncoder.paramCount + canonicalNoiselessDecoder.paramCount) < 86000 ∧
      10 * (canonicalNoisyEncoder.paramCount + canonicalNoiselessDecoder.paramCount) < 91000 := by
  rw [canonicalNoisyEncoder_paramCount, canonicalNoiselessDecoder_paramCount]
  norm_num

/-- Elementwise gradient clipping `max (-θ) (min θ g)` to the symmetric interval `[-θ, θ]`. -/
def clipGrad (θ g : ℝ) : ℝ :=
  max (-θ) (min θ g)

/-- Definitional unfolding of `clipGrad`. -/
@[simp]
theorem clipGrad_def (θ g : ℝ) :
    clipGrad θ g = max (-θ) (min θ g) := rfl

/-- For `0 ≤ θ`, the clipped gradient `clipGrad θ g` satisfies `|clipGrad θ g| ≤ θ`. -/
theorem abs_clipGrad_le {θ : ℝ} (hθ : 0 ≤ θ) (g : ℝ) :
    |clipGrad θ g| ≤ θ := by
  rw [clipGrad_def, abs_le]
  exact ⟨le_max_left (-θ) (min θ g), max_le (neg_le_self hθ) (min_le_left θ g)⟩

private theorem clipGrad_eq_self_of_bounds {θ g : ℝ} (hLo : -θ ≤ g) (hHi : g ≤ θ) :
    clipGrad θ g = g := by
  rw [clipGrad_def, min_eq_right hHi, max_eq_right hLo]

/-- Whenever `|g| ≤ θ`, gradient clipping leaves `g` unchanged. -/
theorem clipGrad_eq_self {θ g : ℝ} (hg : |g| ≤ θ) :
    clipGrad θ g = g := by
  obtain ⟨hLo, hHi⟩ := abs_le.mp hg
  exact clipGrad_eq_self_of_bounds hLo hHi

/-- Gradient clipping at the canonical threshold `canonicalTrainingHyperparams.gradClip` bounds
every gradient coordinate in magnitude by `1 / 2`. -/
theorem canonical_clipGrad_le (g : ℝ) :
    |clipGrad canonicalTrainingHyperparams.gradClip g| ≤ 1 / 2 := by
  rw [canonicalTrainingHyperparams_def]
  exact abs_clipGrad_le (by norm_num) g

/-- Explicit `θ = 1 / 2` gradient clipping bound `|clipGrad (1 / 2) g| ≤ 1 / 2`. -/
theorem abs_clipGrad_half_le (g : ℝ) :
    |clipGrad (1 / 2) g| ≤ 1 / 2 :=
  abs_clipGrad_le (by norm_num) g

/-- Under the noisy feedback channel relation `yTilde j = xHist j + nHist j + nTildeHist j`,
passing `fun j ↦ yTilde j - xHist j` as the noise history in `noisyRoundInput` equals
`noisyRoundInput K D i u xHist (fun j ↦ nHist j + nTildeHist j)`. -/
theorem noisyRoundInput_eq_of_channel (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (xHist yTilde nHist nTildeHist : Fin D → ℝ)
    (hy : ∀ j : Fin D, yTilde j = xHist j + nHist j + nTildeHist j) :
    noisyRoundInput K D i u xHist (fun j ↦ yTilde j - xHist j) =
      noisyRoundInput K D i u xHist (fun j ↦ nHist j + nTildeHist j) := by
  refine noisyRoundInput_causal K D i u xHist xHist
    (fun j ↦ yTilde j - xHist j) (fun j ↦ nHist j + nTildeHist j)
    (fun _ _ ↦ rfl) fun j _ ↦ ?_
  rw [hy j]
  ring

/-- Causal variant of `noisyRoundInput_eq_of_channel` requiring the noisy feedback channel
equation only for strictly earlier rounds `j < i`. -/
theorem noisyRoundInput_eq_of_channel_causal (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (xHist yTilde nHist nTildeHist : Fin D → ℝ)
    (hy : ∀ j : Fin D, j.val < i.val → yTilde j = xHist j + nHist j + nTildeHist j) :
    noisyRoundInput K D i u xHist (fun j ↦ yTilde j - xHist j) =
      noisyRoundInput K D i u xHist (fun j ↦ nHist j + nTildeHist j) := by
  refine noisyRoundInput_causal K D i u xHist xHist
    (fun j ↦ yTilde j - xHist j) (fun j ↦ nHist j + nTildeHist j)
    (fun _ _ ↦ rfl) fun j hj ↦ ?_
  rw [hy j hj]
  ring

/-- Compact-input counterpart of `noisyRoundInput_eq_of_channel`: subtracting `xHist` from
`yTilde` recovers `nHist + nTildeHist` inside `noisyCompactRoundInput`. -/
theorem noisyCompactRoundInput_eq_of_channel (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (xHist yTilde nHist nTildeHist : Fin D → ℝ)
    (hy : ∀ j : Fin D, yTilde j = xHist j + nHist j + nTildeHist j) :
    noisyCompactRoundInput K D i u xHist (fun j ↦ yTilde j - xHist j) =
      noisyCompactRoundInput K D i u xHist (fun j ↦ nHist j + nTildeHist j) := by
  refine noisyCompactRoundInput_causal K D i u xHist xHist
    (fun j ↦ yTilde j - xHist j) (fun j ↦ nHist j + nTildeHist j)
    (fun _ _ ↦ rfl) fun j _ ↦ ?_
  rw [hy j]
  ring

/-- Causal compact-input variant requiring `yTilde j = xHist j + nHist j + nTildeHist j` only for
strictly earlier rounds `j < i`. -/
theorem noisyCompactRoundInput_eq_of_channel_causal (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (xHist yTilde nHist nTildeHist : Fin D → ℝ)
    (hy : ∀ j : Fin D, j.val < i.val → yTilde j = xHist j + nHist j + nTildeHist j) :
    noisyCompactRoundInput K D i u xHist (fun j ↦ yTilde j - xHist j) =
      noisyCompactRoundInput K D i u xHist (fun j ↦ nHist j + nTildeHist j) := by
  refine noisyCompactRoundInput_causal K D i u xHist xHist
    (fun j ↦ yTilde j - xHist j) (fun j ↦ nHist j + nTildeHist j)
    (fun _ _ ↦ rfl) fun j hj ↦ ?_
  rw [hy j hj]
  ring

/-! ### Moderate blocklength modular scaling -/

/-- Overall block error probability `p_L = 1 - (1 - p_K)^l` for modular LightCode encoding
across `l` independent sub-blocks of length `K`, each with sub-block error probability `pK`. -/
def modularBlockErrProb (pK : ℝ) (l : ℕ) : ℝ :=
  InformationTheory.productBlockErrProb pK l

/-- Definitional unfolding of `modularBlockErrProb`. -/
@[simp]
theorem modularBlockErrProb_def (pK : ℝ) (l : ℕ) :
    modularBlockErrProb pK l = InformationTheory.productBlockErrProb pK l := rfl

/-- Closed-form polynomial expression `1 - (1 - pK) ^ l` for `modularBlockErrProb`. -/
theorem modularBlockErrProb_eq (pK : ℝ) (l : ℕ) :
    modularBlockErrProb pK l = 1 - (1 - pK) ^ l := by
  rw [modularBlockErrProb_def, InformationTheory.productBlockErrProb_def]

/-- On the `l`-fold product probability space `Fin l → Ω`, `l` independent sub-blocks decoded
independently with sub-block error event `E` (`pK = μ.real E`) have overall block error
probability `1 - (1 - μ.real E) ^ l`. -/
theorem modular_subblock_error_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (l : ℕ) {E : Set Ω} (hE : MeasurableSet E) :
    (Measure.pi (fun _ : Fin l ↦ μ)).real {ω : Fin l → Ω | ∃ r : Fin l, ω r ∈ E} =
      1 - (1 - μ.real E) ^ l := by
  rw [InformationTheory.measureReal_exists_mem_pi_eq_productBlockErrProb μ l hE,
    ← modularBlockErrProb_def, modularBlockErrProb_eq]

/-- Product-space block error probability for `l` independent `K`-bit sub-blocks decoded
independently by a sub-block decoder `dec : Ω → Fin (2 ^ K)` against message `msg`. -/
theorem modular_subblock_decoder_error_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K l : ℕ)
    (msg dec : Ω → Fin (2 ^ K)) (hMeas : MeasurableSet {ω | dec ω ≠ msg ω}) :
    (Measure.pi (fun _ : Fin l ↦ μ)).real
        {ω : Fin l → Ω | (fun r ↦ dec (ω r)) ≠ (fun r ↦ msg (ω r))} =
      1 - (1 - μ.real {ω | dec ω ≠ msg ω}) ^ l := by
  have hEvent : {ω : Fin l → Ω | (fun r ↦ dec (ω r)) ≠ (fun r ↦ msg (ω r))} =
      {ω : Fin l → Ω | ∃ r : Fin l, ω r ∈ {ω₀ | dec ω₀ ≠ msg ω₀}} := by
    ext ω
    simp [Function.ne_iff]
  rw [hEvent]
  exact modular_subblock_error_prob μ l hMeas

/-- Nonnegativity of `modularBlockErrProb pK l` when `0 ≤ pK ≤ 1`. -/
theorem modularBlockErrProb_nonneg {pK : ℝ} (hp0 : 0 ≤ pK) (hp1 : pK ≤ 1) (l : ℕ) :
    0 ≤ modularBlockErrProb pK l := by
  rw [modularBlockErrProb_def]
  exact InformationTheory.productBlockErrProb_nonneg hp0 hp1 l

/-- Upper bound `modularBlockErrProb pK l ≤ 1` when `pK ≤ 1`. -/
theorem modularBlockErrProb_le_one {pK : ℝ} (hp1 : pK ≤ 1) (l : ℕ) :
    modularBlockErrProb pK l ≤ 1 := by
  rw [modularBlockErrProb_def]
  exact InformationTheory.productBlockErrProb_le_one hp1 l

/-- Union bound `modularBlockErrProb pK l ≤ l * pK` for `pK ≤ 1`. -/
theorem modularBlockErrProb_le_mul {pK : ℝ} (hp1 : pK ≤ 1) (l : ℕ) :
    modularBlockErrProb pK l ≤ l * pK := by
  rw [modularBlockErrProb_def]
  exact InformationTheory.productBlockErrProb_le_mul hp1 l

/-- Monotonicity of `modularBlockErrProb` in the sub-block error probability `pK ≤ 1`. -/
theorem modularBlockErrProb_mono_left {p₁ p₂ : ℝ} (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) (l : ℕ) :
    modularBlockErrProb p₁ l ≤ modularBlockErrProb p₂ l := by
  rw [modularBlockErrProb_def, modularBlockErrProb_def]
  exact InformationTheory.productBlockErrProb_mono_left hp₁₂ hp₂ l

/-- Monotonicity of `modularBlockErrProb` in the number of sub-blocks `l` for `0 ≤ pK ≤ 1`. -/
theorem modularBlockErrProb_mono_right {pK : ℝ} (hp0 : 0 ≤ pK) (hp1 : pK ≤ 1)
    {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    modularBlockErrProb pK l₁ ≤ modularBlockErrProb pK l₂ := by
  rw [modularBlockErrProb_def, modularBlockErrProb_def]
  exact InformationTheory.productBlockErrProb_mono_right hp0 hp1 hl

/-- As the number of independent sub-blocks `l → ∞` with `0 < pK ≤ 1`,
`modularBlockErrProb pK l` converges to `1`. -/
theorem tendsto_modularBlockErrProb_atTop_one {pK : ℝ} (hp0 : 0 < pK) (hp1 : pK ≤ 1) :
    Filter.Tendsto (modularBlockErrProb pK) Filter.atTop (nhds 1) :=
  (InformationTheory.tendsto_productBlockErrProb_atTop_one hp0 hp1).congr fun l ↦
    (modularBlockErrProb_def pK l).symm

/-- At forward SNR `-1.0` dB (`p₃ = 4.5 × 10⁻¹⁰`), modular rate-`3/9` LightCode over `L = 51`
bits (`l = 17` sub-blocks) achieves block error probability strictly between `7 × 10⁻⁹` and
`8 × 10⁻⁹`. -/
theorem rate39_block51_errProb_bounds :
    7 / 10 ^ 9 < modularBlockErrProb (45 / 10 ^ 11) 17 ∧
      modularBlockErrProb (45 / 10 ^ 11) 17 < 8 / 10 ^ 9 := by
  rw [modularBlockErrProb_eq]
  norm_num

/-- At forward SNR `-1.0` dB (`p₃ = 4.5 × 10⁻¹⁰`), modular rate-`3/9` LightCode over `L = 6` bits
(`l = 2` sub-blocks) has exact block error probability `9 / 10 ^ 10 - (45 / 10 ^ 11) ^ 2`, which
is strictly below the monolithic `K = 6` LightCode error probability `2.4 × 10⁻⁶`. -/
theorem rate39_block6_modular_vs_monolithic :
    modularBlockErrProb (45 / 10 ^ 11) 2 = 9 / 10 ^ 10 - (45 / 10 ^ 11) ^ 2 ∧
      modularBlockErrProb (45 / 10 ^ 11) 2 < 24 / 10 ^ 7 := by
  rw [modularBlockErrProb_eq]
  norm_num

/-! ### Throughput and decoder-width complexity scaling -/

/-- Encoder information bit throughput `T_{EK} = (K / D) * T_E` (bits/sec) for a rate-`K/D` code
with encoder symbol throughput `TE`. -/
noncomputable def encoderBitThroughput (K D : ℕ) (TE : ℝ) : ℝ :=
  ((K : ℝ) / D) * TE

/-- Definitional unfolding of `encoderBitThroughput`. -/
@[simp]
theorem encoderBitThroughput_def (K D : ℕ) (TE : ℝ) :
    encoderBitThroughput K D TE = ((K : ℝ) / D) * TE := rfl

/-- Decoder information bit throughput `T_{DK} = (K / D) * T_D` (bits/sec) for a rate-`K/D` code
with decoder symbol throughput `TD`. -/
noncomputable def decoderBitThroughput (K D : ℕ) (TD : ℝ) : ℝ :=
  ((K : ℝ) / D) * TD

/-- Definitional unfolding of `decoderBitThroughput`. -/
@[simp]
theorem decoderBitThroughput_def (K D : ℕ) (TD : ℝ) :
    decoderBitThroughput K D TD = ((K : ℝ) / D) * TD := rfl

/-- For fixed positive rate parameters `0 < K` and `0 < D`, the ratio of encoder bit throughputs
equals the ratio of raw symbol throughputs `TE₂ / TE₁`. -/
theorem encoderBitThroughput_div {K D : ℕ} (hK : 0 < K) (hD : 0 < D)
    {TE₁ : ℝ} (hTE₁ : TE₁ ≠ 0) (TE₂ : ℝ) :
    encoderBitThroughput K D TE₂ / encoderBitThroughput K D TE₁ = TE₂ / TE₁ := by
  rw [encoderBitThroughput_def, encoderBitThroughput_def]
  have hKNe : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hDNe : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp

/-- For fixed positive rate parameters `0 < K` and `0 < D`, the ratio of decoder bit throughputs
equals the ratio of raw symbol throughputs `TD₂ / TD₁`. -/
theorem decoderBitThroughput_div {K D : ℕ} (hK : 0 < K) (hD : 0 < D)
    {TD₁ : ℝ} (hTD₁ : TD₁ ≠ 0) (TD₂ : ℝ) :
    decoderBitThroughput K D TD₂ / decoderBitThroughput K D TD₁ = TD₂ / TD₁ := by
  rw [decoderBitThroughput_def, decoderBitThroughput_def]
  have hKNe : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hDNe : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp

/-- Monotonicity of `encoderBitThroughput` in the raw symbol throughput `TE`. -/
theorem encoderBitThroughput_mono_throughput (K D : ℕ) {TE₁ TE₂ : ℝ} (hTE : TE₁ ≤ TE₂) :
    encoderBitThroughput K D TE₁ ≤ encoderBitThroughput K D TE₂ := by
  rw [encoderBitThroughput_def, encoderBitThroughput_def]
  exact mul_le_mul_of_nonneg_left hTE (by positivity)

/-- Monotonicity of `decoderBitThroughput` in the raw symbol throughput `TD`. -/
theorem decoderBitThroughput_mono_throughput (K D : ℕ) {TD₁ TD₂ : ℝ} (hTD : TD₁ ≤ TD₂) :
    decoderBitThroughput K D TD₁ ≤ decoderBitThroughput K D TD₂ := by
  rw [decoderBitThroughput_def, decoderBitThroughput_def]
  exact mul_le_mul_of_nonneg_left hTD (by positivity)

/-- Strict monotonicity of `encoderBitThroughput` in `TE` when `0 < K` and `0 < D`. -/
theorem encoderBitThroughput_strictMono_throughput {K D : ℕ} (hK : 0 < K) (hD : 0 < D)
    {TE₁ TE₂ : ℝ} (hTE : TE₁ < TE₂) :
    encoderBitThroughput K D TE₁ < encoderBitThroughput K D TE₂ := by
  rw [encoderBitThroughput_def, encoderBitThroughput_def]
  have hRatePos : 0 < (K : ℝ) / D := div_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hD)
  exact mul_lt_mul_of_pos_left hTE hRatePos

/-- Strict monotonicity of `decoderBitThroughput` in `TD` when `0 < K` and `0 < D`. -/
theorem decoderBitThroughput_strictMono_throughput {K D : ℕ} (hK : 0 < K) (hD : 0 < D)
    {TD₁ TD₂ : ℝ} (hTD : TD₁ < TD₂) :
    decoderBitThroughput K D TD₁ < decoderBitThroughput K D TD₂ := by
  rw [decoderBitThroughput_def, decoderBitThroughput_def]
  have hRatePos : 0 < (K : ℝ) / D := div_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hD)
  exact mul_lt_mul_of_pos_left hTD hRatePos

/-- CPU decoder throughput speedup of rate-`3/9` LightCode (`1.3 × 10^7` sym/s) over Robust Coding
(`7.6 × 10^4` sym/s) exceeds `171×`. -/
theorem rate39_cpu_dec_throughput_speedup :
    171 < decoderBitThroughput 3 9 (13 * 10 ^ 6) /
      decoderBitThroughput 3 9 (76 * 10 ^ 3) := by
  rw [decoderBitThroughput_div (by decide) (by decide) (by norm_num)]
  norm_num

/-- Total trainable parameter count of a rate-`3/9` `dIn`-input LightCode encoder (`dHidden = 32`,
`dFeat = 16`) and `9`-input decoder (`dHidden = dDec`, `dFeat = dDec / 2`, MLP head width `dMlp`,
`K = 3`), evaluated on genuine `LightCodeEncoder` and `LightCodeDecoder` instances. -/
def decoderComplexityParamCount (dIn dDec dMlp : ℕ) : ℕ :=
  (rate39Encoder dIn).paramCount + (rate39ScaledDecoder 9 dDec dMlp).paramCount

/-- Definitional unfolding of `decoderComplexityParamCount`. -/
@[simp]
theorem decoderComplexityParamCount_def (dIn dDec dMlp : ℕ) :
    decoderComplexityParamCount dIn dDec dMlp =
      (rate39Encoder dIn).paramCount + (rate39ScaledDecoder 9 dDec dMlp).paramCount := rfl

/-- Any `LightCodeEncoder dIn 32 16` and `LightCodeDecoder 9 dDec (dDec / 2) dMlp 3` have combined
parameter count equal to `decoderComplexityParamCount dIn dDec dMlp`. -/
theorem decoderComplexityParamCount_eq_any (dIn dDec dMlp : ℕ)
    (enc : LightCodeEncoder dIn 32 16)
    (dec : LightCodeDecoder 9 dDec (dDec / 2) dMlp 3) :
    enc.paramCount + dec.paramCount = decoderComplexityParamCount dIn dDec dMlp := rfl

/-- Closed-form polynomial expression for `decoderComplexityParamCount dIn (2 * k) dMlp` at even
decoder hidden widths `dDec = 2 * k`. -/
theorem decoderComplexityParamCount_even (dIn k dMlp : ℕ) :
    decoderComplexityParamCount dIn (2 * k) dMlp =
      32 * dIn + 12 * k * k + 25 * k + k * dMlp + 9 * dMlp + 3209 := by
  rw [decoderComplexityParamCount_def, LightCodeEncoder.paramCount_eq,
    LightCodeDecoder.paramCount_eq, FeatureExtractor.paramCount_eq, FeatureExtractor.paramCount_eq,
    FeatureExtractor.weightCount_eq, FeatureExtractor.weightCount_eq,
    Nat.mul_div_right k two_pos]
  ring

/-- For fixed `dIn` and `dMlp`, `decoderComplexityParamCount dIn · dMlp` is strictly increasing in
the decoder hidden width `dDec`. -/
theorem strictMono_decoderComplexityParamCount_dDec (dIn dMlp : ℕ) :
    StrictMono (fun dDec ↦ decoderComplexityParamCount dIn dDec dMlp) := by
  intro d₁ d₂ hd
  dsimp only
  rw [decoderComplexityParamCount_def, decoderComplexityParamCount_def]
  simp only [LightCodeEncoder.paramCount_eq, LightCodeDecoder.paramCount_eq,
    FeatureExtractor.paramCount_eq, FeatureExtractor.weightCount_eq]
  have hd_le : d₁ ≤ d₂ := Nat.le_of_lt hd
  have hdiv_le : d₁ / 2 ≤ d₂ / 2 := Nat.div_le_div_right hd_le
  have hmul9 : d₁ * 9 < d₂ * 9 := Nat.mul_lt_mul_of_pos_right hd (by decide)
  have hsq : d₁ * d₁ ≤ d₂ * d₂ := Nat.mul_le_mul hd_le hd_le
  have hfeat : (d₁ / 2) * (d₁ + d₁) ≤ (d₂ / 2) * (d₂ + d₂) :=
    Nat.mul_le_mul hdiv_le (Nat.add_le_add hd_le hd_le)
  have hmlp : (d₁ / 2) * dMlp ≤ (d₂ / 2) * dMlp := Nat.mul_le_mul_right dMlp hdiv_le
  omega

/-- For fixed `dIn` and `dDec`, `decoderComplexityParamCount dIn dDec` is strictly increasing in
the decoder MLP head width `dMlp`. -/
theorem strictMono_decoderComplexityParamCount_dMlp (dIn dDec : ℕ) :
    StrictMono (decoderComplexityParamCount dIn dDec) := by
  intro m₁ m₂ hm
  rw [decoderComplexityParamCount_def, decoderComplexityParamCount_def]
  simp only [LightCodeEncoder.paramCount_eq, LightCodeDecoder.paramCount_eq,
    FeatureExtractor.paramCount_eq, FeatureExtractor.weightCount_eq]
  have hfeat : (dDec / 2) * m₁ ≤ (dDec / 2) * m₂ := Nat.mul_le_mul_left _ hm.le
  have h8 : m₁ * 2 ^ 3 < m₂ * 2 ^ 3 := Nat.mul_lt_mul_of_pos_right hm (by decide)
  omega

/-- Joint strict monotonicity of `decoderComplexityParamCount` when `d₁ < d₂` and `m₁ ≤ m₂`. -/
theorem decoderComplexityParamCount_lt_of_lt_of_le {dIn d₁ d₂ m₁ m₂ : ℕ}
    (hd : d₁ < d₂) (hm : m₁ ≤ m₂) :
    decoderComplexityParamCount dIn d₁ m₁ < decoderComplexityParamCount dIn d₂ m₂ := by
  rcases eq_or_lt_of_le hm with rfl | hmlt
  · exact strictMono_decoderComplexityParamCount_dDec dIn m₁ hd
  · exact (strictMono_decoderComplexityParamCount_dDec dIn m₁ hd).trans
      (strictMono_decoderComplexityParamCount_dMlp dIn d₂ hmlt)

/-- Coupled decoder scaling `dDec ↦ decoderComplexityParamCount dIn dDec (dDec / 2)` is strictly
increasing with `dDec`. -/
theorem strictMono_decoderComplexityParamCount (dIn : ℕ) :
    StrictMono (fun dDec ↦ decoderComplexityParamCount dIn dDec (dDec / 2)) := fun _ _ hd ↦
  decoderComplexityParamCount_lt_of_lt_of_le hd (Nat.div_le_div_right hd.le)

/-- Exact parameter counts for `dDec ∈ {32, 16, 12, 8}` under compact `11`-input encoder and
coupled `dMlp = dDec / 2` decoder scaling (`7433, 4665, 4233, 3905`, where `4665, 4233, 3905`
round to `4.7 × 10^3`, `4.2 × 10^3`, and `3.9 × 10^3`). -/
theorem decoderComplexityParamCount_figure_values :
    decoderComplexityParamCount 11 32 16 = 7433 ∧
      decoderComplexityParamCount 11 16 8 = 4665 ∧
      decoderComplexityParamCount 11 12 6 = 4233 ∧
      decoderComplexityParamCount 11 8 4 = 3905 := by
  decide

/-- Exact parameter counts for `dDec ∈ {32, 16, 12, 8}` under zero-padded `12`-input encoder and
coupled `dMlp = dDec / 2` decoder scaling (`7465, 4697, 4265, 3937`, where `4697, 4265, 3937`
round to `4.7 × 10^3`, `4.3 × 10^3`, and `3.9 × 10^3`). -/
theorem decoderComplexityParamCount_padded_figure_values :
    decoderComplexityParamCount 12 32 16 = 7465 ∧
      decoderComplexityParamCount 12 16 8 = 4697 ∧
      decoderComplexityParamCount 12 12 6 = 4265 ∧
      decoderComplexityParamCount 12 8 4 = 3937 := by
  decide

/-- Exact parameter counts for `dDec ∈ {32, 16, 12, 8}` under zero-padded `12`-input encoder and
fixed `dMlp = 8` decoder head (`7265, 4697, 4295, 3989`). -/
theorem decoderComplexityParamCount_fixed_mlp8_values :
    decoderComplexityParamCount 12 32 8 = 7265 ∧
      decoderComplexityParamCount 12 16 8 = 4697 ∧
      decoderComplexityParamCount 12 12 8 = 4295 ∧
      decoderComplexityParamCount 12 8 8 = 3989 := by
  decide

/-! ### Boundary PAM asymmetry and L^2 linear regression interpretability -/

/-- AWGN symbol error probability of the `m`-th point in a unit-average-power `2 ^ K`-ary PAM
constellation under minimum-distance detection and additive noise variance `v`. -/
noncomputable def pamSymbolErr (K : ℕ) (v : ℝ≥0) (m : Fin (2 ^ K)) : ℝ :=
  (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
    {y | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ m}

/-- Definitional unfolding of `pamSymbolErr`. -/
@[simp]
theorem pamSymbolErr_def (K : ℕ) (v : ℝ≥0) (m : Fin (2 ^ K)) :
    pamSymbolErr K v m =
      (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
        {y | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ m} := rfl

private lemma gaussianReal_real_Ioi_add {v : ℝ≥0} (hv : 0 < v) (μ d : ℝ) :
    (gaussianReal μ v).real (Set.Ioi (μ + d)) = gaussianQ (d / √(v : ℝ)) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv.ne' (μ + d),
    ProbabilityTheory.gaussianQ_eq_cdf_neg]
  congr 1
  ring

private lemma gaussianReal_real_Iic_sub {v : ℝ≥0} (hv : 0 < v) (μ d : ℝ) :
    (gaussianReal μ v).real (Set.Iic (μ - d)) = gaussianQ (d / √(v : ℝ)) := by
  rw [← ProbabilityTheory.cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv.ne' (μ - d),
    ProbabilityTheory.gaussianQ_eq_cdf_neg]
  congr 1
  ring

private lemma two_le_pow_two_of_two_le {K : ℕ} (hK : 2 ≤ K) : 2 ≤ 2 ^ K := by
  calc
    2 ≤ 2 ^ 2 := by decide
    _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK

/-- Left boundary symbol `0` of `2 ^ K`-ary PAM (`K ≥ 2`) tolerates arbitrarily negative AWGN
noise and incurs single-tail error probability `gaussianQ (pamScale K / √v)`. -/
theorem pamSymbolErr_zero_eq {K : ℕ} (hK : 2 ≤ K) {v : ℝ≥0} (hv : 0 < v) :
    pamSymbolErr K v ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ =
      gaussianQ (InformationTheory.pamScale K / √(v : ℝ)) := by
  have hM : 2 ≤ 2 ^ K := two_le_pow_two_of_two_le hK
  rw [pamSymbolErr_def, InformationTheory.pamBinaryPoint_def, InformationTheory.pamScale_def]
  have hSet :
      {y | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠
        ⟨0, Nat.pos_of_ne_zero (by positivity)⟩} =
        Set.Ioi (InformationTheory.pamPoint (2 ^ K) ⟨0, by omega⟩ +
          InformationTheory.pamSpacing (2 ^ K)) := by
    ext y
    change InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ ⟨0, by omega⟩ ↔
      InformationTheory.pamPoint (2 ^ K) ⟨0, by omega⟩ +
        InformationTheory.pamSpacing (2 ^ K) < y
    rw [ne_eq, InformationTheory.pamNearestIndex_eq_zero_iff hM y, not_le]
  rw [hSet, gaussianReal_real_Ioi_add hv]

/-- Right boundary symbol `2 ^ K - 1` of `2 ^ K`-ary PAM (`K ≥ 2`) tolerates arbitrarily positive
AWGN noise and incurs single-tail error probability `gaussianQ (pamScale K / √v)`. -/
theorem pamSymbolErr_last_eq {K : ℕ} (hK : 2 ≤ K) {v : ℝ≥0} (hv : 0 < v) :
    pamSymbolErr K v ⟨2 ^ K - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ =
      gaussianQ (InformationTheory.pamScale K / √(v : ℝ)) := by
  have hM : 2 ≤ 2 ^ K := two_le_pow_two_of_two_le hK
  rw [pamSymbolErr_def, InformationTheory.pamBinaryPoint_def, InformationTheory.pamScale_def]
  have hSet :
      {y | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠
        ⟨2 ^ K - 1, Nat.sub_lt (by positivity) zero_lt_one⟩} =
        Set.Iic (InformationTheory.pamPoint (2 ^ K)
          ⟨2 ^ K - 1, Nat.sub_lt (by omega) zero_lt_one⟩ -
          InformationTheory.pamSpacing (2 ^ K)) := by
    ext y
    change InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠
        ⟨2 ^ K - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ↔
      y ≤ InformationTheory.pamPoint (2 ^ K) ⟨2 ^ K - 1, Nat.sub_lt (by omega) zero_lt_one⟩ -
        InformationTheory.pamSpacing (2 ^ K)
    rw [ne_eq, InformationTheory.pamNearestIndex_eq_last_iff hM y, not_lt]
  rw [hSet, gaussianReal_real_Iic_sub hv]

/-- Interior symbols `0 < m.1` and `m.1 + 1 < 2 ^ K` of `2 ^ K`-ary PAM (`K ≥ 2`) fail on both
upper and lower decision thresholds, incurring two-sided error probability
`2 * gaussianQ (pamScale K / √v)`. -/
theorem pamSymbolErr_interior_eq {K : ℕ} (hK : 2 ≤ K) {v : ℝ≥0} (hv : 0 < v)
    (m : Fin (2 ^ K)) (hm0 : 0 < m.1) (hmMax : m.1 + 1 < 2 ^ K) :
    pamSymbolErr K v m = 2 * gaussianQ (InformationTheory.pamScale K / √(v : ℝ)) := by
  have hM : 2 ≤ 2 ^ K := two_le_pow_two_of_two_le hK
  set d : ℝ := InformationTheory.pamSpacing (2 ^ K)
  set μ : ℝ := InformationTheory.pamPoint (2 ^ K) m
  have hd : 0 < d := InformationTheory.pamSpacing_pos hM
  rw [pamSymbolErr_def, InformationTheory.pamBinaryPoint_def, InformationTheory.pamScale_def]
  have hSet : {y | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ m} =
      Set.Iic (μ - d) ∪ Set.Ioi (μ + d) := by
    ext y
    change InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ m ↔
      y ≤ μ - d ∨ μ + d < y
    rw [ne_eq, InformationTheory.pamNearestIndex_eq_interior_iff hM m hm0 hmMax y,
      not_and_or, not_lt, not_le]
  have hDisj : Disjoint (Set.Iic (μ - d)) (Set.Ioi (μ + d)) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
      linarith [Set.mem_Iic.mp hy1, Set.mem_Ioi.mp hy2]
  change (gaussianReal μ v).real
    {y | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ m} =
    2 * gaussianQ (d / √(v : ℝ))
  rw [hSet, MeasureTheory.measureReal_union hDisj measurableSet_Ioi,
    gaussianReal_real_Iic_sub hv, gaussianReal_real_Ioi_add hv, two_mul]

/-- Every boundary symbol (`b = 0` or `b = 2 ^ K - 1`) of `2 ^ K`-ary PAM (`K ≥ 2`) has strictly
lower AWGN symbol error probability than any interior symbol `m`. -/
theorem pamSymbolErr_boundary_lt_interior {K : ℕ} (hK : 2 ≤ K) {v : ℝ≥0} (hv : 0 < v)
    (b m : Fin (2 ^ K)) (hb : b.1 = 0 ∨ b.1 = 2 ^ K - 1)
    (hm0 : 0 < m.1) (hmMax : m.1 + 1 < 2 ^ K) :
    pamSymbolErr K v b < pamSymbolErr K v m := by
  have hInt := pamSymbolErr_interior_eq hK hv m hm0 hmMax
  have hQPos : 0 < gaussianQ (InformationTheory.pamScale K / √(v : ℝ)) :=
    ProbabilityTheory.gaussianQ_pos _
  rcases hb with hb0 | hbLast
  · have hbEq : b = ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ := Fin.ext hb0
    rw [hbEq, pamSymbolErr_zero_eq hK hv, hInt]
    linarith
  · have hbEq : b = ⟨2 ^ K - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ := Fin.ext hbLast
    rw [hbEq, pamSymbolErr_last_eq hK hv, hInt]
    linarith

/-- Linear regression predictor `\hat{x}_{i+1} = ∑_{j=0}^{i-1} (α_j x_j + β_j n_j) + c`
approximating the round-`(i+1)` encoder output from past symbols `xHist` and noises `nHist`. -/
def linearRegressionPred {i : ℕ} (α β : Fin i → ℝ) (c : ℝ)
    (xHist nHist : Fin i → ℝ) : ℝ :=
  (∑ j : Fin i, (α j * xHist j + β j * nHist j)) + c

/-- Definitional unfolding of `linearRegressionPred`. -/
@[simp]
theorem linearRegressionPred_def {i : ℕ} (α β : Fin i → ℝ) (c : ℝ)
    (xHist nHist : Fin i → ℝ) :
    linearRegressionPred α β c xHist nHist =
      (∑ j : Fin i, (α j * xHist j + β j * nHist j)) + c := rfl

/-- Pythagorean decomposition of $L^2(\mu)$ mean squared error for linear regression: when
`predOpt - pred` is orthogonal in $L^2(\mu)$ to the residual `xNext - predOpt`, the MSE of
`pred` splits orthogonally into `MSE(predOpt) + ‖predOpt - pred‖_{L^2}^2`. -/
theorem linearRegression_mse_pythagoras {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {xNext predOpt pred : Ω → ℝ}
    (hx : MemLp xNext 2 μ) (hOpt : MemLp predOpt 2 μ) (hPred : MemLp pred 2 μ)
    (hOrth : ∫ ω, (xNext ω - predOpt ω) * (predOpt ω - pred ω) ∂μ = 0) :
    ∫ ω, (xNext ω - pred ω) ^ 2 ∂μ =
      ∫ ω, (xNext ω - predOpt ω) ^ 2 ∂μ + ∫ ω, (predOpt ω - pred ω) ^ 2 ∂μ := by
  have hResMem : MemLp (fun ω ↦ xNext ω - predOpt ω) 2 μ := hx.sub hOpt
  have hDiffMem : MemLp (fun ω ↦ predOpt ω - pred ω) 2 μ := hOpt.sub hPred
  have hResSqInt : Integrable (fun ω ↦ (xNext ω - predOpt ω) ^ 2) μ :=
    hResMem.integrable_sq
  have hDiffSqInt : Integrable (fun ω ↦ (predOpt ω - pred ω) ^ 2) μ :=
    hDiffMem.integrable_sq
  have hCrossInt : Integrable (fun ω ↦ 2 * ((xNext ω - predOpt ω) * (predOpt ω - pred ω))) μ :=
    (hResMem.integrable_mul hDiffMem).const_mul 2
  have hExpand : (fun ω ↦ (xNext ω - pred ω) ^ 2) =
      fun ω ↦ (xNext ω - predOpt ω) ^ 2 +
        2 * ((xNext ω - predOpt ω) * (predOpt ω - pred ω)) +
        (predOpt ω - pred ω) ^ 2 := by
    funext ω
    ring
  have hAdd1 : (∫ ω, ((xNext ω - predOpt ω) ^ 2 +
      2 * ((xNext ω - predOpt ω) * (predOpt ω - pred ω)) +
      (predOpt ω - pred ω) ^ 2) ∂μ) =
      (∫ ω, ((xNext ω - predOpt ω) ^ 2 +
        2 * ((xNext ω - predOpt ω) * (predOpt ω - pred ω))) ∂μ) +
      ∫ ω, (predOpt ω - pred ω) ^ 2 ∂μ :=
    integral_add (hResSqInt.add hCrossInt) hDiffSqInt
  have hAdd2 : (∫ ω, ((xNext ω - predOpt ω) ^ 2 +
      2 * ((xNext ω - predOpt ω) * (predOpt ω - pred ω))) ∂μ) =
      (∫ ω, (xNext ω - predOpt ω) ^ 2 ∂μ) +
      ∫ ω, 2 * ((xNext ω - predOpt ω) * (predOpt ω - pred ω)) ∂μ :=
    integral_add hResSqInt hCrossInt
  rw [hExpand, hAdd1, hAdd2, integral_const_mul, hOrth, mul_zero, add_zero]

/-- $L^2(\mu)$ optimality of the orthogonal regression predictor `predOpt`: any square-integrable
predictor `pred` with `predOpt - pred ⊥ xNext - predOpt` has MSE at least that of `predOpt`. -/
theorem linearRegression_mse_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {xNext predOpt pred : Ω → ℝ}
    (hx : MemLp xNext 2 μ) (hOpt : MemLp predOpt 2 μ) (hPred : MemLp pred 2 μ)
    (hOrth : ∫ ω, (xNext ω - predOpt ω) * (predOpt ω - pred ω) ∂μ = 0) :
    ∫ ω, (xNext ω - predOpt ω) ^ 2 ∂μ ≤ ∫ ω, (xNext ω - pred ω) ^ 2 ∂μ := by
  rw [linearRegression_mse_pythagoras μ hx hOpt hPred hOrth]
  exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg (predOpt ω - pred ω))

/-- Any affine feedback encoding rule `xNext ω = linearRegressionPred α β c (xHist · ω) (nHist · ω)`
attains exact zero linear-regression MSE. -/
theorem linear_encoder_zero_regression_mse {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {i : ℕ} (α β : Fin i → ℝ) (c : ℝ)
    (xHist nHist : Fin i → Ω → ℝ) (xNext : Ω → ℝ)
    (hxNext : ∀ ω, xNext ω =
      linearRegressionPred α β c (fun j ↦ xHist j ω) (fun j ↦ nHist j ω)) :
    ∫ ω, (xNext ω - linearRegressionPred α β c (fun j ↦ xHist j ω) (fun j ↦ nHist j ω)) ^ 2
      ∂μ = 0 := by
  have hZero : (fun ω ↦
      (xNext ω - linearRegressionPred α β c (fun j ↦ xHist j ω) (fun j ↦ nHist j ω)) ^ 2) =
      fun _ ↦ (0 : ℝ) := by
    funext ω
    rw [hxNext ω, sub_self, zero_pow two_ne_zero]
  rw [hZero, integral_zero]

/-- Concrete `LightCodeEncoder 12 32 16` witness routing coordinate `0` through the positive ReLU
branch of `FeatureExtractor.eval` and linear scalar readout `LightCodeEncoder.eval`. -/
def reluWitnessEncoder : LightCodeEncoder 12 32 16 where
  fe :=
    { w1 := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
      b1 := fun _ ↦ 0
      w2 := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
      b2 := fun _ ↦ 0
      w3 := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
      b3 := fun _ ↦ 0
      w4 := Matrix.of fun i j ↦ if i = 0 ∧ j = Fin.castAdd 32 0 then 1 else 0
      b4 := fun _ ↦ 0 }
  wOut := fun j ↦ if j = 0 then 1 else 0
  bOut := 0

private lemma singleEntry_affineMap_zero_self {m n : ℕ} (r₀ : Fin m) (c₀ : Fin n)
    (x : Fin n → ℝ) :
    affineMap (Matrix.of fun r c ↦ if r = r₀ ∧ c = c₀ then (1 : ℝ) else 0)
      (fun _ ↦ 0) x r₀ = x c₀ := by
  rw [affineMap_apply, add_zero, Finset.sum_eq_single c₀]
  · simp
  · intro c _ hc
    simp [hc]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ c₀))

/-- `reluWitnessEncoder` evaluates to `max 0 (x 0)` on every input vector `x : Fin 12 → ℝ`. -/
theorem reluWitnessEncoder_eval (x : Fin 12 → ℝ) :
    reluWitnessEncoder.eval x = max 0 (x 0) := by
  rw [LightCodeEncoder.eval_def]
  have hHead : (∑ j : Fin 16, reluWitnessEncoder.wOut j * reluWitnessEncoder.fe.eval x j) +
      reluWitnessEncoder.bOut = reluWitnessEncoder.fe.eval x 0 := by
    dsimp only [reluWitnessEncoder]
    rw [add_zero, Finset.sum_eq_single (0 : Fin 16)]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hHead, FeatureExtractor.eval_apply]
  dsimp only [reluWitnessEncoder]
  rw [reluLayer_apply, singleEntry_affineMap_zero_self 0 (Fin.castAdd 32 0),
    Fin.append_left, reluLayer_apply, singleEntry_affineMap_zero_self 0 0,
    reluLayer_apply, singleEntry_affineMap_zero_self 0 0,
    reluLayer_apply, singleEntry_affineMap_zero_self 0 0]
  simp only [max_eq_right (le_max_left 0 (x 0))]

/-- On constant inputs `fun _ ↦ t`, `reluWitnessEncoder` evaluates to `max 0 t`. -/
theorem reluWitnessEncoder_eval_const (t : ℝ) :
    reluWitnessEncoder.eval (fun _ ↦ t) = max 0 t :=
  reluWitnessEncoder_eval (fun _ ↦ t)

/-- The ReLU response `t ↦ reluWitnessEncoder.eval (fun _ ↦ t)` is not an affine function on
`ℝ`. -/
theorem reluWitnessEncoder_not_affine :
    ¬ ∃ a b : ℝ, ∀ t : ℝ, reluWitnessEncoder.eval (fun _ ↦ t) = a * t + b := by
  rintro ⟨a, b, hab⟩
  have hm1 := hab (-1)
  have h0 := hab 0
  have hp1 := hab 1
  rw [reluWitnessEncoder_eval_const] at hm1 h0 hp1
  norm_num at hm1 h0 hp1
  linarith

private noncomputable def uniformFin3 : Measure (Fin 3) :=
  (1 / 3 : ENNReal) • Measure.count

private lemma isProbabilityMeasure_uniformFin3 : IsProbabilityMeasure uniformFin3 := by
  refine ⟨?_⟩
  rw [uniformFin3, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Explicit `LightCodeEncoder 12 32 16` witness whose ReLU nonlinearity produces a strictly
non-affine map on `ℝ` and incurs strictly positive $L^2$ linear-regression MSE on the uniform
three-point noise ensemble `{-1, 0, 1}` for every choice of regression parameters `(α, β, c)`. -/
theorem relu_encoder_nonzero_regression_residual :
    ∃ (enc : LightCodeEncoder 12 32 16) (μ : Measure (Fin 3)) (_ : IsProbabilityMeasure μ),
      (¬ ∃ a b : ℝ, ∀ t : ℝ, enc.eval (fun _ ↦ t) = a * t + b) ∧
      ∀ (i : ℕ) (α β : Fin i → ℝ) (c : ℝ) (xHist nHist : Fin i → Fin 3 → ℝ),
        (∀ j, ∃ aX bX : ℝ, ∀ ω : Fin 3, xHist j ω = aX * (((ω : ℕ) : ℝ) - 1) + bX) →
        (∀ j, ∃ aN bN : ℝ, ∀ ω : Fin 3, nHist j ω = aN * (((ω : ℕ) : ℝ) - 1) + bN) →
        0 < ∫ ω : Fin 3,
          (enc.eval (fun _ ↦ ((ω : ℕ) : ℝ) - 1) -
            linearRegressionPred α β c (fun j ↦ xHist j ω) (fun j ↦ nHist j ω)) ^ 2 ∂μ := by
  have hProb : IsProbabilityMeasure uniformFin3 := isProbabilityMeasure_uniformFin3
  refine ⟨reluWitnessEncoder, uniformFin3, hProb, reluWitnessEncoder_not_affine, ?_⟩
  intro i α β c xHist nHist hxAff hnAff
  choose aX bX hxEq using hxAff
  choose aN bN hnEq using hnAff
  let a : ℝ := ∑ j : Fin i, (α j * aX j + β j * aN j)
  let b : ℝ := (∑ j : Fin i, (α j * bX j + β j * bN j)) + c
  have hPredEq : ∀ ω : Fin 3,
      linearRegressionPred α β c (fun j ↦ xHist j ω) (fun j ↦ nHist j ω) =
        a * (((ω : ℕ) : ℝ) - 1) + b := by
    intro ω
    rw [linearRegressionPred_def]
    simp_rw [hxEq, hnEq]
    dsimp only [a, b]
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  let f : Fin 3 → ℝ := fun ω ↦
    (reluWitnessEncoder.eval (fun _ ↦ ((ω : ℕ) : ℝ) - 1) -
      linearRegressionPred α β c (fun j ↦ xHist j ω) (fun j ↦ nHist j ω)) ^ 2
  change 0 < ∫ ω : Fin 3, f ω ∂uniformFin3
  rw [integral_fintype Integrable.of_finite]
  have hSmul : ∀ ω : Fin 3, uniformFin3.real {ω} • f ω = (1 / 3 : ℝ) * f ω := by
    intro ω
    rw [measureReal_def, uniformFin3, smul_apply, Measure.count_singleton ω]
    change ((1 / 3 : ENNReal) * 1).toReal * f ω = (1 / 3 : ℝ) * f ω
    rw [mul_one, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  simp_rw [hSmul]
  rw [← Finset.mul_sum, Fin.sum_univ_three]
  dsimp only [f]
  rw [hPredEq 0, hPredEq 1, hPredEq 2,
    reluWitnessEncoder_eval_const, reluWitnessEncoder_eval_const, reluWitnessEncoder_eval_const]
  norm_num
  nlinarith [sq_nonneg (2 * a - 1), sq_nonneg (3 * b + a - 1)]

end Papers.arxiv_2403_10751
