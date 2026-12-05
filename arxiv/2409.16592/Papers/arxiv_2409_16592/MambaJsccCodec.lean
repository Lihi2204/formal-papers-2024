module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Meixia Tao, Yaping
   Sun, Xiaodong Xu, Wenjun Zhang, Ping Zhang, "MambaJSCC: Adaptive Deep Joint Source-Channel
   Coding with Generalized State Space Model", arXiv:2409.16592 (v1),
   https://arxiv.org/abs/2409.16592v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16592.ChannelsAndMetrics
public import Papers.arxiv_2409_16592.ContinuousAndDiscreteSSM
public import Papers.arxiv_2409_16592.GssmAndGlobalCapture
public import Papers.arxiv_2409_16592.CsiRestAndMambaParams
public import Papers.arxiv_2409_16592.VssmCaBlock

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hierarchical MambaJSCC Codec, Complexity Analysis, and End-to-End Witness

Formalizes the multi-stage hierarchical MambaJSCC encoder, wireless channel with MMSE
equalization, hierarchical decoder, exact parameter and MAC complexity accounting with zero
CSI-ReST overhead, linear `O(T)` token scaling, two-versus-four GSSM savings, Basic/Large stage
configurations, and a non-vacuous end-to-end witness from Wu et al., *MambaJSCC: Adaptive Deep
Joint Source-Channel Coding with Generalized State Space Model* (`arXiv:2409.16592v1`), under
standard Lean axioms.

## Main declarations

- Hierarchical codec architecture: `VssmCaChain`, `vssmCaChainForward`, `EncoderPipeline`,
  `encoderPipelineForward`, `DecoderPipeline`, `decoderPipelineForward`, `WirelessChannel`,
  `channelTransmit`, `MambaJsccCodec`, `mambaJsccEncode`, `mambaJsccDecode`,
  `mambaJsccForward`, `mambaJsccMse`, `mambaJsccCbr`, `avgSignalPower_mambaJsccEncode`.
- Complexity, zero-overhead CSI-ReST, and configurations: `vssmCaParamCountWithCsiCost`,
  `vssmCaParamCount`, `vssmCaMacCountWithCsiCost`, `vssmCaMacCount`,
  `vssmCaChainParamCountWithCsiCost`, `vssmCaChainMacCountWithCsiCost`,
  `encoderPipelineParamCountWithCsiCost`, `encoderPipelineMacCountWithCsiCost`,
  `decoderPipelineParamCountWithCsiCost`, `decoderPipelineMacCountWithCsiCost`,
  `mambaJsccParamCountWithCsiCost`, `mambaJsccParamCount`, `mambaJsccMacCountWithCsiCost`,
  `mambaJsccMacCount`, `vssmCaParamCount_eq_zero_refresh`, `vssmCaMacCount_eq_zero_refresh`,
  `mambaJsccParamCount_eq_zero_refresh`, `mambaJsccMacCount_eq_zero_refresh`,
  `vssmCaParamCount_lt_withCsiCost`, `vssmCaMacCount_lt_withCsiCost`,
  `vssmCaMacCount_eq_mul_seqLen`, `gssmBranchParamCount`, `gssmBranchMacCount`,
  `gssmBranchParamCount_two_lt_four`, `gssmBranchMacCount_two_lt_four`,
  `two_gssm_global_and_cheaper_than_four`, `mambaJsccBasicStageBlocks`,
  `mambaJsccBasicStageChannels`, `mambaJsccLargeStageBlocks`, `mambaJsccBasicStageBlocks_sum`,
  `mambaJsccLargeStageBlocks_sum`.
- End-to-end non-vacuity witness: `exists_nontrivial_mambaJscc_witness`.

## Source correspondence

From `MambaJSCC-v7.tex` (`arXiv:2409.16592v1`):
- Section II.B and Fig. 1(a): `VssmCaChain`, `EncoderPipeline`,
  `DecoderPipeline`, `WirelessChannel`, `channelTransmit`, `MambaJsccCodec`, `mambaJsccEncode`,
  `mambaJsccDecode`, `mambaJsccForward`, `mambaJsccMse`, `mambaJsccCbr`, and
  `avgSignalPower_mambaJsccEncode`.
- Section IV.A–C and Tables 1–3: exact parameter/MAC counts, zero-overhead CSI-ReST invariance
  across `l_s`, strict savings over auxiliary channel modulation, linear `O(T)` token scaling,
  two-versus-four GSSM savings (`two_gssm_global_and_cheaper_than_four`), Basic/Large model
  configurations, and `exists_nontrivial_mambaJscc_witness`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_16592

@[expose] public section

open Matrix

/-! ### End-to-end hierarchical MambaJSCC codec -/

section CodecArchitecture

/-- Finite sequential chain of VSSM-CA blocks at spatial shape `c × p × w`. -/
inductive VssmCaChain (c p w : ℕ) : Type
  | nil : VssmCaChain c p w
  | cons {Cz Ksz O N Hmlp : ℕ} (params : VssmCaParams c Cz Ksz O N Hmlp)
      (tail : VssmCaChain c p w) : VssmCaChain c p w

/-- Forward evaluation of a `VssmCaChain` at refresh interval `l_s` and channel `snr`. -/
noncomputable def vssmCaChainForward {c p w : ℕ} :
    VssmCaChain c p w → ℕ → ℝ → (Fin c → Fin p → Fin w → ℝ) → Fin c → Fin p → Fin w → ℝ
  | .nil, _, _, X => X
  | .cons params tail, l_s, snr, X => vssmCaChainForward tail l_s snr (vssmCaBlock params l_s snr X)

/-- Forward pass of an empty `VssmCaChain` is the identity. -/
@[simp, grind =] theorem vssmCaChainForward_nil {c p w : ℕ} (l_s : ℕ) (snr : ℝ)
    (X : Fin c → Fin p → Fin w → ℝ) : vssmCaChainForward .nil l_s snr X = X := rfl

/-- Forward pass of `.cons params tail` composes `vssmCaBlock params` then `tail`. -/
@[simp, grind =] theorem vssmCaChainForward_cons {c p w Cz Ksz O N Hmlp : ℕ}
    (params : VssmCaParams c Cz Ksz O N Hmlp) (tail : VssmCaChain c p w)
    (l_s : ℕ) (snr : ℝ) (X : Fin c → Fin p → Fin w → ℝ) :
    vssmCaChainForward (.cons params tail) l_s snr X =
      vssmCaChainForward tail l_s snr (vssmCaBlock params l_s snr X) := rfl

/-- Multi-stage hierarchical MambaJSCC encoder pipeline (`PatchMergeParams` then `VssmCaChain`). -/
inductive EncoderPipeline : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type
  | stage (cIn cOut rH rW hOut wOut : ℕ) (merge : PatchMergeParams cIn rH rW cOut)
      (blocks : VssmCaChain cOut hOut wOut) :
      EncoderPipeline cIn (rH * hOut) (rW * wOut) cOut hOut wOut
  | comp {c0 h0 w0 c1 h1 w1 c2 h2 w2 : ℕ} (first : EncoderPipeline c0 h0 w0 c1 h1 w1)
      (second : EncoderPipeline c1 h1 w1 c2 h2 w2) : EncoderPipeline c0 h0 w0 c2 h2 w2

/-- Forward pass of an `EncoderPipeline`. -/
noncomputable def encoderPipelineForward {cIn hIn wIn cOut hOut wOut : ℕ} :
    EncoderPipeline cIn hIn wIn cOut hOut wOut → ℕ → ℝ →
    (Fin cIn → Fin hIn → Fin wIn → ℝ) → Fin cOut → Fin hOut → Fin wOut → ℝ
  | .stage _ _ _ _ _ _ merge blocks, l_s, snr, X =>
    vssmCaChainForward blocks l_s snr (patchMergeForward merge X)
  | .comp first second, l_s, snr, X =>
    encoderPipelineForward second l_s snr (encoderPipelineForward first l_s snr X)

/-- Forward evaluation of a single encoder stage. -/
@[simp, grind =] theorem encoderPipelineForward_stage (cIn cOut rH rW hOut wOut : ℕ)
    (merge : PatchMergeParams cIn rH rW cOut) (blocks : VssmCaChain cOut hOut wOut)
    (l_s : ℕ) (snr : ℝ) (X : Fin cIn → Fin (rH * hOut) → Fin (rW * wOut) → ℝ) :
    encoderPipelineForward (.stage cIn cOut rH rW hOut wOut merge blocks) l_s snr X =
      vssmCaChainForward blocks l_s snr (patchMergeForward merge X) := rfl

/-- Forward evaluation of composed encoder stages. -/
@[simp, grind =] theorem encoderPipelineForward_comp {c0 h0 w0 c1 h1 w1 c2 h2 w2 : ℕ}
    (first : EncoderPipeline c0 h0 w0 c1 h1 w1) (second : EncoderPipeline c1 h1 w1 c2 h2 w2)
    (l_s : ℕ) (snr : ℝ) (X : Fin c0 → Fin h0 → Fin w0 → ℝ) :
    encoderPipelineForward (.comp first second) l_s snr X =
      encoderPipelineForward second l_s snr (encoderPipelineForward first l_s snr X) := rfl

/-- Multi-stage hierarchical MambaJSCC decoder pipeline (`VssmCaChain` then `PatchDivideParams`). -/
inductive DecoderPipeline : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type
  | stage (cIn cOut rH rW hIn wIn : ℕ) (blocks : VssmCaChain cIn hIn wIn)
      (divide : PatchDivideParams cIn rH rW cOut) :
      DecoderPipeline cIn hIn wIn cOut (rH * hIn) (rW * wIn)
  | comp {c0 h0 w0 c1 h1 w1 c2 h2 w2 : ℕ} (first : DecoderPipeline c0 h0 w0 c1 h1 w1)
      (second : DecoderPipeline c1 h1 w1 c2 h2 w2) : DecoderPipeline c0 h0 w0 c2 h2 w2

/-- Forward pass of a `DecoderPipeline`. -/
noncomputable def decoderPipelineForward {cIn hIn wIn cOut hOut wOut : ℕ} :
    DecoderPipeline cIn hIn wIn cOut hOut wOut → ℕ → ℝ →
    (Fin cIn → Fin hIn → Fin wIn → ℝ) → Fin cOut → Fin hOut → Fin wOut → ℝ
  | .stage _ _ _ _ _ _ blocks divide, l_s, snr, X =>
    patchDivideForward divide (vssmCaChainForward blocks l_s snr X)
  | .comp first second, l_s, snr, X =>
    decoderPipelineForward second l_s snr (decoderPipelineForward first l_s snr X)

/-- Forward evaluation of a single decoder stage. -/
@[simp, grind =] theorem decoderPipelineForward_stage (cIn cOut rH rW hIn wIn : ℕ)
    (blocks : VssmCaChain cIn hIn wIn) (divide : PatchDivideParams cIn rH rW cOut)
    (l_s : ℕ) (snr : ℝ) (X : Fin cIn → Fin hIn → Fin wIn → ℝ) :
    decoderPipelineForward (.stage cIn cOut rH rW hIn wIn blocks divide) l_s snr X =
      patchDivideForward divide (vssmCaChainForward blocks l_s snr X) := rfl

/-- Forward evaluation of composed decoder stages. -/
@[simp, grind =] theorem decoderPipelineForward_comp {c0 h0 w0 c1 h1 w1 c2 h2 w2 : ℕ}
    (first : DecoderPipeline c0 h0 w0 c1 h1 w1) (second : DecoderPipeline c1 h1 w1 c2 h2 w2)
    (l_s : ℕ) (snr : ℝ) (X : Fin c0 → Fin h0 → Fin w0 → ℝ) :
    decoderPipelineForward (.comp first second) l_s snr X =
      decoderPipelineForward second l_s snr (decoderPipelineForward first l_s snr X) := rfl

/-- Wireless channel over `k` complex channel uses: AWGN or Rayleigh fading with MMSE
equalization. -/
inductive WirelessChannel (k : ℕ) : Type
  | awgn (noise : Fin k → ℂ) : WirelessChannel k
  | rayleigh (h noise : Fin k → ℂ) (σSq : ℝ) : WirelessChannel k

/-- Transmit `k` complex symbols `x` with transmit power `Ptx` over a `WirelessChannel k`. -/
noncomputable def channelTransmit {k : ℕ} (Ptx : ℝ) : WirelessChannel k → (Fin k → ℂ) → Fin k → ℂ
  | .awgn noise, x => awgnChannel x noise
  | .rayleigh h noise σSq, x => mmseEqualizerWithPower Ptx h σSq (rayleighChannel h x noise)

/-- Transmission over an AWGN channel adds `noise`. -/
@[simp, grind =] theorem channelTransmit_awgn {k : ℕ} (Ptx : ℝ) (noise x : Fin k → ℂ) :
    channelTransmit Ptx (.awgn noise) x = awgnChannel x noise := rfl

/-- Transmission over a Rayleigh channel applies `mmseEqualizerWithPower` after fading + noise. -/
@[simp, grind =] theorem channelTransmit_rayleigh {k : ℕ} (Ptx : ℝ) (h noise : Fin k → ℂ)
    (σSq : ℝ) (x : Fin k → ℂ) :
    channelTransmit Ptx (.rayleigh h noise σSq) x =
      mmseEqualizerWithPower Ptx h σSq (rayleighChannel h x noise) := rfl

/-- Complete end-to-end MambaJSCC codec parameters for `3 × P × W` RGB images and
`(2 * c) × pLat × wLat` real bottleneck latent representations. -/
@[ext] structure MambaJsccCodec (P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ) where
  /-- Hierarchical patch-merging + VSSM-CA encoder stages. -/
  encoder : EncoderPipeline 3 P W cLat pLat wLat
  /-- Encoder bottleneck 2D convolution mapping `cLat` to `2 * c` real channels. -/
  convEnc : Conv2dParams cLat (2 * c) khEnc kwEnc
  /-- Average transmit power constraint $P_{\mathrm{tx}}$. -/
  txPower : ℝ
  /-- Decoder bottleneck 2D convolution mapping `2 * c` real channels back to `cLat`. -/
  convDec : Conv2dParams (2 * c) cLat khDec kwDec
  /-- Hierarchical VSSM-CA + patch-division decoder stages. -/
  decoder : DecoderPipeline cLat pLat wLat 3 P W

/-- MambaJSCC encoding pipeline: encoder stages, 2D conv, complex packing, and power norm. -/
noncomputable def mambaJsccEncode {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec)
    (l_s : ℕ) (snr : ℝ) (s : Fin 3 → Fin P → Fin W → ℝ) : Fin (c * pLat * wLat) → ℂ :=
  powerNorm codec.txPower (realPatchesToComplex
    (conv2dSame codec.convEnc (encoderPipelineForward codec.encoder l_s snr s)))

/-- Definitional unfolding of `mambaJsccEncode`. -/
theorem mambaJsccEncode_def {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec) (l_s : ℕ) (snr : ℝ)
    (s : Fin 3 → Fin P → Fin W → ℝ) : mambaJsccEncode codec l_s snr s = powerNorm codec.txPower
      (realPatchesToComplex (conv2dSame codec.convEnc
        (encoderPipelineForward codec.encoder l_s snr s))) := rfl

/-- MambaJSCC decoding pipeline: complex-to-real unpacking, 2D conv, and decoder stages. -/
noncomputable def mambaJsccDecode {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec) (l_s : ℕ) (snr : ℝ)
    (qHat : Fin (c * pLat * wLat) → ℂ) : Fin 3 → Fin P → Fin W → ℝ :=
  decoderPipelineForward codec.decoder l_s snr
    (conv2dSame codec.convDec (complexToRealPatches qHat))

/-- Definitional unfolding of `mambaJsccDecode`. -/
theorem mambaJsccDecode_def {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec) (l_s : ℕ) (snr : ℝ)
    (qHat : Fin (c * pLat * wLat) → ℂ) : mambaJsccDecode codec l_s snr qHat =
      decoderPipelineForward codec.decoder l_s snr
        (conv2dSame codec.convDec (complexToRealPatches qHat)) := rfl

/-- End-to-end MambaJSCC reconstruction $\hat{\mathbf{s}}$ over a wireless channel `ch`. -/
noncomputable def mambaJsccForward {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec)
    (ch : WirelessChannel (c * pLat * wLat)) (l_s : ℕ) (snr : ℝ)
    (s : Fin 3 → Fin P → Fin W → ℝ) : Fin 3 → Fin P → Fin W → ℝ :=
  mambaJsccDecode codec l_s snr (channelTransmit codec.txPower ch (mambaJsccEncode codec l_s snr s))

/-- Definitional unfolding of `mambaJsccForward`. -/
theorem mambaJsccForward_def {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec)
    (ch : WirelessChannel (c * pLat * wLat)) (l_s : ℕ) (snr : ℝ) (s : Fin 3 → Fin P → Fin W → ℝ) :
    mambaJsccForward codec ch l_s snr s = mambaJsccDecode codec l_s snr
      (channelTransmit codec.txPower ch (mambaJsccEncode codec l_s snr s)) := rfl

/-- End-to-end image reconstruction MSE `imageMse s (mambaJsccForward codec ch l_s snr s)`. -/
noncomputable def mambaJsccMse {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec)
    (ch : WirelessChannel (c * pLat * wLat)) (l_s : ℕ) (snr : ℝ)
    (s : Fin 3 → Fin P → Fin W → ℝ) : ℝ := imageMse s (mambaJsccForward codec ch l_s snr s)

/-- Definitional unfolding of `mambaJsccMse`. -/
theorem mambaJsccMse_def {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec)
    (ch : WirelessChannel (c * pLat * wLat)) (l_s : ℕ) (snr : ℝ) (s : Fin 3 → Fin P → Fin W → ℝ) :
    mambaJsccMse codec ch l_s snr s = imageMse s (mambaJsccForward codec ch l_s snr s) := rfl

/-- Channel bandwidth ratio $\mathrm{CBR} = \frac{c p_{\mathrm{lat}} w_{\mathrm{lat}}}{3 P W}$. -/
noncomputable def mambaJsccCbr {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (_codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec) : ℝ :=
  channelBandwidthRatio c pLat wLat P W

/-- Definitional unfolding of `mambaJsccCbr`. -/
theorem mambaJsccCbr_def {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec) :
    mambaJsccCbr codec = channelBandwidthRatio c pLat wLat P W := rfl

/-- Power-normalized encoder symbols meet the transmit power constraint `codec.txPower`. -/
theorem avgSignalPower_mambaJsccEncode {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec) (l_s : ℕ) (snr : ℝ)
    (s : Fin 3 → Fin P → Fin W → ℝ) (hPtx : 0 < codec.txPower) (hk : 0 < c * pLat * wLat)
    (hne : realPatchesToComplex (conv2dSame codec.convEnc
      (encoderPipelineForward codec.encoder l_s snr s)) ≠ 0) :
    avgSignalPower (mambaJsccEncode codec l_s snr s) = codec.txPower :=
  avgSignalPower_powerNorm hk hPtx.le hne

end CodecArchitecture

/-! ### Complexity, zero-overhead CSI-ReST, and architecture configurations -/

section ComplexityAndConfigs

/-- Parameter count of a single VSSM-CA block with CSI cost `csiParamCost`. -/
def vssmCaParamCountWithCsiCost (C Cz Ksz O N Hmlp l_s csiParamCost : ℕ) : ℕ :=
  2 * C + (Cz * C + Cz) + (Cz * Ksz + Cz) +
    Cz * biGssmParamCountWithCsiCost O N l_s csiParamCost + 2 * Cz +
    (Cz * C + Cz) + (C * Cz + C) + 2 * C + (Hmlp * C + Hmlp + C * Hmlp + C)

/-- Definitional unfolding of `vssmCaParamCountWithCsiCost`. -/
theorem vssmCaParamCountWithCsiCost_def (C Cz Ksz O N Hmlp l_s csiParamCost : ℕ) :
    vssmCaParamCountWithCsiCost C Cz Ksz O N Hmlp l_s csiParamCost =
      2 * C + (Cz * C + Cz) + (Cz * Ksz + Cz) +
        Cz * biGssmParamCountWithCsiCost O N l_s csiParamCost + 2 * Cz +
        (Cz * C + Cz) + (C * Cz + C) + 2 * C + (Hmlp * C + Hmlp + C * Hmlp + C) := rfl

/-- Parameter count of a CSI-ReST VSSM-CA block (`csiParamCost = 0`). -/
def vssmCaParamCount (C Cz Ksz O N Hmlp l_s : ℕ) : ℕ :=
  vssmCaParamCountWithCsiCost C Cz Ksz O N Hmlp l_s 0

/-- Definitional unfolding of `vssmCaParamCount`. -/
theorem vssmCaParamCount_def (C Cz Ksz O N Hmlp l_s : ℕ) :
    vssmCaParamCount C Cz Ksz O N Hmlp l_s = vssmCaParamCountWithCsiCost C Cz Ksz O N Hmlp l_s 0 :=
  rfl

/-- MAC count of a single VSSM-CA block at spatial resolution `H × W` with `refreshCost`. -/
def vssmCaMacCountWithCsiCost (H W C Cz Ksz O N Hmlp l_s refreshCost : ℕ) : ℕ :=
  (H * W) * (4 * C + Cz * C + Cz * Ksz + Cz + Cz * C + C * Cz + 4 * C + Hmlp * C + C * Hmlp) +
    Cz * biGssmMacCountWithRefreshCost (H * W) O N l_s refreshCost

/-- Definitional unfolding of `vssmCaMacCountWithCsiCost`. -/
theorem vssmCaMacCountWithCsiCost_def (H W C Cz Ksz O N Hmlp l_s refreshCost : ℕ) :
    vssmCaMacCountWithCsiCost H W C Cz Ksz O N Hmlp l_s refreshCost = (H * W) * (4 * C + Cz * C +
      Cz * Ksz + Cz + Cz * C + C * Cz + 4 * C + Hmlp * C + C * Hmlp) +
      Cz * biGssmMacCountWithRefreshCost (H * W) O N l_s refreshCost := rfl

/-- MAC count of a CSI-ReST VSSM-CA block (`refreshCost = 0`). -/
def vssmCaMacCount (H W C Cz Ksz O N Hmlp l_s : ℕ) : ℕ :=
  vssmCaMacCountWithCsiCost H W C Cz Ksz O N Hmlp l_s 0

/-- Definitional unfolding of `vssmCaMacCount`. -/
theorem vssmCaMacCount_def (H W C Cz Ksz O N Hmlp l_s : ℕ) :
    vssmCaMacCount H W C Cz Ksz O N Hmlp l_s =
      vssmCaMacCountWithCsiCost H W C Cz Ksz O N Hmlp l_s 0 := rfl

/-- Parameter count of a `VssmCaChain` with per-block CSI cost `csiParamCost`. -/
def vssmCaChainParamCountWithCsiCost {c p w : ℕ} (l_s csiParamCost : ℕ) : VssmCaChain c p w → ℕ
  | .nil => 0
  | .cons (Cz := Cz) (Ksz := Ksz) (O := O) (N := N) (Hmlp := Hmlp) _ tail =>
    vssmCaParamCountWithCsiCost c Cz Ksz O N Hmlp l_s csiParamCost +
      vssmCaChainParamCountWithCsiCost l_s csiParamCost tail

/-- MAC count of a `VssmCaChain` with per-refresh MAC cost `refreshCost`. -/
def vssmCaChainMacCountWithCsiCost {c p w : ℕ} (l_s refreshCost : ℕ) : VssmCaChain c p w → ℕ
  | .nil => 0
  | .cons (Cz := Cz) (Ksz := Ksz) (O := O) (N := N) (Hmlp := Hmlp) _ tail =>
    vssmCaMacCountWithCsiCost p w c Cz Ksz O N Hmlp l_s refreshCost +
      vssmCaChainMacCountWithCsiCost l_s refreshCost tail

/-- Parameter count of an `EncoderPipeline` with CSI parameter cost `csiParamCost`. -/
def encoderPipelineParamCountWithCsiCost {cIn hIn wIn cOut hOut wOut : ℕ}
    (l_s csiParamCost : ℕ) : EncoderPipeline cIn hIn wIn cOut hOut wOut → ℕ
  | .stage cIn cOut rH rW _ _ _ b =>
    (2 * (cIn * (rH * rW)) + cOut * (cIn * (rH * rW)) + cOut) +
      vssmCaChainParamCountWithCsiCost l_s csiParamCost b
  | .comp first second => encoderPipelineParamCountWithCsiCost l_s csiParamCost first +
      encoderPipelineParamCountWithCsiCost l_s csiParamCost second

/-- MAC count of an `EncoderPipeline` with per-refresh MAC cost `refreshCost`. -/
def encoderPipelineMacCountWithCsiCost {cIn hIn wIn cOut hOut wOut : ℕ}
    (l_s refreshCost : ℕ) : EncoderPipeline cIn hIn wIn cOut hOut wOut → ℕ
  | .stage cIn cOut rH rW hOut wOut _ b =>
    (hOut * wOut) * (4 * (cIn * (rH * rW)) + cOut * (cIn * (rH * rW))) +
      vssmCaChainMacCountWithCsiCost l_s refreshCost b
  | .comp first second => encoderPipelineMacCountWithCsiCost l_s refreshCost first +
      encoderPipelineMacCountWithCsiCost l_s refreshCost second

/-- Parameter count of a `DecoderPipeline` with CSI parameter cost `csiParamCost`. -/
def decoderPipelineParamCountWithCsiCost {cIn hIn wIn cOut hOut wOut : ℕ}
    (l_s csiParamCost : ℕ) : DecoderPipeline cIn hIn wIn cOut hOut wOut → ℕ
  | .stage cIn cOut rH rW _ _ b _ =>
    vssmCaChainParamCountWithCsiCost l_s csiParamCost b +
      (2 * cIn + cOut * (rH * rW) * cIn + cOut * (rH * rW))
  | .comp first second => decoderPipelineParamCountWithCsiCost l_s csiParamCost first +
      decoderPipelineParamCountWithCsiCost l_s csiParamCost second

/-- MAC count of a `DecoderPipeline` with per-refresh MAC cost `refreshCost`. -/
def decoderPipelineMacCountWithCsiCost {cIn hIn wIn cOut hOut wOut : ℕ}
    (l_s refreshCost : ℕ) : DecoderPipeline cIn hIn wIn cOut hOut wOut → ℕ
  | .stage cIn cOut rH rW hIn wIn b _ =>
    vssmCaChainMacCountWithCsiCost l_s refreshCost b +
      (hIn * wIn) * (4 * cIn + cOut * (rH * rW) * cIn)
  | .comp first second => decoderPipelineMacCountWithCsiCost l_s refreshCost first +
      decoderPipelineMacCountWithCsiCost l_s refreshCost second

/-- Total parameter count of a `MambaJsccCodec` with CSI cost `csiParamCost`. -/
def mambaJsccParamCountWithCsiCost {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec)
    (l_s csiParamCost : ℕ) : ℕ :=
  encoderPipelineParamCountWithCsiCost l_s csiParamCost codec.encoder +
    (2 * c * cLat * khEnc * kwEnc + 2 * c) + (cLat * (2 * c) * khDec * kwDec + cLat) +
    decoderPipelineParamCountWithCsiCost l_s csiParamCost codec.decoder

/-- Total parameter count of a CSI-ReST `MambaJsccCodec` (`csiParamCost = 0`). -/
def mambaJsccParamCount {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec) (l_s : ℕ) : ℕ :=
  mambaJsccParamCountWithCsiCost codec l_s 0

/-- Total MAC count of a `MambaJsccCodec` with per-refresh cost `refreshCost`. -/
def mambaJsccMacCountWithCsiCost {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec)
    (l_s refreshCost : ℕ) : ℕ :=
  encoderPipelineMacCountWithCsiCost l_s refreshCost codec.encoder +
    (pLat * wLat) * (2 * c * cLat * khEnc * kwEnc) +
    (pLat * wLat) * (cLat * (2 * c) * khDec * kwDec) +
    decoderPipelineMacCountWithCsiCost l_s refreshCost codec.decoder

/-- Total MAC count of a CSI-ReST `MambaJsccCodec` (`refreshCost = 0`). -/
def mambaJsccMacCount {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec) (l_s : ℕ) : ℕ :=
  mambaJsccMacCountWithCsiCost codec l_s 0

/-- **Zero parameter overhead**: `vssmCaParamCount` is independent of `l_s`. -/
theorem vssmCaParamCount_eq_zero_refresh (C Cz Ksz O N Hmlp l_s : ℕ) :
    vssmCaParamCount C Cz Ksz O N Hmlp l_s = vssmCaParamCount C Cz Ksz O N Hmlp 0 := by
  simp [vssmCaParamCount, vssmCaParamCountWithCsiCost, biGssmParamCountWithCsiCost_def]

/-- **Zero computational overhead**: `vssmCaMacCount` is independent of `l_s`. -/
theorem vssmCaMacCount_eq_zero_refresh (H W C Cz Ksz O N Hmlp l_s : ℕ) :
    vssmCaMacCount H W C Cz Ksz O N Hmlp l_s = vssmCaMacCount H W C Cz Ksz O N Hmlp 0 := by
  simp [vssmCaMacCount, vssmCaMacCountWithCsiCost, biGssmMacCountWithRefreshCost_def]

private lemma chainCount_zero (c p w l_s : ℕ) (ch : VssmCaChain c p w) :
    vssmCaChainParamCountWithCsiCost l_s 0 ch = vssmCaChainParamCountWithCsiCost 0 0 ch ∧
    vssmCaChainMacCountWithCsiCost l_s 0 ch = vssmCaChainMacCountWithCsiCost 0 0 ch := by
  induction ch with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp [vssmCaChainParamCountWithCsiCost, vssmCaChainMacCountWithCsiCost,
      ih.1, ih.2, ← vssmCaParamCount_def, ← vssmCaMacCount_def,
      vssmCaParamCount_eq_zero_refresh, vssmCaMacCount_eq_zero_refresh]

private lemma encCount_zero {cIn hIn wIn cOut hOut wOut : ℕ} (l_s : ℕ)
    (e : EncoderPipeline cIn hIn wIn cOut hOut wOut) :
    encoderPipelineParamCountWithCsiCost l_s 0 e = encoderPipelineParamCountWithCsiCost 0 0 e ∧
    encoderPipelineMacCountWithCsiCost l_s 0 e = encoderPipelineMacCountWithCsiCost 0 0 e := by
  induction e with
  | stage _ _ _ _ _ _ _ b => simp [encoderPipelineParamCountWithCsiCost,
      encoderPipelineMacCountWithCsiCost, (chainCount_zero _ _ _ l_s b).1,
      (chainCount_zero _ _ _ l_s b).2]
  | comp _ _ ih1 ih2 =>
    simp [encoderPipelineParamCountWithCsiCost, encoderPipelineMacCountWithCsiCost, ih1, ih2]

private lemma decCount_zero {cIn hIn wIn cOut hOut wOut : ℕ} (l_s : ℕ)
    (d : DecoderPipeline cIn hIn wIn cOut hOut wOut) :
    decoderPipelineParamCountWithCsiCost l_s 0 d = decoderPipelineParamCountWithCsiCost 0 0 d ∧
    decoderPipelineMacCountWithCsiCost l_s 0 d = decoderPipelineMacCountWithCsiCost 0 0 d := by
  induction d with
  | stage _ _ _ _ _ _ b _ => simp [decoderPipelineParamCountWithCsiCost,
      decoderPipelineMacCountWithCsiCost, (chainCount_zero _ _ _ l_s b).1,
      (chainCount_zero _ _ _ l_s b).2]
  | comp _ _ ih1 ih2 =>
    simp [decoderPipelineParamCountWithCsiCost, decoderPipelineMacCountWithCsiCost, ih1, ih2]

/-- End-to-end parameter count of `MambaJsccCodec` is independent of `l_s`. -/
theorem mambaJsccParamCount_eq_zero_refresh {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec) (l_s : ℕ) :
    mambaJsccParamCount codec l_s = mambaJsccParamCount codec 0 := by
  simp [mambaJsccParamCount, mambaJsccParamCountWithCsiCost,
    (encCount_zero l_s codec.encoder).1, (decCount_zero l_s codec.decoder).1]

/-- End-to-end MAC count of `MambaJsccCodec` is independent of `l_s`. -/
theorem mambaJsccMacCount_eq_zero_refresh {P W c pLat wLat cLat khEnc kwEnc khDec kwDec : ℕ}
    (codec : MambaJsccCodec P W c pLat wLat cLat khEnc kwEnc khDec kwDec) (l_s : ℕ) :
    mambaJsccMacCount codec l_s = mambaJsccMacCount codec 0 := by
  simp [mambaJsccMacCount, mambaJsccMacCountWithCsiCost,
    (encCount_zero l_s codec.encoder).2, (decCount_zero l_s codec.decoder).2]

/-- **Strict parameter savings over auxiliary-network channel modulation**: CSI-ReST uses
strictly fewer parameters than any method with positive `csiParamCost` when `0 < Cz, 0 < l_s`. -/
theorem vssmCaParamCount_lt_withCsiCost {C Cz Ksz O N Hmlp l_s csiParamCost : ℕ}
    (hCz : 0 < Cz) (hls : 0 < l_s) (hcost : 0 < csiParamCost) :
    vssmCaParamCount C Cz Ksz O N Hmlp l_s <
      vssmCaParamCountWithCsiCost C Cz Ksz O N Hmlp l_s csiParamCost := by
  simp only [vssmCaParamCount_def, vssmCaParamCountWithCsiCost_def, biGssmParamCountWithCsiCost_def,
    hls, ↓reduceIte, one_mul, mul_zero, add_zero]
  have : 0 < Cz * csiParamCost := Nat.mul_pos hCz hcost
  rw [mul_add]; omega

/-- **Strict computational (MAC) savings**: CSI-ReST uses strictly fewer MACs than any scheme
incurring positive `refreshCost` when `0 < Cz`. -/
theorem vssmCaMacCount_lt_withCsiCost {H W C Cz Ksz O N Hmlp l_s refreshCost : ℕ}
    (hCz : 0 < Cz) (hcost : 0 < refreshCost) :
    vssmCaMacCount H W C Cz Ksz O N Hmlp l_s <
      vssmCaMacCountWithCsiCost H W C Cz Ksz O N Hmlp l_s refreshCost := by
  have href : 0 < csiRestRefreshCount (H * W) l_s := Finset.card_pos.mpr ⟨0, by simp⟩
  simp only [vssmCaMacCount_def, vssmCaMacCountWithCsiCost_def, biGssmMacCountWithRefreshCost_def,
    mul_zero, add_zero]
  have hpos : 0 < Cz * (2 * (csiRestRefreshCount (H * W) l_s * refreshCost)) :=
    Nat.mul_pos hCz (Nat.mul_pos (by decide) (Nat.mul_pos href hcost))
  nlinarith

/-- **Linear $O(T)$ computational complexity**: for every resolution `H × W`, the VSSM-CA MAC
count equals `T = H * W` times a per-token constant independent of `T` and `l_s`. -/
theorem vssmCaMacCount_eq_mul_seqLen (H W C Cz Ksz O N Hmlp l_s : ℕ) :
    vssmCaMacCount H W C Cz Ksz O N Hmlp l_s = (H * W) * ((4 * C + Cz * C + Cz * Ksz + Cz +
      Cz * C + C * Cz + 4 * C + Hmlp * C + C * Hmlp) +
      Cz * (2 * (O + 1 + 5 * N + 2 * (N * N)) + 1)) := by
  rw [vssmCaMacCount_def, vssmCaMacCountWithCsiCost_def]
  change (H * W) * _ + Cz * biGssmMacCount (H * W) O N l_s = _
  rw [biGssmMacCount_eq]; ring

/-- Parameter count of `g` parallel Mamba GSSM branches with parameter dim `O` and latent `N`. -/
def gssmBranchParamCount (g O N : ℕ) : ℕ := g * mambaSsmParamCount O N

/-- MAC count of `g` parallel Mamba GSSM branches over sequence length `T` with `g - 1` adds. -/
def gssmBranchMacCount (g T O N : ℕ) : ℕ :=
  g * (T * (O + 1 + 5 * N + 2 * (N * N))) + (g - 1) * T

/-- **Two-vs-four GSSM parameter reduction**: two-GSSM (`g = 2`) uses fewer parameters than 4. -/
theorem gssmBranchParamCount_two_lt_four (O N : ℕ) :
    gssmBranchParamCount 2 O N < gssmBranchParamCount 4 O N := by
  have hm : 0 < mambaSsmParamCount O N := by simp [mambaSsmParamCount_def]
  simp only [gssmBranchParamCount]; omega

/-- **Two-vs-four GSSM MAC reduction**: for `T > 0`, two GSSM branches use fewer MACs than 4. -/
theorem gssmBranchMacCount_two_lt_four {T : ℕ} (hT : 0 < T) (O N : ℕ) :
    gssmBranchMacCount 2 T O N < gssmBranchMacCount 4 T O N := by
  simp only [gssmBranchMacCount]; nlinarith

/-- Two-GSSM achieves global receptive capture (all entries of `biGssmMatrix P₁ P₂` positive)
while requiring strictly fewer parameters and MACs than four-GSSM. -/
theorem two_gssm_global_and_cheaper_than_four (T O N : ℕ) (hT : 0 < T) (hN : 0 < N) :
    (∃ (P₁ P₂ : DiscreteSsmCoeffs ℝ T N) (Atilde₁ Atilde₂ : Matrix (Fin N) (Fin N) ℝ)
      (Δ₁ Δ₂ : Fin T → ℝ),
      (∀ k, P₁.A k = NormedSpace.exp (Δ₁ k • Atilde₁)) ∧
      (∀ k, P₂.A k = NormedSpace.exp (Δ₂ k • Atilde₂)) ∧
      (∀ k, 0 < Δ₁ k) ∧ (∀ k, 0 < Δ₂ k) ∧ (∀ t s : Fin T, 0 < biGssmMatrix P₁ P₂ t s)) ∧
    gssmBranchParamCount 2 O N < gssmBranchParamCount 4 O N ∧
    gssmBranchMacCount 2 T O N < gssmBranchMacCount 4 T O N :=
  ⟨exists_biGssm_all_entries_pos T N hN, gssmBranchParamCount_two_lt_four O N,
    gssmBranchMacCount_two_lt_four hT O N⟩

/-- Block depth counts `[2, 2, 6, 2]` across the 4 stages of MambaJSCC-Basic. -/
def mambaJsccBasicStageBlocks : Fin 4 → ℕ := ![2, 2, 6, 2]

/-- Channel widths `[128, 192, 256, 320]` across the 4 stages of MambaJSCC-Basic. -/
def mambaJsccBasicStageChannels : Fin 4 → ℕ := ![128, 192, 256, 320]

/-- Block depth counts `[2, 2, 17, 2]` across the 4 stages of MambaJSCC-Large. -/
def mambaJsccLargeStageBlocks : Fin 4 → ℕ := ![2, 2, 17, 2]

/-- Total VSSM-CA block count of MambaJSCC-Basic equals `12`. -/
theorem mambaJsccBasicStageBlocks_sum : (∑ i : Fin 4, mambaJsccBasicStageBlocks i) = 12 := by decide

/-- Total VSSM-CA block count of MambaJSCC-Large equals `23`. -/
theorem mambaJsccLargeStageBlocks_sum : (∑ i : Fin 4, mambaJsccLargeStageBlocks i) = 23 := by decide

end ComplexityAndConfigs

/-! ### Non-vacuous end-to-end MambaJSCC witness -/

section EndToEndWitness

private noncomputable def witnessEncStage1 : EncoderPipeline 3 4 4 2 4 4 :=
  .stage 3 2 1 1 4 4
    { eps := 1, lnGamma := 1, lnBeta := 0,
      fcWeight := Matrix.of fun i j ↦ (![![1, 0, 1], ![0, 1, 1]] : Matrix (Fin 2) (Fin 3) ℝ) i
        ⟨j.1, by omega⟩, fcBias := 0 } (.cons (witnessVssmCaParams 10) .nil)

private noncomputable def witnessPm2 : PatchMergeParams 2 2 2 2 :=
  { eps := 1, lnGamma := 1, lnBeta := 0, fcWeight := Matrix.of fun _ _ ↦ 1, fcBias := 0 }
private noncomputable def witnessDecStage2Divide : PatchDivideParams 2 2 2 2 :=
  { eps := 1, lnGamma := 1, lnBeta := 0, fcWeight := Matrix.of fun _ _ ↦ 1, fcBias := 0 }
private noncomputable def witnessDecStage2 : DecoderPipeline 2 2 2 2 4 4 :=
  .stage 2 2 2 2 2 2 (.cons (witnessVssmCaParams 10) .nil) witnessDecStage2Divide
private noncomputable def witnessDecStage1Divide : PatchDivideParams 2 1 1 3 :=
  { eps := 1, lnGamma := ![1, 1], lnBeta := ![0, 0], fcBias := 0,
    fcWeight := Matrix.of fun i j ↦
      (![![1, -1], ![1, 1], ![-1, 1]] : Matrix (Fin 3) (Fin 2) ℝ) ⟨i.1, by omega⟩ j }
private noncomputable def witnessDecStage1 : DecoderPipeline 2 4 4 3 4 4 :=
  .stage 2 3 1 1 4 4 (.cons (witnessVssmCaParams (10 ^ 9)) .nil) witnessDecStage1Divide
private noncomputable def witnessCodec : MambaJsccCodec 4 4 1 2 2 2 1 1 1 1 where
  encoder := .comp witnessEncStage1
    (.stage 2 2 2 2 2 2 witnessPm2 (.cons (witnessVssmCaParams 10) .nil))
  convEnc := { weight := fun co ci _ _ ↦ if co = ci then 1 else 0, bias := ![10 ^ 8, 1] }
  txPower := 1
  convDec := { weight := fun co ci _ _ ↦ if co = ci then 1 else 0, bias := 0 }
  decoder := .comp witnessDecStage2 witnessDecStage1

private lemma realPatchesToComplex_zero_re_122 (f : Fin (2 * 1) → Fin 2 → Fin 2 → ℝ) :
    (realPatchesToComplex f (0 : Fin (1 * 2 * 2))).re = f 0 0 0 := by
  simp [realPatchesToComplex_apply, show finProdFinEquiv.symm (0 : Fin (1 * 2 * 2)) = (0, 0) by
    decide, show finProdFinEquiv.symm (0 : Fin (1 * 2)) = (0, 0) by decide,
    show finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)) = 0 by decide]

private noncomputable def witnessDec1Block (snr : ℝ) (X : Fin 2 → Fin 4 → Fin 4 → ℝ)
    (c : Fin 2) : ℝ :=
  vssmCaBlock (witnessVssmCaParams (10 ^ 9)) 2 snr X c ⟨0, by decide⟩ ⟨0, by decide⟩

/-- Non-vacuous end-to-end witness for the full MambaJSCC codec over a nonzero `3 × 4 × 4` image,
a two-stage encoder/decoder, and a Rayleigh fading channel with MMSE equalization. -/
theorem exists_nontrivial_mambaJscc_witness :
    ∃ (codec : MambaJsccCodec 4 4 1 2 2 2 1 1 1 1) (ch : WirelessChannel (1 * 2 * 2))
      (s : Fin 3 → Fin 4 → Fin 4 → ℝ) (snr₁ snr₂ : ℝ),
      s ≠ 0 ∧ 0 < codec.txPower ∧ 0 < mambaJsccParamCount codec 2 ∧ mambaJsccCbr codec = 1 / 12 ∧
      avgSignalPower (mambaJsccEncode codec 2 0 s) = codec.txPower ∧ snr₁ ≠ snr₂ ∧
      mambaJsccForward codec ch 2 snr₁ s ≠ mambaJsccForward codec ch 2 snr₂ s ∧
      0 ≤ mambaJsccMse codec ch 2 snr₁ s := by
  let h : Fin (1 * 2 * 2) → ℂ := fun _ ↦ 1 + Complex.I
  let noise : Fin (1 * 2 * 2) → ℂ := fun _ ↦ 1
  let ch : WirelessChannel (1 * 2 * 2) := .rayleigh h noise 1
  let s : Fin 3 → Fin 4 → Fin 4 → ℝ := fun c i j ↦ (c.1 : ℝ) + (i.1 : ℝ) + (j.1 : ℝ) + 1
  have hs0 : s ≠ 0 := fun hs ↦ by
    have h0 := congrFun (congrFun (congrFun hs 0) 0) 0; norm_num [s] at h0
  have hCBR : mambaJsccCbr witnessCodec = 1 / 12 := by
    norm_num [mambaJsccCbr_def, channelBandwidthRatio_def]
  have hPow : avgSignalPower (mambaJsccEncode witnessCodec 2 0 s) = witnessCodec.txPower := by
    refine avgSignalPower_mambaJsccEncode witnessCodec 2 0 s (by norm_num [witnessCodec])
      (by decide) ?_
    let enc1 := encoderPipelineForward witnessEncStage1 2 0 s
    let xEnc2 := patchMergeForward (H := 2) (W := 2) witnessPm2 enc1
    have hxEnc2 : ∀ c i j, |xEnc2 c i j| ≤ 24 := fun c i j ↦ by
      change |applyPixelFc witnessPm2.fcWeight witnessPm2.fcBias
        (applyPixelLayerNorm witnessPm2.eps witnessPm2.lnGamma witnessPm2.lnBeta
          (pixelUnshuffle enc1)) c i j| ≤ 24
      rw [applyPixelFc_apply, show witnessPm2.fcBias c = 0 from rfl, add_zero]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (3 : ℝ))
        fun k _ ↦ ?_).trans_eq (by simp; norm_num))
      rw [show witnessPm2.fcWeight c k = 1 from rfl, one_mul, applyPixelLayerNorm_eq,
        show witnessPm2.eps = 1 from rfl]
      have hle := abs_layerNorm_le (by norm_num : (0 : ℝ) < 1) witnessPm2.lnGamma
        witnessPm2.lnBeta (fun k' ↦ pixelUnshuffle enc1 k' i j) k
      have hsq8 : Real.sqrt ((2 * (2 * 2) : ℕ) : ℝ) ≤ 3 := by
        rw [show ((2 * (2 * 2) : ℕ) : ℝ) = 8 by norm_num, Real.sqrt_le_left (by norm_num)]; norm_num
      rw [show witnessPm2.lnGamma = 1 from rfl, show witnessPm2.lnBeta = 0 from rfl,
        Pi.one_apply, Pi.zero_apply, abs_one, one_mul, abs_zero, add_zero] at hle
      exact hle.trans hsq8
    obtain ⟨_, _, _, h0abs, _, _⟩ := witnessVssmCaParams_pointwise (H := 2) (W := 2)
      (by decide) (by decide) (B := 24) 10 hxEnc2 0
    have h0le := h0abs rfl; norm_num at h0le
    have hconv0 : conv2dSame witnessCodec.convEnc
        (encoderPipelineForward witnessCodec.encoder 2 0 s) 0 0 0 =
        vssmCaBlock (witnessVssmCaParams 10) 2 0 xEnc2 0 0 0 + 10 ^ 8 := by
      rw [conv2dSame_kernel_one, applyPixelFc_apply]
      have hw0 : (Matrix.of fun co ci ↦ witnessCodec.convEnc.weight co ci 0 0) 0 = ![1, 0] := by
        ext ci; fin_cases ci <;> rfl
      have henc : encoderPipelineForward witnessCodec.encoder 2 0 s =
          vssmCaBlock (witnessVssmCaParams 10) 2 0 xEnc2 := by
        simp [witnessCodec, encoderPipelineForward_comp, encoderPipelineForward_stage, enc1, xEnc2]
      rw [henc, show witnessCodec.convEnc.bias 0 = 10 ^ 8 from rfl, hw0, Fin.sum_univ_two]; simp
    have hpos : 0 < conv2dSame witnessCodec.convEnc
        (encoderPipelineForward witnessCodec.encoder 2 0 s) 0 0 0 := by
      rw [hconv0]; linarith [abs_le.mp h0le]
    intro hzero; have hz0 := congrArg Complex.re (congrFun hzero 0)
    rw [realPatchesToComplex_zero_re_122] at hz0
    simp only [Pi.zero_apply, Complex.zero_re] at hz0; linarith
  have hDec1Bound : ∀ (snr : ℝ) (xIn : Fin 2 → Fin 2 → Fin 2 → ℝ) (c : Fin 2)
      (i : Fin 4) (j : Fin 4), |decoderPipelineForward witnessDecStage2 2 snr xIn c i j| ≤ 2 := by
    intro snr xIn c i j
    rw [witnessDecStage2, decoderPipelineForward_stage, patchDivideForward_apply,
      pixelShuffle_apply, applyPixelFc_apply, show witnessDecStage2Divide.fcBias _ = 0 from rfl,
      add_zero]
    set xCh := vssmCaChainForward (.cons (witnessVssmCaParams 10) .nil) 2 snr xIn
    set q := (pixelShuffleEquiv 2 2 2 2 2).symm (c, i, j)
    have hgam : witnessDecStage2Divide.lnGamma = ![1, 1] := by ext k'; fin_cases k' <;> rfl
    have hbet : witnessDecStage2Divide.lnBeta = ![0, 0] := by ext k'; fin_cases k' <;> rfl
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ ?_).trans_eq (by simp))
    rw [show witnessDecStage2Divide.fcWeight q.1 k = 1 from rfl, one_mul, applyPixelLayerNorm_eq,
      show witnessDecStage2Divide.eps = 1 from rfl, hgam, hbet]
    exact (abs_layerNorm_two_lt_one (by norm_num) (fun c' ↦ xCh c' q.2.1 q.2.2) k).le
  let xDec1 (snr : ℝ) := decoderPipelineForward witnessDecStage2 2 snr
    (conv2dSame witnessCodec.convDec (complexToRealPatches
      (channelTransmit witnessCodec.txPower ch (mambaJsccEncode witnessCodec 2 snr s))))
  have hXB0 : ∀ c i j, |xDec1 0 c i j| ≤ 2 := fun c i j ↦ hDec1Bound 0 _ c i j
  obtain ⟨hord0, snr₂, hsnr₂_pos, hord2⟩ := witnessVssmCaParams_channel_order (H := 4) (W := 4)
    (by decide) (by decide) (B := 2) (by norm_num) (fcOutBias1 := 10 ^ 9) (by norm_num) hXB0
  have hord_snr₂ : witnessDec1Block snr₂ (xDec1 snr₂) 1 < witnessDec1Block snr₂ (xDec1 snr₂) 0 :=
    hord2 (xDec1 snr₂) (fun c i j ↦ hDec1Bound snr₂ _ c i j)
  have hFwd_eq : ∀ snr, mambaJsccForward witnessCodec ch 2 snr s 0 0 0 =
      2 * NeuralNetwork.layerNorm 1 ![1, 1] ![0, 0]
        ![witnessDec1Block snr (xDec1 snr) 0, witnessDec1Block snr (xDec1 snr) 1] 0 := by
    intro snr
    rw [mambaJsccForward_def, mambaJsccDecode_def,
      show witnessCodec.decoder = .comp witnessDecStage2 witnessDecStage1 from rfl,
      decoderPipelineForward_comp, witnessDecStage1, decoderPipelineForward_stage]
    change patchDivideForward _ (vssmCaChainForward (.cons _ .nil) 2 snr (xDec1 snr)) 0 0 0 = _
    rw [vssmCaChainForward_cons, vssmCaChainForward_nil, patchDivideForward_apply,
      pixelShuffle_apply, show (pixelShuffleEquiv 3 4 4 1 1).symm (0, 0, 0) = (0, 0, 0) by decide,
      applyPixelFc_apply, Fin.sum_univ_two]
    have hln0 : ∀ c' : Fin 2, applyPixelLayerNorm 1 ![1, 1] ![0, 0]
        (vssmCaBlock (witnessVssmCaParams (10 ^ 9)) 2 snr (xDec1 snr)) c' 0 0 =
        NeuralNetwork.layerNorm 1 ![1, 1] ![0, 0]
          ![witnessDec1Block snr (xDec1 snr) 0, witnessDec1Block snr (xDec1 snr) 1] c' :=
      fun c' ↦ by rw [applyPixelLayerNorm_eq]; congr 1; ext j; fin_cases j <;> rfl
    rw [show witnessDecStage1Divide.eps = 1 from rfl,
      show witnessDecStage1Divide.lnGamma = ![1, 1] from rfl,
      show witnessDecStage1Divide.lnBeta = ![0, 0] from rfl,
      show witnessDecStage1Divide.fcBias 0 = 0 from rfl,
      show witnessDecStage1Divide.fcWeight 0 0 = 1 by norm_num [witnessDecStage1Divide],
      show witnessDecStage1Divide.fcWeight 0 1 = -1 by norm_num [witnessDecStage1Divide],
      hln0 0, hln0 1]
    have hsum0 := layerNorm_two_sum_eq_zero 1
      ![witnessDec1Block snr (xDec1 snr) 0, witnessDec1Block snr (xDec1 snr) 1]
    linarith
  have hneg : mambaJsccForward witnessCodec ch 2 0 s 0 0 0 < 0 := by
    rw [hFwd_eq 0]; have hl := layerNorm_two_zero_neg (by norm_num : (0 : ℝ) < 1)
      (x := ![witnessDec1Block 0 (xDec1 0) 0, witnessDec1Block 0 (xDec1 0) 1]) hord0; linarith
  have hpos : 0 < mambaJsccForward witnessCodec ch 2 snr₂ s 0 0 0 := by
    rw [hFwd_eq snr₂]; have hl := layerNorm_two_zero_pos (by norm_num : (0 : ℝ) < 1)
      (x := ![witnessDec1Block snr₂ (xDec1 snr₂) 0, witnessDec1Block snr₂ (xDec1 snr₂) 1]) hord_snr₂
    linarith
  refine ⟨witnessCodec, ch, s, 0, snr₂, hs0, by norm_num [witnessCodec], ?_, hCBR, hPow,
    hsnr₂_pos.ne, ?_, imageMse_nonneg _ _⟩
  · simp only [mambaJsccParamCount, mambaJsccParamCountWithCsiCost]; omega
  · intro heq; have h00 := congrFun (congrFun (congrFun heq 0) 0) 0; linarith

end EndToEndWitness

end

end Papers.arxiv_2409_16592
