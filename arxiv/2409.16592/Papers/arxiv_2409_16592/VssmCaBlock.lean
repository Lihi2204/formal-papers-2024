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
public import Papers.arxiv_2409_16592.GssmAndGlobalCapture
public import Papers.arxiv_2409_16592.CsiRestAndMambaParams

import Papers.arxiv_2409_16592.ContinuousAndDiscreteSSM
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial Primitives, Complex Channel Packing, and the VSSM-CA Block

Formalizes the pixel-wise spatial primitives, 2D same-padded convolution, 2D patch embedding /
merging and patch division modules, real-to-complex channel symbol packing, power-parameterized
MMSE equalization, and the Visual State Space Model with Channel Adaptation (VSSM-CA) block from
Wu et al., *MambaJSCC: Adaptive Deep Joint Source-Channel Coding with Generalized State Space
Model* (`arXiv:2409.16592v1`), under standard Lean axioms.

## Main declarations

- Spatial & complex primitives: `applyPixelLayerNorm`, `applyPixelFc`, `applyPixelChannelMlp`,
  `Conv2dParams`, `conv2dSame`, `conv2dSame_kernel_one`, `conv2dDepthwiseSame`,
  `conv2dDepthwiseSame_kernel_one`, `PatchMergeParams`, `patchMergeForward`,
  `PatchDivideParams`, `patchDivideForward`, `realPatchesToComplex`, `complexToRealPatches`,
  `complexSignalEnergy_realPatchesToComplex`, `mmseEqualizerWithPower`,
  `mmseEqualizerWithPower_one`.
- VSSM-CA block & SNR sensitivity: `VssmCaParams`, `vssmCaForward`, `vssmCaBlock`,
  `vssmCaBranch1Skip_eq_diagonal_fcAffine`, `csiRestBiGssmIdRev_zero_snr_of_no_refresh`,
  `vssmCaBlock_zero_snr_no_refresh_eq_biGssmOp`, `witnessVssmCaParams`,
  `witnessVssmCaParams_pointwise`, `witnessVssmCaParams_channel_order`,
  `exists_vssmCaBlock_snr_sensitive`.

## Source correspondence

From `MambaJSCC-v7.tex` (`arXiv:2409.16592v1`):
- Section II.B and Fig. 1(a): `PatchMergeParams`, `patchMergeForward`,
  `PatchDivideParams`, `patchDivideForward`, `Conv2dParams`, `conv2dSame`, `realPatchesToComplex`,
  `complexToRealPatches`, `mmseEqualizerWithPower`.
- Section III.C and Fig. 1(b) (`figs/Mamba_Model.pdf`): pixelwise primitives `applyPixelLayerNorm`
  (both the initial LayerNorm and the pre-C-MLP LayerNorm explicitly depicted in Fig. 1(b)),
  `applyPixelFc`, `conv2dDepthwiseSame`, `applyPixelChannelMlp`, `VssmCaParams`, `vssmCaForward`,
  `vssmCaBlock`, branch-1 skip equivalence `vssmCaBranch1Skip_eq_diagonal_fcAffine`, zero-SNR
  reduction `vssmCaBlock_zero_snr_no_refresh_eq_biGssmOp`, and non-degenerate SNR sensitivity
  `exists_vssmCaBlock_snr_sensitive`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_16592

public section

open Matrix

/-! ### Pixel-wise spatial primitives, 2D convolution, and complex mapping -/

section SpatialPrimitives

private lemma reshapeRowMajor_apply_eq {R : Type*} {H W : ℕ} (v : Fin (H * W) → R)
    (i : Fin H) (j : Fin W) : reshapeRowMajor v i j = v (finProdFinEquiv (i, j)) := by
  rw [← rowMajorVec_finProdFinEquiv (reshapeRowMajor v) i j, rowMajorVec_reshapeRowMajor]

/-- Pixel-wise channel layer normalization on a `C × H × W` feature tensor. -/
noncomputable def applyPixelLayerNorm {C H W : ℕ} (eps : ℝ) (γ β : Fin C → ℝ)
    (X : Fin C → Fin H → Fin W → ℝ) : Fin C → Fin H → Fin W → ℝ :=
  fun c i j ↦ NeuralNetwork.layerNorm eps γ β (fun c' ↦ X c' i j) c

/-- Definitional unfolding of `applyPixelLayerNorm`. -/
theorem applyPixelLayerNorm_def {C H W : ℕ} (eps : ℝ) (γ β : Fin C → ℝ)
    (X : Fin C → Fin H → Fin W → ℝ) : applyPixelLayerNorm eps γ β X =
      fun c i j ↦ NeuralNetwork.layerNorm eps γ β (fun c' ↦ X c' i j) c := by rfl

/-- Coordinatewise `NeuralNetwork.layerNorm` form of `applyPixelLayerNorm`. -/
theorem applyPixelLayerNorm_eq {C H W : ℕ} (eps : ℝ) (γ β : Fin C → ℝ)
    (X : Fin C → Fin H → Fin W → ℝ) (c : Fin C) (i : Fin H) (j : Fin W) :
    applyPixelLayerNorm eps γ β X c i j =
      NeuralNetwork.layerNorm eps γ β (fun c' ↦ X c' i j) c := by rfl

/-- Expanded coordinatewise evaluation of `applyPixelLayerNorm`. -/
@[simp, grind =] theorem applyPixelLayerNorm_apply {C H W : ℕ} (eps : ℝ) (γ β : Fin C → ℝ)
    (X : Fin C → Fin H → Fin W → ℝ) (c : Fin C) (i : Fin H) (j : Fin W) :
    applyPixelLayerNorm eps γ β X c i j =
      γ c * ((X c i j - NeuralNetwork.coordMean (fun c' ↦ X c' i j)) /
        Real.sqrt (NeuralNetwork.coordVar (fun c' ↦ X c' i j) + eps)) + β c := by
  rw [applyPixelLayerNorm_eq, NeuralNetwork.layerNorm_apply]

/-- Pixel-wise fully-connected affine projection mapping `cIn × H × W` to `cOut × H × W`. -/
def applyPixelFc {cIn cOut H W : ℕ} (weight : Matrix (Fin cOut) (Fin cIn) ℝ)
    (bias : Fin cOut → ℝ) (X : Fin cIn → Fin H → Fin W → ℝ) : Fin cOut → Fin H → Fin W → ℝ :=
  fun c i j ↦ NeuralNetwork.AffineLayer.eval ⟨weight, bias⟩ (fun c' ↦ X c' i j) c

/-- Definitional unfolding of `applyPixelFc`. -/
theorem applyPixelFc_def {cIn cOut H W : ℕ} (weight : Matrix (Fin cOut) (Fin cIn) ℝ)
    (bias : Fin cOut → ℝ) (X : Fin cIn → Fin H → Fin W → ℝ) :
    applyPixelFc weight bias X =
      fun c i j ↦ NeuralNetwork.AffineLayer.eval ⟨weight, bias⟩ (fun c' ↦ X c' i j) c := by rfl

/-- Coordinatewise `NeuralNetwork.AffineLayer.eval` form of `applyPixelFc`. -/
theorem applyPixelFc_eq {cIn cOut H W : ℕ} (weight : Matrix (Fin cOut) (Fin cIn) ℝ)
    (bias : Fin cOut → ℝ) (X : Fin cIn → Fin H → Fin W → ℝ) (c : Fin cOut) (i : Fin H)
    (j : Fin W) : applyPixelFc weight bias X c i j =
      NeuralNetwork.AffineLayer.eval ⟨weight, bias⟩ (fun c' ↦ X c' i j) c := by rfl

/-- Expanded coordinatewise evaluation of `applyPixelFc`. -/
@[simp, grind =] theorem applyPixelFc_apply {cIn cOut H W : ℕ}
    (weight : Matrix (Fin cOut) (Fin cIn) ℝ) (bias : Fin cOut → ℝ)
    (X : Fin cIn → Fin H → Fin W → ℝ) (c : Fin cOut) (i : Fin H) (j : Fin W) :
    applyPixelFc weight bias X c i j = (∑ c', weight c c' * X c' i j) + bias c := by
  rw [applyPixelFc_eq, NeuralNetwork.AffineLayer.eval_apply]; rfl

/-- Pixel-wise two-layer channel multilayer perceptron on `C × H × W` feature tensors. -/
def applyPixelChannelMlp {C Hmlp H W : ℕ} (W₁ : Matrix (Fin Hmlp) (Fin C) ℝ)
    (b₁ : Fin Hmlp → ℝ) (W₂ : Matrix (Fin C) (Fin Hmlp) ℝ) (b₂ : Fin C → ℝ)
    (act : ℝ → ℝ) (X : Fin C → Fin H → Fin W → ℝ) : Fin C → Fin H → Fin W → ℝ :=
  fun c i j ↦ NeuralNetwork.FeedForwardSublayer.eval ⟨⟨W₁, b₁⟩, ⟨W₂, b₂⟩⟩ act
    (fun c' ↦ X c' i j) c

/-- Definitional unfolding of `applyPixelChannelMlp`. -/
theorem applyPixelChannelMlp_def {C Hmlp H W : ℕ} (W₁ : Matrix (Fin Hmlp) (Fin C) ℝ)
    (b₁ : Fin Hmlp → ℝ) (W₂ : Matrix (Fin C) (Fin Hmlp) ℝ) (b₂ : Fin C → ℝ) (act : ℝ → ℝ)
    (X : Fin C → Fin H → Fin W → ℝ) : applyPixelChannelMlp W₁ b₁ W₂ b₂ act X =
      fun c i j ↦ NeuralNetwork.FeedForwardSublayer.eval ⟨⟨W₁, b₁⟩, ⟨W₂, b₂⟩⟩ act
        (fun c' ↦ X c' i j) c := by rfl

/-- Coordinatewise `NeuralNetwork.FeedForwardSublayer.eval` form of `applyPixelChannelMlp`. -/
theorem applyPixelChannelMlp_eq {C Hmlp H W : ℕ} (W₁ : Matrix (Fin Hmlp) (Fin C) ℝ)
    (b₁ : Fin Hmlp → ℝ) (W₂ : Matrix (Fin C) (Fin Hmlp) ℝ) (b₂ : Fin C → ℝ) (act : ℝ → ℝ)
    (X : Fin C → Fin H → Fin W → ℝ) (c : Fin C) (i : Fin H) (j : Fin W) :
    applyPixelChannelMlp W₁ b₁ W₂ b₂ act X c i j =
      NeuralNetwork.FeedForwardSublayer.eval ⟨⟨W₁, b₁⟩, ⟨W₂, b₂⟩⟩ act (fun c' ↦ X c' i j) c := by
  rfl

/-- Expanded coordinatewise evaluation of `applyPixelChannelMlp`. -/
@[simp, grind =] theorem applyPixelChannelMlp_apply {C Hmlp H W : ℕ}
    (W₁ : Matrix (Fin Hmlp) (Fin C) ℝ) (b₁ : Fin Hmlp → ℝ) (W₂ : Matrix (Fin C) (Fin Hmlp) ℝ)
    (b₂ : Fin C → ℝ) (act : ℝ → ℝ) (X : Fin C → Fin H → Fin W → ℝ)
    (c : Fin C) (i : Fin H) (j : Fin W) : applyPixelChannelMlp W₁ b₁ W₂ b₂ act X c i j =
      (∑ j', W₂ c j' * act ((∑ k', W₁ j' k' * X k' i j) + b₁ j')) + b₂ c := by
  rw [applyPixelChannelMlp_eq, NeuralNetwork.FeedForwardSublayer.eval_apply,
    NeuralNetwork.AffineLayer.eval_apply]
  simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]

/-- Parameters of a 2D spatial convolution (`cIn`, `cOut`, kernel `kh × kw`). -/
@[ext] structure Conv2dParams (cIn cOut kh kw : ℕ) where
  /-- Four-dimensional convolution kernel weights `(cOut, cIn, kh, kw)`. -/
  weight : Fin cOut → Fin cIn → Fin kh → Fin kw → ℝ
  /-- Per-output-channel additive bias. -/
  bias : Fin cOut → ℝ

/-- Same-padded 2D spatial convolution over `Fin cIn → Fin H → Fin W → ℝ`. -/
def conv2dSame {cIn cOut kh kw H W : ℕ} (p : Conv2dParams cIn cOut kh kw)
    (X : Fin cIn → Fin H → Fin W → ℝ) : Fin cOut → Fin H → Fin W → ℝ :=
  fun co i j ↦ (∑ ci : Fin cIn, ∑ u : Fin kh, ∑ v : Fin kw,
    let ii : ℤ := (i.1 : ℤ) + (u.1 : ℤ) - ((kh / 2 : ℕ) : ℤ)
    let jj : ℤ := (j.1 : ℤ) + (v.1 : ℤ) - ((kw / 2 : ℕ) : ℤ)
    if h : 0 ≤ ii ∧ ii < (H : ℤ) ∧ 0 ≤ jj ∧ jj < (W : ℤ) then
      p.weight co ci u v * X ci ⟨ii.toNat, by omega⟩ ⟨jj.toNat, by omega⟩ else 0) + p.bias co

/-- Definitional unfolding of `conv2dSame`. -/
theorem conv2dSame_def {cIn cOut kh kw H W : ℕ} (p : Conv2dParams cIn cOut kh kw)
    (X : Fin cIn → Fin H → Fin W → ℝ) : conv2dSame p X = fun co i j ↦ (∑ ci : Fin cIn, ∑ u : Fin kh,
      ∑ v : Fin kw, let ii : ℤ := (i.1 : ℤ) + (u.1 : ℤ) - ((kh / 2 : ℕ) : ℤ)
      let jj : ℤ := (j.1 : ℤ) + (v.1 : ℤ) - ((kw / 2 : ℕ) : ℤ)
      if h : 0 ≤ ii ∧ ii < (H : ℤ) ∧ 0 ≤ jj ∧ jj < (W : ℤ) then
        p.weight co ci u v * X ci ⟨ii.toNat, by omega⟩ ⟨jj.toNat, by omega⟩
      else 0) + p.bias co := by
  rfl

/-- Coordinatewise evaluation of `conv2dSame`. -/
@[simp, grind =] theorem conv2dSame_apply {cIn cOut kh kw H W : ℕ}
    (p : Conv2dParams cIn cOut kh kw) (X : Fin cIn → Fin H → Fin W → ℝ)
    (co : Fin cOut) (i : Fin H) (j : Fin W) : conv2dSame p X co i j = (∑ ci : Fin cIn,
      ∑ u : Fin kh, ∑ v : Fin kw, let ii : ℤ := (i.1 : ℤ) + (u.1 : ℤ) - ((kh / 2 : ℕ) : ℤ)
      let jj : ℤ := (j.1 : ℤ) + (v.1 : ℤ) - ((kw / 2 : ℕ) : ℤ)
      if h : 0 ≤ ii ∧ ii < (H : ℤ) ∧ 0 ≤ jj ∧ jj < (W : ℤ) then
        p.weight co ci u v * X ci ⟨ii.toNat, by omega⟩ ⟨jj.toNat, by omega⟩
      else 0) + p.bias co := by
  rfl

/-- A `1 × 1` `conv2dSame` reduces exactly to a pixel-wise affine `applyPixelFc` transform. -/
theorem conv2dSame_kernel_one {cIn cOut H W : ℕ} (p : Conv2dParams cIn cOut 1 1)
    (X : Fin cIn → Fin H → Fin W → ℝ) :
    conv2dSame p X = applyPixelFc (Matrix.of fun co ci ↦ p.weight co ci 0 0) p.bias X := by
  ext co i j
  simp only [conv2dSame_apply, Fin.sum_univ_one, Fin.val_zero, show (1 / 2 : ℕ) = 0 from rfl,
    Nat.cast_zero, add_zero, sub_zero, applyPixelFc_apply, Matrix.of_apply]
  congr 1; refine Finset.sum_congr rfl fun ci _ ↦ ?_
  split_ifs with h
  · simp
  · exact absurd ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i.isLt,
      Int.natCast_nonneg _, Int.ofNat_lt.mpr j.isLt⟩ h

/-- Same-padded 2D depthwise spatial convolution over `Fin C → Fin H → Fin W → ℝ`,
using centered zero-padding with offset `(kh / 2, kw / 2)`. -/
def conv2dDepthwiseSame {C kh kw H W : ℕ} (K : Fin C → Fin kh → Fin kw → ℝ)
    (b : Fin C → ℝ) (X : Fin C → Fin H → Fin W → ℝ) : Fin C → Fin H → Fin W → ℝ :=
  fun c i j ↦ (∑ u : Fin kh, ∑ v : Fin kw,
    let ii : ℤ := (i.1 : ℤ) + (u.1 : ℤ) - ((kh / 2 : ℕ) : ℤ)
    let jj : ℤ := (j.1 : ℤ) + (v.1 : ℤ) - ((kw / 2 : ℕ) : ℤ)
    if h : 0 ≤ ii ∧ ii < (H : ℤ) ∧ 0 ≤ jj ∧ jj < (W : ℤ) then
      K c u v * X c ⟨ii.toNat, by omega⟩ ⟨jj.toNat, by omega⟩ else 0) + b c

/-- Definitional unfolding of `conv2dDepthwiseSame`. -/
theorem conv2dDepthwiseSame_def {C kh kw H W : ℕ} (K : Fin C → Fin kh → Fin kw → ℝ)
    (b : Fin C → ℝ) (X : Fin C → Fin H → Fin W → ℝ) :
    conv2dDepthwiseSame K b X = fun c i j ↦ (∑ u : Fin kh, ∑ v : Fin kw,
      let ii : ℤ := (i.1 : ℤ) + (u.1 : ℤ) - ((kh / 2 : ℕ) : ℤ)
      let jj : ℤ := (j.1 : ℤ) + (v.1 : ℤ) - ((kw / 2 : ℕ) : ℤ)
      if h : 0 ≤ ii ∧ ii < (H : ℤ) ∧ 0 ≤ jj ∧ jj < (W : ℤ) then
        K c u v * X c ⟨ii.toNat, by omega⟩ ⟨jj.toNat, by omega⟩ else 0) + b c := by
  rfl

/-- Coordinatewise evaluation of `conv2dDepthwiseSame`. -/
@[simp, grind =] theorem conv2dDepthwiseSame_apply {C kh kw H W : ℕ}
    (K : Fin C → Fin kh → Fin kw → ℝ) (b : Fin C → ℝ) (X : Fin C → Fin H → Fin W → ℝ)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    conv2dDepthwiseSame K b X c i j = (∑ u : Fin kh, ∑ v : Fin kw,
      let ii : ℤ := (i.1 : ℤ) + (u.1 : ℤ) - ((kh / 2 : ℕ) : ℤ)
      let jj : ℤ := (j.1 : ℤ) + (v.1 : ℤ) - ((kw / 2 : ℕ) : ℤ)
      if h : 0 ≤ ii ∧ ii < (H : ℤ) ∧ 0 ≤ jj ∧ jj < (W : ℤ) then
        K c u v * X c ⟨ii.toNat, by omega⟩ ⟨jj.toNat, by omega⟩ else 0) + b c := by
  rfl

/-- Applying `conv2dDepthwiseSame` to the zero tensor returns the channel bias `b`. -/
theorem conv2dDepthwiseSame_zero_input {C kh kw H W : ℕ} (K : Fin C → Fin kh → Fin kw → ℝ)
    (b : Fin C → ℝ) (c : Fin C) (i : Fin H) (j : Fin W) :
    conv2dDepthwiseSame K b 0 c i j = b c := by
  simp

/-- For kernel size `1 × 1`, `conv2dDepthwiseSame` reduces to pointwise channel scaling plus
bias. -/
theorem conv2dDepthwiseSame_kernel_one {C H W : ℕ} (K : Fin C → Fin 1 → Fin 1 → ℝ)
    (b : Fin C → ℝ) (X : Fin C → Fin H → Fin W → ℝ) (c : Fin C) (i : Fin H) (j : Fin W) :
    conv2dDepthwiseSame K b X c i j = K c 0 0 * X c i j + b c := by
  simp only [conv2dDepthwiseSame_apply, Fin.sum_univ_one, Fin.val_zero,
    show (1 / 2 : ℕ) = 0 from rfl, Nat.cast_zero, add_zero, sub_zero]
  split_ifs with h
  · simp
  · exact absurd ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i.isLt,
      Int.natCast_nonneg _, Int.ofNat_lt.mpr j.isLt⟩ h

/-- Zero-bias `conv2dDepthwiseSame` is additive in the input tensor. -/
theorem conv2dDepthwiseSame_add {C kh kw H W : ℕ} (K : Fin C → Fin kh → Fin kw → ℝ)
    (X Y : Fin C → Fin H → Fin W → ℝ) :
    conv2dDepthwiseSame K 0 (X + Y) =
      conv2dDepthwiseSame K 0 X + conv2dDepthwiseSame K 0 Y := by
  ext c i j
  simp only [conv2dDepthwiseSame_apply, Pi.zero_apply, add_zero, Pi.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> ring

/-- Parameters for a 2D patch embedding or patch merging layer with downsampling `(rH, rW)`. -/
@[ext] structure PatchMergeParams (cIn rH rW cOut : ℕ) where
  /-- Layer normalization stability constant. -/
  eps : ℝ
  /-- Layer normalization scale parameter on the `cIn * (rH * rW)` stacked channels. -/
  lnGamma : Fin (cIn * (rH * rW)) → ℝ
  /-- Layer normalization shift parameter on the `cIn * (rH * rW)` stacked channels. -/
  lnBeta : Fin (cIn * (rH * rW)) → ℝ
  /-- Linear projection weight matrix mapping `cIn * (rH * rW)` to `cOut`. -/
  fcWeight : Matrix (Fin cOut) (Fin (cIn * (rH * rW))) ℝ
  /-- Linear projection bias vector of dimension `cOut`. -/
  fcBias : Fin cOut → ℝ

/-- Forward pass of a 2D patch embedding / merging module. -/
noncomputable def patchMergeForward {cIn rH rW cOut H W : ℕ}
    (p : PatchMergeParams cIn rH rW cOut) (X : Fin cIn → Fin (rH * H) → Fin (rW * W) → ℝ) :
    Fin cOut → Fin H → Fin W → ℝ :=
  applyPixelFc p.fcWeight p.fcBias (applyPixelLayerNorm p.eps p.lnGamma p.lnBeta
    (pixelUnshuffle (c := cIn) (kh := H) (kw := W) (rh := rH) (rw := rW) X))

/-- Definitional unfolding of `patchMergeForward`. -/
theorem patchMergeForward_def {cIn rH rW cOut H W : ℕ} (p : PatchMergeParams cIn rH rW cOut)
    (X : Fin cIn → Fin (rH * H) → Fin (rW * W) → ℝ) : patchMergeForward p X =
      applyPixelFc p.fcWeight p.fcBias (applyPixelLayerNorm p.eps p.lnGamma p.lnBeta
        (pixelUnshuffle (c := cIn) (kh := H) (kw := W) (rh := rH) (rw := rW) X)) := by
  cases p; rfl

/-- Coordinatewise evaluation of `patchMergeForward`. -/
theorem patchMergeForward_apply {cIn rH rW cOut H W : ℕ} (p : PatchMergeParams cIn rH rW cOut)
    (X : Fin cIn → Fin (rH * H) → Fin (rW * W) → ℝ) (co : Fin cOut) (i : Fin H) (j : Fin W) :
    patchMergeForward p X co i j = applyPixelFc p.fcWeight p.fcBias (applyPixelLayerNorm p.eps
      p.lnGamma p.lnBeta (pixelUnshuffle (c := cIn) (kh := H) (kw := W) (rh := rH) (rw := rW) X))
      co i j := by
  cases p; rfl

/-- Parameters for a 2D patch division module upsampling spatially by factors `(rH, rW)`. -/
@[ext] structure PatchDivideParams (cIn rH rW cOut : ℕ) where
  /-- Layer normalization stability constant. -/
  eps : ℝ
  /-- Layer normalization scale parameter on the `cIn` input channels. -/
  lnGamma : Fin cIn → ℝ
  /-- Layer normalization shift parameter on the `cIn` input channels. -/
  lnBeta : Fin cIn → ℝ
  /-- Linear expansion weight matrix mapping `cIn` to `cOut * (rH * rW)`. -/
  fcWeight : Matrix (Fin (cOut * (rH * rW))) (Fin cIn) ℝ
  /-- Linear expansion bias vector of dimension `cOut * (rH * rW)`. -/
  fcBias : Fin (cOut * (rH * rW)) → ℝ

/-- Forward pass of a 2D patch division module: `applyPixelLayerNorm`, `applyPixelFc`, and
`pixelShuffle`. -/
noncomputable def patchDivideForward {cIn rH rW cOut H W : ℕ}
    (p : PatchDivideParams cIn rH rW cOut) (X : Fin cIn → Fin H → Fin W → ℝ) :
    Fin cOut → Fin (rH * H) → Fin (rW * W) → ℝ :=
  pixelShuffle (c := cOut) (kh := H) (kw := W) (rh := rH) (rw := rW)
    (applyPixelFc p.fcWeight p.fcBias (applyPixelLayerNorm p.eps p.lnGamma p.lnBeta X))

/-- Definitional unfolding of `patchDivideForward`. -/
theorem patchDivideForward_def {cIn rH rW cOut H W : ℕ} (p : PatchDivideParams cIn rH rW cOut)
    (X : Fin cIn → Fin H → Fin W → ℝ) : patchDivideForward p X = pixelShuffle (c := cOut)
      (kh := H) (kw := W) (rh := rH) (rw := rW) (applyPixelFc p.fcWeight p.fcBias
        (applyPixelLayerNorm p.eps p.lnGamma p.lnBeta X)) := by rfl

/-- Coordinatewise evaluation of `patchDivideForward`. -/
theorem patchDivideForward_apply {cIn rH rW cOut H W : ℕ} (p : PatchDivideParams cIn rH rW cOut)
    (X : Fin cIn → Fin H → Fin W → ℝ) (co : Fin cOut) (i : Fin (rH * H)) (j : Fin (rW * W)) :
    patchDivideForward p X co i j = pixelShuffle (c := cOut) (kh := H) (kw := W) (rh := rH)
      (rw := rW) (applyPixelFc p.fcWeight p.fcBias
        (applyPixelLayerNorm p.eps p.lnGamma p.lnBeta X)) co i j := by rfl

/-- Pack `(2 * c) × p × w` real latent patches into `c * p * w` complex channel symbols. -/
def realPatchesToComplex {c p w : ℕ} (x : Fin (2 * c) → Fin p → Fin w → ℝ) :
    Fin (c * p * w) → ℂ := fun k ↦
  let p1 := finProdFinEquiv.symm k; let p2 := finProdFinEquiv.symm p1.1
  ⟨x (finProdFinEquiv (0, p2.1)) p2.2 p1.2, x (finProdFinEquiv (1, p2.1)) p2.2 p1.2⟩

/-- Unpack `c * p * w` complex channel symbols back into `(2 * c) × p × w` real patches. -/
def complexToRealPatches {c p w : ℕ} (q : Fin (c * p * w) → ℂ) :
    Fin (2 * c) → Fin p → Fin w → ℝ := fun ch i j ↦
  let pCh := finProdFinEquiv.symm ch; let k := finProdFinEquiv (finProdFinEquiv (pCh.2, i), j)
  if pCh.1 = 0 then (q k).re else (q k).im

/-- Definitional unfolding of `realPatchesToComplex`. -/
theorem realPatchesToComplex_def {c p w : ℕ} (x : Fin (2 * c) → Fin p → Fin w → ℝ) :
    realPatchesToComplex x = fun k ↦ let p1 := finProdFinEquiv.symm k
      let p2 := finProdFinEquiv.symm p1.1
      ⟨x (finProdFinEquiv (0, p2.1)) p2.2 p1.2, x (finProdFinEquiv (1, p2.1)) p2.2 p1.2⟩ := by
  rfl

/-- Coordinatewise evaluation of `realPatchesToComplex`. -/
@[simp, grind =] theorem realPatchesToComplex_apply {c p w : ℕ}
    (x : Fin (2 * c) → Fin p → Fin w → ℝ) (k : Fin (c * p * w)) :
    realPatchesToComplex x k = let p1 := finProdFinEquiv.symm k; let p2 := finProdFinEquiv.symm p1.1
      ⟨x (finProdFinEquiv (0, p2.1)) p2.2 p1.2, x (finProdFinEquiv (1, p2.1)) p2.2 p1.2⟩ := by
  rfl

/-- Definitional unfolding of `complexToRealPatches`. -/
theorem complexToRealPatches_def {c p w : ℕ} (q : Fin (c * p * w) → ℂ) :
    complexToRealPatches q = fun ch i j ↦ let pCh := finProdFinEquiv.symm ch
      let k := finProdFinEquiv (finProdFinEquiv (pCh.2, i), j)
      if pCh.1 = 0 then (q k).re else (q k).im := by rfl

/-- Coordinatewise evaluation of `complexToRealPatches`. -/
@[simp, grind =] theorem complexToRealPatches_apply {c p w : ℕ} (q : Fin (c * p * w) → ℂ)
    (ch : Fin (2 * c)) (i : Fin p) (j : Fin w) :
    complexToRealPatches q ch i j = let pCh := finProdFinEquiv.symm ch
      let k := finProdFinEquiv (finProdFinEquiv (pCh.2, i), j)
      if pCh.1 = 0 then (q k).re else (q k).im := by rfl

/-- `complexToRealPatches` is a left inverse to `realPatchesToComplex`. -/
@[simp, grind =] theorem complexToRealPatches_realPatchesToComplex {c p w : ℕ}
    (x : Fin (2 * c) → Fin p → Fin w → ℝ) :
    complexToRealPatches (realPatchesToComplex x) = x := by
  ext ch i j
  simp only [complexToRealPatches_apply, realPatchesToComplex_apply, Equiv.symm_apply_apply]
  split_ifs with h0
  · rw [show (0, (finProdFinEquiv.symm ch).2) = finProdFinEquiv.symm ch from
      Prod.ext h0.symm rfl, Equiv.apply_symm_apply]
  · have h1 : (finProdFinEquiv.symm ch).1 = 1 := by omega
    rw [show (1, (finProdFinEquiv.symm ch).2) = finProdFinEquiv.symm ch from
      Prod.ext h1.symm rfl, Equiv.apply_symm_apply]

/-- `realPatchesToComplex` is a left inverse to `complexToRealPatches`. -/
@[simp, grind =] theorem realPatchesToComplex_complexToRealPatches {c p w : ℕ}
    (q : Fin (c * p * w) → ℂ) : realPatchesToComplex (complexToRealPatches q) = q := by
  ext k
  simp only [realPatchesToComplex_apply, complexToRealPatches_apply]
  apply Complex.ext <;>
    simp only [Fin.isValue, finProdFinEquiv_symm_apply, Equiv.symm_apply_apply, one_ne_zero,
      ↓reduceIte] <;>
    congr 2 <;> apply Fin.ext <;> simp [finProdFinEquiv, Fin.divNat, Fin.modNat, Nat.mod_add_div]

/-- `realPatchesToComplex` preserves total squared Euclidean signal energy. -/
theorem complexSignalEnergy_realPatchesToComplex {c p w : ℕ}
    (x : Fin (2 * c) → Fin p → Fin w → ℝ) :
    complexSignalEnergy (realPatchesToComplex x) =
      ∑ ch : Fin (2 * c), ∑ i : Fin p, ∑ j : Fin w, (x ch i j) ^ 2 := by
  rw [complexSignalEnergy_def]
  have hlhs : (∑ k : Fin (c * p * w), ‖realPatchesToComplex x k‖ ^ 2) =
      ∑ ci : Fin c, ∑ i : Fin p, ∑ j : Fin w,
        ((x (finProdFinEquiv (0, ci)) i j) ^ 2 + (x (finProdFinEquiv (1, ci)) i j) ^ 2) := by
    rw [(Equiv.sum_comp finProdFinEquiv
      (fun k : Fin (c * p * w) ↦ ‖realPatchesToComplex x k‖ ^ 2)).symm, Fintype.sum_prod_type,
      (Equiv.sum_comp finProdFinEquiv (fun m : Fin (c * p) ↦
        ∑ j : Fin w, ‖realPatchesToComplex x (finProdFinEquiv (m, j))‖ ^ 2)).symm,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ci _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [realPatchesToComplex_apply, Equiv.symm_apply_apply, Complex.sq_norm,
      Complex.normSq_apply]; ring
  rw [hlhs, (Equiv.sum_comp finProdFinEquiv (fun ch : Fin (2 * c) ↦
    ∑ i : Fin p, ∑ j : Fin w, (x ch i j) ^ 2)).symm, Fintype.sum_prod_type, Fin.sum_univ_two,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ci _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]

/-- Per-symbol MMSE linear equalizer parameterized by transmit power `Ptx`. -/
noncomputable def mmseEqualizerWithPower {k : ℕ} (Ptx : ℝ) (h : Fin k → ℂ)
    (σSq : ℝ) (r : Fin k → ℂ) : Fin k → ℂ :=
  fun i ↦ ((Ptx : ℂ) * star (h i) / ((Ptx * ‖h i‖ ^ 2 + σSq : ℝ) : ℂ)) * r i

/-- Definitional unfolding of `mmseEqualizerWithPower`. -/
theorem mmseEqualizerWithPower_def {k : ℕ} (Ptx : ℝ) (h : Fin k → ℂ) (σSq : ℝ) (r : Fin k → ℂ) :
    mmseEqualizerWithPower Ptx h σSq r =
      fun i ↦ ((Ptx : ℂ) * star (h i) / ((Ptx * ‖h i‖ ^ 2 + σSq : ℝ) : ℂ)) * r i := by rfl

/-- Coordinatewise evaluation of `mmseEqualizerWithPower`. -/
@[simp, grind =] theorem mmseEqualizerWithPower_apply {k : ℕ} (Ptx : ℝ) (h : Fin k → ℂ)
    (σSq : ℝ) (r : Fin k → ℂ) (i : Fin k) : mmseEqualizerWithPower Ptx h σSq r i =
      ((Ptx : ℂ) * star (h i) / ((Ptx * ‖h i‖ ^ 2 + σSq : ℝ) : ℂ)) * r i := by rfl

/-- At unit transmit power `Ptx = 1`, `mmseEqualizerWithPower` coincides with `mmseEqualizer`. -/
theorem mmseEqualizerWithPower_one {k : ℕ} :
    (mmseEqualizerWithPower 1 : (Fin k → ℂ) → ℝ → (Fin k → ℂ) → Fin k → ℂ) = mmseEqualizer := by
  ext h σSq r i; simp [mmseEqualizerWithPower_apply, mmseEqualizer_apply]

end SpatialPrimitives

/-! ### VSSM-CA block and CSI-sensitivity guarantees -/

section VssmCaBlock

/-- Learnable parameters of a Visual State Space Model with Channel Adaptation (VSSM-CA) block
with input/output channels `C`, expanded branch channels `Cz`, depthwise 2D convolution kernel
size `Ksz × Ksz`, Mamba parameter dimension `O`, latent SSM dimension `N`, and channel-MLP hidden
dimension `Hmlp`. -/
@[ext]
structure VssmCaParams (C Cz Ksz O N Hmlp : ℕ) where
  /-- Layer normalization stability constant. -/
  eps : ℝ
  /-- First layer normalization scale vector. -/
  ln1Gamma : Fin C → ℝ
  /-- First layer normalization shift vector. -/
  ln1Beta : Fin C → ℝ
  /-- Branch 1 input linear projection weight matrix. -/
  fc1Weight : Matrix (Fin Cz) (Fin C) ℝ
  /-- Branch 1 input linear projection bias vector. -/
  fc1Bias : Fin Cz → ℝ
  /-- Branch 1 depthwise 2D convolution kernel `(Cz, Ksz, Ksz)`. -/
  convKernel : Fin Cz → Fin Ksz → Fin Ksz → ℝ
  /-- Branch 1 depthwise 2D convolution bias. -/
  convBias : Fin Cz → ℝ
  /-- Forward selective Mamba SSM parameters for each of the `Cz` sequences. -/
  ssmFwd : Fin Cz → MambaSsmParams O N
  /-- Reverse selective Mamba SSM parameters for each of the `Cz` sequences. -/
  ssmRev : Fin Cz → MambaSsmParams O N
  /-- First GSSM diagonal skip weight vector $\mathbf{D}_1$. -/
  d1 : Fin Cz → ℝ
  /-- Second GSSM diagonal skip weight vector $\mathbf{D}_2$. -/
  d2 : Fin Cz → ℝ
  /-- Branch 2 gating linear projection weight matrix. -/
  fc2Weight : Matrix (Fin Cz) (Fin C) ℝ
  /-- Branch 2 gating linear projection bias vector. -/
  fc2Bias : Fin Cz → ℝ
  /-- Post-Hadamard output linear projection weight matrix. -/
  fcOutWeight : Matrix (Fin C) (Fin Cz) ℝ
  /-- Post-Hadamard output linear projection bias vector. -/
  fcOutBias : Fin C → ℝ
  /-- Second layer normalization scale vector before C-MLP (depicted in Fig. 1(b),
  `figs/Mamba_Model.pdf`, before the C-MLP block). -/
  ln2Gamma : Fin C → ℝ
  /-- Second layer normalization shift vector before C-MLP (depicted in Fig. 1(b),
  `figs/Mamba_Model.pdf`, before the C-MLP block). -/
  ln2Beta : Fin C → ℝ
  /-- Channel-MLP first layer weight matrix. -/
  mlpW1 : Matrix (Fin Hmlp) (Fin C) ℝ
  /-- Channel-MLP first layer bias vector. -/
  mlpB1 : Fin Hmlp → ℝ
  /-- Channel-MLP second layer weight matrix. -/
  mlpW2 : Matrix (Fin C) (Fin Hmlp) ℝ
  /-- Channel-MLP second layer bias vector. -/
  mlpB2 : Fin C → ℝ

/-- General forward pass of a VSSM-CA block parameterized by scan matrices `Rκ₁`, `Rκ₂`,
channel-MLP activation `mlpAct`, CSI-ReST refresh interval `l_s`, and channel `snr`.
In Branch 1, FC, 2D depthwise convolution, and SiLU act on the 2D patches before
vectorizing into `Cz` 1D sequences via `rowMajorVec`; after the post-Hadamard FC + residual
addition, the pre-C-MLP `Layer-norm` depicted in Fig. 1(b) (`figs/Mamba_Model.pdf`) precedes
the channel MLP. -/
noncomputable def vssmCaForward {C Cz Ksz O N Hmlp H W : ℕ}
    (p : VssmCaParams C Cz Ksz O N Hmlp)
    (Rκ₁ Rκ₂ : Matrix (Fin (H * W)) (Fin (H * W)) ℝ)
    (mlpAct : ℝ → ℝ) (l_s : ℕ) (snr : ℝ)
    (X : Fin C → Fin H → Fin W → ℝ) : Fin C → Fin H → Fin W → ℝ :=
  let xNorm1 := applyPixelLayerNorm p.eps p.ln1Gamma p.ln1Beta X
  let b1Fc := applyPixelFc p.fc1Weight p.fc1Bias xNorm1
  let b1Conv := conv2dDepthwiseSame p.convKernel p.convBias b1Fc
  let b1Act : Fin Cz → Fin H → Fin W → ℝ := fun c i j ↦ silu (b1Conv c i j)
  let zSeq : Fin Cz → Fin (H * W) → ℝ := fun c ↦ rowMajorVec (Matrix.of (b1Act c))
  let uSeq : Fin Cz → Fin (H * W) → ℝ := fun c ↦
    csiRestBiGssm (p.ssmFwd c) (p.ssmRev c) Rκ₁ Rκ₂ l_s snr (zSeq c) +
      (p.d1 c + p.d2 c) • zSeq c
  let b1 : Fin Cz → Fin H → Fin W → ℝ := fun c i j ↦ reshapeRowMajor (uSeq c) i j
  let b2Fc := applyPixelFc p.fc2Weight p.fc2Bias xNorm1
  let b2 : Fin Cz → Fin H → Fin W → ℝ := fun c i j ↦ silu (b2Fc c i j)
  let hadamard : Fin Cz → Fin H → Fin W → ℝ := fun c i j ↦ b1 c i j * b2 c i j
  let y1 := applyPixelFc p.fcOutWeight p.fcOutBias hadamard + X
  y1 + applyPixelChannelMlp p.mlpW1 p.mlpB1 p.mlpW2 p.mlpB2 mlpAct
    (applyPixelLayerNorm p.eps p.ln2Gamma p.ln2Beta y1)

/-- Definitional unfolding of `vssmCaForward`. -/
theorem vssmCaForward_def {C Cz Ksz O N Hmlp H W : ℕ} (p : VssmCaParams C Cz Ksz O N Hmlp)
    (Rκ₁ Rκ₂ : Matrix (Fin (H * W)) (Fin (H * W)) ℝ) (mlpAct : ℝ → ℝ) (l_s : ℕ) (snr : ℝ)
    (X : Fin C → Fin H → Fin W → ℝ) :
    vssmCaForward p Rκ₁ Rκ₂ mlpAct l_s snr X =
      let xN := applyPixelLayerNorm p.eps p.ln1Gamma p.ln1Beta X
      let b1Fc := applyPixelFc p.fc1Weight p.fc1Bias xN
      let b1Conv := conv2dDepthwiseSame p.convKernel p.convBias b1Fc
      let z : Fin Cz → Fin (H * W) → ℝ :=
        fun c ↦ rowMajorVec (Matrix.of fun i j ↦ silu (b1Conv c i j))
      let u : Fin Cz → Fin (H * W) → ℝ := fun c ↦
        csiRestBiGssm (p.ssmFwd c) (p.ssmRev c) Rκ₁ Rκ₂ l_s snr (z c) + (p.d1 c + p.d2 c) • z c
      let b1 : Fin Cz → Fin H → Fin W → ℝ := fun c i j ↦ reshapeRowMajor (u c) i j
      let b2Fc := applyPixelFc p.fc2Weight p.fc2Bias xN
      let y1 := applyPixelFc p.fcOutWeight p.fcOutBias (fun c i j ↦ b1 c i j * silu (b2Fc c i j))
        + X
      y1 + applyPixelChannelMlp p.mlpW1 p.mlpB1 p.mlpW2 p.mlpB2 mlpAct
        (applyPixelLayerNorm p.eps p.ln2Gamma p.ln2Beta y1) := by rfl

/-- Coordinatewise evaluation of `vssmCaForward`. -/
theorem vssmCaForward_apply {C Cz Ksz O N Hmlp H W : ℕ} (p : VssmCaParams C Cz Ksz O N Hmlp)
    (Rκ₁ Rκ₂ : Matrix (Fin (H * W)) (Fin (H * W)) ℝ) (mlpAct : ℝ → ℝ) (l_s : ℕ) (snr : ℝ)
    (X : Fin C → Fin H → Fin W → ℝ) (c : Fin C) (i : Fin H) (j : Fin W) :
    vssmCaForward p Rκ₁ Rκ₂ mlpAct l_s snr X c i j =
      (let xN := applyPixelLayerNorm p.eps p.ln1Gamma p.ln1Beta X
      let b1Fc := applyPixelFc p.fc1Weight p.fc1Bias xN
      let b1Conv := conv2dDepthwiseSame p.convKernel p.convBias b1Fc
      let z : Fin Cz → Fin (H * W) → ℝ :=
        fun c' ↦ rowMajorVec (Matrix.of fun i' j' ↦ silu (b1Conv c' i' j'))
      let u : Fin Cz → Fin (H * W) → ℝ := fun c' ↦
        csiRestBiGssm (p.ssmFwd c') (p.ssmRev c') Rκ₁ Rκ₂ l_s snr (z c') +
          (p.d1 c' + p.d2 c') • z c'
      let b1 : Fin Cz → Fin H → Fin W → ℝ := fun c' i' j' ↦ reshapeRowMajor (u c') i' j'
      let b2Fc := applyPixelFc p.fc2Weight p.fc2Bias xN
      let y1 := applyPixelFc p.fcOutWeight p.fcOutBias
        (fun c' i' j' ↦ b1 c' i' j' * silu (b2Fc c' i' j')) + X
      y1 c i j + applyPixelChannelMlp p.mlpW1 p.mlpB1 p.mlpW2 p.mlpB2 mlpAct
        (applyPixelLayerNorm p.eps p.ln2Gamma p.ln2Beta y1) c i j) := by rfl

/-- Canonical VSSM-CA block instantiating `vssmCaForward` with bidirectional forward/reverse
scan matrices (`idScanMatrix`, `revScanMatrix`) and `silu` C-MLP activation. -/
noncomputable def vssmCaBlock {C Cz Ksz O N Hmlp H W : ℕ} (p : VssmCaParams C Cz Ksz O N Hmlp)
    (l_s : ℕ) (snr : ℝ) (X : Fin C → Fin H → Fin W → ℝ) : Fin C → Fin H → Fin W → ℝ :=
  vssmCaForward p idScanMatrix revScanMatrix silu l_s snr X

/-- Definitional unfolding of `vssmCaBlock`. -/
theorem vssmCaBlock_def {C Cz Ksz O N Hmlp H W : ℕ} (p : VssmCaParams C Cz Ksz O N Hmlp)
    (l_s : ℕ) (snr : ℝ) (X : Fin C → Fin H → Fin W → ℝ) :
    vssmCaBlock p l_s snr X = vssmCaForward p idScanMatrix revScanMatrix silu l_s snr X := by rfl

/-- Coordinatewise evaluation of `vssmCaBlock`. -/
theorem vssmCaBlock_apply {C Cz Ksz O N Hmlp H W : ℕ} (p : VssmCaParams C Cz Ksz O N Hmlp)
    (l_s : ℕ) (snr : ℝ) (X : Fin C → Fin H → Fin W → ℝ) (c : Fin C) (i : Fin H) (j : Fin W) :
    vssmCaBlock p l_s snr X c i j =
      vssmCaForward p idScanMatrix revScanMatrix silu l_s snr X c i j := by rfl

/-- Reshaping the `(d1 + d2) • zSeq` branch-1 skip connection back to 2D coincides pixelwise
with zero-bias diagonal linear projection
`NeuralNetwork.AffineLayer.eval ⟨Matrix.diagonal (d1 + d2), 0⟩`. -/
theorem vssmCaBranch1Skip_eq_diagonal_fcAffine {Cz H W : ℕ} (d1 d2 : Fin Cz → ℝ)
    (zSeq : Fin Cz → Fin (H * W) → ℝ) (c : Fin Cz) (i : Fin H) (j : Fin W) :
    reshapeRowMajor ((d1 c + d2 c) • zSeq c) i j =
      NeuralNetwork.AffineLayer.eval ⟨Matrix.diagonal (d1 + d2), 0⟩
        (fun c' ↦ reshapeRowMajor (zSeq c') i j) c := by
  rw [reshapeRowMajor_apply_eq, Pi.smul_apply, smul_eq_mul, NeuralNetwork.AffineLayer.eval_apply]
  simp only [Pi.zero_apply, add_zero, Matrix.mulVec_diagonal, Pi.add_apply,
    reshapeRowMajor_apply_eq]

/-- At zero SNR and when no CSI-ReST refresh step fires (`l_s = 0 ∨ T < l_s`),
`csiRestBiGssmIdRev` reduces to the zero-initial-state bidirectional operator `biGssmOp`. -/
theorem csiRestBiGssmIdRev_zero_snr_of_no_refresh {T O N : ℕ} (θ₁ θ₂ : MambaSsmParams O N)
    {l_s : ℕ} (hl : l_s = 0 ∨ T < l_s) (z : Fin T → ℝ) :
    csiRestBiGssmIdRev θ₁ θ₂ l_s 0 z =
      biGssmOp (mambaDiscretize θ₁ (scanExchange idScanMatrix z))
        (mambaDiscretize θ₂ (scanExchange revScanMatrix z)) 0 0 z := by
  rw [csiRestBiGssmIdRev_def, csiRestBiGssm_eq_sum_scanRecover, biGssmOp_def, gssmOp_def,
    gssmOp_def, csiRestSsmOp_zero_snr_of_no_refresh _ hl,
    csiRestSsmOp_zero_snr_of_no_refresh _ hl]

/-- At zero SNR and when `l_s = 0 ∨ H * W < l_s`, the two-GSSM module inside `vssmCaBlock`
reduces exactly to the zero-state bidirectional GSSM operator `biGssmOp ... 0 0`. -/
theorem vssmCaBlock_zero_snr_no_refresh_eq_biGssmOp {C Cz Ksz O N Hmlp H W : ℕ}
    (p : VssmCaParams C Cz Ksz O N Hmlp) {l_s : ℕ} (hl : l_s = 0 ∨ H * W < l_s)
    (X : Fin C → Fin H → Fin W → ℝ) :
    vssmCaBlock p l_s 0 X =
      let xN := applyPixelLayerNorm p.eps p.ln1Gamma p.ln1Beta X
      let b1Fc := applyPixelFc p.fc1Weight p.fc1Bias xN
      let b1Conv := conv2dDepthwiseSame p.convKernel p.convBias b1Fc
      let z : Fin Cz → Fin (H * W) → ℝ :=
        fun c ↦ rowMajorVec (Matrix.of fun i j ↦ silu (b1Conv c i j))
      let u : Fin Cz → Fin (H * W) → ℝ := fun c ↦
        biGssmOp (mambaDiscretize (p.ssmFwd c) (scanExchange idScanMatrix (z c)))
          (mambaDiscretize (p.ssmRev c) (scanExchange revScanMatrix (z c))) 0 0 (z c) +
          (p.d1 c + p.d2 c) • z c
      let b1 : Fin Cz → Fin H → Fin W → ℝ := fun c i j ↦ reshapeRowMajor (u c) i j
      let b2Fc := applyPixelFc p.fc2Weight p.fc2Bias xN
      let y1 := applyPixelFc p.fcOutWeight p.fcOutBias (fun c i j ↦ b1 c i j * silu (b2Fc c i j))
        + X
      y1 + applyPixelChannelMlp p.mlpW1 p.mlpB1 p.mlpW2 p.mlpB2 silu
        (applyPixelLayerNorm p.eps p.ln2Gamma p.ln2Beta y1) := by
  rw [vssmCaBlock_def, vssmCaForward_def]
  have hbranch : ∀ c (z : Fin (H * W) → ℝ),
      csiRestBiGssm (p.ssmFwd c) (p.ssmRev c) idScanMatrix revScanMatrix l_s 0 z =
        biGssmOp (mambaDiscretize (p.ssmFwd c) (scanExchange idScanMatrix z))
          (mambaDiscretize (p.ssmRev c) (scanExchange revScanMatrix z)) 0 0 z := fun c z ↦ by
    rw [← csiRestBiGssmIdRev_def, csiRestBiGssmIdRev_zero_snr_of_no_refresh _ _ hl z]
  dsimp only; simp_rw [hbranch]

private lemma one_div_81_lt_exp_neg_four : (1 / 81 : ℝ) < Real.exp (-4) := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlt : Real.exp 4 < 81 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
  rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 4) hlt

/-- Concrete `MambaSsmParams 1 2` instance with diagonal continuous state matrix `diag(-1, -2)`. -/
noncomputable def unitMambaSsm : MambaSsmParams 1 2 where
  G := ![1]; Hd := ![1]; delta := 0; Hb := ![1, 1]; Hc := ![1, 1]
  Atilde := Matrix.diagonal ![-1, -2]

private lemma mambaDelta_unitMambaSsm_lt_four {u : ℝ} (hu : u ≤ 3) :
    mambaDelta unitMambaSsm u < 4 := by
  rw [mambaDelta_def, Real.softplus_def, show unitMambaSsm.G ⬝ᵥ unitMambaSsm.Hd = 1 by
    simp [unitMambaSsm, dotProduct], mul_one, show unitMambaSsm.delta = 0 from rfl, add_zero]
  have he1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have he3 : 8 < Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (8 : ℝ) = 2 ^ 3) ▸ pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  have h13 : 1 + Real.exp u < Real.exp 4 := by
    have hle := Real.exp_le_exp.mpr hu
    have h4 : Real.exp 4 = Real.exp 1 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
    nlinarith
  exact (Real.log_lt_log (by positivity) h13).trans_eq (Real.log_exp 4)

private lemma unitMamba_A_diag {T : ℕ} (x : Fin T → ℝ) (s : Fin T) :
    (mambaDiscretize unitMambaSsm x).A s = Matrix.diagonal
      ![Real.exp (mambaDelta unitMambaSsm (x s) * -1),
        Real.exp (mambaDelta unitMambaSsm (x s) * -2)] := by
  rw [mambaDiscretize_A_diagonal unitMambaSsm x rfl s]
  congr 1; ext i; fin_cases i <;> simp [unitMambaSsm]

private lemma csiRestSsmOp_unitMamba_one_zero_bounds {T : ℕ} (x : Fin T → ℝ)
    (hx : ∀ t, 1 / 2 ≤ x t ∧ x t ≤ 3) (t : Fin T) :
    Real.exp (-4) / 2 ≤ csiRestSsmOp (mambaDiscretize unitMambaSsm x) 2 1 0 t ∧
      csiRestSsmOp (mambaDiscretize unitMambaSsm x) 2 1 0 t ≤ 3 := by
  let P := mambaDiscretize unitMambaSsm x
  have hAnon := mambaDiscretize_A_diagonal_nonneg unitMambaSsm x rfl
  have hB0 : ∀ s i, 0 ≤ ((0 : Fin T → ℝ) s • P.B s) i := fun _ _ ↦ by simp
  have hA0 : ∀ s : Fin T, Real.exp (-4) ≤ P.A s 0 0 := fun s ↦ by
    rw [unitMamba_A_diag, Matrix.diagonal_apply_eq]
    exact Real.exp_le_exp.mpr (by linarith [mambaDelta_unitMambaSsm_lt_four (hx s).2])
  have hge : ∀ k, Real.exp (-4) ≤ csiRestState P 2 1 0 k 0 := fun k ↦ by
    simpa using csiRestState_zero_idx_ge (by norm_num) P (by norm_num : 0 < 2)
      (α := Real.exp (-4)) (Real.exp_pos (-4)).le (Real.exp_le_one_iff.mpr (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 1) 0 hAnon hA0 hB0 k
  have hle1 : ∀ k, csiRestState P 2 1 0 k 0 ≤ 1 ∧ csiRestState P 2 1 0 k 1 = 0 := fun k ↦ by
    induction k using Fin.induction with
    | zero => simp [csiRestState_zero, injectCsiCoord_apply]
    | succ s ih =>
      have hmul0 : (P.A s *ᵥ csiRestState P 2 1 0 s.castSucc) 0 ≤ 1 := by
        rw [unitMamba_A_diag, Matrix.mulVec_diagonal]
        have hd0 : Real.exp (mambaDelta unitMambaSsm (x s) * -1) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [(mambaDelta_pos unitMambaSsm (x s)).le])
        exact (mul_le_of_le_one_left
          (csiRestState_nonneg P 2 1 (by norm_num) 0 hAnon hB0 s.castSucc 0) hd0).trans ih.1
      have hmul1 : (P.A s *ᵥ csiRestState P 2 1 0 s.castSucc) 1 = 0 := by
        rw [unitMamba_A_diag, Matrix.mulVec_diagonal]; simp [ih.2]
      change csiRestState P 2 1 0 s.succ 0 ≤ 1 ∧ csiRestState P 2 1 0 s.succ 1 = 0
      rw [csiRestState_succ]; by_cases hmod : (s.1 + 1) % 2 = 0
      · rw [csiRestStep_of_mod_eq_zero _ _ _ _ _ hmod]; simp [injectCsiCoord_apply, hmul1]
      · simp [csiRestStep_of_mod_ne_zero _ _ _ _ _ hmod, hmul0, hmul1]
  have hst1 := hle1 t.succ; have hst0 := hge t.succ
  rw [csiRestSsmOp_apply, mambaDiscretize_C, show (x t • unitMambaSsm.Hc) ⬝ᵥ
      csiRestState P 2 1 0 t.succ = x t * csiRestState P 2 1 0 t.succ 0 by
    simp only [unitMambaSsm, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]; rw [hst1.2, mul_zero, add_zero]]
  exact ⟨by linarith [mul_le_mul (hx t).1 hst0 (Real.exp_pos _).le (by linarith [(hx t).1])],
    (mul_le_mul (hx t).2 hst1.1 (le_trans (Real.exp_pos _).le hst0)
      (by norm_num)).trans_eq (mul_one 3)⟩

private lemma csiRestSsmOp_unitMamba_zero_snr_bounds {T : ℕ} (x : Fin T → ℝ)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 3) (t : Fin T) :
    0 ≤ csiRestSsmOp (mambaDiscretize unitMambaSsm x) 2 0 x t ∧
      csiRestSsmOp (mambaDiscretize unitMambaSsm x) 2 0 x t ≤ 216 * (T : ℝ) := by
  let P := mambaDiscretize unitMambaSsm x
  have hAnon := mambaDiscretize_A_diagonal_nonneg unitMambaSsm x rfl
  have hBnon := mambaDiscretize_B_smul_nonneg unitMambaSsm x fun i ↦ by
    fin_cases i <;> norm_num [unitMambaSsm]
  have hst : ∀ (k : Fin (T + 1)) (i : Fin 2),
      0 ≤ csiRestState P 2 0 x k i ∧ csiRestState P 2 0 x k i ≤ 36 * (k.1 : ℝ) := fun k i ↦ by
    refine ⟨csiRestState_nonneg P 2 0 le_rfl x hAnon hBnon k i, ?_⟩
    induction k using Fin.induction generalizing i with
    | zero => simp [csiRestState_zero, injectCsiCoord_apply]
    | succ s ih =>
      have hmul : (P.A s *ᵥ csiRestState P 2 0 x s.castSucc) i ≤ 36 * (s.1 : ℝ) := by
        rw [unitMamba_A_diag, Matrix.mulVec_diagonal]
        have hd : ![Real.exp (mambaDelta unitMambaSsm (x s) * -1),
            Real.exp (mambaDelta unitMambaSsm (x s) * -2)] i ≤ 1 := by
          fin_cases i <;> exact Real.exp_le_one_iff.mpr (by
            have hΔ := (mambaDelta_pos unitMambaSsm (x s)).le; nlinarith)
        exact (mul_le_of_le_one_left (csiRestState_nonneg P 2 0 le_rfl x hAnon hBnon s.castSucc i)
          hd).trans (ih i)
      have hB : (x s • P.B s) i ≤ 36 := by
        rw [Pi.smul_apply, mambaDiscretize_B, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          show unitMambaSsm.Hb i = 1 by fin_cases i <;> rfl, mul_one]
        have hΔ := (mambaDelta_unitMambaSsm_lt_four (hx s).2).le
        have hdx : mambaDelta unitMambaSsm (x s) * x s ≤ 12 :=
          (mul_le_mul hΔ (hx s).2 (hx s).1 (by norm_num)).trans_eq (by norm_num)
        have hΔ0 := (mambaDelta_pos unitMambaSsm (x s)).le; nlinarith [(hx s).1, (hx s).2]
      have hnext : (P.A s *ᵥ csiRestState P 2 0 x s.castSucc + x s • P.B s) i ≤
          36 * (s.succ.1 : ℝ) := by
        rw [Pi.add_apply, Fin.val_succ, Nat.cast_add, Nat.cast_one]; linarith
      rw [csiRestState_succ]; by_cases hmod : (s.1 + 1) % 2 = 0
      · rw [csiRestStep_of_mod_eq_zero _ _ _ _ _ hmod, injectCsiCoord_apply]
        split_ifs <;> [positivity; exact hnext]
      · rw [csiRestStep_of_mod_ne_zero _ _ _ _ _ hmod]; exact hnext
  rw [csiRestSsmOp_apply, mambaDiscretize_C, show (x t • unitMambaSsm.Hc) ⬝ᵥ
      csiRestState P 2 0 x t.succ = x t * (csiRestState P 2 0 x t.succ 0 +
      csiRestState P 2 0 x t.succ 1) by simp [unitMambaSsm, dotProduct, Fin.sum_univ_two]; ring]
  have h0 := hst t.succ 0; have h1 := hst t.succ 1
  have htT : (t.succ.1 : ℝ) ≤ T := by exact_mod_cast Nat.succ_le_of_lt t.isLt
  refine ⟨mul_nonneg (hx t).1 (add_nonneg h0.1 h1.1), ?_⟩
  nlinarith [(hx t).1, (hx t).2, h0.1, h0.2, h1.1, h1.2, htT]

private noncomputable def witnessUnitBiGssm {H W : ℕ} (l_s : ℕ) (snr : ℝ)
    (z : Fin (H * W) → ℝ) : Fin (H * W) → ℝ :=
  csiRestBiGssm unitMambaSsm unitMambaSsm idScanMatrix revScanMatrix l_s snr z

private lemma witnessUnitBiGssm_bounds {H W : ℕ} (z : Fin (H * W) → ℝ)
    (hz : ∀ t, 1 / 2 ≤ z t ∧ z t ≤ 3) (snr : ℝ) (t : Fin (H * W)) :
    ∃ a d : ℝ, witnessUnitBiGssm 2 snr z t = a + snr * d ∧
      0 ≤ a ∧ a ≤ 432 * ((H * W : ℕ) : ℝ) ∧ Real.exp (-4) ≤ d ∧ d ≤ 6 := by
  let x₁ := scanExchange idScanMatrix z; let x₂ := scanExchange revScanMatrix z
  let P₁ := mambaDiscretize unitMambaSsm x₁; let P₂ := mambaDiscretize unitMambaSsm x₂
  have hid : ∀ v : Fin (H * W) → ℝ, scanRecover idScanMatrix v t = v t := fun v ↦ by
    rw [scanRecover_def, idScanMatrix_inv, idScanMatrix_def, Matrix.one_mulVec]
  have hrev : ∀ v : Fin (H * W) → ℝ, scanRecover revScanMatrix v t = v (Fin.rev t) := fun v ↦ by
    rw [scanRecover_def, revScanMatrix_inv, revScanMatrix_def, Matrix.permMatrix_mulVec]
    simp [Fin.revPerm_apply]
  have hx₁ : ∀ s, 1 / 2 ≤ x₁ s ∧ x₁ s ≤ 3 := fun s ↦ by
    simpa [x₁, scanExchange_apply, idScanMatrix_def] using hz s
  have hx₂ : ∀ s, 1 / 2 ≤ x₂ s ∧ x₂ s ≤ 3 := fun s ↦ by
    simpa [x₂, scanExchange_apply, revScanMatrix_def, Matrix.permMatrix_mulVec] using hz (Fin.rev s)
  have h10 := csiRestSsmOp_unitMamba_one_zero_bounds x₁ hx₁ t
  have h20 := csiRestSsmOp_unitMamba_one_zero_bounds x₂ hx₂ (Fin.rev t)
  have h1z := csiRestSsmOp_unitMamba_zero_snr_bounds x₁ (fun s ↦ ⟨by linarith [(hx₁ s).1],
    (hx₁ s).2⟩) t
  have h2z := csiRestSsmOp_unitMamba_zero_snr_bounds x₂ (fun s ↦ ⟨by linarith [(hx₂ s).1],
    (hx₂ s).2⟩) (Fin.rev t)
  refine ⟨csiRestSsmOp P₁ 2 0 x₁ t + csiRestSsmOp P₂ 2 0 x₂ (Fin.rev t),
    csiRestSsmOp P₁ 2 1 0 t + csiRestSsmOp P₂ 2 1 0 (Fin.rev t), ?_,
    by linarith, by linarith, by linarith, by linarith⟩
  rw [witnessUnitBiGssm, csiRestBiGssm_eq_sum_scanRecover, Pi.add_apply]
  change scanRecover idScanMatrix (csiRestSsmOp P₁ 2 snr x₁) t +
    scanRecover revScanMatrix (csiRestSsmOp P₂ 2 snr x₂) t = _
  rw [csiRestSsmOp_affine_decomp P₁ 2 snr x₁, csiRestSsmOp_affine_decomp P₂ 2 snr x₂,
    scanRecover_def, Matrix.mulVec_add, Matrix.mulVec_smul, scanRecover_def, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, ← scanRecover_def, ← scanRecover_def, ← scanRecover_def, ← scanRecover_def,
    hid, hid, hrev, hrev]; ring

/-- Non-degenerate `VssmCaParams 2 2 1 1 2 2` instance parameterized by output bias `fcOutBias1`
on channel `1`, used to certify SNR sensitivity of `vssmCaBlock`. -/
noncomputable def witnessVssmCaParams (fcOutBias1 : ℝ) : VssmCaParams 2 2 1 1 2 2 where
  eps := 1; ln1Gamma := ![1, 1]; ln1Beta := ![0, 0]
  fc1Weight := 1; fc1Bias := ![2, 2]; convKernel := fun _ _ _ ↦ 1; convBias := 0
  ssmFwd := fun _ ↦ unitMambaSsm; ssmRev := fun _ ↦ unitMambaSsm
  d1 := ![1, 1]; d2 := ![1, 1]; fc2Weight := 1; fc2Bias := ![2, 2]
  fcOutWeight := ![![10000, 0], ![0, 1]]; fcOutBias := ![0, fcOutBias1]
  ln2Gamma := ![1, 1]; ln2Beta := ![0, 0]; mlpW1 := 1; mlpB1 := 0; mlpW2 := 1; mlpB2 := 0

private lemma witness_mlp_entry_le (v : Fin 2 → ℝ) (c : Fin 2) :
    |(⟨⟨1, 0⟩, ⟨1, 0⟩⟩ : NeuralNetwork.FeedForwardSublayer 2 2).eval silu
      (NeuralNetwork.layerNorm 1 ![1, 1] ![0, 0] v) c| ≤ 1 := by
  have heq : (⟨⟨1, 0⟩, ⟨1, 0⟩⟩ : NeuralNetwork.FeedForwardSublayer 2 2).eval silu
      (NeuralNetwork.layerNorm 1 ![1, 1] ![0, 0] v) c =
      silu (NeuralNetwork.layerNorm 1 ![1, 1] ![0, 0] v c) := by
    rw [NeuralNetwork.FeedForwardSublayer.eval_apply, NeuralNetwork.AffineLayer.eval_apply]
    fin_cases c <;>
      simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [heq]
  exact (abs_silu_le_abs _).trans (abs_layerNorm_two_lt_one (by norm_num) v c).le

/-- Pointwise SNR-response bounds at pixel `(0, 0)` for `vssmCaBlock (witnessVssmCaParams _) 2`
over any `2 × H × W` input bounded entrywise by `B`. -/
theorem witnessVssmCaParams_pointwise {H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    {B : ℝ} (fcOutBias1 : ℝ) {X : Fin 2 → Fin H → Fin W → ℝ}
    (hXB : ∀ c i j, |X c i j| ≤ B) (snr : ℝ) :
    ∃ y0 y1 : ℝ,
      vssmCaBlock (witnessVssmCaParams fcOutBias1) 2 snr X 0 ⟨0, hH⟩ ⟨0, hW⟩ -
        vssmCaBlock (witnessVssmCaParams fcOutBias1) 2 snr X 1 ⟨0, hH⟩ ⟨0, hW⟩ =
        (y0 - y1) +
          ((⟨⟨1, 0⟩, ⟨1, 0⟩⟩ : NeuralNetwork.FeedForwardSublayer 2 2).eval silu
              (NeuralNetwork.layerNorm 1 ![1, 1] ![0, 0] ![y0, y1]) 0 -
            (⟨⟨1, 0⟩, ⟨1, 0⟩⟩ : NeuralNetwork.FeedForwardSublayer 2 2).eval silu
              (NeuralNetwork.layerNorm 1 ![1, 1] ![0, 0] ![y0, y1]) 1) ∧
      (snr = 0 → |vssmCaBlock (witnessVssmCaParams fcOutBias1) 2 snr X 0 ⟨0, hH⟩ ⟨0, hW⟩| ≤
        10000 * (3 * (432 * ((H * W : ℕ) : ℝ) + 6)) + B + 1) ∧
      (snr = 0 → y0 - y1 ≤ 10000 * (3 * (432 * ((H * W : ℕ) : ℝ) + 6)) + 2 * B - fcOutBias1) ∧
      (0 ≤ snr → 43 * snr -
        (fcOutBias1 + 3 * (432 * ((H * W : ℕ) : ℝ) + 6) + 2 * B) ≤ y0 - y1) := by
  let p := witnessVssmCaParams fcOutBias1
  let i₀ : Fin H := ⟨0, hH⟩; let j₀ : Fin W := ⟨0, hW⟩; let k₀ := finProdFinEquiv (i₀, j₀)
  let xN := applyPixelLayerNorm p.eps p.ln1Gamma p.ln1Beta X
  let b1Fc := applyPixelFc p.fc1Weight p.fc1Bias xN
  let b1Conv := conv2dDepthwiseSame p.convKernel p.convBias b1Fc
  let zSeq : Fin 2 → Fin (H * W) → ℝ :=
    fun c ↦ rowMajorVec (Matrix.of fun i j ↦ silu (b1Conv c i j))
  let uSeq : Fin 2 → Fin (H * W) → ℝ := fun c ↦
    csiRestBiGssm (p.ssmFwd c) (p.ssmRev c) idScanMatrix revScanMatrix 2 snr (zSeq c) +
      (p.d1 c + p.d2 c) • zSeq c
  let b1 : Fin 2 → Fin H → Fin W → ℝ := fun c i j ↦ reshapeRowMajor (uSeq c) i j
  let b2 : Fin 2 → Fin H → Fin W → ℝ :=
    fun c i j ↦ silu (applyPixelFc p.fc2Weight p.fc2Bias xN c i j)
  let had : Fin 2 → Fin H → Fin W → ℝ := fun c i j ↦ b1 c i j * b2 c i j
  let y1 := applyPixelFc p.fcOutWeight p.fcOutBias had + X
  have hNorm : ∀ c i j, |xN c i j| < 1 := fun c i j ↦ by
    change |applyPixelLayerNorm p.eps p.ln1Gamma p.ln1Beta X c i j| < 1
    rw [applyPixelLayerNorm_eq, show p.eps = 1 from rfl, show p.ln1Gamma = ![1, 1] from rfl,
      show p.ln1Beta = ![0, 0] from rfl]
    exact abs_layerNorm_two_lt_one (by norm_num) (fun c' ↦ X c' i j) c
  have hFc : ∀ (Wmat : Matrix (Fin 2) (Fin 2) ℝ) (bias : Fin 2 → ℝ), Wmat = 1 → bias = ![2, 2] →
      ∀ c i j, 1 < applyPixelFc Wmat bias xN c i j ∧ applyPixelFc Wmat bias xN c i j < 3 := by
    intro Wmat bias hWmat hbias2 c i j
    rw [applyPixelFc_apply, hWmat, hbias2, show (∑ c' : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) c c' *
      xN c' i j) = xN c i j by fin_cases c <;> simp [Matrix.one_apply],
      show (![2, 2] : Fin 2 → ℝ) c = 2 by fin_cases c <;> rfl]
    have hlt := abs_lt.mp (hNorm c i j); exact ⟨by linarith, by linarith⟩
  have hz_range : ∀ c t, 1 / 2 < zSeq c t ∧ zSeq c t < 3 := fun c t ↦ by
    have hk : b1Conv c (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 =
        b1Fc c (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 := by
      dsimp only [b1Conv]; rw [conv2dDepthwiseSame_kernel_one]; simp [p, witnessVssmCaParams]
    have hc : 1 < b1Conv c (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 ∧
        b1Conv c (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 < 3 :=
      hk ▸ hFc p.fc1Weight p.fc1Bias rfl rfl c
        (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
    have hzt : zSeq c t =
        silu (b1Conv c (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
      simp [zSeq]
    rw [hzt]
    exact ⟨one_half_lt_silu_of_one_le hc.1.le,
      (silu_le_of_nonneg (by linarith [hc.1])).trans_lt hc.2⟩
  have hb2_range : ∀ c, 1 / 2 < b2 c i₀ j₀ ∧ b2 c i₀ j₀ < 3 := fun c ↦ by
    have hc := hFc p.fc2Weight p.fc2Bias rfl rfl c i₀ j₀
    exact ⟨one_half_lt_silu_of_one_le hc.1.le,
      (silu_le_of_nonneg (by linarith [hc.1])).trans_lt hc.2⟩
  obtain ⟨a0, d0, hu0, ha0_nn, ha0_le, hd0_ge, _⟩ :=
    witnessUnitBiGssm_bounds (zSeq 0) (fun t ↦ ⟨(hz_range 0 t).1.le, (hz_range 0 t).2.le⟩) snr k₀
  obtain ⟨a1, d1, hu1, ha1_nn, ha1_le, hd1_ge, hd1_le⟩ :=
    witnessUnitBiGssm_bounds (zSeq 1) (fun t ↦ ⟨(hz_range 1 t).1.le, (hz_range 1 t).2.le⟩) snr k₀
  have hhad_gen : ∀ (c : Fin 2) (a d : ℝ), witnessUnitBiGssm 2 snr (zSeq c) k₀ = a + snr * d →
      had c i₀ j₀ = ((a + 2 * zSeq c k₀) + snr * d) * b2 c i₀ j₀ := fun c a d hEq ↦ by
    dsimp only [had, b1]; rw [reshapeRowMajor_apply_eq]; dsimp only [uSeq]
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      show p.d1 c + p.d2 c = 2 by fin_cases c <;> norm_num [p, witnessVssmCaParams]]
    have hsm : csiRestBiGssm (p.ssmFwd c) (p.ssmRev c) idScanMatrix revScanMatrix 2 snr (zSeq c)
        (finProdFinEquiv (i₀, j₀)) = witnessUnitBiGssm 2 snr (zSeq c) k₀ := rfl
    rw [hsm, hEq]; ring
  have hhad0 := hhad_gen 0 a0 d0 hu0; have hhad1 := hhad_gen 1 a1 d1 hu1
  have hy1_c0 : y1 0 i₀ j₀ = 10000 * had 0 i₀ j₀ + X 0 i₀ j₀ := by
    change applyPixelFc p.fcOutWeight p.fcOutBias had 0 i₀ j₀ + X 0 i₀ j₀ = _
    rw [applyPixelFc_apply, show p.fcOutWeight = ![![10000, 0], ![0, 1]] from rfl,
      show p.fcOutBias 0 = 0 from rfl, Fin.sum_univ_two]; simp
  have hy1_c1 : y1 1 i₀ j₀ = had 1 i₀ j₀ + fcOutBias1 + X 1 i₀ j₀ := by
    change applyPixelFc p.fcOutWeight p.fcOutBias had 1 i₀ j₀ + X 1 i₀ j₀ = _
    rw [applyPixelFc_apply, show p.fcOutWeight = ![![10000, 0], ![0, 1]] from rfl,
      show p.fcOutBias 1 = fcOutBias1 from rfl, Fin.sum_univ_two]; simp [add_assoc]
  have hblk_eq : ∀ c : Fin 2, vssmCaBlock p 2 snr X c i₀ j₀ = y1 c i₀ j₀ +
      (⟨⟨1, 0⟩, ⟨1, 0⟩⟩ : NeuralNetwork.FeedForwardSublayer 2 2).eval silu
        (NeuralNetwork.layerNorm 1 ![1, 1] ![0, 0] ![y1 0 i₀ j₀, y1 1 i₀ j₀]) c := fun c ↦ by
    have hc := vssmCaBlock_apply p 2 snr X c i₀ j₀; rw [vssmCaForward_apply] at hc; dsimp only at hc
    have hvec : (fun c' : Fin 2 ↦ y1 c' i₀ j₀) = ![y1 0 i₀ j₀, y1 1 i₀ j₀] := by
      ext c'; fin_cases c' <;> rfl
    have hmlp : applyPixelChannelMlp p.mlpW1 p.mlpB1 p.mlpW2 p.mlpB2 silu
        (applyPixelLayerNorm p.eps p.ln2Gamma p.ln2Beta y1) c i₀ j₀ =
        (⟨⟨1, 0⟩, ⟨1, 0⟩⟩ : NeuralNetwork.FeedForwardSublayer 2 2).eval silu
          (NeuralNetwork.layerNorm 1 ![1, 1] ![0, 0] ![y1 0 i₀ j₀, y1 1 i₀ j₀]) c := by
      rw [applyPixelChannelMlp_eq]; congr 1; ext c'; rw [applyPixelLayerNorm_eq, hvec]; rfl
    rw [hc]; change y1 c i₀ j₀ + _ = _; rw [hmlp]
  have hX0 := abs_le.mp (hXB 0 i₀ j₀); have hX1 := abs_le.mp (hXB 1 i₀ j₀)
  have hz0 := hz_range 0 k₀; have hz1 := hz_range 1 k₀
  have hb0 := hb2_range 0; have hb1 := hb2_range 1
  refine ⟨y1 0 i₀ j₀, y1 1 i₀ j₀, by rw [hblk_eq 0, hblk_eq 1]; ring, ?_, ?_, ?_⟩
  · intro hsnr; rw [hsnr, zero_mul, add_zero] at hhad0
    have h0_nn : 0 ≤ had 0 i₀ j₀ := by
      rw [hhad0]; exact mul_nonneg (by linarith only [ha0_nn, hz0.1]) (by linarith only [hb0.1])
    have h0_le : had 0 i₀ j₀ ≤ 3 * (432 * ((H * W : ℕ) : ℝ) + 6) := by
      rw [hhad0]; nlinarith only [ha0_nn, ha0_le, hz0.1, hz0.2, hb0.1, hb0.2]
    have hm0 := abs_le.mp (witness_mlp_entry_le ![y1 0 i₀ j₀, y1 1 i₀ j₀] 0)
    rw [hblk_eq 0]; exact abs_le.mpr ⟨by linarith only [hy1_c0, h0_nn, hX0.1, hm0.1],
      by linarith only [hy1_c0, h0_le, hX0.2, hm0.2]⟩
  · intro hsnr; rw [hsnr, zero_mul, add_zero] at hhad0 hhad1
    have h0_le : had 0 i₀ j₀ ≤ 3 * (432 * ((H * W : ℕ) : ℝ) + 6) := by
      rw [hhad0]; nlinarith only [ha0_nn, ha0_le, hz0.1, hz0.2, hb0.1, hb0.2]
    have h1_nn : 0 ≤ had 1 i₀ j₀ := by
      rw [hhad1]; exact mul_nonneg (by linarith only [ha1_nn, hz1.1]) (by linarith only [hb1.1])
    linarith only [hy1_c0, hy1_c1, h0_le, h1_nn, hX0.2, hX1.1]
  · intro hsnr
    have hs0 : 61 ≤ 10000 * (d0 * b2 0 i₀ j₀) := by
      linarith only [mul_le_mul (one_div_81_lt_exp_neg_four.le.trans hd0_ge) hb0.1.le (by norm_num)
        (by linarith [Real.exp_pos (-4)])]
    have h0_low : 61 * snr - B ≤ y1 0 i₀ j₀ := by
      have h0_nn : 0 ≤ (a0 + 2 * zSeq 0 k₀) * b2 0 i₀ j₀ :=
        mul_nonneg (by linarith only [ha0_nn, hz0.1]) (by linarith only [hb0.1])
      rw [hy1_c0, hhad0]; nlinarith only [hsnr, hs0, h0_nn, hX0.1]
    have h1_high : y1 1 i₀ j₀ ≤
        18 * snr + 3 * (432 * ((H * W : ℕ) : ℝ) + 6) + fcOutBias1 + B := by
      have h1_z : (a1 + 2 * zSeq 1 k₀) * b2 1 i₀ j₀ ≤ 3 * (432 * ((H * W : ℕ) : ℝ) + 6) := by
        nlinarith only [ha1_nn, ha1_le, hz1.1, hz1.2, hb1.1, hb1.2]
      have hs1 : d1 * b2 1 i₀ j₀ ≤ 18 := by
        have hd1_nn : 0 ≤ d1 := le_trans (Real.exp_pos (-4)).le hd1_ge
        nlinarith only [hd1_nn, hd1_le, hb1.1, hb1.2]
      rw [hy1_c1, hhad1]; nlinarith only [hsnr, h1_z, hs1, hX1.2]
    linarith only [h0_low, h1_high]

/-- Channel-ordering reversal under SNR shift for `witnessVssmCaParams fcOutBias1` over
uniformly bounded inputs `|X c i j| ≤ B`. -/
theorem witnessVssmCaParams_channel_order {H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    {B : ℝ} (hB : 0 ≤ B) {fcOutBias1 : ℝ}
    (hbias : 10000 * (3 * (432 * ((H * W : ℕ) : ℝ) + 6)) + 2 * B + 2 < fcOutBias1)
    {X₀ : Fin 2 → Fin H → Fin W → ℝ} (hX₀ : ∀ c i j, |X₀ c i j| ≤ B) :
    vssmCaBlock (witnessVssmCaParams fcOutBias1) 2 0 X₀ 0 ⟨0, hH⟩ ⟨0, hW⟩ <
      vssmCaBlock (witnessVssmCaParams fcOutBias1) 2 0 X₀ 1 ⟨0, hH⟩ ⟨0, hW⟩ ∧
    ∃ snr₂ : ℝ, 0 < snr₂ ∧ ∀ X : Fin 2 → Fin H → Fin W → ℝ, (∀ c i j, |X c i j| ≤ B) →
      vssmCaBlock (witnessVssmCaParams fcOutBias1) 2 snr₂ X 1 ⟨0, hH⟩ ⟨0, hW⟩ <
        vssmCaBlock (witnessVssmCaParams fcOutBias1) 2 snr₂ X 0 ⟨0, hH⟩ ⟨0, hW⟩ := by
  have hfcBiasPos : 0 < fcOutBias1 := by
    have : 0 ≤ 10000 * (3 * (432 * ((H * W : ℕ) : ℝ) + 6)) + 2 * B + 2 := by positivity
    linarith
  constructor
  · obtain ⟨y0, y1, hdiff, _, hz, _⟩ := witnessVssmCaParams_pointwise hH hW fcOutBias1 hX₀ 0
    have hm0 := abs_le.mp (witness_mlp_entry_le ![y0, y1] 0)
    have hm1 := abs_le.mp (witness_mlp_entry_le ![y0, y1] 1); have hz0 := hz rfl; linarith
  · let C0 : ℝ := fcOutBias1 + 3 * (432 * ((H * W : ℕ) : ℝ) + 6) + 2 * B + 3
    have hC0 : 0 < C0 := by dsimp only [C0]; positivity
    refine ⟨C0 / 43, by positivity, fun X hXB ↦ ?_⟩
    obtain ⟨y0, y1, hdiff, _, _, hs⟩ := witnessVssmCaParams_pointwise hH hW fcOutBias1 hXB (C0 / 43)
    have hm0 := abs_le.mp (witness_mlp_entry_le ![y0, y1] 0)
    have hm1 := abs_le.mp (witness_mlp_entry_le ![y0, y1] 1)
    have hs0 := hs (by positivity); dsimp only [C0] at hs0; linarith

/-- Concrete non-degenerate `VssmCaParams` witness (`C = 2, Cz = 2, Ksz = 1, O = 1, N = 2,
Hmlp = 2`, spatial resolution `2 × 2`, `l_s = 2`) whose `vssmCaBlock` output strictly changes with
channel `snr`. -/
theorem exists_vssmCaBlock_snr_sensitive :
    ∃ (p : VssmCaParams 2 2 1 1 2 2) (X : Fin 2 → Fin 2 → Fin 2 → ℝ) (snr₁ snr₂ : ℝ),
      X ≠ 0 ∧ p.fc1Weight ≠ 0 ∧ p.fc2Weight ≠ 0 ∧ p.fcOutWeight ≠ 0 ∧
      p.mlpW1 ≠ 0 ∧ p.mlpW2 ≠ 0 ∧ snr₁ ≠ snr₂ ∧
      vssmCaBlock p 2 snr₁ X ≠ vssmCaBlock p 2 snr₂ X := by
  let p := witnessVssmCaParams (10 ^ 9)
  let X : Fin 2 → Fin 2 → Fin 2 → ℝ := fun c i j ↦
    if c = 0 then (i.1 : ℝ) + (j.1 : ℝ) + 2 else (i.1 : ℝ) + (j.1 : ℝ)
  have hXB : ∀ c i j, |X c i j| ≤ 4 := fun c i j ↦ by
    fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [X] <;> norm_num
  have hne : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ), M 0 0 ≠ 0 → M ≠ 0 :=
    fun M h0 heq ↦ h0 (by rw [heq]; rfl)
  obtain ⟨_, snr₂, hsnr₂_pos, h2⟩ := witnessVssmCaParams_channel_order (H := 2) (W := 2)
    (by decide) (by decide) (B := 4) (by norm_num) (fcOutBias1 := 10 ^ 9) (by norm_num) hXB
  refine ⟨p, X, 0, snr₂, (fun h ↦ by
    have hx := congrFun (congrFun (congrFun h 0) 0) 0; norm_num [X] at hx),
    hne _ (by norm_num [p, witnessVssmCaParams]), hne _ (by norm_num [p, witnessVssmCaParams]),
    hne _ (by norm_num [p, witnessVssmCaParams]), hne _ (by norm_num [p, witnessVssmCaParams]),
    hne _ (by norm_num [p, witnessVssmCaParams]), hsnr₂_pos.ne, fun heq ↦ ?_⟩
  have hc0 := congrFun (congrFun (congrFun heq 0) ⟨0, by decide⟩) ⟨0, by decide⟩
  have hc1 := congrFun (congrFun (congrFun heq 1) ⟨0, by decide⟩) ⟨0, by decide⟩
  have h2X := h2 X hXB; linarith

end VssmCaBlock

end

end Papers.arxiv_2409_16592
