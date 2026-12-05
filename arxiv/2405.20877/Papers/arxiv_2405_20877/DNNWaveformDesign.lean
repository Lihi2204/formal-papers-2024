module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Panagiotis Sarigiannidis, Ioannis T. Rekanos,
   George K. Karagiannidis, "Waveform Design for Over-the-Air Computing", arXiv:2405.20877 (v1),
   https://arxiv.org/abs/2405.20877v1, DOI: https://doi.org/10.1109/TWC.2025.3613838. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20877.WaveformDesign
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Layer ReLU DNN Waveform Design, Loss Functions, and Averaging

This module formalizes Section IV-B and Algorithm 1 of `arXiv:2405.20877v1` under standard Lean
axioms: the three-hidden-layer ReLU deep neural network architecture built on
`NeuralNetwork.AffineLayer` and `NeuralNetwork.ANN`, the custom training loss functions
(`dnnMSELoss`, `dnnBandwidthLoss`, `dnnEnergyLoss`, `dnnSymmetryLoss`, `dnnTotalLoss`) together
with their nonnegativity and exact zero-loss characterizations, and test-time dataset waveform
averaging (`averagedWaveform`) with constraint preservation under averaging.

## Main declarations

* `ThreeLayerReLUNet`, `continuous_threeLayerReLUNet`, `threeLayerReLUNet_paper_hasPosDims`,
  `exists_nonlinear_threeLayerReLUNet`: three-hidden-layer ReLU DNN realization on
  `NeuralNetwork.ANN`, continuity, positive-dimension invariant, and nonlinear width-`256` witness.
* `dnnReceivedSignal`, `dnnMSELoss`, `dnnBandwidthLoss`, `dnnEnergy`, `dnnEnergyLoss`,
  `dnnSymmetryLoss`, `dnnTotalLoss`: custom training loss components, nonnegativity, and zero-loss
  characterizations.
* `averagedWaveform`, `averagedWaveform_symmetric`, `averagedWaveform_symmetric_on`,
  `dft_averagedWaveform`, `averagedWaveform_bandwidth_zero`, `averagedWaveform_bandwidth_le`,
  `dnnEnergy_averagedWaveform_le`, `dnnEnergy_averagedWaveform_eq_of_nonneg_real`,
  `dnnEnergy_averagedWaveform_eq_of_symmetric_nonneg`: Algorithm 1 test-time dataset waveform
  averaging and constraint preservation.

## Source correspondence

* `arXiv:2405.20877v1` Section IV-B (`Final.tex`): Eq. (41),
  Eq. (42), Algorithm 1, Eq. (44), Eq. (45), Eq. (46),
  Eq. (47), Eq. (48), and test-time output
  averaging.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2405_20877

/-! ### Three-Layer ReLU DNN, Custom Loss Functions, and Batch Averaging -/

section DNNAndLoss

/-- Three-hidden-layer ReLU deep neural network architecture mapping `ℝ^inDim` to `ℝ^outDim`
through hidden widths `h₁, h₂, h₃`, built over `NeuralNetwork.AffineLayer` and
`NeuralNetwork.ANN`. -/
@[ext]
structure ThreeLayerReLUNet (inDim h₁ h₂ h₃ outDim : ℕ) where
  /-- Input-to-first-hidden affine layer. -/
  layer1 : NeuralNetwork.AffineLayer inDim h₁
  /-- First-to-second-hidden affine layer. -/
  layer2 : NeuralNetwork.AffineLayer h₁ h₂
  /-- Second-to-third-hidden affine layer. -/
  layer3 : NeuralNetwork.AffineLayer h₂ h₃
  /-- Third-hidden-to-output linear/affine layer. -/
  layer4 : NeuralNetwork.AffineLayer h₃ outDim

/-- Embedding of `ThreeLayerReLUNet` into `NeuralNetwork.ANN` as a 4-layer chain (3 hidden ReLU
layers plus 1 linear output layer). -/
def ThreeLayerReLUNet.toANN {inDim h₁ h₂ h₃ outDim : ℕ}
    (net : ThreeLayerReLUNet inDim h₁ h₂ h₃ outDim) : NeuralNetwork.ANN :=
  ⟨inDim, outDim,
    NeuralNetwork.ANNChain.cons net.layer1
      (NeuralNetwork.ANNChain.cons net.layer2
        (NeuralNetwork.ANNChain.cons net.layer3
          (NeuralNetwork.ANNChain.single net.layer4)))⟩

/-- Definitional unfolding of `ThreeLayerReLUNet.toANN`. -/
theorem ThreeLayerReLUNet.toANN_def {inDim h₁ h₂ h₃ outDim : ℕ}
    (net : ThreeLayerReLUNet inDim h₁ h₂ h₃ outDim) :
    net.toANN =
      ⟨inDim, outDim,
        NeuralNetwork.ANNChain.cons net.layer1
          (NeuralNetwork.ANNChain.cons net.layer2
            (NeuralNetwork.ANNChain.cons net.layer3
              (NeuralNetwork.ANNChain.single net.layer4)))⟩ := by
  unfold ThreeLayerReLUNet.toANN
  rfl

/-- Number of hidden layers of `net.toANN` is `3`. -/
theorem ThreeLayerReLUNet.hiddenLength_toANN {inDim h₁ h₂ h₃ outDim : ℕ}
    (net : ThreeLayerReLUNet inDim h₁ h₂ h₃ outDim) :
    net.toANN.hiddenLength = 3 := by
  rw [ThreeLayerReLUNet.toANN_def]
  rfl

/-- Hidden-layer widths of `net.toANN` are `[h₁, h₂, h₃]`. -/
theorem ThreeLayerReLUNet.hiddenDim_toANN {inDim h₁ h₂ h₃ outDim : ℕ}
    (net : ThreeLayerReLUNet inDim h₁ h₂ h₃ outDim) :
    net.toANN.hiddenDim = [h₁, h₂, h₃] := by
  rw [ThreeLayerReLUNet.toANN_def]
  rfl

/-- Forward realization `(Fin inDim → ℝ) → (Fin outDim → ℝ)` of a three-hidden-layer ReLU DNN. -/
def ThreeLayerReLUNet.eval {inDim h₁ h₂ h₃ outDim : ℕ}
    (net : ThreeLayerReLUNet inDim h₁ h₂ h₃ outDim) (x : Fin inDim → ℝ) :
    Fin outDim → ℝ :=
  net.toANN.realize NeuralNetwork.relu x

/-- Layer-by-layer unfolding of `ThreeLayerReLUNet.eval` using `NeuralNetwork.multidimAct` and
`NeuralNetwork.relu`. -/
theorem ThreeLayerReLUNet.eval_def {inDim h₁ h₂ h₃ outDim : ℕ}
    (net : ThreeLayerReLUNet inDim h₁ h₂ h₃ outDim) (x : Fin inDim → ℝ) :
    net.eval x =
      net.layer4.eval
        (NeuralNetwork.multidimAct NeuralNetwork.relu
          (net.layer3.eval
            (NeuralNetwork.multidimAct NeuralNetwork.relu
              (net.layer2.eval
                (NeuralNetwork.multidimAct NeuralNetwork.relu (net.layer1.eval x)))))) := by
  unfold ThreeLayerReLUNet.eval ThreeLayerReLUNet.toANN
  rfl

/-- Continuity of the forward realization of any three-hidden-layer ReLU DNN. -/
theorem continuous_threeLayerReLUNet {inDim h₁ h₂ h₃ outDim : ℕ}
    (net : ThreeLayerReLUNet inDim h₁ h₂ h₃ outDim) : Continuous net.eval :=
  net.toANN.continuous_realize NeuralNetwork.continuous_relu

/-- Three-hidden-layer width-`256` network mapping `[a, b, h, x₀]` (`3 * K + 1` inputs) to `Ns`
output waveform samples satisfies `HasPosDims` whenever `0 < Ns`. -/
theorem threeLayerReLUNet_paper_hasPosDims {K Ns : ℕ} (hNs : 0 < Ns)
    (net : ThreeLayerReLUNet (3 * K + 1) 256 256 256 Ns) :
    net.toANN.HasPosDims := by
  rw [ThreeLayerReLUNet.toANN_def]
  simp [NeuralNetwork.ANN.hasPosDims_def, hNs]

/-- Non-degenerate instantiation of `ThreeLayerReLUNet (3 * 2 + 1) 256 256 256 3` at the paper's
hidden width `256` (`K = 2` devices, `Ns = 3` samples) realizing a genuinely nonlinear ReLU map
(`eval (-1) = 0`, `eval 0 = 0`, `eval 1 = 1`). -/
theorem exists_nonlinear_threeLayerReLUNet :
    ∃ net : ThreeLayerReLUNet (3 * 2 + 1) 256 256 256 3,
      net.toANN.HasPosDims ∧
      net.eval (fun _ ↦ -1) 0 = 0 ∧
      net.eval (fun _ ↦ 0) 0 = 0 ∧
      net.eval (fun _ ↦ 1) 0 = 1 := by
  let l1 : NeuralNetwork.AffineLayer (3 * 2 + 1) 256 :=
    { weight := Matrix.of fun _ j ↦ if j = 0 then 1 else 0, bias := 0 }
  let lMid : NeuralNetwork.AffineLayer 256 256 :=
    { weight := Matrix.of fun _ j ↦ if j = 0 then 1 else 0, bias := 0 }
  let l4 : NeuralNetwork.AffineLayer 256 3 :=
    { weight := Matrix.of fun _ j ↦ if j = 0 then 1 else 0, bias := 0 }
  let net : ThreeLayerReLUNet (3 * 2 + 1) 256 256 256 3 := ⟨l1, lMid, lMid, l4⟩
  have hEval0 : ∀ c : ℝ, net.eval (fun _ ↦ c) 0 =
      NeuralNetwork.relu (NeuralNetwork.relu (NeuralNetwork.relu c)) := fun c ↦ by
    have hl1 : l1.eval (fun _ ↦ c) = fun _ ↦ c := by
      ext i; simp [l1, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    have hlMid : ∀ d : ℝ, lMid.eval (fun _ ↦ d) = fun _ ↦ d := fun d ↦ by
      ext i; simp [lMid, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    have hAct : ∀ d : ℝ,
        NeuralNetwork.multidimAct NeuralNetwork.relu (fun _ : Fin 256 ↦ d) =
          fun _ ↦ NeuralNetwork.relu d := fun d ↦ by
      ext i; simp
    rw [ThreeLayerReLUNet.eval_def]
    dsimp only [net]
    rw [hl1, hAct, hlMid, hAct, hlMid, hAct]
    simp [l4, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  have hm1 : NeuralNetwork.relu (-1) = 0 := NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num)
  have h1 : NeuralNetwork.relu 1 = 1 := NeuralNetwork.relu_eq_self_of_nonneg zero_le_one
  refine ⟨net, threeLayerReLUNet_paper_hasPosDims (by omega) net, ?_, ?_, ?_⟩
  · rw [hEval0, hm1, NeuralNetwork.relu_zero, NeuralNetwork.relu_zero]
  · rw [hEval0, NeuralNetwork.relu_zero, NeuralNetwork.relu_zero, NeuralNetwork.relu_zero]
  · rw [hEval0, h1, h1, h1]

/-- Received baseband signal generated by a shared discrete waveform `z : ZMod N → ℝ` at integer
sample `m` and sample-specific parameters `(a, b, h, x, n)`. -/
def dnnReceivedSignal {K N : ℕ} (halfMu : ℕ) (samplesPerPeriod : ℤ) (a : ℝ)
    (z : ZMod N → ℝ) (b h : Fin K → ℝ) (x : Fin K → ℤ → ℝ) (m : ℤ) (n : ℝ) : ℝ :=
  discreteReceivedSignal halfMu samplesPerPeriod a (fun _ ↦ z) b h x m n

/-- Definitional unfolding of `dnnReceivedSignal`. -/
theorem dnnReceivedSignal_def {K N : ℕ} (halfMu : ℕ) (samplesPerPeriod : ℤ) (a : ℝ)
    (z : ZMod N → ℝ) (b h : Fin K → ℝ) (x : Fin K → ℤ → ℝ) :
    dnnReceivedSignal halfMu samplesPerPeriod a z b h x =
      fun m n ↦ discreteReceivedSignal halfMu samplesPerPeriod a (fun _ ↦ z) b h x m n := by
  unfold dnnReceivedSignal
  rfl

/-- `simp` reduction of `dnnReceivedSignal` to `discreteReceivedSignal`. -/
@[simp]
theorem dnnReceivedSignal_apply {K N : ℕ} (halfMu : ℕ) (samplesPerPeriod : ℤ) (a : ℝ)
    (z : ZMod N → ℝ) (b h : Fin K → ℝ) (x : Fin K → ℤ → ℝ) (m : ℤ) (n : ℝ) :
    dnnReceivedSignal halfMu samplesPerPeriod a z b h x m n =
      discreteReceivedSignal halfMu samplesPerPeriod a (fun _ ↦ z) b h x m n := by
  unfold dnnReceivedSignal
  rfl

/-- Custom MSE training loss averaged over training samples `D` and weighted by the discrete
synchronization PMF `fEps` on `[-halfSync, halfSync]`. -/
def dnnMSELoss {ι : Type*} {K N : ℕ} (D : Finset ι) (halfMu : ℕ) (samplesPerPeriod : ℤ)
    (halfSync : ℕ) (fEps : ℤ → ℝ) (a : ι → ℝ) (z : ι → ZMod N → ℝ)
    (b h : ι → Fin K → ℝ) (x : ι → Fin K → ℤ → ℝ) (noise : ι → ℝ) : ℝ :=
  (1 / (D.card : ℝ)) * ∑ d ∈ D, ∑ m ∈ Finset.Icc (-(halfSync : ℤ)) (halfSync : ℤ),
    fEps m * (dnnReceivedSignal halfMu samplesPerPeriod (a d) (z d) (b d) (h d) (x d) m
      (noise d) - idealTargetSignal (fun k ↦ x d k 0)) ^ 2

/-- Definitional unfolding of `dnnMSELoss`. -/
theorem dnnMSELoss_def {ι : Type*} {K N : ℕ} (D : Finset ι) (halfMu : ℕ)
    (samplesPerPeriod : ℤ) (halfSync : ℕ) (fEps : ℤ → ℝ) (a : ι → ℝ) (z : ι → ZMod N → ℝ)
    (b h : ι → Fin K → ℝ) (x : ι → Fin K → ℤ → ℝ) (noise : ι → ℝ) :
    dnnMSELoss D halfMu samplesPerPeriod halfSync fEps a z b h x noise =
      (1 / (D.card : ℝ)) * ∑ d ∈ D, ∑ m ∈ Finset.Icc (-(halfSync : ℤ)) (halfSync : ℤ),
        fEps m * (dnnReceivedSignal halfMu samplesPerPeriod (a d) (z d) (b d) (h d) (x d) m
          (noise d) - idealTargetSignal (fun k ↦ x d k 0)) ^ 2 := by
  unfold dnnMSELoss
  rfl

/-- Nonnegativity of `dnnMSELoss` whenever `fEps` is nonnegative on `[-halfSync, halfSync]`. -/
theorem dnnMSELoss_nonneg {ι : Type*} {K N : ℕ} (D : Finset ι) (halfMu : ℕ)
    (samplesPerPeriod : ℤ) (halfSync : ℕ) {fEps : ℤ → ℝ}
    (hfEps : ∀ m ∈ Finset.Icc (-(halfSync : ℤ)) (halfSync : ℤ), 0 ≤ fEps m)
    (a : ι → ℝ) (z : ι → ZMod N → ℝ) (b h : ι → Fin K → ℝ)
    (x : ι → Fin K → ℤ → ℝ) (noise : ι → ℝ) :
    0 ≤ dnnMSELoss D halfMu samplesPerPeriod halfSync fEps a z b h x noise := by
  rw [dnnMSELoss_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ ↦ ?_)
  exact Finset.sum_nonneg fun m hm ↦ mul_nonneg (hfEps m hm) (sq_nonneg _)

/-- Custom stopband DFT loss penalizing deviations of `‖ZMod.dft (z d) (n : ZMod N)‖` from
threshold `Γthr` across the 0-indexed stopband DFT bins `Nt < n < N`. -/
def dnnBandwidthLoss {ι : Type*} {N : ℕ} [NeZero N] (D : Finset ι) (Nt : ℕ) (Γthr : ℝ)
    (z : ι → ZMod N → ℝ) : ℝ :=
  (1 / (D.card : ℝ)) * ∑ d ∈ D, ∑ n ∈ Finset.Ico (Nt + 1) N,
    (‖ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) (n : ZMod N)‖ - Γthr) ^ 2

/-- Definitional unfolding of `dnnBandwidthLoss`. -/
theorem dnnBandwidthLoss_def {ι : Type*} {N : ℕ} [NeZero N] (D : Finset ι) (Nt : ℕ) (Γthr : ℝ)
    (z : ι → ZMod N → ℝ) :
    dnnBandwidthLoss D Nt Γthr z =
      (1 / (D.card : ℝ)) * ∑ d ∈ D, ∑ n ∈ Finset.Ico (Nt + 1) N,
        (‖ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) (n : ZMod N)‖ - Γthr) ^ 2 := by
  unfold dnnBandwidthLoss
  rfl

/-- `dnnBandwidthLoss` is unconditionally nonnegative. -/
theorem dnnBandwidthLoss_nonneg {ι : Type*} {N : ℕ} [NeZero N] (D : Finset ι) (Nt : ℕ)
    (Γthr : ℝ) (z : ι → ZMod N → ℝ) : 0 ≤ dnnBandwidthLoss D Nt Γthr z := by
  rw [dnnBandwidthLoss_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-loss characterization for `dnnBandwidthLoss` on a nonempty dataset `D`. -/
theorem dnnBandwidthLoss_eq_zero_iff {ι : Type*} {N : ℕ} [NeZero N] {D : Finset ι}
    (hD : D.Nonempty) (Nt : ℕ) (Γthr : ℝ) (z : ι → ZMod N → ℝ) :
    dnnBandwidthLoss D Nt Γthr z = 0 ↔
      ∀ d ∈ D, ∀ n : ℕ, Nt < n → n < N →
        ‖ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) (n : ZMod N)‖ = Γthr := by
  rw [dnnBandwidthLoss_def, mul_eq_zero]
  have hpos : (1 / (D.card : ℝ)) ≠ 0 := by
    have hc : 0 < D.card := hD.card_pos
    positivity
  rw [or_iff_right hpos, Finset.sum_eq_zero_iff_of_nonneg
    (fun d _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h d hd n hn1 hn2
    have hinner := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp (h d hd)
    have hsq : (‖ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) (n : ZMod N)‖ - Γthr) ^ 2 = 0 :=
      hinner n (Finset.mem_Ico.mpr ⟨hn1, hn2⟩)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h d hd
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    rw [h d hd n hn.1 hn.2, sub_self, sq, mul_zero]

/-- Normalized spectral energy `(1 / N) * ∑ n : ZMod N, ‖ZMod.dft z n‖`. -/
def dnnEnergy {N : ℕ} [NeZero N] (z : ZMod N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : ZMod N, ‖ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) n‖

/-- Definitional unfolding of `dnnEnergy`. -/
theorem dnnEnergy_def {N : ℕ} [NeZero N] (z : ZMod N → ℝ) :
    dnnEnergy z = (1 / (N : ℝ)) * ∑ n : ZMod N, ‖ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) n‖ := by
  unfold dnnEnergy
  rfl

/-- `dnnEnergy` is unconditionally nonnegative. -/
theorem dnnEnergy_nonneg {N : ℕ} [NeZero N] (z : ZMod N → ℝ) : 0 ≤ dnnEnergy z := by
  rw [dnnEnergy_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Custom energy penalty loss `(1 / |D|) * ∑ d ∈ D, (dnnEnergy (z d) - E) ^ 2`. -/
def dnnEnergyLoss {ι : Type*} {N : ℕ} [NeZero N] (D : Finset ι) (E : ℝ)
    (z : ι → ZMod N → ℝ) : ℝ :=
  (1 / (D.card : ℝ)) * ∑ d ∈ D, (dnnEnergy (z d) - E) ^ 2

/-- Definitional unfolding of `dnnEnergyLoss`. -/
theorem dnnEnergyLoss_def {ι : Type*} {N : ℕ} [NeZero N] (D : Finset ι) (E : ℝ)
    (z : ι → ZMod N → ℝ) :
    dnnEnergyLoss D E z = (1 / (D.card : ℝ)) * ∑ d ∈ D, (dnnEnergy (z d) - E) ^ 2 := by
  unfold dnnEnergyLoss
  rfl

/-- `dnnEnergyLoss` is unconditionally nonnegative. -/
theorem dnnEnergyLoss_nonneg {ι : Type*} {N : ℕ} [NeZero N] (D : Finset ι) (E : ℝ)
    (z : ι → ZMod N → ℝ) : 0 ≤ dnnEnergyLoss D E z := by
  rw [dnnEnergyLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-loss characterization for `dnnEnergyLoss` on a nonempty dataset `D`. -/
theorem dnnEnergyLoss_eq_zero_iff {ι : Type*} {N : ℕ} [NeZero N] {D : Finset ι}
    (hD : D.Nonempty) (E : ℝ) (z : ι → ZMod N → ℝ) :
    dnnEnergyLoss D E z = 0 ↔ ∀ d ∈ D, dnnEnergy (z d) = E := by
  rw [dnnEnergyLoss_def, mul_eq_zero]
  have hpos : (1 / (D.card : ℝ)) ≠ 0 := by
    have hc : 0 < D.card := hD.card_pos
    positivity
  rw [or_iff_right hpos, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h d hd ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h d hd)), fun h d hd ↦ ?_⟩
  rw [h d hd, sub_self, sq, mul_zero]

/-- Custom time-symmetry loss `(1 / |D|) * ∑ d ∈ D, ∑ m ∈ [1, halfNs], (z d m - z d (-m)) ^ 2`. -/
def dnnSymmetryLoss {ι : Type*} {N : ℕ} (D : Finset ι) (halfNs : ℕ)
    (z : ι → ZMod N → ℝ) : ℝ :=
  (1 / (D.card : ℝ)) * ∑ d ∈ D, ∑ m ∈ Finset.Icc 1 halfNs,
    (z d (m : ZMod N) - z d (-(m : ZMod N))) ^ 2

/-- Definitional unfolding of `dnnSymmetryLoss`. -/
theorem dnnSymmetryLoss_def {ι : Type*} {N : ℕ} (D : Finset ι) (halfNs : ℕ)
    (z : ι → ZMod N → ℝ) :
    dnnSymmetryLoss D halfNs z =
      (1 / (D.card : ℝ)) * ∑ d ∈ D, ∑ m ∈ Finset.Icc 1 halfNs,
        (z d (m : ZMod N) - z d (-(m : ZMod N))) ^ 2 := by
  unfold dnnSymmetryLoss
  rfl

/-- `dnnSymmetryLoss` is unconditionally nonnegative. -/
theorem dnnSymmetryLoss_nonneg {ι : Type*} {N : ℕ} (D : Finset ι) (halfNs : ℕ)
    (z : ι → ZMod N → ℝ) : 0 ≤ dnnSymmetryLoss D halfNs z := by
  rw [dnnSymmetryLoss_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-loss characterization for `dnnSymmetryLoss` on a nonempty dataset `D`. -/
theorem dnnSymmetryLoss_eq_zero_iff {ι : Type*} {N : ℕ} {D : Finset ι} (hD : D.Nonempty)
    (halfNs : ℕ) (z : ι → ZMod N → ℝ) :
    dnnSymmetryLoss D halfNs z = 0 ↔
      ∀ d ∈ D, ∀ m : ℕ, 0 < m → m ≤ halfNs → z d (m : ZMod N) = z d (-(m : ZMod N)) := by
  rw [dnnSymmetryLoss_def, mul_eq_zero]
  have hpos : (1 / (D.card : ℝ)) ≠ 0 := by
    have hc : 0 < D.card := hD.card_pos
    positivity
  rw [or_iff_right hpos, Finset.sum_eq_zero_iff_of_nonneg
    (fun d _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h d hd m hm1 hm2
    have hinner := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp (h d hd)
    have hsq : (z d (m : ZMod N) - z d (-(m : ZMod N))) ^ 2 = 0 :=
      hinner m (Finset.mem_Icc.mpr ⟨hm1, hm2⟩)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h d hd
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [h d hd m hm.1 hm.2, sub_self, sq, mul_zero]

/-- Total composite DNN training loss `L_MSE + Mf * L_f + Me * L_e + Ms * L_s`. -/
def dnnTotalLoss {ι : Type*} {K N : ℕ} [NeZero N] (D : Finset ι) (halfMu : ℕ)
    (samplesPerPeriod : ℤ) (halfSync halfNs Nt : ℕ) (fEps : ℤ → ℝ)
    (Γthr E Mf Me Ms : ℝ) (a : ι → ℝ) (z : ι → ZMod N → ℝ)
    (b h : ι → Fin K → ℝ) (x : ι → Fin K → ℤ → ℝ) (noise : ι → ℝ) : ℝ :=
  dnnMSELoss D halfMu samplesPerPeriod halfSync fEps a z b h x noise +
    Mf * dnnBandwidthLoss D Nt Γthr z +
    Me * dnnEnergyLoss D E z +
    Ms * dnnSymmetryLoss D halfNs z

/-- Definitional unfolding of `dnnTotalLoss`. -/
theorem dnnTotalLoss_def {ι : Type*} {K N : ℕ} [NeZero N] (D : Finset ι) (halfMu : ℕ)
    (samplesPerPeriod : ℤ) (halfSync halfNs Nt : ℕ) (fEps : ℤ → ℝ)
    (Γthr E Mf Me Ms : ℝ) (a : ι → ℝ) (z : ι → ZMod N → ℝ)
    (b h : ι → Fin K → ℝ) (x : ι → Fin K → ℤ → ℝ) (noise : ι → ℝ) :
    dnnTotalLoss D halfMu samplesPerPeriod halfSync halfNs Nt fEps Γthr E Mf Me Ms a z b h x
        noise =
      dnnMSELoss D halfMu samplesPerPeriod halfSync fEps a z b h x noise +
        Mf * dnnBandwidthLoss D Nt Γthr z +
        Me * dnnEnergyLoss D E z +
        Ms * dnnSymmetryLoss D halfNs z := by
  unfold dnnTotalLoss
  rfl

/-- Nonnegativity of `dnnTotalLoss` for nonnegative PMF weights `fEps` and penalty factors
`Mf, Me, Ms`. -/
theorem dnnTotalLoss_nonneg {ι : Type*} {K N : ℕ} [NeZero N] (D : Finset ι) (halfMu : ℕ)
    (samplesPerPeriod : ℤ) (halfSync halfNs Nt : ℕ) {fEps : ℤ → ℝ}
    (hfEps : ∀ m ∈ Finset.Icc (-(halfSync : ℤ)) (halfSync : ℤ), 0 ≤ fEps m)
    (Γthr E : ℝ) {Mf Me Ms : ℝ} (hMf : 0 ≤ Mf) (hMe : 0 ≤ Me) (hMs : 0 ≤ Ms)
    (a : ι → ℝ) (z : ι → ZMod N → ℝ) (b h : ι → Fin K → ℝ)
    (x : ι → Fin K → ℤ → ℝ) (noise : ι → ℝ) :
    0 ≤ dnnTotalLoss D halfMu samplesPerPeriod halfSync halfNs Nt fEps Γthr E Mf Me Ms
      a z b h x noise := by
  rw [dnnTotalLoss_def]
  have h1 := dnnMSELoss_nonneg D halfMu samplesPerPeriod halfSync hfEps a z b h x noise
  have h2 := mul_nonneg hMf (dnnBandwidthLoss_nonneg D Nt Γthr z)
  have h3 := mul_nonneg hMe (dnnEnergyLoss_nonneg D E z)
  have h4 := mul_nonneg hMs (dnnSymmetryLoss_nonneg D halfNs z)
  linarith

/-- Zero-loss characterization of `dnnTotalLoss` when all penalty factors are strictly positive
and the dataset `D` is nonempty. -/
theorem dnnTotalLoss_eq_zero_iff {ι : Type*} {K N : ℕ} [NeZero N] {D : Finset ι}
    (hD : D.Nonempty) (halfMu : ℕ) (samplesPerPeriod : ℤ) (halfSync halfNs Nt : ℕ)
    {fEps : ℤ → ℝ} (hfEps : ∀ m ∈ Finset.Icc (-(halfSync : ℤ)) (halfSync : ℤ), 0 ≤ fEps m)
    (Γthr E : ℝ) {Mf Me Ms : ℝ} (hMf : 0 < Mf) (hMe : 0 < Me) (hMs : 0 < Ms)
    (a : ι → ℝ) (z : ι → ZMod N → ℝ) (b h : ι → Fin K → ℝ)
    (x : ι → Fin K → ℤ → ℝ) (noise : ι → ℝ) :
    dnnTotalLoss D halfMu samplesPerPeriod halfSync halfNs Nt fEps Γthr E Mf Me Ms
        a z b h x noise = 0 ↔
      dnnMSELoss D halfMu samplesPerPeriod halfSync fEps a z b h x noise = 0 ∧
      (∀ d ∈ D, ∀ n : ℕ, Nt < n → n < N →
        ‖ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) (n : ZMod N)‖ = Γthr) ∧
      (∀ d ∈ D, dnnEnergy (z d) = E) ∧
      (∀ d ∈ D, ∀ m : ℕ, 0 < m → m ≤ halfNs → z d (m : ZMod N) = z d (-(m : ZMod N))) := by
  rw [dnnTotalLoss_def]
  have h1 := dnnMSELoss_nonneg D halfMu samplesPerPeriod halfSync hfEps a z b h x noise
  have h2 := mul_nonneg hMf.le (dnnBandwidthLoss_nonneg D Nt Γthr z)
  have h3 := mul_nonneg hMe.le (dnnEnergyLoss_nonneg D E z)
  have h4 := mul_nonneg hMs.le (dnnSymmetryLoss_nonneg D halfNs z)
  constructor
  · intro htot
    have hm : dnnMSELoss D halfMu samplesPerPeriod halfSync fEps a z b h x noise = 0 := by
      linarith
    have hf : Mf * dnnBandwidthLoss D Nt Γthr z = 0 := by linarith
    have he : Me * dnnEnergyLoss D E z = 0 := by linarith
    have hs : Ms * dnnSymmetryLoss D halfNs z = 0 := by linarith
    refine ⟨hm, ?_, ?_, ?_⟩
    · exact (dnnBandwidthLoss_eq_zero_iff hD Nt Γthr z).mp
        ((mul_eq_zero.mp hf).resolve_left hMf.ne')
    · exact (dnnEnergyLoss_eq_zero_iff hD E z).mp
        ((mul_eq_zero.mp he).resolve_left hMe.ne')
    · exact (dnnSymmetryLoss_eq_zero_iff hD halfNs z).mp
        ((mul_eq_zero.mp hs).resolve_left hMs.ne')
  · rintro ⟨hm, hf, he, hs⟩
    rw [hm, (dnnBandwidthLoss_eq_zero_iff hD Nt Γthr z).mpr hf,
      (dnnEnergyLoss_eq_zero_iff hD E z).mpr he,
      (dnnSymmetryLoss_eq_zero_iff hD halfNs z).mpr hs]
    ring

/-- Test-time averaged waveform obtained by averaging sample-dependent DNN outputs `z d` across
`d ∈ D`. -/
def averagedWaveform {ι : Type*} {N : ℕ} (D : Finset ι) (z : ι → ZMod N → ℝ)
    (j : ZMod N) : ℝ :=
  (1 / (D.card : ℝ)) * ∑ d ∈ D, z d j

/-- Definitional unfolding of `averagedWaveform`. -/
theorem averagedWaveform_def {ι : Type*} {N : ℕ} (D : Finset ι) (z : ι → ZMod N → ℝ) :
    averagedWaveform D z = fun j ↦ (1 / (D.card : ℝ)) * ∑ d ∈ D, z d j := by
  unfold averagedWaveform
  rfl

/-- Pointwise evaluation formula for `averagedWaveform`. -/
@[simp]
theorem averagedWaveform_apply {ι : Type*} {N : ℕ} (D : Finset ι) (z : ι → ZMod N → ℝ)
    (j : ZMod N) :
    averagedWaveform D z j = (D.card : ℝ)⁻¹ * ∑ d ∈ D, z d j := by
  unfold averagedWaveform
  rw [one_div]

/-- Averaging preserves global even symmetry `z (-j) = z j` on `ZMod N`. -/
theorem averagedWaveform_symmetric {ι : Type*} {N : ℕ} (D : Finset ι) (z : ι → ZMod N → ℝ)
    (hz : ∀ d ∈ D, ∀ j : ZMod N, z d (-j) = z d j) (j : ZMod N) :
    averagedWaveform D z (-j) = averagedWaveform D z j := by
  simp only [averagedWaveform_apply]
  congr 1
  exact Finset.sum_congr rfl fun d hd ↦ hz d hd j

/-- Averaging preserves `(P4)` half-window symmetry `z m = z (-m)` for `0 < m ≤ halfNs`. -/
theorem averagedWaveform_symmetric_on {ι : Type*} {N : ℕ} (D : Finset ι) (halfNs : ℕ)
    (z : ι → ZMod N → ℝ)
    (hz : ∀ d ∈ D, ∀ m : ℕ, 0 < m → m ≤ halfNs → z d (m : ZMod N) = z d (-(m : ZMod N)))
    {m : ℕ} (hm1 : 0 < m) (hm2 : m ≤ halfNs) :
    averagedWaveform D z (m : ZMod N) = averagedWaveform D z (-(m : ZMod N)) := by
  simp only [averagedWaveform_apply]
  congr 1
  exact Finset.sum_congr rfl fun d hd ↦ hz d hd m hm1 hm2

/-- Linearity of `ZMod.dft` under dataset waveform averaging. -/
theorem dft_averagedWaveform {ι : Type*} {N : ℕ} [NeZero N] (D : Finset ι)
    (z : ι → ZMod N → ℝ) (n : ZMod N) :
    ZMod.dft (fun j : ZMod N ↦ (averagedWaveform D z j : ℂ)) n =
      ((1 / (D.card : ℝ) : ℝ) : ℂ) * ∑ d ∈ D, ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) n := by
  have hfun : (fun j : ZMod N ↦ (averagedWaveform D z j : ℂ)) =
      ((1 / (D.card : ℝ) : ℝ) : ℂ) • ∑ d ∈ D, (fun j : ZMod N ↦ (z d j : ℂ)) := by
    ext j
    simp [averagedWaveform_apply, Finset.sum_apply]
  rw [hfun, ZMod.dft.map_smul, map_sum]
  simp [Finset.sum_apply]

/-- Averaging preserves exact stopband vanishing (`dft = 0` on `Nt < n < N`). -/
theorem averagedWaveform_bandwidth_zero {ι : Type*} {N : ℕ} [NeZero N] (D : Finset ι)
    (Nt : ℕ) (z : ι → ZMod N → ℝ)
    (hz : ∀ d ∈ D, ∀ n : ℕ, Nt < n → n < N →
      ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) (n : ZMod N) = 0)
    {n : ℕ} (hn1 : Nt < n) (hn2 : n < N) :
    ZMod.dft (fun j : ZMod N ↦ (averagedWaveform D z j : ℂ)) (n : ZMod N) = 0 := by
  rw [dft_averagedWaveform, Finset.sum_eq_zero (fun d hd ↦ hz d hd n hn1 hn2), mul_zero]

/-- Averaging preserves stopband spectral norm bounds `‖dft‖ ≤ Γthr` on `Nt < n < N`. -/
theorem averagedWaveform_bandwidth_le {ι : Type*} {N : ℕ} [NeZero N] {D : Finset ι}
    (hD : D.Nonempty) (Nt : ℕ) (Γthr : ℝ) (z : ι → ZMod N → ℝ)
    (hz : ∀ d ∈ D, ∀ n : ℕ, Nt < n → n < N →
      ‖ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) (n : ZMod N)‖ ≤ Γthr)
    {n : ℕ} (hn1 : Nt < n) (hn2 : n < N) :
    ‖ZMod.dft (fun j : ZMod N ↦ (averagedWaveform D z j : ℂ)) (n : ZMod N)‖ ≤ Γthr := by
  rw [dft_averagedWaveform, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ d ∈ D, ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) (n : ZMod N)‖ ≤
      (D.card : ℝ) * Γthr := by
    calc
      ‖∑ d ∈ D, ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) (n : ZMod N)‖ ≤
          ∑ d ∈ D, ‖ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) (n : ZMod N)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ D, Γthr := Finset.sum_le_sum fun d hd ↦ hz d hd n hn1 hn2
      _ = (D.card : ℝ) * Γthr := by simp
  have hc : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.card_pos.ne'
  calc
    (1 / (D.card : ℝ)) * ‖∑ d ∈ D, ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) (n : ZMod N)‖ ≤
        (1 / (D.card : ℝ)) * ((D.card : ℝ) * Γthr) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Γthr := by field_simp

/-- Convexity upper bound for `dnnEnergy` under waveform averaging:
`dnnEnergy (averagedWaveform D z) ≤ (1 / |D|) * ∑ d ∈ D, dnnEnergy (z d)`. -/
theorem dnnEnergy_averagedWaveform_le {ι : Type*} {N : ℕ} [NeZero N] (D : Finset ι)
    (z : ι → ZMod N → ℝ) :
    dnnEnergy (averagedWaveform D z) ≤ (1 / (D.card : ℝ)) * ∑ d ∈ D, dnnEnergy (z d) := by
  rw [dnnEnergy_def]
  have hterm : ∀ n : ZMod N,
      ‖ZMod.dft (fun j : ZMod N ↦ (averagedWaveform D z j : ℂ)) n‖ ≤
        (1 / (D.card : ℝ)) * ∑ d ∈ D, ‖ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) n‖ := by
    intro n
    rw [dft_averagedWaveform, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  calc
    (1 / (N : ℝ)) * ∑ n : ZMod N,
        ‖ZMod.dft (fun j : ZMod N ↦ (averagedWaveform D z j : ℂ)) n‖ ≤
        (1 / (N : ℝ)) * ∑ n : ZMod N,
          (1 / (D.card : ℝ)) * ∑ d ∈ D, ‖ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) n‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hterm n) (by positivity)
    _ = (1 / (D.card : ℝ)) * ∑ d ∈ D, dnnEnergy (z d) := by
      simp_rw [dnnEnergy_def, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      ring

/-- Exact additivity of `dnnEnergy` under waveform averaging when all DFT components are
nonnegative reals (`im = 0` and `0 ≤ re`). -/
theorem dnnEnergy_averagedWaveform_eq_of_nonneg_real {ι : Type*} {N : ℕ} [NeZero N]
    (D : Finset ι) (z : ι → ZMod N → ℝ)
    (hreal : ∀ d ∈ D, ∀ n : ZMod N,
      (ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) n).im = 0 ∧
      0 ≤ (ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) n).re) :
    dnnEnergy (averagedWaveform D z) = (1 / (D.card : ℝ)) * ∑ d ∈ D, dnnEnergy (z d) := by
  rw [dnnEnergy_def]
  have hterm : ∀ n : ZMod N,
      ‖ZMod.dft (fun j : ZMod N ↦ (averagedWaveform D z j : ℂ)) n‖ =
        (1 / (D.card : ℝ)) * ∑ d ∈ D, ‖ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) n‖ := by
    intro n
    rw [dft_averagedWaveform, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    congr 1
    have hsumC : (∑ d ∈ D, ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) n) =
        ((∑ d ∈ D, (ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) n).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      exact Complex.ext rfl (hreal d hd n).1
    have hre_nonneg : 0 ≤ ∑ d ∈ D, (ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) n).re :=
      Finset.sum_nonneg fun d hd ↦ (hreal d hd n).2
    rw [hsumC, Complex.norm_real, Real.norm_of_nonneg hre_nonneg]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hC : ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) n =
        (((ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) n).re : ℝ) : ℂ) :=
      Complex.ext rfl (hreal d hd n).1
    conv_rhs => rw [hC]
    rw [Complex.norm_real, Real.norm_of_nonneg (hreal d hd n).2]
  simp_rw [hterm, dnnEnergy_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- For globally symmetric waveforms (`z d (-j) = z d j`, whose DFT is real by
`dft_even_of_symmetric`) with nonnegative real DFT coefficients, `dnnEnergy` commutes with
dataset waveform averaging. -/
theorem dnnEnergy_averagedWaveform_eq_of_symmetric_nonneg {ι : Type*} {N : ℕ} [NeZero N]
    (D : Finset ι) (z : ι → ZMod N → ℝ)
    (hsym : ∀ d ∈ D, ∀ j : ZMod N, z d (-j) = z d j)
    (hnonneg : ∀ d ∈ D, ∀ n : ZMod N,
      0 ≤ (ZMod.dft (fun j : ZMod N ↦ (z d j : ℂ)) n).re) :
    dnnEnergy (averagedWaveform D z) = (1 / (D.card : ℝ)) * ∑ d ∈ D, dnnEnergy (z d) :=
  dnnEnergy_averagedWaveform_eq_of_nonneg_real D z fun d hd n ↦
    ⟨(dft_even_of_symmetric (hsym d hd)).2 n, hnonneg d hd n⟩

end DNNAndLoss

end Papers.arxiv_2405_20877

end

end
