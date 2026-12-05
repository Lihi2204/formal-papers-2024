module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SoftplusNetwork.Activation
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth Neural Network Feedback Control Architectures

This module formalizes the smooth neural network feedback control parameterizations used for TDHF
dipole control in Section 4 of Bhat, Bassi, and Isborn, *"Nonlinear Optimal Control of Electron
Dynamics within Hartree-Fock Theory"* (`arXiv:2412.03672`), under standard Lean axioms, building
directly on `Real.softplus` and `NeuralNetwork.{AffineLayer,ANNChain,ANN,multidimAct}` from
`PaperLib`.

## Main declarations

* `Papers.arxiv_2412_03672.scaledTanh`: smooth bounded output activation $z \mapsto c \tanh(z)$,
  with strict magnitude bound $|c \tanh(z)| < c$ and $C^\infty$ smoothness via
  `NeuralNetwork.contDiff_tanh`.
* `Papers.arxiv_2412_03672.unpackAffineLayer`: slice unpacking from flat parameter vectors
  `EuclideanSpace ℝ (Fin M)` into `NeuralNetwork.AffineLayer dIn dOut`.
* `Papers.arxiv_2412_03672.twoHiddenParamCount`,
  `Papers.arxiv_2412_03672.unpackTwoHiddenChain`,
  `Papers.arxiv_2412_03672.unpackTwoHiddenANN`,
  `Papers.arxiv_2412_03672.twoHiddenNetEval`: two-hidden-layer network (`Real.softplus` hidden
  activations and identity output via `NeuralNetwork.ANN.realize`, `45` parameters for
  `4 → 4 → 4 → 1`), joint $C^\infty$ smoothness in `(x, θ)`, and partial differentiability.
* `Papers.arxiv_2412_03672.threeHiddenParamCount`,
  `Papers.arxiv_2412_03672.unpackThreeHiddenChain`,
  `Papers.arxiv_2412_03672.unpackThreeHiddenANN`,
  `Papers.arxiv_2412_03672.threeHiddenNetEval`: three-hidden-layer network (`Real.softplus` hidden
  activations and `NeuralNetwork.multidimAct (scaledTanh 10)` output, `203` parameters for
  `36 → 4 → 4 → 4 → 3`), joint $C^\infty$ smoothness, partial differentiability, and strict
  componentwise bounds in `(-10, 10)`.
-/

public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2412_03672

/-! ### Scaled Tanh Activation and Smoothness Helpers -/

private theorem contDiff_softplus : ContDiff ℝ ∞ Real.softplus := by
  have h : Real.softplus = Real.rescaledSoftplus 1 :=
    funext fun z ↦ (Real.rescaledSoftplus_one z).symm
  rw [h]
  exact Real.contDiff_rescaledSoftplus 1

/-- Scaled hyperbolic tangent activation `scaledTanh c x = c * Real.tanh x`. -/
def scaledTanh (c x : ℝ) : ℝ :=
  c * Real.tanh x

/-- Unfolding lemma for `scaledTanh`. -/
theorem scaledTanh_def (c x : ℝ) :
    scaledTanh c x = c * Real.tanh x := by
  unfold scaledTanh
  rfl

/-- For `c > 0`, `|scaledTanh c x| < c` for every `x : ℝ`. -/
theorem abs_scaledTanh_lt {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |scaledTanh c x| < c := by
  rw [scaledTanh_def, abs_mul, abs_of_pos hc]
  simpa using mul_lt_mul_of_pos_left (Real.abs_tanh_lt_one x) hc

/-- `scaledTanh c` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_scaledTanh (c : ℝ) :
    ContDiff ℝ ∞ (scaledTanh c) := by
  have h : scaledTanh c = fun x : ℝ ↦ c * Real.tanh x := funext (scaledTanh_def c)
  rw [h]
  exact contDiff_const.mul NeuralNetwork.contDiff_tanh

/-- `scaledTanh c` is differentiable on `ℝ`. -/
theorem differentiable_scaledTanh (c : ℝ) :
    Differentiable ℝ (scaledTanh c) :=
  (contDiff_scaledTanh c).differentiable (by simp)

/-- Partial differentiability in the first argument for a `C^∞` map on a product space. -/
theorem differentiableAt_left_of_prod {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} (hf : ContDiff ℝ ∞ f) (x : E) (θ : F) :
    DifferentiableAt ℝ (fun y ↦ f (y, θ)) x := by
  have h1 : DifferentiableAt ℝ f (x, θ) := hf.differentiable (by simp) (x, θ)
  have h2 : DifferentiableAt ℝ (fun y : E ↦ (y, θ)) x :=
    differentiableAt_id.prodMk (differentiableAt_const θ)
  exact h1.comp x h2

/-- Partial differentiability in the second argument for a `C^∞` map on a product space. -/
theorem differentiableAt_right_of_prod {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} (hf : ContDiff ℝ ∞ f) (x : E) (θ : F) :
    DifferentiableAt ℝ (fun φ ↦ f (x, φ)) θ := by
  have h1 : DifferentiableAt ℝ f (x, θ) := hf.differentiable (by simp) (x, θ)
  have h2 : DifferentiableAt ℝ (fun φ : F ↦ (x, φ)) θ :=
    (differentiableAt_const x).prodMk differentiableAt_id
  exact h1.comp θ h2

/-! ### Unpacking Flat Parameter Vectors into `NeuralNetwork.AffineLayer` -/

private def sliceMatrixLinearMap {M : ℕ} (off r c : ℕ) (h : off + r * c ≤ M) :
    EuclideanSpace ℝ (Fin M) →ₗ[ℝ] (Fin r → Fin c → ℝ) where
  toFun θ i j := θ ⟨off + (i.1 * c + j.1), Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (by
      calc i.1 * c + j.1 < i.1 * c + c := Nat.add_lt_add_left j.isLt _
        _ = (i.1 + 1) * c := by ring
        _ ≤ r * c := Nat.mul_le_mul_right c i.isLt) off) h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def sliceMatrixCLM {M : ℕ} (off r c : ℕ) (h : off + r * c ≤ M) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin r → Fin c → ℝ) where
  toLinearMap := sliceMatrixLinearMap off r c h
  cont := by
    have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin M)) := inferInstance
    exact LinearMap.continuous_of_finiteDimensional (sliceMatrixLinearMap off r c h)

private def sliceVecLinearMap {M : ℕ} (off r : ℕ) (h : off + r ≤ M) :
    EuclideanSpace ℝ (Fin M) →ₗ[ℝ] (Fin r → ℝ) where
  toFun θ i := θ ⟨off + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt off) h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def sliceVecCLM {M : ℕ} (off r : ℕ) (h : off + r ≤ M) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin r → ℝ) where
  toLinearMap := sliceVecLinearMap off r h
  cont := by
    have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin M)) := inferInstance
    exact LinearMap.continuous_of_finiteDimensional (sliceVecLinearMap off r h)

/-- Unpack an affine layer `NeuralNetwork.AffineLayer dIn dOut` starting at scalar offset `off`
of a flat parameter vector `θ : EuclideanSpace ℝ (Fin M)`. -/
def unpackAffineLayer {M : ℕ} (off dIn dOut : ℕ) (h : off + (dOut * dIn + dOut) ≤ M)
    (θ : EuclideanSpace ℝ (Fin M)) : NeuralNetwork.AffineLayer dIn dOut where
  weight := Matrix.of (sliceMatrixCLM off dOut dIn (by omega) θ)
  bias := sliceVecCLM (off + dOut * dIn) dOut (by omega) θ

/-- Weight entry evaluation for `unpackAffineLayer`. -/
theorem unpackAffineLayer_weight_apply {M : ℕ} (off dIn dOut : ℕ)
    (h : off + (dOut * dIn + dOut) ≤ M) (θ : EuclideanSpace ℝ (Fin M))
    (i : Fin dOut) (j : Fin dIn)
    (hij : off + (i.1 * dIn + j.1) < M) :
    (unpackAffineLayer off dIn dOut h θ).weight i j =
      θ ⟨off + (i.1 * dIn + j.1), hij⟩ := by
  unfold unpackAffineLayer sliceMatrixCLM sliceMatrixLinearMap
  rfl

/-- Bias entry evaluation for `unpackAffineLayer`. -/
theorem unpackAffineLayer_bias_apply {M : ℕ} (off dIn dOut : ℕ)
    (h : off + (dOut * dIn + dOut) ≤ M) (θ : EuclideanSpace ℝ (Fin M)) (i : Fin dOut)
    (hi : (off + dOut * dIn) + i.1 < M) :
    (unpackAffineLayer off dIn dOut h θ).bias i =
      θ ⟨(off + dOut * dIn) + i.1, hi⟩ := by
  unfold unpackAffineLayer sliceVecCLM sliceVecLinearMap
  rfl

private theorem contDiff_unpackAffineLayer_eval {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {M : ℕ} (off dIn dOut : ℕ) (h : off + (dOut * dIn + dOut) ≤ M)
    {x : X × EuclideanSpace ℝ (Fin M) → Fin dIn → ℝ} (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞
      (fun p : X × EuclideanSpace ℝ (Fin M) ↦
        (unpackAffineLayer off dIn dOut h p.2).eval (x p)) := by
  refine contDiff_pi' fun i ↦ ?_
  have heq :
      (fun p : X × EuclideanSpace ℝ (Fin M) ↦
        (unpackAffineLayer off dIn dOut h p.2).eval (x p) i) =
      fun p ↦ (∑ j : Fin dIn,
          sliceMatrixCLM off dOut dIn (by omega) p.2 i j * x p j) +
        sliceVecCLM (off + dOut * dIn) dOut (by omega) p.2 i := by
    funext p
    rw [NeuralNetwork.AffineLayer.eval_apply]
    rfl
  rw [heq]
  have hsnd : ContDiff ℝ ∞
      (fun p : X × EuclideanSpace ℝ (Fin M) ↦ p.2) := contDiff_snd
  refine (ContDiff.sum fun j _ ↦ ?_).add ?_
  · exact ((contDiff_apply_apply ℝ i j).comp
      ((sliceMatrixCLM off dOut dIn (by omega)).contDiff.comp hsnd)).mul
      ((contDiff_apply ℝ _ j).comp hx)
  · exact (contDiff_apply ℝ _ i).comp
      ((sliceVecCLM (off + dOut * dIn) dOut (by omega)).contDiff.comp hsnd)

/-! ### Two-Hidden-Layer Neural Network Architecture (`NeuralNetwork.ANN`) -/

/-- Total scalar parameter count of a two-hidden-layer dense feedforward network with layer
widths `dIn → dH1 → dH2 → dOut`. -/
abbrev twoHiddenParamCount (dIn dH1 dH2 dOut : ℕ) : ℕ :=
  (dH1 * dIn + dH1) + (dH2 * dH1 + dH2) + (dOut * dH2 + dOut)

/-- Unfolding lemma for `twoHiddenParamCount`. -/
theorem twoHiddenParamCount_def (dIn dH1 dH2 dOut : ℕ) :
    twoHiddenParamCount dIn dH1 dH2 dOut =
      (dH1 * dIn + dH1) + (dH2 * dH1 + dH2) + (dOut * dH2 + dOut) :=
  rfl

/-- Exact parameter count `45` for the `4 → 4 → 4 → 1` network used for $\mathrm{H}_2$ and
$\mathrm{HeH}^+$. -/
theorem twoHiddenParamCount_h2_heh :
    twoHiddenParamCount 4 4 4 1 = 45 :=
  rfl

/-- Unpack a parameter vector `θ` into a 3-layer `NeuralNetwork.ANNChain dIn dOut` with widths
`dIn → dH1 → dH2 → dOut`. -/
def unpackTwoHiddenChain (dIn dH1 dH2 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut))) :
    NeuralNetwork.ANNChain dIn dOut :=
  NeuralNetwork.ANNChain.cons
    (unpackAffineLayer 0 dIn dH1 (by dsimp [twoHiddenParamCount]; omega) θ)
    (NeuralNetwork.ANNChain.cons
      (unpackAffineLayer (dH1 * dIn + dH1) dH1 dH2 (by dsimp [twoHiddenParamCount]; omega) θ)
      (NeuralNetwork.ANNChain.single
        (unpackAffineLayer ((dH1 * dIn + dH1) + (dH2 * dH1 + dH2)) dH2 dOut
          (by dsimp [twoHiddenParamCount]; omega) θ)))

/-- Unfolding lemma for `unpackTwoHiddenChain`. -/
theorem unpackTwoHiddenChain_def (dIn dH1 dH2 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut))) :
    unpackTwoHiddenChain dIn dH1 dH2 dOut θ =
      NeuralNetwork.ANNChain.cons
        (unpackAffineLayer 0 dIn dH1 (by dsimp [twoHiddenParamCount]; omega) θ)
        (NeuralNetwork.ANNChain.cons
          (unpackAffineLayer (dH1 * dIn + dH1) dH1 dH2 (by dsimp [twoHiddenParamCount]; omega) θ)
          (NeuralNetwork.ANNChain.single
            (unpackAffineLayer ((dH1 * dIn + dH1) + (dH2 * dH1 + dH2)) dH2 dOut
              (by dsimp [twoHiddenParamCount]; omega) θ))) := by
  unfold unpackTwoHiddenChain
  rfl

/-- Unpack a parameter vector `θ` into a bundled `NeuralNetwork.ANN` with widths
`dIn → dH1 → dH2 → dOut`. -/
@[expose]
def unpackTwoHiddenANN (dIn dH1 dH2 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut))) :
    NeuralNetwork.ANN :=
  ⟨dIn, dOut, unpackTwoHiddenChain dIn dH1 dH2 dOut θ⟩

/-- Unfolding lemma for `unpackTwoHiddenANN`. -/
theorem unpackTwoHiddenANN_def (dIn dH1 dH2 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut))) :
    unpackTwoHiddenANN dIn dH1 dH2 dOut θ =
      ⟨dIn, dOut, unpackTwoHiddenChain dIn dH1 dH2 dOut θ⟩ :=
  rfl

/-- Layer dimension tuple `[dIn, dH1, dH2, dOut]` of `unpackTwoHiddenANN`. -/
theorem unpackTwoHiddenANN_dims (dIn dH1 dH2 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut))) :
    (unpackTwoHiddenANN dIn dH1 dH2 dOut θ).dims = [dIn, dH1, dH2, dOut] := by
  rw [unpackTwoHiddenANN_def, NeuralNetwork.ANN.dims_mk, unpackTwoHiddenChain_def,
    NeuralNetwork.ANNChain.dims_cons, NeuralNetwork.ANNChain.dims_cons,
    NeuralNetwork.ANNChain.dims_single]

/-- Layer depth `3` and hidden-layer count `2` of `unpackTwoHiddenANN`. -/
theorem unpackTwoHiddenANN_length (dIn dH1 dH2 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut))) :
    (unpackTwoHiddenANN dIn dH1 dH2 dOut θ).length = 3 ∧
      (unpackTwoHiddenANN dIn dH1 dH2 dOut θ).hiddenLength = 2 := by
  rw [unpackTwoHiddenANN_def, NeuralNetwork.ANN.length_mk, NeuralNetwork.ANN.hiddenLength_mk,
    unpackTwoHiddenChain_def, NeuralNetwork.ANNChain.hiddenLength_cons,
    NeuralNetwork.ANNChain.length_cons, NeuralNetwork.ANNChain.length_cons,
    NeuralNetwork.ANNChain.length_single]
  exact ⟨rfl, rfl⟩

/-- Parameter count equality `(unpackTwoHiddenANN ... θ).paramCount = twoHiddenParamCount ...`. -/
theorem unpackTwoHiddenANN_paramCount (dIn dH1 dH2 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut))) :
    (unpackTwoHiddenANN dIn dH1 dH2 dOut θ).paramCount =
      twoHiddenParamCount dIn dH1 dH2 dOut := by
  rw [unpackTwoHiddenANN_def, NeuralNetwork.ANN.paramCount_mk, unpackTwoHiddenChain_def,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_cons,
    NeuralNetwork.ANNChain.paramCount_single, twoHiddenParamCount_def]
  ring

/-- Forward evaluation of a two-hidden-layer neural network on input
`x : EuclideanSpace ℝ (Fin dIn)` and parameter vector
`θ : EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut))`, realized via
`NeuralNetwork.ANN.realize` with `Real.softplus` hidden activations and identity output. -/
def twoHiddenNetEval (dIn dH1 dH2 dOut : ℕ)
    (x : EuclideanSpace ℝ (Fin dIn))
    (θ : EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut))) :
    Fin dOut → ℝ :=
  (unpackTwoHiddenANN dIn dH1 dH2 dOut θ).realize Real.softplus x.ofLp

/-- Unfolding lemma for `twoHiddenNetEval` in terms of `NeuralNetwork.ANNChain.realize`. -/
theorem twoHiddenNetEval_def (dIn dH1 dH2 dOut : ℕ)
    (x : EuclideanSpace ℝ (Fin dIn))
    (θ : EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut))) :
    twoHiddenNetEval dIn dH1 dH2 dOut x θ =
      (unpackTwoHiddenChain dIn dH1 dH2 dOut θ).realize Real.softplus x.ofLp := by
  unfold twoHiddenNetEval
  rfl

/-- `twoHiddenNetEval` is jointly `C^∞` smooth in `(x, θ)`. -/
theorem contDiff_twoHiddenNetEval (dIn dH1 dH2 dOut : ℕ) :
    ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin dIn) ×
          EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut)) ↦
        twoHiddenNetEval dIn dH1 dH2 dOut p.1 p.2) := by
  simp_rw [twoHiddenNetEval_def, unpackTwoHiddenChain_def, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single]
  let fstE := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin dIn))
    (EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut)))
  let toPi := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dIn ↦ ℝ)
  have hx : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin dIn) ×
          EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut)) ↦ p.1.ofLp) :=
    toPi.contDiff.comp fstE.contDiff
  have hh1 := (NeuralNetwork.contDiff_multidimAct contDiff_softplus).comp
    (contDiff_unpackAffineLayer_eval 0 dIn dH1
      (by dsimp [twoHiddenParamCount]; omega) hx)
  have hh2 := (NeuralNetwork.contDiff_multidimAct contDiff_softplus).comp
    (contDiff_unpackAffineLayer_eval (dH1 * dIn + dH1) dH1 dH2
      (by dsimp [twoHiddenParamCount]; omega) hh1)
  exact contDiff_unpackAffineLayer_eval ((dH1 * dIn + dH1) + (dH2 * dH1 + dH2)) dH2 dOut
    (by dsimp [twoHiddenParamCount]; omega) hh2

/-- `twoHiddenNetEval` is differentiable with respect to the input `x` at every `(x, θ)`. -/
theorem differentiableAt_twoHiddenNetEval_input (dIn dH1 dH2 dOut : ℕ)
    (x : EuclideanSpace ℝ (Fin dIn))
    (θ : EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut))) :
    DifferentiableAt ℝ (fun y ↦ twoHiddenNetEval dIn dH1 dH2 dOut y θ) x :=
  differentiableAt_left_of_prod (contDiff_twoHiddenNetEval dIn dH1 dH2 dOut) x θ

/-- `twoHiddenNetEval` is differentiable with respect to the parameter vector `θ` at every
`(x, θ)`. -/
theorem differentiableAt_twoHiddenNetEval_param (dIn dH1 dH2 dOut : ℕ)
    (x : EuclideanSpace ℝ (Fin dIn))
    (θ : EuclideanSpace ℝ (Fin (twoHiddenParamCount dIn dH1 dH2 dOut))) :
    DifferentiableAt ℝ (fun φ ↦ twoHiddenNetEval dIn dH1 dH2 dOut x φ) θ :=
  differentiableAt_right_of_prod (contDiff_twoHiddenNetEval dIn dH1 dH2 dOut) x θ

/-! ### Three-Hidden-Layer Neural Network Architecture (`NeuralNetwork.ANN`) -/

/-- Total scalar parameter count of a three-hidden-layer dense feedforward network with layer
widths `dIn → dH1 → dH2 → dH3 → dOut`. -/
abbrev threeHiddenParamCount (dIn dH1 dH2 dH3 dOut : ℕ) : ℕ :=
  (dH1 * dIn + dH1) + (dH2 * dH1 + dH2) + (dH3 * dH2 + dH3) + (dOut * dH3 + dOut)

/-- Unfolding lemma for `threeHiddenParamCount`. -/
theorem threeHiddenParamCount_def (dIn dH1 dH2 dH3 dOut : ℕ) :
    threeHiddenParamCount dIn dH1 dH2 dH3 dOut =
      (dH1 * dIn + dH1) + (dH2 * dH1 + dH2) + (dH3 * dH2 + dH3) + (dOut * dH3 + dOut) :=
  rfl

/-- Exact parameter count `203` for the `36 → 4 → 4 → 4 → 3` network used for $\mathrm{LiH}$. -/
theorem threeHiddenParamCount_lih :
    threeHiddenParamCount 36 4 4 4 3 = 203 :=
  rfl

/-- Unpack a parameter vector `θ` into a 4-layer `NeuralNetwork.ANNChain dIn dOut` with widths
`dIn → dH1 → dH2 → dH3 → dOut`. -/
def unpackThreeHiddenChain (dIn dH1 dH2 dH3 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut))) :
    NeuralNetwork.ANNChain dIn dOut :=
  NeuralNetwork.ANNChain.cons
    (unpackAffineLayer 0 dIn dH1 (by dsimp [threeHiddenParamCount]; omega) θ)
    (NeuralNetwork.ANNChain.cons
      (unpackAffineLayer (dH1 * dIn + dH1) dH1 dH2
        (by dsimp [threeHiddenParamCount]; omega) θ)
      (NeuralNetwork.ANNChain.cons
        (unpackAffineLayer ((dH1 * dIn + dH1) + (dH2 * dH1 + dH2)) dH2 dH3
          (by dsimp [threeHiddenParamCount]; omega) θ)
        (NeuralNetwork.ANNChain.single
          (unpackAffineLayer ((dH1 * dIn + dH1) + (dH2 * dH1 + dH2) + (dH3 * dH2 + dH3))
            dH3 dOut (by dsimp [threeHiddenParamCount]; omega) θ))))

/-- Unfolding lemma for `unpackThreeHiddenChain`. -/
theorem unpackThreeHiddenChain_def (dIn dH1 dH2 dH3 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut))) :
    unpackThreeHiddenChain dIn dH1 dH2 dH3 dOut θ =
      NeuralNetwork.ANNChain.cons
        (unpackAffineLayer 0 dIn dH1 (by dsimp [threeHiddenParamCount]; omega) θ)
        (NeuralNetwork.ANNChain.cons
          (unpackAffineLayer (dH1 * dIn + dH1) dH1 dH2
            (by dsimp [threeHiddenParamCount]; omega) θ)
          (NeuralNetwork.ANNChain.cons
            (unpackAffineLayer ((dH1 * dIn + dH1) + (dH2 * dH1 + dH2)) dH2 dH3
              (by dsimp [threeHiddenParamCount]; omega) θ)
            (NeuralNetwork.ANNChain.single
              (unpackAffineLayer ((dH1 * dIn + dH1) + (dH2 * dH1 + dH2) + (dH3 * dH2 + dH3))
                dH3 dOut (by dsimp [threeHiddenParamCount]; omega) θ)))) := by
  unfold unpackThreeHiddenChain
  rfl

/-- Unpack a parameter vector `θ` into a bundled `NeuralNetwork.ANN` with widths
`dIn → dH1 → dH2 → dH3 → dOut`. -/
@[expose]
def unpackThreeHiddenANN (dIn dH1 dH2 dH3 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut))) :
    NeuralNetwork.ANN :=
  ⟨dIn, dOut, unpackThreeHiddenChain dIn dH1 dH2 dH3 dOut θ⟩

/-- Unfolding lemma for `unpackThreeHiddenANN`. -/
theorem unpackThreeHiddenANN_def (dIn dH1 dH2 dH3 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut))) :
    unpackThreeHiddenANN dIn dH1 dH2 dH3 dOut θ =
      ⟨dIn, dOut, unpackThreeHiddenChain dIn dH1 dH2 dH3 dOut θ⟩ :=
  rfl

/-- Layer dimension tuple `[dIn, dH1, dH2, dH3, dOut]` of `unpackThreeHiddenANN`. -/
theorem unpackThreeHiddenANN_dims (dIn dH1 dH2 dH3 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut))) :
    (unpackThreeHiddenANN dIn dH1 dH2 dH3 dOut θ).dims = [dIn, dH1, dH2, dH3, dOut] := by
  rw [unpackThreeHiddenANN_def, NeuralNetwork.ANN.dims_mk, unpackThreeHiddenChain_def,
    NeuralNetwork.ANNChain.dims_cons, NeuralNetwork.ANNChain.dims_cons,
    NeuralNetwork.ANNChain.dims_cons, NeuralNetwork.ANNChain.dims_single]

/-- Layer depth `4` and hidden-layer count `3` of `unpackThreeHiddenANN`. -/
theorem unpackThreeHiddenANN_length (dIn dH1 dH2 dH3 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut))) :
    (unpackThreeHiddenANN dIn dH1 dH2 dH3 dOut θ).length = 4 ∧
      (unpackThreeHiddenANN dIn dH1 dH2 dH3 dOut θ).hiddenLength = 3 := by
  rw [unpackThreeHiddenANN_def, NeuralNetwork.ANN.length_mk, NeuralNetwork.ANN.hiddenLength_mk,
    unpackThreeHiddenChain_def, NeuralNetwork.ANNChain.hiddenLength_cons,
    NeuralNetwork.ANNChain.length_cons, NeuralNetwork.ANNChain.length_cons,
    NeuralNetwork.ANNChain.length_cons, NeuralNetwork.ANNChain.length_single]
  exact ⟨rfl, rfl⟩

/-- Parameter count equality `(unpackThreeHiddenANN ... θ).paramCount` equals
`threeHiddenParamCount ...`. -/
theorem unpackThreeHiddenANN_paramCount (dIn dH1 dH2 dH3 dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut))) :
    (unpackThreeHiddenANN dIn dH1 dH2 dH3 dOut θ).paramCount =
      threeHiddenParamCount dIn dH1 dH2 dH3 dOut := by
  rw [unpackThreeHiddenANN_def, NeuralNetwork.ANN.paramCount_mk, unpackThreeHiddenChain_def,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_cons,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single,
    threeHiddenParamCount_def]
  ring

/-- Forward evaluation of a three-hidden-layer neural network on input
`x : EuclideanSpace ℝ (Fin dIn)` and parameter vector
`θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut))`, applying
`NeuralNetwork.multidimAct (scaledTanh 10)` to
`(unpackThreeHiddenANN ... θ).realize Real.softplus`. -/
def threeHiddenNetEval (dIn dH1 dH2 dH3 dOut : ℕ)
    (x : EuclideanSpace ℝ (Fin dIn))
    (θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut))) :
    Fin dOut → ℝ :=
  NeuralNetwork.multidimAct (scaledTanh 10)
    ((unpackThreeHiddenANN dIn dH1 dH2 dH3 dOut θ).realize Real.softplus x.ofLp)

/-- Unfolding lemma for `threeHiddenNetEval` in terms of `NeuralNetwork.multidimAct` and
`NeuralNetwork.ANNChain.realize`. -/
theorem threeHiddenNetEval_def (dIn dH1 dH2 dH3 dOut : ℕ)
    (x : EuclideanSpace ℝ (Fin dIn))
    (θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut))) :
    threeHiddenNetEval dIn dH1 dH2 dH3 dOut x θ =
      NeuralNetwork.multidimAct (scaledTanh 10)
        ((unpackThreeHiddenChain dIn dH1 dH2 dH3 dOut θ).realize Real.softplus x.ofLp) := by
  unfold threeHiddenNetEval
  rfl

/-- `threeHiddenNetEval` is jointly `C^∞` smooth in `(x, θ)`. -/
theorem contDiff_threeHiddenNetEval (dIn dH1 dH2 dH3 dOut : ℕ) :
    ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin dIn) ×
          EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut)) ↦
        threeHiddenNetEval dIn dH1 dH2 dH3 dOut p.1 p.2) := by
  simp_rw [threeHiddenNetEval_def, unpackThreeHiddenChain_def, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single]
  let fstE := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin dIn))
    (EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut)))
  let toPi := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dIn ↦ ℝ)
  have hx : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin dIn) ×
          EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut)) ↦ p.1.ofLp) :=
    toPi.contDiff.comp fstE.contDiff
  have hh1 := (NeuralNetwork.contDiff_multidimAct contDiff_softplus).comp
    (contDiff_unpackAffineLayer_eval 0 dIn dH1
      (by dsimp [threeHiddenParamCount]; omega) hx)
  have hh2 := (NeuralNetwork.contDiff_multidimAct contDiff_softplus).comp
    (contDiff_unpackAffineLayer_eval (dH1 * dIn + dH1) dH1 dH2
      (by dsimp [threeHiddenParamCount]; omega) hh1)
  have hh3 := (NeuralNetwork.contDiff_multidimAct contDiff_softplus).comp
    (contDiff_unpackAffineLayer_eval ((dH1 * dIn + dH1) + (dH2 * dH1 + dH2)) dH2 dH3
      (by dsimp [threeHiddenParamCount]; omega) hh2)
  have hh4 := contDiff_unpackAffineLayer_eval
    ((dH1 * dIn + dH1) + (dH2 * dH1 + dH2) + (dH3 * dH2 + dH3)) dH3 dOut
    (by dsimp [threeHiddenParamCount]; omega) hh3
  exact (NeuralNetwork.contDiff_multidimAct (contDiff_scaledTanh 10)).comp hh4

/-- `threeHiddenNetEval` is differentiable with respect to the input `x` at every `(x, θ)`. -/
theorem differentiableAt_threeHiddenNetEval_input (dIn dH1 dH2 dH3 dOut : ℕ)
    (x : EuclideanSpace ℝ (Fin dIn))
    (θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut))) :
    DifferentiableAt ℝ (fun y ↦ threeHiddenNetEval dIn dH1 dH2 dH3 dOut y θ) x :=
  differentiableAt_left_of_prod (contDiff_threeHiddenNetEval dIn dH1 dH2 dH3 dOut) x θ

/-- `threeHiddenNetEval` is differentiable with respect to the parameter vector `θ` at every
`(x, θ)`. -/
theorem differentiableAt_threeHiddenNetEval_param (dIn dH1 dH2 dH3 dOut : ℕ)
    (x : EuclideanSpace ℝ (Fin dIn))
    (θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut))) :
    DifferentiableAt ℝ (fun φ ↦ threeHiddenNetEval dIn dH1 dH2 dH3 dOut x φ) θ :=
  differentiableAt_right_of_prod (contDiff_threeHiddenNetEval dIn dH1 dH2 dH3 dOut) x θ

/-- Every output component of `threeHiddenNetEval` has magnitude strictly less than `10`. -/
theorem abs_threeHiddenNetEval_lt (dIn dH1 dH2 dH3 dOut : ℕ)
    (x : EuclideanSpace ℝ (Fin dIn))
    (θ : EuclideanSpace ℝ (Fin (threeHiddenParamCount dIn dH1 dH2 dH3 dOut)))
    (j : Fin dOut) :
    |threeHiddenNetEval dIn dH1 dH2 dH3 dOut x θ j| < 10 := by
  rw [threeHiddenNetEval_def, NeuralNetwork.multidimAct_apply]
  exact abs_scaledTanh_lt (by norm_num) _

end Papers.arxiv_2412_03672
