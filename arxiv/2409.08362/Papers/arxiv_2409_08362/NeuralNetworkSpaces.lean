module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v1), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2409_08362.VariationalFormulation
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Feedforward and Residual Neural Network Spaces and Abstract Deep Ritz Minimization

Formalization of Sections 1.2, 1.3, and the residual neural network architecture of Section 3 from
`DeepRitz_FE.tex` (`arXiv:2409.08362v1`):

- Feedforward neural network parameterizations `\theta \mapsto u_\theta`, total parameter dimension
  `\sum_{k=0}^{L-1} d_{k+1}(d_k + 1)`, function spaces `V_{\mathcal{N}}`, proof that
  `V_{\mathcal{N}}` is not linear even for the minimal ReLU architecture `[1, 1, 1]`, and Sobolev
  embeddings of `C^1` and Lipschitz functions into `W^{1,2}(\Omega)` and `W^{1,2}_0(\Omega)`.
- Residual neural networks `ResidualBlock` and `ResidualNet` (`Section 3`) and smoothness for
  `C^k` activations (including `Real.tanh`).
- Abstract Deep Ritz minimization (`IsAbstractDeepRitzMinimizer`) over `V_{\mathcal{N}}`.

## Main declarations

- Neural network parameterizations & non-linearity (`\label{Se:1NN}`): `annParamDim`,
  `annParamDim_def`, `HasANNDims`, `hasANNDims_iff`, `paramCount_eq_annParamDim`, `ANNParamVec`,
  `finrank_annParamVec`, `annParamVecToANNChain`, `annParamVecToANN`, `hasANNDims_annParamVecToANN`,
  `annFunctionFamily`, `mem_annFunctionFamily_iff`, `exists_not_mem_annFunctionFamily_add`.
- Sobolev embeddings & NN Sobolev space: `w1pOfContDiff`, `value_w1pOfContDiff_ae`,
  `gradient_w1pOfContDiff_ae`, `w1pOfLipschitz`, `value_w1pOfLipschitz_ae`, `w1pOfLipschitzOn`,
  `value_w1pOfLipschitzOn_ae`, `w1pOfLipschitzOn_eq_of_lipschitzOnWith`,
  `w1pOfLipschitzOn_mem_w1p0Submodule`, `exists_lipschitzWith_ann_realizeEuclidScalar`,
  `annSobolevFamily`, `mem_annSobolevFamily_iff`, `w1pOfContDiff_mem_annSobolevFamily`.
- Residual neural networks (`\label{NR}`): `ResidualBlock`, `ResidualBlock.paramCount`,
  `ResidualBlock.eval`, `ResidualBlock.contDiff_eval`, `ResidualNet`, `ResidualNet.paramCount`,
  `ResidualNet.evalBlocks`, `ResidualNet.realize`, `ResidualNet.realizeEuclidScalar`,
  `ResidualNet.contDiff_realizeEuclidScalar`, `ResidualNet.contDiff_realizeEuclidScalar_tanh`.
- Abstract Deep Ritz minimizer (`\label{abstract_mm_nn}`): `IsAbstractDeepRitzMinimizer`,
  `isAbstractDeepRitzMinimizer_iff`, `dirichletEnergy_le_of_isAbstractDeepRitzMinimizer`.

## Source correspondence

- `\label{Se:1NN}`, `\eqref{C_L}`, `\eqref{C_k}`: `annParamDim`, `ANNParamVec`,
  `annParamVecToANN`, `annFunctionFamily`, `exists_not_mem_annFunctionFamily_add`,
  `annSobolevFamily`.
- `\label{abstract_mm_nn}`, `\eqref{mm_nn:abstract}`: `IsAbstractDeepRitzMinimizer`.
- `\label{NR}` (ResNet block definition): `ResidualBlock`, `ResidualNet`.

## Formalization notes

See `Papers/arxiv-2409.08362/Errata.lean` for the claim in Section 1.2 regarding injectivity of
`\theta \mapsto u_\theta`.
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Matrix NNReal

/-! ### Feedforward Neural Network Spaces and Sobolev Embeddings (Section 1.2) -/

section NeuralNetworkSpaces

open NeuralNetwork

/-- Total parameter count `\dim \mathcal{N} = \sum_{k=0}^{L-1} d_{k+1}(d_k + 1)` of an `L`-layer
feedforward network with layer widths `dims`. -/
def annParamDim (L : ℕ) (dims : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range L, dims (k + 1) * (dims k + 1)

/-- Definitional expansion of `annParamDim`. -/
lemma annParamDim_def (L : ℕ) (dims : ℕ → ℕ) :
    annParamDim L dims = ∑ k ∈ Finset.range L, dims (k + 1) * (dims k + 1) := by rfl

/-- Predicate selecting feedforward neural networks `Φ` with fixed layer count `L` and width
profile `dims`. -/
def HasANNDims (L : ℕ) (dims : ℕ → ℕ) (Φ : ANN) : Prop :=
  Φ.length = L ∧ ∀ k ≤ L, Φ.dimAt k = dims k

/-- Characterization of `HasANNDims`. -/
lemma hasANNDims_iff (L : ℕ) (dims : ℕ → ℕ) (Φ : ANN) :
    HasANNDims L dims Φ ↔ Φ.length = L ∧ ∀ k ≤ L, Φ.dimAt k = dims k := Iff.rfl

/-- Every network satisfying `HasANNDims L dims` has parameter count `annParamDim L dims`. -/
theorem paramCount_eq_annParamDim {L : ℕ} {dims : ℕ → ℕ} {Φ : ANN}
    (hΦ : HasANNDims L dims Φ) : Φ.paramCount = annParamDim L dims := by
  rw [ANN.paramCount_eq_sum_dimAt, hΦ.1, annParamDim_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkL : k ≤ L := le_of_lt (Finset.mem_range.mp hk)
  have hk1L : k + 1 ≤ L := Finset.mem_range.mp hk
  rw [hΦ.2 (k + 1) hk1L, hΦ.2 k hkL]

/-- Real vector space of parameters `(W_k, b_k)` (`0 \le k \le m`) for an `(m + 1)`-layer
feedforward neural network with widths `dims : Fin (m + 2) → ℕ`. -/
abbrev ANNParamVec (m : ℕ) (dims : Fin (m + 2) → ℕ) : Type :=
  (k : Fin (m + 1)) →
    (Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) ℝ) × (Fin (dims k.succ) → ℝ)

/-- Total real dimension of `ANNParamVec m dims` equals `\sum_k d_{k+1}(d_k + 1)`. -/
theorem finrank_annParamVec (m : ℕ) (dims : Fin (m + 2) → ℕ) :
    Module.finrank ℝ (ANNParamVec m dims) =
      ∑ k : Fin (m + 1), dims k.succ * (dims k.castSucc + 1) := by
  classical
  change Module.finrank ℝ ((k : Fin (m + 1)) →
    (Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) ℝ) × (Fin (dims k.succ) → ℝ)) = _
  rw [Module.finrank_pi_fintype ℝ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_fintype_fun_eq_card ℝ,
    Module.finrank_self ℝ, mul_one, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Recursively build the `ANNChain` associated with an explicit parameter vector
`θ : ANNParamVec m dims`. -/
def annParamVecToANNChain :
    (m : ℕ) → (dims : Fin (m + 2) → ℕ) → ANNParamVec m dims →
      ANNChain (dims 0) (dims (Fin.last (m + 1)))
  | 0, _, θ => ANNChain.single ⟨(θ 0).1, (θ 0).2⟩
  | m + 1, dims, θ =>
    ANNChain.cons ⟨(θ 0).1, (θ 0).2⟩
      (annParamVecToANNChain m (fun j ↦ dims j.succ) (fun j ↦ θ j.succ))

/-- Construct an `ANN` from an explicit parameter vector `θ : ANNParamVec m dims`. -/
@[expose] def annParamVecToANN (m : ℕ) (dims : Fin (m + 2) → ℕ) (θ : ANNParamVec m dims) : ANN :=
  ⟨dims 0, dims (Fin.last (m + 1)), annParamVecToANNChain m dims θ⟩

/-- Base-case expansion of `annParamVecToANNChain` for `m = 0`. -/
@[simp]
lemma annParamVecToANNChain_zero (dims : Fin 2 → ℕ) (θ : ANNParamVec 0 dims) :
    annParamVecToANNChain 0 dims θ = ANNChain.single ⟨(θ 0).1, (θ 0).2⟩ := by rfl

/-- Inductive expansion of `annParamVecToANNChain` for `m + 1`. -/
@[simp]
lemma annParamVecToANNChain_succ (m : ℕ) (dims : Fin (m + 3) → ℕ)
    (θ : ANNParamVec (m + 1) dims) :
    annParamVecToANNChain (m + 1) dims θ =
      ANNChain.cons ⟨(θ 0).1, (θ 0).2⟩
        (annParamVecToANNChain m (fun j ↦ dims j.succ) (fun j ↦ θ j.succ)) := by rfl

/-- Definitional expansion of `annParamVecToANN`. -/
lemma annParamVecToANN_def (m : ℕ) (dims : Fin (m + 2) → ℕ) (θ : ANNParamVec m dims) :
    annParamVecToANN m dims θ =
      ⟨dims 0, dims (Fin.last (m + 1)), annParamVecToANNChain m dims θ⟩ := by
  rfl

/-- Input dimension of `annParamVecToANN`. -/
@[simp]
theorem inDim_annParamVecToANN (m : ℕ) (dims : Fin (m + 2) → ℕ) (θ : ANNParamVec m dims) :
    (annParamVecToANN m dims θ).inDim = dims 0 := by rfl

/-- Output dimension of `annParamVecToANN`. -/
@[simp]
theorem outDim_annParamVecToANN (m : ℕ) (dims : Fin (m + 2) → ℕ) (θ : ANNParamVec m dims) :
    (annParamVecToANN m dims θ).outDim = dims (Fin.last (m + 1)) := by rfl

/-- Chain of `annParamVecToANN`. -/
@[simp]
theorem chain_annParamVecToANN (m : ℕ) (dims : Fin (m + 2) → ℕ) (θ : ANNParamVec m dims) :
    (annParamVecToANN m dims θ).chain = annParamVecToANNChain m dims θ := by rfl

private lemma length_annParamVecToANNChain :
    ∀ (m : ℕ) (dims : Fin (m + 2) → ℕ) (θ : ANNParamVec m dims),
      (annParamVecToANNChain m dims θ).length = m + 1
  | 0, _, _ => rfl
  | m + 1, dims, θ =>
    (congrArg ANNChain.length (annParamVecToANNChain_succ m dims θ)).trans
      ((ANNChain.length_cons _ _).trans
        (congrArg (· + 1)
          (length_annParamVecToANNChain m (fun j ↦ dims j.succ) (fun j ↦ θ j.succ))))

private lemma dimAt_annParamVecToANNChain :
    ∀ (m : ℕ) (dims : Fin (m + 2) → ℕ) (θ : ANNParamVec m dims) (k : ℕ)
      (hk : k ≤ m + 1),
      (annParamVecToANNChain m dims θ).dimAt k = dims ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _, _, 0, _ => rfl
  | 0, _, _, 1, _ => rfl
  | 0, _, _, k + 2, hk => by omega
  | m + 1, dims, θ, 0, _ => rfl
  | m + 1, dims, θ, k + 1, hk =>
    (congrArg (fun c ↦ c.dimAt (k + 1)) (annParamVecToANNChain_succ m dims θ)).trans
      ((ANNChain.dimAt_cons_succ _ _ k).trans
        (dimAt_annParamVecToANNChain m (fun j ↦ dims j.succ) (fun j ↦ θ j.succ) k (by omega)))

/-- The network produced by `annParamVecToANN` has exact architecture `(m + 1, dims)`. -/
theorem hasANNDims_annParamVecToANN (m : ℕ) (dims : Fin (m + 2) → ℕ)
    (θ : ANNParamVec m dims) :
    HasANNDims (m + 1) (fun k ↦ if h : k < m + 2 then dims ⟨k, h⟩ else 0)
      (annParamVecToANN m dims θ) := by
  refine ⟨length_annParamVecToANNChain m dims θ, fun k hk ↦ ?_⟩
  have hlt : k < m + 2 := Nat.lt_succ_of_le hk
  rw [annParamVecToANN_def, ANN.dimAt_mk]
  dsimp only
  split_ifs
  exact dimAt_annParamVecToANNChain m dims θ k hk

/-- Scalar neural network function family `V_{\mathcal{N}}` on `EuclideanSpace ℝ (Fin d)`
generated by networks of fixed depth `L` and width profile `dims` with activation `σ`. -/
def annFunctionFamily (L : ℕ) (dims : ℕ → ℕ) (σ : ℝ → ℝ) (d : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {u | ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
    HasANNDims L dims Φ ∧ u = Φ.realizeEuclidScalar σ hin hout}

/-- Characterization of membership in `annFunctionFamily`. -/
lemma mem_annFunctionFamily_iff (L : ℕ) (dims : ℕ → ℕ) (σ : ℝ → ℝ) (d : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    u ∈ annFunctionFamily L dims σ d ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
        HasANNDims L dims Φ ∧ u = Φ.realizeEuclidScalar σ hin hout :=
  Iff.rfl

private lemma monotone_or_antitone_comp_affine {f : ℝ → ℝ}
    (hf : Monotone f ∨ Antitone f) (w₁ b₁ w₂ b₂ : ℝ) :
    Monotone (fun t : ℝ ↦ w₂ * f (w₁ * t + b₁) + b₂) ∨
      Antitone (fun t : ℝ ↦ w₂ * f (w₁ * t + b₁) + b₂) := by
  have hlin : Monotone (fun t : ℝ ↦ w₁ * t + b₁) ∨ Antitone (fun t : ℝ ↦ w₁ * t + b₁) := by
    rcases le_total 0 w₁ with hw₁ | hw₁
    · left; intro s t hst; dsimp only
      linarith [mul_le_mul_of_nonneg_left hst hw₁]
    · right; intro s t hst; dsimp only
      linarith [mul_le_mul_of_nonpos_left hst hw₁]
  have hcomp : Monotone (fun t : ℝ ↦ f (w₁ * t + b₁)) ∨
      Antitone (fun t : ℝ ↦ f (w₁ * t + b₁)) := by
    rcases hf with hfM | hfA <;> rcases hlin with hlM | hlA
    · left; exact hfM.comp hlM
    · right; exact hfM.comp_antitone hlA
    · right; exact hfA.comp_monotone hlM
    · left; exact hfA.comp hlA
  rcases le_total 0 w₂ with hw₂ | hw₂ <;> rcases hcomp with hcM | hcA
  · left; intro s t hst; dsimp only
    linarith [mul_le_mul_of_nonneg_left (hcM hst) hw₂]
  · right; intro s t hst; dsimp only
    linarith [mul_le_mul_of_nonneg_left (hcA hst) hw₂]
  · right; intro s t hst; dsimp only
    linarith [mul_le_mul_of_nonpos_left (hcM hst) hw₂]
  · left; intro s t hst; dsimp only
    linarith [mul_le_mul_of_nonpos_left (hcA hst) hw₂]

private lemma monotone_or_antitone_relu : Monotone relu ∨ Antitone relu := by
  left
  intro s t hst
  exact max_le_max hst le_rfl

private def reluSingleNeuron (w₁ : ℝ) : ANN :=
  ANN.mk 1 1
    (ANNChain.cons
      ⟨(Matrix.of fun _ _ ↦ w₁ : Matrix (Fin 1) (Fin 1) ℝ), 0⟩
      (ANNChain.single ⟨(Matrix.of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩))

private lemma reluSingleNeuron_inDim (w₁ : ℝ) : (reluSingleNeuron w₁).inDim = 1 := rfl

private lemma reluSingleNeuron_outDim (w₁ : ℝ) : (reluSingleNeuron w₁).outDim = 1 := rfl

private lemma reluSingleNeuron_mem (w₁ : ℝ) :
    (reluSingleNeuron w₁).realizeEuclidScalar relu
        (reluSingleNeuron_inDim w₁) (reluSingleNeuron_outDim w₁) ∈
      annFunctionFamily 2 (fun k ↦ if k ≤ 2 then 1 else 0) relu 1 := by
  refine ⟨reluSingleNeuron w₁, reluSingleNeuron_inDim w₁, reluSingleNeuron_outDim w₁,
    ⟨rfl, fun k hk ↦ ?_⟩, rfl⟩
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => omega

private lemma reluSingleNeuron_eval (w₁ t : ℝ) :
    (reluSingleNeuron w₁).realizeEuclidScalar relu
        (reluSingleNeuron_inDim w₁) (reluSingleNeuron_outDim w₁) (WithLp.toLp 2 fun _ ↦ t) =
      relu (w₁ * t) := by
  rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_apply]
  unfold reluSingleNeuron
  simp only [ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, multidimAct_apply, Matrix.of_apply, Pi.zero_apply,
    add_zero, one_mul]
  rfl

/-- The neural network function space `V_{\mathcal{N}}` is not linear in general: even for the
minimal 1-hidden-neuron ReLU architecture `[1, 1, 1]`, the sum of two realizations need not belong
to `V_{\mathcal{N}}`. -/
theorem exists_not_mem_annFunctionFamily_add :
    ∃ u v : EuclideanSpace ℝ (Fin 1) → ℝ,
      u ∈ annFunctionFamily 2 (fun k ↦ if k ≤ 2 then 1 else 0) relu 1 ∧
      v ∈ annFunctionFamily 2 (fun k ↦ if k ≤ 2 then 1 else 0) relu 1 ∧
      u + v ∉ annFunctionFamily 2 (fun k ↦ if k ≤ 2 then 1 else 0) relu 1 := by
  let u := (reluSingleNeuron 1).realizeEuclidScalar relu
    (reluSingleNeuron_inDim 1) (reluSingleNeuron_outDim 1)
  let v := (reluSingleNeuron (-1)).realizeEuclidScalar relu
    (reluSingleNeuron_inDim (-1)) (reluSingleNeuron_outDim (-1))
  refine ⟨u, v, reluSingleNeuron_mem 1, reluSingleNeuron_mem (-1), ?_⟩
  rintro ⟨Φ, hin, hout, harch, hEq⟩
  have h1 : Φ.dimAt 1 = 1 := harch.2 1 (by decide)
  let t0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (0 : ℝ))
  let tp : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let tm : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  have hEvalForm : ∃ w₁ b₁ w₂ b₂ : ℝ, ∀ t : ℝ,
      Φ.realizeEuclidScalar relu hin hout (WithLp.toLp 2 (fun _ ↦ t)) =
        w₂ * relu (w₁ * t + b₁) + b₂ := by
    rcases Φ with ⟨m, n, c⟩
    cases c with
    | single _ =>
      have hlen := harch.1
      rw [ANN.length_mk, ANNChain.length_single] at hlen
      omega
    | cons head tail =>
      cases tail with
      | single tailL =>
        rename_i k_mid
        have hin' : m = 1 := hin
        have hout' : n = 1 := hout
        have hk : k_mid = 1 := by
          rw [ANN.dimAt_mk, ANNChain.dimAt_cons_succ, ANNChain.dimAt_zero] at h1
          exact h1
        subst hin'; subst hout'; subst hk
        refine ⟨head.weight 0 0, head.bias 0, tailL.weight 0 0, tailL.bias 0, fun t ↦ ?_⟩
        rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_rfl, ANN.realize_mk,
          ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_apply]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, multidimAct_apply,
          AffineLayer.eval_apply]
      | cons _ tail' =>
        have hlen1 := tail'.one_le_length
        have hL := harch.1
        rw [ANN.length_mk, ANNChain.length_cons, ANNChain.length_cons] at hL
        omega
  obtain ⟨w₁, b₁, w₂, b₂, hEval⟩ := hEvalForm
  have hMono := monotone_or_antitone_comp_affine monotone_or_antitone_relu w₁ b₁ w₂ b₂
  have hvM1 : (u + v) tm = 1 := by
    dsimp only [u, v]
    rw [Pi.add_apply, reluSingleNeuron_eval, reluSingleNeuron_eval, relu_def, relu_def]
    norm_num
  have hv0 : (u + v) t0 = 0 := by
    dsimp only [u, v]
    rw [Pi.add_apply, reluSingleNeuron_eval, reluSingleNeuron_eval, relu_def]
    norm_num
  have hvP1 : (u + v) tp = 1 := by
    dsimp only [u, v]
    rw [Pi.add_apply, reluSingleNeuron_eval, reluSingleNeuron_eval, relu_def, relu_def]
    norm_num
  have hfM1 : Φ.realizeEuclidScalar relu hin hout tm = 1 := by rw [← hEq, hvM1]
  have hf0 : Φ.realizeEuclidScalar relu hin hout t0 = 0 := by rw [← hEq, hv0]
  have hfP1 : Φ.realizeEuclidScalar relu hin hout tp = 1 := by rw [← hEq, hvP1]
  rcases hMono with hInc | hDec
  · have hle := hInc (show (-1 : ℝ) ≤ 0 by norm_num)
    dsimp only at hle
    rw [← hEval (-1), ← hEval 0] at hle
    change Φ.realizeEuclidScalar relu hin hout tm ≤
      Φ.realizeEuclidScalar relu hin hout t0 at hle
    linarith [hfM1, hf0]
  · have hle := hDec (show (0 : ℝ) ≤ 1 by norm_num)
    dsimp only at hle
    rw [← hEval 0, ← hEval 1] at hle
    change Φ.realizeEuclidScalar relu hin hout tp ≤
      Φ.realizeEuclidScalar relu hin hout t0 at hle
    linarith [hfP1, hf0]

/-- Embed a `C^1` function on a bounded open domain `\Omega` into `W^{1,2}(\Omega)`. -/
noncomputable def w1pOfContDiff {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) :
    TauCeti.W1p volume Omega 2 :=
  have hmemU : MemLp u 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    _root_.ContinuousOn.memLp_restrict_of_subset_isCompact
      (hu.continuous.continuousOn (s := closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
      hOmega.isCompact_closure Omega.isOpen.measurableSet subset_closure 2
  have hgradC : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hu.continuous_fderiv one_ne_zero)
  have hmemG : MemLp (∇ u) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    _root_.ContinuousOn.memLp_restrict_of_subset_isCompact
      (hgradC.continuousOn (s := closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
      hOmega.isCompact_closure Omega.isOpen.measurableSet subset_closure 2
  TauCeti.W1p.mk (hmemU.toLp u) (hmemG.toLp (∇ u)) <|
    ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hu.contDiffOn).congr_ae
      hmemU.coeFn_toLp.symm).congr_ae_deriv
      (hmemG.coeFn_toLp.mono fun _ hx ↦ by simp [hx])

/-- The Sobolev value of `w1pOfContDiff` agrees almost everywhere on `\Omega` with `u`. -/
@[simp]
theorem value_w1pOfContDiff_ae {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) :
    (TauCeti.W1p.value (w1pOfContDiff hOmega hu) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] u := by
  have hmemU : MemLp u 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    _root_.ContinuousOn.memLp_restrict_of_subset_isCompact
      (hu.continuous.continuousOn (s := closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
      hOmega.isCompact_closure Omega.isOpen.measurableSet subset_closure 2
  rw [w1pOfContDiff, TauCeti.W1p.value_mk]
  exact hmemU.coeFn_toLp

/-- The weak gradient of `w1pOfContDiff` agrees almost everywhere on `\Omega` with `\nabla u`. -/
@[simp]
theorem gradient_w1pOfContDiff_ae {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) :
    (TauCeti.W1p.gradient (w1pOfContDiff hOmega hu) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] ∇ u := by
  have hgradC : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hu.continuous_fderiv one_ne_zero)
  have hmemG : MemLp (∇ u) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    _root_.ContinuousOn.memLp_restrict_of_subset_isCompact
      (hgradC.continuousOn (s := closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
      hOmega.isCompact_closure Omega.isOpen.measurableSet subset_closure 2
  rw [w1pOfContDiff, TauCeti.W1p.gradient_mk]
  exact hmemG.coeFn_toLp

/-- If a `C^1` function vanishes on `\partial \Omega`, then `w1pOfContDiff` belongs to
`W^{1,2}_0(\Omega)`. -/
theorem w1pOfContDiff_mem_w1p0Submodule {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u)
    (hu0 : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))), u x = 0) :
    w1pOfContDiff hOmega hu ∈ TauCeti.w1p0Submodule volume Omega 2 :=
  TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hOmega
    hu.continuous.continuousOn hu0 (value_w1pOfContDiff_ae hOmega hu)

/-- Embed a globally Lipschitz function (such as a ReLU neural network) on a bounded open
domain `\Omega` into `W^{1,2}(\Omega)`. -/
noncomputable def w1pOfLipschitz {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LipschitzWith K u) :
    TauCeti.W1p volume Omega 2 :=
  have hfin : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (MeasureTheory.measure_mono
        (subset_closure : (Omega : Set (EuclideanSpace ℝ (Fin d))) ⊆ closure _)).trans_lt
        hOmega.isCompact_closure.measure_lt_top⟩
  have hmemU : MemLp u 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    _root_.ContinuousOn.memLp_restrict_of_subset_isCompact
      (hu.continuous.continuousOn (s := closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
      hOmega.isCompact_closure Omega.isOpen.measurableSet subset_closure 2
  have hdual : MemLp (fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ u x)) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    MemLp.of_bound
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ u)).aestronglyMeasurable (K : ℝ)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [LinearIsometryEquiv.norm_map]
        exact norm_fderiv_le_of_lipschitz ℝ hu)
  have hweak : TauCeti.HasWeakFDerivOn volume Omega u (fderiv ℝ u) :=
    _root_.LocallyLipschitzOn.hasWeakFDerivOn_fderiv
      (hu.locallyLipschitz.locallyLipschitzOn (s := (Omega : Set (EuclideanSpace ℝ (Fin d)))))
  TauCeti.W1p.mk (hmemU.toLp u) (hdual.toLp _) <|
    ((hweak.congr_ae hmemU.coeFn_toLp.symm).congr_ae_deriv
      (hdual.coeFn_toLp.mono fun x hx ↦ by
        ext w
        simp [hx]))

/-- The Sobolev value of `w1pOfLipschitz` agrees almost everywhere on `\Omega` with `u`. -/
@[simp]
theorem value_w1pOfLipschitz_ae {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LipschitzWith K u) :
    (TauCeti.W1p.value (w1pOfLipschitz hOmega hu) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] u := by
  have hmemU : MemLp u 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    _root_.ContinuousOn.memLp_restrict_of_subset_isCompact
      (hu.continuous.continuousOn (s := closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
      hOmega.isCompact_closure Omega.isOpen.measurableSet subset_closure 2
  rw [w1pOfLipschitz, TauCeti.W1p.value_mk]
  exact hmemU.coeFn_toLp

/-- Embed a function `u` Lipschitz on `closure \Omega` into `W^{1,2}(\Omega)`. -/
noncomputable def w1pOfLipschitzOn {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LipschitzOnWith K u (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.W1p volume Omega 2 :=
  w1pOfLipschitz hOmega hu.extend_real.choose_spec.1

/-- The Sobolev value of `w1pOfLipschitzOn` agrees almost everywhere on `\Omega` with `u`. -/
@[simp]
theorem value_w1pOfLipschitzOn_ae {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LipschitzOnWith K u (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    (TauCeti.W1p.value (w1pOfLipschitzOn hOmega hu) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] u := by
  have hval := value_w1pOfLipschitz_ae hOmega hu.extend_real.choose_spec.1
  filter_upwards [hval, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxO
  exact hx.trans (hu.extend_real.choose_spec.2 (subset_closure hxO)).symm

/-- Canonical uniqueness of `w1pOfLipschitzOn`: any two Lipschitz witnesses for the same function
`u` yield the exact same element of `W^{1,2}(\Omega)`. -/
theorem w1pOfLipschitzOn_eq_of_lipschitzOnWith {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K₁ K₂ : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : LipschitzOnWith K₁ u (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (hu₂ : LipschitzOnWith K₂ u (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    w1pOfLipschitzOn hOmega hu₁ = w1pOfLipschitzOn hOmega hu₂ :=
  TauCeti.W1p.ext_value <| Lp.ext <|
    (value_w1pOfLipschitzOn_ae hOmega hu₁).trans (value_w1pOfLipschitzOn_ae hOmega hu₂).symm

/-- If `u` is Lipschitz on `closure \Omega` and vanishes on `\partial \Omega`, then
`w1pOfLipschitzOn hOmega hu` belongs to `W^{1,2}_0(\Omega)`. -/
theorem w1pOfLipschitzOn_mem_w1p0Submodule {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LipschitzOnWith K u (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (hu0 : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))), u x = 0) :
    w1pOfLipschitzOn hOmega hu ∈ TauCeti.w1p0Submodule volume Omega 2 :=
  TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hOmega hu.continuousOn hu0
    (value_w1pOfLipschitzOn_ae hOmega hu)

private lemma lipschitzWith_castVec {m n : ℕ} (h : m = n) : LipschitzWith 1 (castVec h) := by
  subst h; exact LipschitzWith.id

private lemma lipschitzWith_multidimAct {a : ℝ → ℝ} {K : ℝ≥0} (ha : LipschitzWith K a) (d : ℕ) :
    LipschitzWith K (multidimAct a (d := d)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_pi_le_iff (by positivity)]
  intro i
  exact (ha.dist_le_mul (x i) (y i)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) K.coe_nonneg)

private lemma exists_lipschitzWith_affineLayer {m n : ℕ} (L : AffineLayer m n) :
    ∃ K : ℝ≥0, LipschitzWith K L.eval := by
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.mulVecLin L.weight
  let C : ℝ≥0 := ‖T.toContinuousLinearMap‖₊
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hsub : L.eval x - L.eval y = T (x - y) := by
    ext i
    rw [Pi.sub_apply, AffineLayer.eval_apply, AffineLayer.eval_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  calc dist (L.eval x) (L.eval y)
      = ‖L.eval x - L.eval y‖ := dist_eq_norm _ _
    _ = ‖T.toContinuousLinearMap (x - y)‖ := by rw [hsub]; rfl
    _ ≤ ‖T.toContinuousLinearMap‖ * ‖x - y‖ := T.toContinuousLinearMap.le_opNorm _
    _ = (C : ℝ) * dist x y := by rw [dist_eq_norm]; rfl

private lemma exists_lipschitzWith_annChain :
    ∀ {m n : ℕ} (c : ANNChain m n) {K : ℝ≥0} {σ : ℝ → ℝ},
      LipschitzWith K σ → ∃ C : ℝ≥0, LipschitzWith C (c.realize σ)
  | _, _, ANNChain.single L, _, _, _ => exists_lipschitzWith_affineLayer L
  | _, _, ANNChain.cons head tail, K, σ, hσ => by
    obtain ⟨C₁, hC₁⟩ := exists_lipschitzWith_affineLayer head
    obtain ⟨C₂, hC₂⟩ := exists_lipschitzWith_annChain tail hσ
    exact ⟨C₂ * (K * C₁), hC₂.comp ((lipschitzWith_multidimAct hσ _).comp hC₁)⟩

/-- Every neural network realization with a globally Lipschitz activation (such as `relu`) is
globally Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_lipschitzWith_ann_realizeEuclidScalar (Φ : ANN) {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ∃ C : ℝ≥0, LipschitzWith C (Φ.realizeEuclidScalar σ hin hout) := by
  obtain ⟨C, hC⟩ := exists_lipschitzWith_annChain Φ.chain hσ
  have hEval0 : LipschitzWith (1 : ℝ≥0) (fun x : Fin 1 → ℝ ↦ x 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using dist_le_pi_dist x y 0
  have hOfLp : LipschitzWith (1 : ℝ≥0)
      (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff (by positivity)]
      intro i
      simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i
  refine ⟨1 * (1 * (C * (1 * 1))), ?_⟩
  exact hEval0.comp ((lipschitzWith_castVec hout.symm).comp
    (hC.comp ((lipschitzWith_castVec hin).comp hOfLp)))

/-- Sobolev realization subset `V_{\mathcal{N}} \subset H^1(\Omega)`: all `W^{1,2}(\Omega)`
functions represented almost everywhere by a network realization in `annFunctionFamily`. -/
def annSobolevFamily {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (L : ℕ) (dims : ℕ → ℕ) (σ : ℝ → ℝ) : Set (TauCeti.W1p volume Omega 2) :=
  {v | ∃ u ∈ annFunctionFamily L dims σ d,
    (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] u}

/-- Characterization of membership in `annSobolevFamily`. -/
lemma mem_annSobolevFamily_iff {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (L : ℕ) (dims : ℕ → ℕ) (σ : ℝ → ℝ) (v : TauCeti.W1p volume Omega 2) :
    v ∈ annSobolevFamily Omega L dims σ ↔
      ∃ u ∈ annFunctionFamily L dims σ d,
        (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] u :=
  Iff.rfl

/-- Smooth (`C^1`) networks with architecture `(L, dims)` embed into `annSobolevFamily`. -/
theorem w1pOfContDiff_mem_annSobolevFamily {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {L : ℕ} {dims : ℕ → ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {Φ : ANN} (hΦ : HasANNDims L dims Φ) (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    w1pOfContDiff hOmega (Φ.contDiff_realizeEuclidScalar hσ hin hout) ∈
      annSobolevFamily Omega L dims σ :=
  ⟨Φ.realizeEuclidScalar σ hin hout, ⟨Φ, hin, hout, hΦ, rfl⟩,
    value_w1pOfContDiff_ae hOmega (Φ.contDiff_realizeEuclidScalar hσ hin hout)⟩

/-- Residual block `\mathrm{bl}_k(z) = \sigma((W_{2k} \sigma(W_{1k} z + b_{1k}) + b_{2k}) + z)`
of width `width` (Section 3). -/
@[ext]
structure ResidualBlock (width : ℕ) where
  /-- Inner affine transformation `W_{1k} z + b_{1k}`. -/
  layer1 : AffineLayer width width
  /-- Outer affine transformation `W_{2k} (\cdot) + b_{2k}`. -/
  layer2 : AffineLayer width width

namespace ResidualBlock

/-- Total scalar parameter count of a residual block. -/
def paramCount {width : ℕ} (B : ResidualBlock width) : ℕ :=
  B.layer1.paramCount + B.layer2.paramCount

/-- Definitional expansion of `ResidualBlock.paramCount`. -/
lemma paramCount_def {width : ℕ} (B : ResidualBlock width) :
    B.paramCount = B.layer1.paramCount + B.layer2.paramCount := by rfl

/-- Residual block evaluation `\sigma((W_2 \sigma(W_1 z + b_1) + b_2) + z)`. -/
def eval {width : ℕ} (B : ResidualBlock width) (σ : ℝ → ℝ) (z : Fin width → ℝ) :
    Fin width → ℝ :=
  multidimAct σ (B.layer2.eval (multidimAct σ (B.layer1.eval z)) + z)

/-- Definitional expansion of `ResidualBlock.eval`. -/
lemma eval_def {width : ℕ} (B : ResidualBlock width) (σ : ℝ → ℝ) (z : Fin width → ℝ) :
    B.eval σ z =
      multidimAct σ (B.layer2.eval (multidimAct σ (B.layer1.eval z)) + z) := by rfl

/-- If `σ` is `ContDiff ℝ k`, then `B.eval σ` is `ContDiff ℝ k`. -/
theorem contDiff_eval {width : ℕ} (B : ResidualBlock width) {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) : ContDiff ℝ k (B.eval σ) :=
  (contDiff_multidimAct hσ).comp
    ((B.layer2.contDiff_eval.comp ((contDiff_multidimAct hσ).comp B.layer1.contDiff_eval)).add
      contDiff_id)

end ResidualBlock

/-- Residual neural network `C_o \circ \mathrm{bl}_m \circ \cdots \circ \mathrm{bl}_1 \circ
\sigma \circ C_i` used in the numerical experiments of Section 3. -/
@[ext]
structure ResidualNet (inDim width outDim : ℕ) where
  /-- Input affine lifting layer `C_i : \R^{inDim} \to \R^{width}`. -/
  inputLayer : AffineLayer inDim width
  /-- Sequence of residual blocks `\mathrm{bl}_1, \dots, \mathrm{bl}_m`. -/
  blocks : List (ResidualBlock width)
  /-- Output affine projection layer `C_o : \R^{width} \to \R^{outDim}`. -/
  outputLayer : AffineLayer width outDim

namespace ResidualNet

/-- Total scalar parameter count of a `ResidualNet`. -/
def paramCount {inDim width outDim : ℕ} (R : ResidualNet inDim width outDim) : ℕ :=
  R.inputLayer.paramCount + (R.blocks.map ResidualBlock.paramCount).sum + R.outputLayer.paramCount

/-- Definitional expansion of `ResidualNet.paramCount`. -/
lemma paramCount_def {inDim width outDim : ℕ} (R : ResidualNet inDim width outDim) :
    R.paramCount =
      R.inputLayer.paramCount + (R.blocks.map ResidualBlock.paramCount).sum +
        R.outputLayer.paramCount := by
  rfl

/-- Coordinatewise evaluation of the residual block stack `bl_m \circ \cdots \circ bl_1`. -/
def evalBlocks {width : ℕ} (blocks : List (ResidualBlock width)) (σ : ℝ → ℝ)
    (z : Fin width → ℝ) : Fin width → ℝ :=
  blocks.foldl (fun x B ↦ B.eval σ x) z

/-- Coordinate realization of a `ResidualNet` from `\R^{inDim}` to `\R^{outDim}`. -/
def realize {inDim width outDim : ℕ} (R : ResidualNet inDim width outDim) (σ : ℝ → ℝ)
    (x : Fin inDim → ℝ) : Fin outDim → ℝ :=
  R.outputLayer.eval (evalBlocks R.blocks σ (multidimAct σ (R.inputLayer.eval x)))

/-- Euclidean scalar realization `\R^{inDim} \to \R` (selecting component `0` when `outDim = 1`). -/
def realizeEuclidScalar {inDim width : ℕ} (R : ResidualNet inDim width 1) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin inDim)) : ℝ :=
  R.realize σ x.ofLp 0

/-- Definitional expansion of `ResidualNet.realizeEuclidScalar`. -/
lemma realizeEuclidScalar_def {inDim width : ℕ} (R : ResidualNet inDim width 1) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin inDim)) :
    R.realizeEuclidScalar σ x =
      R.outputLayer.eval
        (evalBlocks R.blocks σ (multidimAct σ (R.inputLayer.eval x.ofLp))) 0 := by
  rfl

private lemma contDiff_evalBlocks {width : ℕ} (blocks : List (ResidualBlock width))
    {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) :
    ContDiff ℝ k (evalBlocks blocks σ) := by
  induction blocks using List.reverseRecOn with
  | nil => exact contDiff_id
  | append_singleton bs b ih =>
    have hcomp : evalBlocks (bs ++ [b]) σ = b.eval σ ∘ evalBlocks bs σ := by
      ext z i
      simp [evalBlocks]
    rw [hcomp]
    exact (b.contDiff_eval hσ).comp ih

/-- Smoothness of `ResidualNet.realizeEuclidScalar` when `σ` is `ContDiff ℝ k`. -/
theorem contDiff_realizeEuclidScalar {inDim width : ℕ} (R : ResidualNet inDim width 1)
    {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) :
    ContDiff ℝ k (R.realizeEuclidScalar σ) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    ((R.outputLayer.contDiff_eval.comp
      ((contDiff_evalBlocks R.blocks hσ).comp
        ((contDiff_multidimAct hσ).comp R.inputLayer.contDiff_eval))).comp
      (PiLp.contDiff_ofLp (p := 2)))

/-- Every `Real.tanh`-activated `ResidualNet` scalar realization is `C^\infty`. -/
theorem contDiff_realizeEuclidScalar_tanh {inDim width : ℕ} (R : ResidualNet inDim width 1)
    {k : WithTop ℕ∞} : ContDiff ℝ k (R.realizeEuclidScalar Real.tanh) :=
  R.contDiff_realizeEuclidScalar contDiff_tanh

end ResidualNet

end NeuralNetworkSpaces

/-! ### Abstract Deep Ritz Minimization on Neural Network Spaces (Section 1.3) -/

section AbstractDeepRitz

/-- Abstract Deep Ritz minimizer of `\E` over a neural network Sobolev subset
`V \subset W^{1,2}(\Omega)`. -/
def IsAbstractDeepRitzMinimizer {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (V : Set (TauCeti.W1p volume Omega 2)) (vStar : TauCeti.W1p volume Omega 2) : Prop :=
  vStar ∈ V ∧ IsMinOn (dirichletEnergy f) V vStar

/-- Characterization of `IsAbstractDeepRitzMinimizer`. -/
lemma isAbstractDeepRitzMinimizer_iff {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (V : Set (TauCeti.W1p volume Omega 2)) (vStar : TauCeti.W1p volume Omega 2) :
    IsAbstractDeepRitzMinimizer f V vStar ↔ vStar ∈ V ∧ IsMinOn (dirichletEnergy f) V vStar :=
  Iff.rfl

/-- Energy optimality of an abstract Deep Ritz minimizer against every element `v \in V`. -/
theorem dirichletEnergy_le_of_isAbstractDeepRitzMinimizer {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {V : Set (TauCeti.W1p volume Omega 2)} {vStar v : TauCeti.W1p volume Omega 2}
    (hmin : IsAbstractDeepRitzMinimizer f V vStar) (hv : v ∈ V) :
    dirichletEnergy f vStar ≤ dirichletEnergy f v :=
  hmin.2 hv

end AbstractDeepRitz

end Papers.arxiv_2409_08362
