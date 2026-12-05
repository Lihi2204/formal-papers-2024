module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, Gaute T. Einevoll, "A rank
   decomposition for the topological classification of neural representations", arXiv:2404.19710
   (v1), https://arxiv.org/abs/2404.19710. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Basic

/-!
# Polytope and Rank Decompositions of Feedforward ReLU Neural Networks

This module formalizes the mathematical framework of feedforward ReLU neural networks, their
layerwise and global polytope decompositions, their piecewise-affine expansion formulas, their
local rank and rank decompositions, and the discretized sphere benchmark function from Section 2.1
and Section 4 of Beshkov and Einevoll (arXiv:2404.19710v1).

Given an input space $\mathbb{R}^m$ containing a dataset or manifold $\mathcal{M} \subseteq
\mathbb{R}^m$ and a multi-layer feedforward ReLU network
$\Phi^K = T_K \circ T_{K-1} \circ \dots \circ T_1$ with single-layer maps
$T_i(x) = \max\{0, W_i x + b_i\}$ built from canonical `NeuralNetwork.AffineLayer` weights/biases
and `NeuralNetwork.relu`, we formalize:

1. **ReLU layer evaluation and multi-layer networks**: single-layer ReLU evaluation
   `reluLayerEval` ($T_i(x) = \mathrm{multidimAct}\,\mathrm{relu}\,(L_i.\mathrm{eval}\,x)$),
   multi-layer compositions $\Phi^K$ (`ReluNetwork`), continuity, and neural representations
   $\Phi^K(\mathcal{M})$.
2. **Activation indicators, codewords, and polytope decompositions**: the binary step indicator
   $S(x) = \mathbf{1}_{x > 0}$, boolean codewords $J \in \{0, 1\}^{n_K}$, the codeword size
   $\|J\|_0$, the layer-$K$ codeword regions $C_J^K = \{x \in \mathcal{M} \mid S(\Phi^K(x)) = J\}$,
   the global codeword regions $C_J$, and the partition identities
   $\mathcal{M} = \bigsqcup_J C_J^K = \bigsqcup_J C_J$.
3. **Diagonal activation matrices and piecewise-affine expansion**: the diagonal matrix
   $Q_J = \mathrm{diag}(J)$, its idempotence, symmetry, and exact rank $\mathrm{rank}(Q_J) =
   \|J\|_0$, the single-layer substitution $T_k(y) = Q_{J_k}(W_k y + b_k)$, and the recursive and
   explicit left-product expansion
   $$\Phi^K(x) = \left(\prod_{k=1}^K Q_{J_k} W_k\right) x +
     \sum_{i=1}^K \left(\prod_{j=i+1}^K Q_{J_j} W_j\right) Q_{J_i} b_i.$$
4. **Local rank, rank decomposition, and codeword-size bounds**: the local rank
   $\mathrm{rank}(\Phi^K(x)) = \mathrm{rank}\left(\prod_{k=1}^K Q_{J_k} W_k\right)$, layerwise
   monotonicity, the codeword-size upper bound $\mathrm{rank}(\Phi^K(x)) \le \|J_K(x)\|_0$, the
   rank regions $\Omega_n^K = \{x \in \mathcal{M} \mid \mathrm{rank}(\Phi^K(x)) = n\}$, the rank
   decomposition partition $\mathcal{M} = \bigsqcup_{n=0}^m \Omega_n^K$, and the sphere regression
   benchmark $f(x) = \sum_{i=1}^d x_i^2$ with its $n$-bin percentile discretization $f_n$.

## Main declarations

* `Papers.arxiv_2404_19710.reluLayerEval`: single-layer feedforward ReLU evaluation
  $T_i(x) = \max\{0, W_i x + b_i\}$ on a canonical `NeuralNetwork.AffineLayer`.
* `Papers.arxiv_2404_19710.ReluNetwork`: a multi-layer feedforward ReLU network
  $\Phi^K = T_K \circ \dots \circ T_1$ built from `NeuralNetwork.AffineLayer` layers, with
  evaluation `ReluNetwork.eval` and image `ReluNetwork.neuralRepresentation`.
* `Papers.arxiv_2404_19710.activationStep`, `Papers.arxiv_2404_19710.vecActivationStep`,
  `Papers.arxiv_2404_19710.activationCodeword`, `Papers.arxiv_2404_19710.codewordToReal`,
  `Papers.arxiv_2404_19710.codewordSize`: activation indicators, binary codewords, and codeword
  L0 norm $\|J\|_0$.
* `Papers.arxiv_2404_19710.ReluNetwork.codewordRegion`,
  `Papers.arxiv_2404_19710.ReluNetwork.globalCodewordRegion`: layerwise polytope regions $C_J^K$
  and global polytope regions $C_J$, with partition theorems `iUnion_codewordRegion` and
  `iUnion_globalCodewordRegion`.
* `Papers.arxiv_2404_19710.diagCodeword`, `Papers.arxiv_2404_19710.rank_diagCodeword`:
  diagonal activation matrix $Q_J = \mathrm{diag}(J)$ and the identity
  $\mathrm{rank}(Q_J) = \|J\|_0$.
* `Papers.arxiv_2404_19710.ReluNetwork.linearMatrixOfCodeword`,
  `Papers.arxiv_2404_19710.ReluNetwork.offsetOfCodeword`,
  `Papers.arxiv_2404_19710.ReluNetwork.eval_eq_affine_of_globalCodeword`,
  `Papers.arxiv_2404_19710.eval_ofUniformLayers_eq_leftMatrixProd_add_sum`: recursive and explicit
  indexed product-and-sum piecewise-affine expansion of $\Phi^K(x)$.
* `Papers.arxiv_2404_19710.ReluNetwork.localRank`,
  `Papers.arxiv_2404_19710.ReluNetwork.localRank_snoc_le_codewordSize`,
  `Papers.arxiv_2404_19710.ReluNetwork.rankRegion`,
  `Papers.arxiv_2404_19710.ReluNetwork.biUnion_rankRegion`: local rank, codeword-size bound, rank
  regions $\Omega_n^K$, and the rank decomposition $\mathcal{M} = \bigsqcup_{n=0}^m \Omega_n^K$.
* `Papers.arxiv_2404_19710.sphereFunction`, `Papers.arxiv_2404_19710.discretizedFunction`:
  the $d$-dimensional sphere function and its $n$-percentile discretization $f_n(x) = k / n$.

## Source correspondence

* Section 2.1, Equation (1) (lines 93–102): `reluLayerEval`, `ReluNetwork`, `ReluNetwork.eval`,
  `ReluNetwork.neuralRepresentation` (reusing `NeuralNetwork.relu`, `NeuralNetwork.multidimAct`,
  and `NeuralNetwork.AffineLayer`).
* Section 2.1, Equation (2) (lines 103–114): `activationStep`, `vecActivationStep`,
  `activationCodeword`, `codewordSize`, `ReluNetwork.codewordRegion`,
  `ReluNetwork.iUnion_codewordRegion`, `ReluNetwork.GlobalCodeword`,
  `ReluNetwork.globalCodewordRegion`, `ReluNetwork.iUnion_globalCodewordRegion`.
* Section 2.1, Equation (3) (lines 113–121): `diagCodeword`, `rank_diagCodeword`,
  `reluLayerEval_eq_diagCodeword_mulVec`, `ReluNetwork.linearMatrixOfCodeword`,
  `ReluNetwork.offsetOfCodeword`, `ReluNetwork.eval_eq_affine_of_globalCodeword`,
  `eval_ofUniformLayers_eq_leftMatrixProd_add_sum`.
* Section 2.1, Equation (4) (lines 122–129): `ReluNetwork.localMatrix`, `ReluNetwork.localOffset`,
  `ReluNetwork.localRank`, `ReluNetwork.rankRegion`, `ReluNetwork.biUnion_rankRegion`,
  `ReluNetwork.rankRegion_eq_biUnion_globalCodewordRegion`.
* Section 4 (lines 282–285): `ReluNetwork.localRank_snoc_le_codewordSize`,
  `ReluNetwork.localRank_lt_of_codewordSize_lt`, `sphereFunction`, `discretizedFunction`,
  `discretizedFunction_eq_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19710

open Matrix BigOperators NeuralNetwork

/-! ### 1. ReLU Activation Bridge and Single Feedforward ReLU Layer Evaluation -/

@[simp] theorem relu_pos_iff {t : ℝ} : 0 < relu t ↔ 0 < t := by
  rw [relu_def, lt_max_iff]; simp

@[simp] theorem relu_eq_zero_iff {t : ℝ} : relu t = 0 ↔ t ≤ 0 := by
  rw [relu_def, max_eq_right_iff]

@[simp] theorem relu_idem (t : ℝ) : relu (relu t) = relu t :=
  relu_eq_self_of_nonneg (relu_nonneg t)

@[simp] theorem multidimAct_relu_zero (n : ℕ) :
    multidimAct relu (0 : Fin n → ℝ) = 0 := by ext i; simp

@[simp] theorem multidimAct_relu_idem {n : ℕ} (v : Fin n → ℝ) :
    multidimAct relu (multidimAct relu v) = multidimAct relu v := by
  ext i; simp

/-- Evaluation $T_i(x) = \max\{0, W_i x + b_i\}$ of a single feedforward ReLU layer built from a
canonical `NeuralNetwork.AffineLayer`. -/
def reluLayerEval {nIn nOut : ℕ} (L : AffineLayer nIn nOut) (x : Fin nIn → ℝ) : Fin nOut → ℝ :=
  multidimAct relu (L.eval x)

theorem reluLayerEval_def {nIn nOut : ℕ} (L : AffineLayer nIn nOut) (x : Fin nIn → ℝ) :
    reluLayerEval L x = multidimAct relu (L.eval x) := by rfl

@[simp] theorem reluLayerEval_apply {nIn nOut : ℕ} (L : AffineLayer nIn nOut)
    (x : Fin nIn → ℝ) (i : Fin nOut) :
    reluLayerEval L x i = relu (L.weight.mulVec x i + L.bias i) := by rfl

theorem reluLayerEval_apply_max {nIn nOut : ℕ} (L : AffineLayer nIn nOut)
    (x : Fin nIn → ℝ) (i : Fin nOut) :
    reluLayerEval L x i = max 0 (L.weight.mulVec x i + L.bias i) := by exact max_comm _ _

theorem reluLayerEval_nonneg {nIn nOut : ℕ} (L : AffineLayer nIn nOut)
    (x : Fin nIn → ℝ) (i : Fin nOut) : 0 ≤ reluLayerEval L x i := by
  exact relu_nonneg (L.eval x i)

theorem continuous_reluLayerEval {nIn nOut : ℕ} (L : AffineLayer nIn nOut) :
    Continuous (reluLayerEval L) := by
  exact (continuous_multidimAct continuous_relu).comp L.continuous_eval

/-! ### 2. Multi-Layer Feedforward ReLU Network and Neural Representation -/

/-- A multi-layer feedforward ReLU neural network $\Phi^K = T_K \circ T_{K-1} \circ \dots \circ T_1$
mapping $\mathbb{R}^m \to \mathbb{R}^{n_K}$, constructed inductively by appending
`NeuralNetwork.AffineLayer` layers with coordinatewise `NeuralNetwork.relu`. -/
inductive ReluNetwork : ℕ → ℕ → Type where
  | nil (m : ℕ) : ReluNetwork m m
  | snoc {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
      (layer : AffineLayer nPrev nOut) : ReluNetwork m nOut

namespace ReluNetwork

/-- A single-layer ReLU network $\Phi^1 = T_1$ built from one `NeuralNetwork.AffineLayer`. -/
def ofLayer {m n₁ : ℕ} (L : AffineLayer m n₁) : ReluNetwork m n₁ := (ReluNetwork.nil m).snoc L
theorem ofLayer_def {m n₁ : ℕ} (L : AffineLayer m n₁) :
    ofLayer L = (ReluNetwork.nil m).snoc L := by rfl

/-- Number of layers $K$ in a feedforward ReLU network $\Phi^K$. -/
def depth {m nOut : ℕ} : ReluNetwork m nOut → ℕ
  | nil _ => 0
  | snoc net _ => net.depth + 1
@[simp] theorem depth_nil (m : ℕ) : (nil m).depth = 0 := by rfl
@[simp] theorem depth_snoc {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
    (layer : AffineLayer nPrev nOut) : (net.snoc layer).depth = net.depth + 1 := by rfl
@[simp] theorem depth_ofLayer {m n₁ : ℕ} (L : AffineLayer m n₁) : (ofLayer L).depth = 1 := by rfl

/-- Evaluation map $\Phi^K : \mathbb{R}^m \to \mathbb{R}^{n_K}$ of a multi-layer ReLU network. -/
def eval {m nOut : ℕ} : ReluNetwork m nOut → (Fin m → ℝ) → (Fin nOut → ℝ)
  | nil _, x => x
  | snoc net layer, x => reluLayerEval layer (net.eval x)
@[simp] theorem eval_nil (m : ℕ) (x : Fin m → ℝ) : (nil m).eval x = x := by rfl
@[simp] theorem eval_snoc {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
    (layer : AffineLayer nPrev nOut) (x : Fin m → ℝ) :
    (net.snoc layer).eval x = reluLayerEval layer (net.eval x) := by rfl
@[simp] theorem eval_ofLayer {m n₁ : ℕ} (L : AffineLayer m n₁) (x : Fin m → ℝ) :
    (ofLayer L).eval x = reluLayerEval L x := by rfl
theorem eval_nonneg_of_snoc {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
    (layer : AffineLayer nPrev nOut) (x : Fin m → ℝ) (i : Fin nOut) :
    0 ≤ (net.snoc layer).eval x i := by exact reluLayerEval_nonneg layer (net.eval x) i

theorem continuous_eval {m nOut : ℕ} (net : ReluNetwork m nOut) : Continuous net.eval := by
  induction net with
  | nil => exact continuous_id
  | snoc _ layer ih => exact (continuous_reluLayerEval layer).comp ih

/-- The neural representation $\Phi^K(\mathcal{M}) \subseteq \mathbb{R}^{n_K}$ of an input space or
embedded manifold $\mathcal{M} \subseteq \mathbb{R}^m$ at the output of the network $\Phi^K$. -/
def neuralRepresentation {m nOut : ℕ} (net : ReluNetwork m nOut)
    (M : Set (Fin m → ℝ)) : Set (Fin nOut → ℝ) := net.eval '' M
theorem neuralRepresentation_def {m nOut : ℕ} (net : ReluNetwork m nOut)
    (M : Set (Fin m → ℝ)) : net.neuralRepresentation M = net.eval '' M := by rfl
@[simp] theorem mem_neuralRepresentation_iff {m nOut : ℕ} (net : ReluNetwork m nOut)
    (M : Set (Fin m → ℝ)) (y : Fin nOut → ℝ) :
    y ∈ net.neuralRepresentation M ↔ ∃ x ∈ M, net.eval x = y := by exact Iff.rfl
@[simp] theorem neuralRepresentation_nil (m : ℕ) (M : Set (Fin m → ℝ)) :
    (nil m).neuralRepresentation M = M := by exact Set.image_id M
@[simp] theorem neuralRepresentation_snoc {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
    (layer : AffineLayer nPrev nOut) (M : Set (Fin m → ℝ)) :
    (net.snoc layer).neuralRepresentation M =
      reluLayerEval layer '' (net.neuralRepresentation M) := by
  ext y; simp [neuralRepresentation, Set.mem_image]

end ReluNetwork

/-! ### 3. Activation Indicators, Codewords, and Polytope Decompositions -/

/-- Scalar activation step function $S(t) = 1$ if $t > 0$ and $0$ if $t \le 0$. -/
noncomputable def activationStep (t : ℝ) : ℝ := if 0 < t then 1 else 0
theorem activationStep_def (t : ℝ) : activationStep t = if 0 < t then 1 else 0 := by rfl
@[simp] theorem activationStep_of_pos {t : ℝ} (ht : 0 < t) : activationStep t = 1 := by
  rw [activationStep_def]; split_ifs; rfl
@[simp] theorem activationStep_of_nonpos {t : ℝ} (ht : t ≤ 0) : activationStep t = 0 := by
  rw [activationStep_def]; split_ifs with h
  · exact False.elim (not_lt_of_ge ht h)
  · rfl
theorem activationStep_zero : activationStep 0 = 0 := activationStep_of_nonpos le_rfl
theorem activationStep_nonneg (t : ℝ) : 0 ≤ activationStep t := by
  unfold activationStep; split_ifs <;> norm_num
@[simp] theorem activationStep_idem_mul (t : ℝ) :
    activationStep t * activationStep t = activationStep t := by
  unfold activationStep; split_ifs <;> ring
@[simp] theorem activationStep_relu (t : ℝ) : activationStep (relu t) = activationStep t := by
  simp [activationStep]

/-- Multiplicative identity $S(t) \cdot t = \mathrm{ReLU}(t)$ replacing ReLU by multiplication with
the activation indicator. -/
@[simp] theorem activationStep_mul_self (t : ℝ) : activationStep t * t = relu t := by
  by_cases ht : 0 < t
  · rw [activationStep_of_pos ht, one_mul, relu_eq_self_of_nonneg (le_of_lt ht)]
  · have hle : t ≤ 0 := le_of_not_gt ht
    rw [activationStep_of_nonpos hle, zero_mul, relu_eq_zero_of_nonpos hle]

/-- Vector activation step function $S : \mathbb{R}^n \to \mathbb{R}^n$ applied coordinatewise. -/
noncomputable def vecActivationStep {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ activationStep (v i)
theorem vecActivationStep_def {n : ℕ} (v : Fin n → ℝ) :
    vecActivationStep v = fun i ↦ activationStep (v i) := by rfl
@[simp] theorem vecActivationStep_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    vecActivationStep v i = activationStep (v i) := by rfl
@[simp] theorem vecActivationStep_multidimAct_relu {n : ℕ} (v : Fin n → ℝ) :
    vecActivationStep (multidimAct relu v) = vecActivationStep v := by ext i; simp

/-- Boolean activation bit $\mathbf{1}_{t > 0} \in \mathrm{Bool}$. -/
noncomputable def activationBit (t : ℝ) : Bool := decide (0 < t)
theorem activationBit_def (t : ℝ) : activationBit t = decide (0 < t) := by rfl
@[simp] theorem activationBit_eq_true_iff {t : ℝ} : activationBit t = true ↔ 0 < t := by
  exact decide_eq_true_iff
@[simp] theorem activationBit_eq_false_iff {t : ℝ} : activationBit t = false ↔ t ≤ 0 := by
  rw [activationBit_def, decide_eq_false_iff_not, not_lt]
@[simp] theorem activationBit_relu (t : ℝ) : activationBit (relu t) = activationBit t := by
  simp [activationBit]

/-- Binary activation codeword $J(v) \in \{0, 1\}^n$ recording the active coordinates $v_i > 0$. -/
noncomputable def activationCodeword {n : ℕ} (v : Fin n → ℝ) : Fin n → Bool :=
  fun i ↦ activationBit (v i)
theorem activationCodeword_def {n : ℕ} (v : Fin n → ℝ) :
    activationCodeword v = fun i ↦ activationBit (v i) := by rfl
@[simp] theorem activationCodeword_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    activationCodeword v i = activationBit (v i) := by rfl
@[simp] theorem activationCodeword_multidimAct_relu {n : ℕ} (v : Fin n → ℝ) :
    activationCodeword (multidimAct relu v) = activationCodeword v := by ext i; simp

/-- Embedding of a binary codeword $J : \mathrm{Fin}\, n \to \mathrm{Bool}$ into $\{0, 1\}^n
\subseteq \mathbb{R}^n$. -/
def codewordToReal {n : ℕ} (J : Fin n → Bool) : Fin n → ℝ := fun i ↦ if J i then 1 else 0
theorem codewordToReal_def {n : ℕ} (J : Fin n → Bool) :
    codewordToReal J = fun i ↦ if J i then 1 else 0 := by rfl
@[simp] theorem codewordToReal_apply {n : ℕ} (J : Fin n → Bool) (i : Fin n) :
    codewordToReal J i = if J i then 1 else 0 := by rfl
theorem codewordToReal_mul_self {n : ℕ} (J : Fin n → Bool) (i : Fin n) :
    codewordToReal J i * codewordToReal J i = codewordToReal J i := by
  simp only [codewordToReal_apply]; split_ifs <;> ring
@[simp] theorem codewordToReal_activationCodeword {n : ℕ} (v : Fin n → ℝ) :
    codewordToReal (activationCodeword v) = vecActivationStep v := by
  ext i; simp [codewordToReal, activationCodeword, activationBit, activationStep]

theorem codewordToReal_injective (n : ℕ) : Function.Injective (@codewordToReal n) := by
  intro J₁ J₂ h; ext i
  have hi : (if J₁ i then (1 : ℝ) else 0) = if J₂ i then (1 : ℝ) else 0 := congr_fun h i
  cases h₁ : J₁ i <;> cases h₂ : J₂ i
  · rfl
  · rw [h₁, h₂] at hi; norm_num at hi
  · rw [h₁, h₂] at hi; norm_num at hi
  · rfl

/-- The codeword size $\|J\|_0$, counting the number of active neurons in $J$. -/
def codewordSize {n : ℕ} (J : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ J i = true).card
theorem codewordSize_def {n : ℕ} (J : Fin n → Bool) :
    codewordSize J = (Finset.univ.filter fun i : Fin n ↦ J i = true).card := by rfl
theorem codewordSize_le {n : ℕ} (J : Fin n → Bool) : codewordSize J ≤ n := by
  simpa [codewordSize] using
    (Finset.card_le_card (Finset.filter_subset (fun i : Fin n ↦ J i = true) Finset.univ))
@[simp] theorem codewordSize_false (n : ℕ) : codewordSize (fun _ : Fin n ↦ false) = 0 := by
  simp [codewordSize]
@[simp] theorem codewordSize_true (n : ℕ) : codewordSize (fun _ : Fin n ↦ true) = n := by
  simp [codewordSize]
theorem sum_codewordToReal {n : ℕ} (J : Fin n → Bool) :
    (∑ i : Fin n, codewordToReal J i) = (codewordSize J : ℝ) := by
  simp [codewordToReal, codewordSize]

namespace ReluNetwork

/-- The layer-$K$ binary codeword $S(\Phi^K(x)) \in \{0, 1\}^{n_K}$ of an input
$x \in \mathbb{R}^m$. -/
noncomputable def layerCodeword {m nK : ℕ} (net : ReluNetwork m nK) (x : Fin m → ℝ) :
    Fin nK → Bool := activationCodeword (net.eval x)

theorem layerCodeword_def {m nK : ℕ} (net : ReluNetwork m nK) (x : Fin m → ℝ) :
    net.layerCodeword x = activationCodeword (net.eval x) := by rfl

@[simp] theorem layerCodeword_snoc_eq_affineEval {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
    (layer : AffineLayer nPrev nOut) (x : Fin m → ℝ) :
    (net.snoc layer).layerCodeword x = activationCodeword (layer.eval (net.eval x)) := by
  simp [layerCodeword, reluLayerEval]

/-- The layer-$K$ codeword region (polytope component)
$C_J^K = \{x \in \mathcal{M} \mid S(\Phi^K(x)) = J\}$. -/
def codewordRegion {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    (J : Fin nK → Bool) : Set (Fin m → ℝ) := {x ∈ M | net.layerCodeword x = J}

theorem codewordRegion_def {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    (J : Fin nK → Bool) : net.codewordRegion M J = {x ∈ M | net.layerCodeword x = J} := by rfl

@[simp] theorem mem_codewordRegion_iff {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    (J : Fin nK → Bool) (x : Fin m → ℝ) :
    x ∈ net.codewordRegion M J ↔ x ∈ M ∧ net.layerCodeword x = J := by exact Iff.rfl

/-- Characterization of $C_J^K$ via the real-valued step indicator $S(\Phi^K(x)) = J$. -/
theorem mem_codewordRegion_iff_vecActivationStep {m nK : ℕ} (net : ReluNetwork m nK)
    (M : Set (Fin m → ℝ)) (J : Fin nK → Bool) (x : Fin m → ℝ) :
    x ∈ net.codewordRegion M J ↔ x ∈ M ∧ vecActivationStep (net.eval x) = codewordToReal J := by
  rw [mem_codewordRegion_iff, ← codewordToReal_activationCodeword]
  exact and_congr_right' (codewordToReal_injective nK).eq_iff.symm

theorem codewordRegion_subset {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    (J : Fin nK → Bool) : net.codewordRegion M J ⊆ M := fun _ hx ↦ hx.1

theorem disjoint_codewordRegion {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    {J₁ J₂ : Fin nK → Bool} (h : J₁ ≠ J₂) :
    Disjoint (net.codewordRegion M J₁) (net.codewordRegion M J₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂; exact h (hx₁.2.symm.trans hx₂.2)

theorem pairwiseDisjoint_codewordRegion {m nK : ℕ} (net : ReluNetwork m nK)
    (M : Set (Fin m → ℝ)) :
    (Set.univ : Set (Fin nK → Bool)).PairwiseDisjoint (net.codewordRegion M) :=
  fun _ _ _ _ h ↦ net.disjoint_codewordRegion M h

/-- Layerwise polytope decomposition $\mathcal{M} = \bigsqcup_J C_J^K$. -/
@[simp] theorem iUnion_codewordRegion {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ)) :
    (⋃ J : Fin nK → Bool, net.codewordRegion M J) = M := by ext x; simp [codewordRegion]

/-- The type of global binary codewords across all neurons in all layers of $\Phi^K$. -/
@[expose] def GlobalCodeword {m nK : ℕ} : ReluNetwork m nK → Type
  | nil _ => PUnit
  | @snoc _ _ nOut net _ => net.GlobalCodeword × (Fin nOut → Bool)

/-- `Fintype` instance on the global codewords of a ReLU network. -/
instance instFintypeGlobalCodeword {m nK : ℕ} :
    (net : ReluNetwork m nK) → Fintype net.GlobalCodeword
  | nil _ => inferInstanceAs (Fintype PUnit)
  | snoc net _ =>
      @instFintypeProd net.GlobalCodeword _ (instFintypeGlobalCodeword net) inferInstance

/-- `DecidableEq` instance on the global codewords of a ReLU network. -/
instance instDecidableEqGlobalCodeword {m nK : ℕ} :
    (net : ReluNetwork m nK) → DecidableEq net.GlobalCodeword
  | nil _ => inferInstanceAs (DecidableEq PUnit)
  | snoc net _ =>
      @instDecidableEqProd net.GlobalCodeword _ (instDecidableEqGlobalCodeword net) inferInstance

/-- The global binary codeword assigned to an input $x \in \mathbb{R}^m$ across all layers of
$\Phi^K$. -/
noncomputable def globalCodewordOf {m nK : ℕ} :
    (net : ReluNetwork m nK) → (Fin m → ℝ) → net.GlobalCodeword
  | nil _, _ => PUnit.unit
  | snoc net layer, x => (net.globalCodewordOf x, (net.snoc layer).layerCodeword x)

@[simp] theorem globalCodewordOf_nil (m : ℕ) (x : Fin m → ℝ) :
    (nil m).globalCodewordOf x = PUnit.unit := by rfl

@[simp] theorem globalCodewordOf_snoc {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
    (layer : AffineLayer nPrev nOut) (x : Fin m → ℝ) :
    (net.snoc layer).globalCodewordOf x =
      (net.globalCodewordOf x, (net.snoc layer).layerCodeword x) := by rfl

/-- The global polytope region $C_J = \{x \in \mathcal{M} \mid J_{\mathrm{global}}(x) = J\}$
determined by the activation pattern across all neurons in the network. -/
def globalCodewordRegion {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    (J : net.GlobalCodeword) : Set (Fin m → ℝ) := {x ∈ M | net.globalCodewordOf x = J}

theorem globalCodewordRegion_def {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    (J : net.GlobalCodeword) :
    net.globalCodewordRegion M J = {x ∈ M | net.globalCodewordOf x = J} := by rfl

@[simp] theorem mem_globalCodewordRegion_iff {m nK : ℕ} (net : ReluNetwork m nK)
    (M : Set (Fin m → ℝ)) (J : net.GlobalCodeword) (x : Fin m → ℝ) :
    x ∈ net.globalCodewordRegion M J ↔ x ∈ M ∧ net.globalCodewordOf x = J := by exact Iff.rfl

theorem globalCodewordRegion_subset {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    (J : net.GlobalCodeword) : net.globalCodewordRegion M J ⊆ M := fun _ hx ↦ hx.1

theorem globalCodewordRegion_subset_codewordRegion {m nPrev nOut : ℕ}
    (net : ReluNetwork m nPrev) (layer : AffineLayer nPrev nOut) (M : Set (Fin m → ℝ))
    (Jprev : net.GlobalCodeword) (JK : Fin nOut → Bool) :
    (net.snoc layer).globalCodewordRegion M (Jprev, JK) ⊆ (net.snoc layer).codewordRegion M JK :=
  fun _ hx ↦ ⟨hx.1, Prod.mk.inj hx.2 |>.2⟩

theorem disjoint_globalCodewordRegion {m nK : ℕ} (net : ReluNetwork m nK)
    (M : Set (Fin m → ℝ)) {J₁ J₂ : net.GlobalCodeword} (h : J₁ ≠ J₂) :
    Disjoint (net.globalCodewordRegion M J₁) (net.globalCodewordRegion M J₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂; exact h (hx₁.2.symm.trans hx₂.2)

theorem pairwiseDisjoint_globalCodewordRegion {m nK : ℕ} (net : ReluNetwork m nK)
    (M : Set (Fin m → ℝ)) :
    (Set.univ : Set net.GlobalCodeword).PairwiseDisjoint (net.globalCodewordRegion M) :=
  fun _ _ _ _ h ↦ net.disjoint_globalCodewordRegion M h

/-- Global polytope decomposition $\mathcal{M} = \bigsqcup_J C_J$. -/
@[simp] theorem iUnion_globalCodewordRegion {m nK : ℕ} (net : ReluNetwork m nK)
    (M : Set (Fin m → ℝ)) :
    (⋃ J : net.GlobalCodeword, net.globalCodewordRegion M J) = M := by
  ext x; simp [globalCodewordRegion]

end ReluNetwork

/-! ### 4. Diagonal Activation Matrix $Q_J$ and Piecewise-Affine Expansion Formula -/

/-- The diagonal matrix $Q_J = \mathrm{diag}(J) \in \mathbb{R}^{n \times n}$ whose $(i, i)$ entry is
$1$ if $J_i = \mathrm{true}$ and $0$ otherwise. -/
def diagCodeword {n : ℕ} (J : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (codewordToReal J)

theorem diagCodeword_def {n : ℕ} (J : Fin n → Bool) :
    diagCodeword J = Matrix.diagonal (codewordToReal J) := by rfl

@[simp] theorem diagCodeword_apply_self {n : ℕ} (J : Fin n → Bool) (i : Fin n) :
    diagCodeword J i i = codewordToReal J i := by exact Matrix.diagonal_apply_eq _ i

theorem diagCodeword_apply_ne {n : ℕ} (J : Fin n → Bool) {i j : Fin n} (h : i ≠ j) :
    diagCodeword J i j = 0 := by exact Matrix.diagonal_apply_ne (codewordToReal J) h

@[simp] theorem diagCodeword_transpose {n : ℕ} (J : Fin n → Bool) :
    (diagCodeword J)ᵀ = diagCodeword J := by exact Matrix.diagonal_transpose (codewordToReal J)

@[simp] theorem diagCodeword_mul_self {n : ℕ} (J : Fin n → Bool) :
    diagCodeword J * diagCodeword J = diagCodeword J := by
  rw [diagCodeword, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact codewordToReal_mul_self J i

@[simp] theorem diagCodeword_mulVec {n : ℕ} (J : Fin n → Bool) (v : Fin n → ℝ) (i : Fin n) :
    (diagCodeword J).mulVec v i = if J i then v i else 0 := by
  rw [diagCodeword, Matrix.mulVec_diagonal, codewordToReal_apply]; split_ifs <;> ring

@[simp] theorem diagCodeword_activationCodeword_mulVec {n : ℕ} (v : Fin n → ℝ) :
    (diagCodeword (activationCodeword v)).mulVec v = multidimAct relu v := by
  ext i
  rw [diagCodeword_mulVec, multidimAct_apply, ← activationStep_mul_self (v i)]
  by_cases hv : 0 < v i <;> simp [activationCodeword, activationBit, activationStep, hv]

/-- Single-layer affine substitution identity $T_k(x) = Q_{J_k}(W_k x + b_k) =
(Q_{J_k} W_k) x + Q_{J_k} b_k$ whenever $J_k = S(T_k(x))$. -/
theorem reluLayerEval_eq_diagCodeword_mulVec {nIn nOut : ℕ} (L : AffineLayer nIn nOut)
    (x : Fin nIn → ℝ) {J : Fin nOut → Bool} (hJ : activationCodeword (reluLayerEval L x) = J) :
    reluLayerEval L x =
      (diagCodeword J * L.weight).mulVec x + (diagCodeword J).mulVec L.bias := by
  have hJ' : activationCodeword (L.eval x) = J := by simpa [reluLayerEval] using hJ
  rw [reluLayerEval, ← diagCodeword_activationCodeword_mulVec (L.eval x), hJ',
    AffineLayer.eval_def, Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- The rank of the diagonal activation matrix $Q_J$ equals the codeword size $\|J\|_0$. -/
theorem rank_diagCodeword {n : ℕ} (J : Fin n → Bool) :
    (diagCodeword J).rank = codewordSize J := by
  rw [Matrix.rank]
  let e : LinearMap.range (diagCodeword J).mulVecLin ≃ₗ[ℝ] ({i : Fin n // J i = true} → ℝ) :=
    { toFun := fun y i ↦ y.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦
        ⟨fun i ↦ if h : J i = true then w ⟨i, h⟩ else 0,
          ⟨fun i ↦ if h : J i = true then w ⟨i, h⟩ else 0, by
            ext i; simp only [Matrix.mulVecLin_apply, diagCodeword_mulVec]; split_ifs <;> rfl⟩⟩
      left_inv := by
        rintro ⟨y, v, rfl⟩
        ext i; simp only [Matrix.mulVecLin_apply, diagCodeword_mulVec]; split_ifs <;> rfl
      right_inv := by intro w; ext ⟨i, hi⟩; simp [hi] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype, codewordSize_def]

namespace ReluNetwork

/-- The linear matrix $\prod_{k=1}^K Q_{J_k} W_k \in \mathbb{R}^{n_K \times m}$ associated to a
global codeword $J$ of a ReLU network $\Phi^K$. -/
def linearMatrixOfCodeword {m nK : ℕ} :
    (net : ReluNetwork m nK) → net.GlobalCodeword → Matrix (Fin nK) (Fin m) ℝ
  | nil _, _ => 1
  | snoc net layer, J => (diagCodeword J.2 * layer.weight) * net.linearMatrixOfCodeword J.1

@[simp] theorem linearMatrixOfCodeword_nil (m : ℕ) (J : (nil m).GlobalCodeword) :
    (nil m).linearMatrixOfCodeword J = 1 := by rfl

@[simp] theorem linearMatrixOfCodeword_snoc {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
    (layer : AffineLayer nPrev nOut) (Jprev : net.GlobalCodeword) (JK : Fin nOut → Bool) :
    (net.snoc layer).linearMatrixOfCodeword (Jprev, JK) =
      (diagCodeword JK * layer.weight) * net.linearMatrixOfCodeword Jprev := by rfl

/-- The cumulative bias offset $\sum_{i=1}^K \left(\prod_{j=i+1}^K Q_{J_j} W_j\right) Q_{J_i} b_i
\in \mathbb{R}^{n_K}$ associated to a global codeword $J$ of a ReLU network $\Phi^K$. -/
def offsetOfCodeword {m nK : ℕ} :
    (net : ReluNetwork m nK) → net.GlobalCodeword → (Fin nK → ℝ)
  | nil _, _ => 0
  | snoc net layer, J =>
      (diagCodeword J.2 * layer.weight).mulVec (net.offsetOfCodeword J.1) +
        (diagCodeword J.2).mulVec layer.bias

@[simp] theorem offsetOfCodeword_nil (m : ℕ) (J : (nil m).GlobalCodeword) :
    (nil m).offsetOfCodeword J = 0 := by rfl

@[simp] theorem offsetOfCodeword_snoc {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
    (layer : AffineLayer nPrev nOut) (Jprev : net.GlobalCodeword) (JK : Fin nOut → Bool) :
    (net.snoc layer).offsetOfCodeword (Jprev, JK) =
      (diagCodeword JK * layer.weight).mulVec (net.offsetOfCodeword Jprev) +
        (diagCodeword JK).mulVec layer.bias := by rfl

/-- Within each global codeword region $C_J$, the ReLU network $\Phi^K$ acts as the affine map
$x \mapsto \left(\prod_{k=1}^K Q_{J_k} W_k\right) x +
\sum_{i=1}^K \left(\prod_{j=i+1}^K Q_{J_j} W_j\right) Q_{J_i} b_i$. -/
theorem eval_eq_affine_of_globalCodeword {m nK : ℕ} (net : ReluNetwork m nK)
    (x : Fin m → ℝ) {J : net.GlobalCodeword} (hJ : net.globalCodewordOf x = J) :
    net.eval x = (net.linearMatrixOfCodeword J).mulVec x + net.offsetOfCodeword J := by
  induction net with
  | nil => simp
  | snoc net layer ih =>
      rcases J with ⟨Jprev, JK⟩
      have hJ₁ : net.globalCodewordOf x = Jprev := congr_arg Prod.fst hJ
      have hJ₂ : (net.snoc layer).layerCodeword x = JK := congr_arg Prod.snd hJ
      rw [eval_snoc, reluLayerEval_eq_diagCodeword_mulVec layer (net.eval x) hJ₂,
        ih hJ₁, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        linearMatrixOfCodeword_snoc, offsetOfCodeword_snoc, add_assoc]

/-- Within a global codeword region $C_J \subseteq \mathcal{M}$, $\Phi^K(x)$ is given by the
codeword's affine transformation. -/
theorem eval_eq_affine_of_mem_globalCodewordRegion {m nK : ℕ} (net : ReluNetwork m nK)
    (M : Set (Fin m → ℝ)) {J : net.GlobalCodeword} {x : Fin m → ℝ}
    (hx : x ∈ net.globalCodewordRegion M J) :
    net.eval x = (net.linearMatrixOfCodeword J).mulVec x + net.offsetOfCodeword J :=
  net.eval_eq_affine_of_globalCodeword x hx.2

end ReluNetwork

/-! ### 4b. Explicit Left-Composed Indexed Product and Sum Expansion -/

/-- A $K$-layer uniform-width ReLU network constructed from an indexed family of layers
`layers : Fin K → AffineLayer n n`. -/
def ReluNetwork.ofUniformLayers {n : ℕ} :
    (K : ℕ) → (Fin K → AffineLayer n n) → ReluNetwork n n
  | 0, _ => ReluNetwork.nil n
  | K + 1, layers =>
      (ReluNetwork.ofUniformLayers K (fun i ↦ layers i.castSucc)).snoc (layers (Fin.last K))

/-- A global codeword for `ReluNetwork.ofUniformLayers K layers` assembled from an indexed family of
layerwise codewords `J : Fin K → (Fin n → Bool)`. -/
def ReluNetwork.uniformGlobalCodeword {n : ℕ} :
    (K : ℕ) → (layers : Fin K → AffineLayer n n) → (Fin K → (Fin n → Bool)) →
      (ReluNetwork.ofUniformLayers K layers).GlobalCodeword
  | 0, _, _ => PUnit.unit
  | K + 1, layers, J =>
      (ReluNetwork.uniformGlobalCodeword K (fun i ↦ layers i.castSucc) (fun i ↦ J i.castSucc),
        J (Fin.last K))

/-- Left-composed matrix product $\prod_{k=1}^K A_k = A_K A_{K-1} \cdots A_1$ of an indexed family
of $n \times n$ matrices. -/
def leftMatrixProd {n : ℕ} :
    (K : ℕ) → (Fin K → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 1
  | K + 1, A => A (Fin.last K) * leftMatrixProd K (fun i ↦ A i.castSucc)

@[simp] theorem leftMatrixProd_zero {n : ℕ} (A : Fin 0 → Matrix (Fin n) (Fin n) ℝ) :
    leftMatrixProd 0 A = 1 := by rfl

@[simp] theorem leftMatrixProd_succ {n K : ℕ} (A : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ) :
    leftMatrixProd (K + 1) A = A (Fin.last K) * leftMatrixProd K (fun i ↦ A i.castSucc) := by rfl

/-- Left-composed tail matrix product $\prod_{j=i+1}^K A_j = A_K A_{K-1} \cdots A_{i+1}$ for each
layer index $i \in \{1, \dots, K\}$. -/
def leftMatrixTailProd {n : ℕ} :
    {K : ℕ} → (Fin K → Matrix (Fin n) (Fin n) ℝ) → Fin K → Matrix (Fin n) (Fin n) ℝ
  | 0, _, i => i.elim0
  | K + 1, A, i =>
      Fin.lastCases 1
        (fun j ↦ A (Fin.last K) * leftMatrixTailProd (fun l ↦ A l.castSucc) j) i

@[simp] theorem leftMatrixTailProd_last {n K : ℕ} (A : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ) :
    leftMatrixTailProd A (Fin.last K) = 1 := by exact Fin.lastCases_last

@[simp] theorem leftMatrixTailProd_castSucc {n K : ℕ} (A : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin K) :
    leftMatrixTailProd A i.castSucc =
      A (Fin.last K) * leftMatrixTailProd (fun l ↦ A l.castSucc) i := by
  exact Fin.lastCases_castSucc i

/-- The linear matrix of a $K$-layer uniform network equals the explicit left-composed matrix
product $\prod_{k=1}^K Q_{J_k} W_k$. -/
theorem linearMatrixOfCodeword_ofUniformLayers {n K : ℕ}
    (layers : Fin K → AffineLayer n n) (J : Fin K → (Fin n → Bool)) :
    (ReluNetwork.ofUniformLayers K layers).linearMatrixOfCodeword
        (ReluNetwork.uniformGlobalCodeword K layers J) =
      leftMatrixProd K (fun k ↦ diagCodeword (J k) * (layers k).weight) := by
  induction K with
  | zero => rfl
  | succ K ih =>
      simp only [ReluNetwork.ofUniformLayers, ReluNetwork.uniformGlobalCodeword,
        ReluNetwork.linearMatrixOfCodeword_snoc, leftMatrixProd_succ]
      rw [ih]

/-- The cumulative offset of a $K$-layer uniform network equals the explicit propagated-bias sum
$\sum_{i=1}^K \left(\prod_{j=i+1}^K Q_{J_j} W_j\right) Q_{J_i} b_i$. -/
theorem offsetOfCodeword_ofUniformLayers {n K : ℕ}
    (layers : Fin K → AffineLayer n n) (J : Fin K → (Fin n → Bool)) :
    (ReluNetwork.ofUniformLayers K layers).offsetOfCodeword
        (ReluNetwork.uniformGlobalCodeword K layers J) =
      ∑ i : Fin K,
        (leftMatrixTailProd (fun k ↦ diagCodeword (J k) * (layers k).weight) i).mulVec
          ((diagCodeword (J i)).mulVec (layers i).bias) := by
  induction K with
  | zero => ext i; rfl
  | succ K ih =>
      simp only [ReluNetwork.ofUniformLayers, ReluNetwork.uniformGlobalCodeword,
        ReluNetwork.offsetOfCodeword_snoc]
      rw [ih, Fin.sum_univ_castSucc, leftMatrixTailProd_last, Matrix.one_mulVec]
      congr 1
      change (diagCodeword (J (Fin.last K)) * (layers (Fin.last K)).weight).mulVecLin
          (∑ i : Fin K,
            (leftMatrixTailProd
              (fun k ↦ diagCodeword (J k.castSucc) * (layers k.castSucc).weight) i).mulVec
              ((diagCodeword (J i.castSucc)).mulVec (layers i.castSucc).bias)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [leftMatrixTailProd_castSucc, ← Matrix.mulVec_mulVec]; rfl

/-- Explicit indexed product-and-sum form of the piecewise-affine expansion
$$\Phi^K(x) = \left(\prod_{k=1}^K Q_{J_k} W_k\right) x +
  \sum_{i=1}^K \left(\prod_{j=i+1}^K Q_{J_j} W_j\right) Q_{J_i} b_i.$$ -/
theorem eval_ofUniformLayers_eq_leftMatrixProd_add_sum {n K : ℕ}
    (layers : Fin K → AffineLayer n n) (J : Fin K → (Fin n → Bool)) (x : Fin n → ℝ)
    (hJ : (ReluNetwork.ofUniformLayers K layers).globalCodewordOf x =
      ReluNetwork.uniformGlobalCodeword K layers J) :
    (ReluNetwork.ofUniformLayers K layers).eval x =
      (leftMatrixProd K (fun k ↦ diagCodeword (J k) * (layers k).weight)).mulVec x +
        ∑ i : Fin K,
          (leftMatrixTailProd (fun k ↦ diagCodeword (J k) * (layers k).weight) i).mulVec
            ((diagCodeword (J i)).mulVec (layers i).bias) := by
  rw [(ReluNetwork.ofUniformLayers K layers).eval_eq_affine_of_globalCodeword x hJ,
    linearMatrixOfCodeword_ofUniformLayers, offsetOfCodeword_ofUniformLayers]

/-! ### 5. Local Rank, Rank Decomposition, and Codeword-Size Bounds -/

namespace ReluNetwork

/-- The local linear matrix $\prod_{k=1}^K Q_{J_k(x)} W_k$ of the affine piece of $\Phi^K$ active at
input $x \in \mathbb{R}^m$. -/
noncomputable def localMatrix {m nK : ℕ} (net : ReluNetwork m nK) (x : Fin m → ℝ) :
    Matrix (Fin nK) (Fin m) ℝ := net.linearMatrixOfCodeword (net.globalCodewordOf x)

theorem localMatrix_def {m nK : ℕ} (net : ReluNetwork m nK) (x : Fin m → ℝ) :
    net.localMatrix x = net.linearMatrixOfCodeword (net.globalCodewordOf x) := by rfl

@[simp] theorem localMatrix_nil (m : ℕ) (x : Fin m → ℝ) : (nil m).localMatrix x = 1 := by rfl

@[simp] theorem localMatrix_snoc {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
    (layer : AffineLayer nPrev nOut) (x : Fin m → ℝ) :
    (net.snoc layer).localMatrix x =
      (diagCodeword ((net.snoc layer).layerCodeword x) * layer.weight) * net.localMatrix x := by rfl

/-- The local bias offset $\sum_{i=1}^K \left(\prod_{j=i+1}^K Q_{J_j(x)} W_j\right) Q_{J_i(x)} b_i$
of the affine piece of $\Phi^K$ active at input $x \in \mathbb{R}^m$. -/
noncomputable def localOffset {m nK : ℕ} (net : ReluNetwork m nK) (x : Fin m → ℝ) : Fin nK → ℝ :=
  net.offsetOfCodeword (net.globalCodewordOf x)

theorem localOffset_def {m nK : ℕ} (net : ReluNetwork m nK) (x : Fin m → ℝ) :
    net.localOffset x = net.offsetOfCodeword (net.globalCodewordOf x) := by rfl

/-- Pointwise piecewise-affine identity $\Phi^K(x) = M_x x + c_x$ at every input $x \in
\mathbb{R}^m$. -/
theorem eval_eq_localMatrix_add_localOffset {m nK : ℕ} (net : ReluNetwork m nK) (x : Fin m → ℝ) :
    net.eval x = (net.localMatrix x).mulVec x + net.localOffset x :=
  net.eval_eq_affine_of_globalCodeword x rfl

/-- The local rank $\mathrm{rank}(\Phi^K(x)) = \mathrm{rank}\left(\prod_{k=1}^K Q_{J_k(x)}
W_k\right)$ of a neural representation at a point $x \in \mathbb{R}^m$. -/
noncomputable def localRank {m nK : ℕ} (net : ReluNetwork m nK) (x : Fin m → ℝ) : ℕ :=
  (net.localMatrix x).rank

theorem localRank_def {m nK : ℕ} (net : ReluNetwork m nK) (x : Fin m → ℝ) :
    net.localRank x = (net.localMatrix x).rank := by rfl

@[simp] theorem localRank_nil (m : ℕ) (x : Fin m → ℝ) : (nil m).localRank x = m := by
  simp [localRank]

theorem localRank_le_inputDim {m nK : ℕ} (net : ReluNetwork m nK) (x : Fin m → ℝ) :
    net.localRank x ≤ m := by simpa [localRank] using (net.localMatrix x).rank_le_width

theorem localRank_le_outputDim {m nK : ℕ} (net : ReluNetwork m nK) (x : Fin m → ℝ) :
    net.localRank x ≤ nK := by simpa [localRank] using (net.localMatrix x).rank_le_height

/-- The local rank is non-increasing as a point $x$ propagates through an additional ReLU layer. -/
theorem localRank_snoc_le_prev {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
    (layer : AffineLayer nPrev nOut) (x : Fin m → ℝ) :
    (net.snoc layer).localRank x ≤ net.localRank x := by
  rw [localRank_def, localMatrix_snoc, localRank_def]; exact Matrix.rank_mul_le_right _ _

/-- The local rank at layer $K$ is bounded above by the layer-$K$ codeword size $\|J_K(x)\|_0$. -/
theorem localRank_snoc_le_codewordSize {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
    (layer : AffineLayer nPrev nOut) (x : Fin m → ℝ) :
    (net.snoc layer).localRank x ≤ codewordSize ((net.snoc layer).layerCodeword x) := by
  rw [localRank_def, localMatrix_snoc, Matrix.mul_assoc,
    ← rank_diagCodeword ((net.snoc layer).layerCodeword x)]
  exact Matrix.rank_mul_le_left _ _

/-- Any input $x$ whose layer-$K$ codeword size $\|J_K(x)\|_0$ is strictly below the input
dimension $m$ necessarily lies in a topologically destructive region of local rank $< m$. -/
theorem localRank_lt_of_codewordSize_lt {m nPrev nOut : ℕ} (net : ReluNetwork m nPrev)
    (layer : AffineLayer nPrev nOut) (x : Fin m → ℝ)
    (h : codewordSize ((net.snoc layer).layerCodeword x) < m) :
    (net.snoc layer).localRank x < m :=
  lt_of_le_of_lt (net.localRank_snoc_le_codewordSize layer x) h

/-- The rank region (rank codeword set)
$\Omega_n^K = \{x \in \mathcal{M} \mid \mathrm{rank}(\Phi^K(x)) = n\}$. -/
def rankRegion {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    (n : ℕ) : Set (Fin m → ℝ) := {x ∈ M | net.localRank x = n}

theorem rankRegion_def {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    (n : ℕ) : net.rankRegion M n = {x ∈ M | net.localRank x = n} := by rfl

@[simp] theorem mem_rankRegion_iff {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    (n : ℕ) (x : Fin m → ℝ) :
    x ∈ net.rankRegion M n ↔ x ∈ M ∧ net.localRank x = n := by exact Iff.rfl

theorem rankRegion_subset {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    (n : ℕ) : net.rankRegion M n ⊆ M := fun _ hx ↦ hx.1

/-- For any $n > m$, the rank-$n$ region $\Omega_n^K$ is empty because the local rank cannot exceed
the input dimension $m$. -/
theorem rankRegion_eq_empty_of_gt {m nK : ℕ} (net : ReluNetwork m nK)
    (M : Set (Fin m → ℝ)) {n : ℕ} (hn : m < n) :
    net.rankRegion M n = ∅ := by
  ext x
  simp only [mem_rankRegion_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hrank
  exact absurd (hrank ▸ net.localRank_le_inputDim x) (not_le_of_gt hn)

theorem disjoint_rankRegion {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))
    {n₁ n₂ : ℕ} (h : n₁ ≠ n₂) :
    Disjoint (net.rankRegion M n₁) (net.rankRegion M n₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂; exact h (hx₁.2.symm.trans hx₂.2)

theorem pairwiseDisjoint_rankRegion {m nK : ℕ} (net : ReluNetwork m nK)
    (M : Set (Fin m → ℝ)) :
    (Set.univ : Set ℕ).PairwiseDisjoint (net.rankRegion M) :=
  fun _ _ _ _ h ↦ net.disjoint_rankRegion M h

/-- The rank decomposition partition $\mathcal{M} = \bigsqcup_{n=0}^m \Omega_n^K$. -/
theorem biUnion_rankRegion {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ)) :
    (⋃ n ∈ Finset.range (m + 1), net.rankRegion M n) = M := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, mem_rankRegion_iff]
  exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨net.localRank x, net.localRank_le_inputDim x, hx, rfl⟩⟩

/-- Each rank region $\Omega_n^K$ is the union of all global codeword regions $C_J$ whose linear
matrix $\prod_{k=1}^K Q_{J_k} W_k$ has rank $n$. -/
theorem rankRegion_eq_biUnion_globalCodewordRegion {m nK : ℕ} (net : ReluNetwork m nK)
    (M : Set (Fin m → ℝ)) (n : ℕ) :
    net.rankRegion M n =
      ⋃ J ∈ Finset.univ.filter
        (fun J : net.GlobalCodeword ↦ (net.linearMatrixOfCodeword J).rank = n),
        net.globalCodewordRegion M J := by
  ext x; simp [rankRegion, globalCodewordRegion, localRank, localMatrix]

end ReluNetwork

/-! ### 6. Sphere Regression Benchmark and $n$-Bin Discretization -/

/-- The $d$-dimensional sphere benchmark function $f(x) = \sum_{i=1}^d x_i^2$. -/
def sphereFunction {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, (x i) ^ 2

theorem sphereFunction_def {d : ℕ} (x : Fin d → ℝ) :
    sphereFunction x = ∑ i : Fin d, (x i) ^ 2 := by rfl

@[simp] theorem sphereFunction_zero (d : ℕ) : sphereFunction (0 : Fin d → ℝ) = 0 := by
  simp [sphereFunction]

theorem sphereFunction_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ sphereFunction x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

@[simp] theorem sphereFunction_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    sphereFunction x = 0 ↔ x = 0 := by
  rw [sphereFunction_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i))]
  simp [funext_iff]

/-- The $n$-bin percentile discretization $f_n(x) = k / n$ where $P_k \le f(x) < P_{k+1}$ for some
$k < n$, and $0$ outside the union of the $n$ percentile intervals. -/
noncomputable def discretizedFunction {α : Type*} (f : α → ℝ) (P : ℕ → ℝ) (n : ℕ) (x : α) : ℝ :=
  if h : ∃ k < n, P k ≤ f x ∧ f x < P (k + 1) then (Nat.find h : ℝ) / (n : ℝ) else 0

theorem discretizedFunction_def {α : Type*} (f : α → ℝ) (P : ℕ → ℝ) (n : ℕ) (x : α) :
    discretizedFunction f P n x =
      if h : ∃ k < n, P k ≤ f x ∧ f x < P (k + 1) then (Nat.find h : ℝ) / (n : ℝ) else 0 := by
  rfl

/-- When the percentile thresholds $P$ are monotone and $P_k \le f(x) < P_{k+1}$ with $k < n$, the
$n$-th discretization evaluates to $f_n(x) = k / n$. -/
theorem discretizedFunction_eq_div {α : Type*} (f : α → ℝ) {P : ℕ → ℝ} (hP : Monotone P)
    {n k : ℕ} (hk : k < n) {x : α} (hlo : P k ≤ f x) (hhi : f x < P (k + 1)) :
    discretizedFunction f P n x = (k : ℝ) / (n : ℝ) := by
  have hex : ∃ m < n, P m ≤ f x ∧ f x < P (m + 1) := ⟨k, hk, hlo, hhi⟩
  rw [discretizedFunction_def]; split_ifs; congr 2
  have hm := (Nat.find_spec hex).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge (le_trans (hP (Nat.succ_le_of_lt hlt)) hlo) hm.2
  · exact not_lt_of_ge (le_trans (hP (Nat.succ_le_of_lt hgt)) hm.1) hhi

theorem discretizedFunction_nonneg {α : Type*} (f : α → ℝ) (P : ℕ → ℝ) (n : ℕ) (x : α) :
    0 ≤ discretizedFunction f P n x := by
  rw [discretizedFunction_def]; split_ifs
  · positivity
  · exact le_rfl

theorem discretizedFunction_lt_one {α : Type*} (f : α → ℝ) (P : ℕ → ℝ) {n : ℕ}
    (hn : 0 < n) (x : α) :
    discretizedFunction f P n x < 1 := by
  rw [discretizedFunction_def]; split_ifs with h
  · rw [div_lt_one (Nat.cast_pos.mpr hn), Nat.cast_lt]; exact (Nat.find_spec h).1
  · exact zero_lt_one

end Papers.arxiv_2404_19710
