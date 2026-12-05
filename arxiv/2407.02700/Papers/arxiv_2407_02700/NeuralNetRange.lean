module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helder Rojas, Nilton Rojas, Espinoza J. B.,
   Luis Huamanchumo, "A simple algorithm for output range analysis for deep neural networks",
   arXiv:2407.02700 (v1), https://arxiv.org/abs/2407.02700. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02700.BoxDomain
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.LocalExtr

/-!
# Residual and Feedforward Neural Networks, Output Range Existence, and Benchmark Functions

This module formalizes the neural network architectures, activation functions, output range
existence theorems on bounded hypercube domains, and experimental benchmark functions:

1. **Standard activations**: `relu`, `lipschitzWith_relu`, `continuous_relu`, `Real.sigmoid`
   (`_root_.continuous_sigmoid`), and `continuous_tanh` (for `Real.tanh`).
2. **Residual and feedforward neural networks**: `AffineLayer` (`eval`, `paramCount`,
   `continuous_eval`), `ResidualBlock` (`eval`, `continuous_eval`), `ResNet` (`hiddenState`,
   `eval`, `evalOnBox`, `paramCount`, `continuous_eval`, `continuous_evalOnBox`), and variable-width
   feedforward chains `FeedforwardLayer` / `feedforwardEval` (`continuous_feedforwardEval`).
3. **Concrete ResNet instantiations and Section 4 range existence**: `unitBoxIdentityResNet`,
   `doubleWellReLUResNet` (with exact global minimum `0` at `0` and non-global local minimum `1`
   at `1`), and `exists_globalMinOn_resNet_boxSet` / `isRangeEstimate_resNet_boxSet` (both for
   general continuous activations and specialized to ReLU, sigmoid, and tanh).
4. **Experimental benchmark functions**: the 2D Ackley function `ackleyFn` on `[-4, 4]^2`, the 2D
   Drop-Wave function `dropWaveFn` on `[-5.12, 5.12]^2`, and the 3D multiple-global-minima
   function `multiGlobalMinFn` on `[-3, 3]^3` with all 8 global minimizers `(±1, ±1, ±1)`.

## Main declarations

* Activations: `Papers.«arxiv-2407.02700».relu`, `Papers.«arxiv-2407.02700».lipschitzWith_relu`,
  `Papers.«arxiv-2407.02700».continuous_relu`, `Papers.«arxiv-2407.02700».continuous_tanh`.
* Neural architectures: `Papers.«arxiv-2407.02700».AffineLayer`,
  `Papers.«arxiv-2407.02700».ResidualBlock`, `Papers.«arxiv-2407.02700».ResNet`,
  `Papers.«arxiv-2407.02700».FeedforwardLayer`, `Papers.«arxiv-2407.02700».feedforwardEval`,
  `Papers.«arxiv-2407.02700».continuous_feedforwardEval`.
* Concrete networks and range analysis: `Papers.«arxiv-2407.02700».unitBoxIdentityResNet`,
  `Papers.«arxiv-2407.02700».doubleWellReLUResNet`,
  `Papers.«arxiv-2407.02700».exists_globalMinOn_resNet_boxSet`,
  `Papers.«arxiv-2407.02700».isRangeEstimate_resNet_boxSet`.
* Benchmark functions: `Papers.«arxiv-2407.02700».ackleyFn`,
  `Papers.«arxiv-2407.02700».dropWaveFn`, `Papers.«arxiv-2407.02700».multiGlobalMinFn`.

## Source correspondence

* `arXiv:2407.02700v1` (`main__1_.tex`):
  * Section `\label{Residual NN}`, equations (1)--(3) and residual-block specification:
    `AffineLayer`, `ResidualBlock`, `ResNet`, `FeedforwardLayer`, `feedforwardEval`, `relu`,
    `Real.sigmoid`, `continuous_tanh`, `ResNet.paramCount`, `FeedforwardLayer.paramCount`.
  * Section `\label{problem}` and Section `\label{SA}` preamble (continuity of $\mathcal{F}$ and
    existence of global extrema on compact hypercubes): `ResNet.continuous_eval`,
    `exists_globalMinOn_resNet_boxSet`, `isRangeEstimate_resNet_boxSet`.
  * Section `\label{Experimentacion}`: `ackleyFn` (`\eqref{AckleyFunction}`), `dropWaveFn`
    (`\eqref{DropWaveFunction}`), and `multiGlobalMinFn` (`\eqref{MultipleGlobalMinimaFunction}`).
-/

@[expose] public section

open Set
open scoped Topology

namespace Papers.arxiv_2407_02700

/-! ### 1. Standard Activation Functions -/

section Activations

/-- Scalar ReLU activation function $\mathrm{ReLU}(x) = \max(0, x)$. -/
noncomputable def relu (x : ℝ) : ℝ := max 0 x

/-- Definitional unfolding of `relu`. -/
theorem relu_def (x : ℝ) : relu x = max 0 x := rfl

/-- Evaluation of `relu` at `0`. -/
@[simp, grind =]
theorem relu_zero : relu 0 = 0 := max_self 0

/-- Nonnegativity of `relu x` for every `x : ℝ`. -/
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x

/-- On nonnegative inputs `0 ≤ x`, `relu x` equals `x`. -/
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_right hx

/-- On nonpositive inputs `x ≤ 0`, `relu x` equals `0`. -/
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_left hx

/-- ReLU is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_relu : LipschitzWith 1 relu := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq, relu_def, max_comm 0 x, max_comm 0 y] using
    abs_max_sub_max_le_abs x y 0

/-- Continuity of the scalar ReLU activation `relu`. -/
@[fun_prop]
theorem continuous_relu : Continuous relu := lipschitzWith_relu.continuous

/-- Continuity of the hyperbolic tangent activation `Real.tanh`. -/
@[fun_prop]
theorem continuous_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

end Activations

/-! ### 2. Affine Layers, Residual Blocks, ResNets, and Feedforward Chains -/

section Architectures

/-- Single affine layer $\mathcal{A}(x) = Wx + b$ mapping `EuclideanSpace ℝ (Fin m)` into
`EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure AffineLayer (m n : ℕ) where
  /-- Weight matrix $W \in \mathbb{R}^{n \times m}$. -/
  weight : Matrix (Fin n) (Fin m) ℝ
  /-- Bias vector $b \in \mathbb{R}^n$. -/
  bias : Fin n → ℝ

namespace AffineLayer

/-- Number of scalar parameters $(m + 1) n$ of an affine layer from `ℝ^m` to `ℝ^n`. -/
def paramCount (m n : ℕ) : ℕ := (m + 1) * n

/-- Definitional unfolding of `AffineLayer.paramCount`. -/
theorem paramCount_def (m n : ℕ) : paramCount m n = (m + 1) * n := rfl

/-- Evaluation of an affine layer `L` on `x : EuclideanSpace ℝ (Fin m)`. -/
noncomputable def eval {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (∑ j : Fin m, L.weight i j * x j) + L.bias i)

/-- Definitional unfolding of `AffineLayer.eval`. -/
theorem eval_def {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) :
    L.eval x = WithLp.toLp 2 (fun i ↦ (∑ j : Fin m, L.weight i j * x j) + L.bias i) := rfl

/-- Coordinate evaluation formula for an affine layer. -/
@[simp, grind =]
theorem eval_apply {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    L.eval x i = (∑ j : Fin m, L.weight i j * x j) + L.bias i := rfl

/-- Every affine layer defines a continuous map `EuclideanSpace ℝ (Fin m) →
EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_eval {m n : ℕ} (L : AffineLayer m n) : Continuous L.eval := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  change Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
    (∑ j : Fin m, L.weight i j * x j) + L.bias i
  fun_prop

end AffineLayer

/-- A residual block on hidden width `h`, computing $x \mapsto \sigma(A(x)) + x$ componentwise. -/
@[ext]
structure ResidualBlock (h : ℕ) where
  /-- Affine transformation inside the residual branch. -/
  affine : AffineLayer h h

namespace ResidualBlock

/-- Componentwise evaluation $x \mapsto \sigma(A(x)) + x$ of a residual block with activation
`σ`. -/
noncomputable def eval {h : ℕ} (B : ResidualBlock h) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin h)) : EuclideanSpace ℝ (Fin h) :=
  WithLp.toLp 2 (fun i ↦ σ (B.affine.eval x i) + x i)

/-- Definitional unfolding of `ResidualBlock.eval`. -/
theorem eval_def {h : ℕ} (B : ResidualBlock h) (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin h)) :
    B.eval σ x = WithLp.toLp 2 (fun i ↦ σ (B.affine.eval x i) + x i) := rfl

/-- Coordinate evaluation formula for a residual block. -/
@[simp, grind =]
theorem eval_apply {h : ℕ} (B : ResidualBlock h) (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin h))
    (i : Fin h) : B.eval σ x i = σ (B.affine.eval x i) + x i := rfl

/-- For every continuous scalar activation `σ`, `B.eval σ` is continuous. -/
@[fun_prop]
theorem continuous_eval {h : ℕ} (B : ResidualBlock h) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (B.eval σ) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin h ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have haff : Continuous (fun x : EuclideanSpace ℝ (Fin h) ↦ B.affine.eval x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin h ↦ ℝ) i).comp B.affine.continuous_eval
  exact (hσ.comp haff).add (PiLp.continuous_apply 2 (fun _ : Fin h ↦ ℝ) i)

end ResidualBlock

/-- Residual neural network mapping `EuclideanSpace ℝ (Fin d)` to `ℝ` with an affine input
projection to width `width`, `depth` residual blocks, and a scalar affine output layer. -/
@[ext]
structure ResNet (d width depth : ℕ) where
  /-- Input affine layer mapping `ℝ^d` to `ℝ^width`. -/
  inputLayer : AffineLayer d width
  /-- Indexed sequence of `depth` residual blocks of width `width`. -/
  blocks : Fin depth → ResidualBlock width
  /-- Output affine layer mapping `ℝ^width` to `ℝ^1`. -/
  outputLayer : AffineLayer width 1

namespace ResNet

/-- Hidden residual stream state after applying the first `min k depth` residual blocks. -/
noncomputable def hiddenState {d width depth : ℕ} (net : ResNet d width depth) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin width)
  | 0 => net.inputLayer.eval x
  | k + 1 =>
    if h : k < depth then
      (net.blocks ⟨k, h⟩).eval σ (net.hiddenState σ x k)
    else
      net.hiddenState σ x k

/-- Initial residual hidden state at step `0` equals `net.inputLayer.eval x`. -/
@[simp, grind =]
theorem hiddenState_zero {d width depth : ℕ} (net : ResNet d width depth) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    net.hiddenState σ x 0 = net.inputLayer.eval x := rfl

/-- Residual hidden state step for `k < depth`, applying the `k`-th residual block. -/
@[simp, grind =]
theorem hiddenState_succ_of_lt {d width depth : ℕ} (net : ResNet d width depth) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < depth) :
    net.hiddenState σ x (k + 1) = (net.blocks ⟨k, hk⟩).eval σ (net.hiddenState σ x k) := by
  simp only [hiddenState]
  split_ifs
  rfl

/-- Beyond `depth` (`depth ≤ k`), `ResNet.hiddenState` stabilizes. -/
theorem hiddenState_succ_of_ge {d width depth : ℕ} (net : ResNet d width depth) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : depth ≤ k) :
    net.hiddenState σ x (k + 1) = net.hiddenState σ x k := by
  simp only [hiddenState]
  split_ifs with hlt
  · exact absurd hlt (not_lt_of_ge hk)
  · rfl

/-- Continuity of the `k`-th residual hidden state map when `σ` is continuous. -/
@[fun_prop]
theorem continuous_hiddenState {d width depth : ℕ} (net : ResNet d width depth) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (k : ℕ) : Continuous (fun x ↦ net.hiddenState σ x k) := by
  induction k with
  | zero => exact net.inputLayer.continuous_eval
  | succ k ih =>
    by_cases hk : k < depth
    · rw [show (fun x ↦ net.hiddenState σ x (k + 1)) =
          (net.blocks ⟨k, hk⟩).eval σ ∘ fun x ↦ net.hiddenState σ x k from
        funext fun x ↦ hiddenState_succ_of_lt net σ x hk]
      exact ((net.blocks ⟨k, hk⟩).continuous_eval hσ).comp ih
    · have hkge : depth ≤ k := le_of_not_gt hk
      rw [show (fun x ↦ net.hiddenState σ x (k + 1)) = fun x ↦ net.hiddenState σ x k from
        funext fun x ↦ hiddenState_succ_of_ge net σ x hkge]
      exact ih

/-- Scalar output evaluation `EuclideanSpace ℝ (Fin d) → ℝ` of a `ResNet`. -/
noncomputable def eval {d width depth : ℕ} (net : ResNet d width depth) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (net.outputLayer.eval (net.hiddenState σ x depth)) 0

/-- Definitional unfolding of `ResNet.eval`. -/
theorem eval_def {d width depth : ℕ} (net : ResNet d width depth) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    net.eval σ x = (net.outputLayer.eval (net.hiddenState σ x depth)) 0 := rfl

/-- Restriction of `ResNet.eval` to the compact hypercube state carrier `BoxState l u`. -/
noncomputable def evalOnBox {d width depth : ℕ} (net : ResNet d width depth) (σ : ℝ → ℝ)
    {l u : Fin d → ℝ} (x : BoxState l u) : ℝ :=
  net.eval σ x.1

/-- Definitional unfolding of `ResNet.evalOnBox`. -/
theorem evalOnBox_def {d width depth : ℕ} (net : ResNet d width depth) (σ : ℝ → ℝ)
    {l u : Fin d → ℝ} (x : BoxState l u) :
    net.evalOnBox σ x = net.eval σ x.1 := rfl

/-- Total number of trainable parameters $N_p$ of a `ResNet d width depth`, summing the input
projection, all `depth` residual blocks, and the output layer. -/
def paramCount {d width depth : ℕ} (_ : ResNet d width depth) : ℕ :=
  AffineLayer.paramCount d width + depth * AffineLayer.paramCount width width +
    AffineLayer.paramCount width 1

/-- Definitional unfolding of `ResNet.paramCount`. -/
theorem paramCount_def {d width depth : ℕ} (net : ResNet d width depth) :
    net.paramCount = AffineLayer.paramCount d width + depth * AffineLayer.paramCount width width +
      AffineLayer.paramCount width 1 := rfl

/-- `ResNet.paramCount` matches the layer-by-layer parameter sum
$\sum_{l=1}^{L+1} (H_{l-1} + 1) H_l$ for the width profile `[d, width, ..., width, 1]`. -/
theorem paramCount_eq_sum {d width depth : ℕ} (net : ResNet d width depth) :
    let H : Fin (depth + 3) → ℕ :=
      fun i ↦ if i.1 = 0 then d else if i.1 = depth + 2 then 1 else width
    net.paramCount = ∑ l : Fin (depth + 2), (H l.castSucc + 1) * H l.succ := by
  intro H
  have hH0 : H 0 = d := rfl
  have hHlast : H (Fin.last (depth + 2)) = 1 := by
    simp only [H, Fin.val_last, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
  have hHmid : ∀ i : Fin (depth + 3), i.1 ≠ 0 → i.1 ≠ depth + 2 → H i = width := by
    intro i hi0 hil
    simp only [H, hi0, ↓reduceIte, hil]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0 : (H (Fin.castSucc 0).castSucc + 1) * H (Fin.castSucc 0).succ =
      AffineLayer.paramCount d width := by
    have hcs : (Fin.castSucc 0).castSucc = (0 : Fin (depth + 3)) := rfl
    have hs1 : H (Fin.castSucc 0).succ = width :=
      hHmid _ (by simp) (by simp)
    rw [hcs, hH0, hs1, AffineLayer.paramCount_def]
  have hlast : (H (Fin.last (depth + 1)).castSucc + 1) * H (Fin.last (depth + 1)).succ =
      AffineLayer.paramCount width 1 := by
    have hs2 : (Fin.last (depth + 1)).succ = Fin.last (depth + 2) := rfl
    have hcs2 : H (Fin.last (depth + 1)).castSucc = width :=
      hHmid _ (by simp) (by simp)
    rw [hcs2, hs2, hHlast, AffineLayer.paramCount_def]
  have hmid : ∀ i : Fin depth,
      (H i.succ.castSucc.castSucc + 1) * H i.succ.castSucc.succ =
        AffineLayer.paramCount width width := by
    intro i
    have ha : H i.succ.castSucc.castSucc = width :=
      hHmid _ (by simp) (by simp; omega)
    have hb : H i.succ.castSucc.succ = width :=
      hHmid _ (by simp) (by simp; omega)
    rw [ha, hb, AffineLayer.paramCount_def]
  rw [h0, hlast, Finset.sum_congr rfl fun i _ ↦ hmid i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [paramCount_def]

/-- Continuity of `net.eval σ` on `EuclideanSpace ℝ (Fin d)` for any continuous activation `σ`. -/
@[fun_prop]
theorem continuous_eval {d width depth : ℕ} (net : ResNet d width depth) {σ : ℝ → ℝ}
    (hσ : Continuous σ) : Continuous (net.eval σ) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
    (net.outputLayer.continuous_eval.comp (net.continuous_hiddenState hσ depth))

/-- Continuity of `net.evalOnBox σ` on the constrained state space `BoxState l u`. -/
@[fun_prop]
theorem continuous_evalOnBox {d width depth : ℕ} (net : ResNet d width depth) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (l u : Fin d → ℝ) :
    Continuous (net.evalOnBox σ (l := l) (u := u)) :=
  (net.continuous_eval hσ).comp continuous_subtype_val

end ResNet

/-- Inductive chain of dimension-compatible affine layers representing a feedforward neural network
$\mathcal{A}^{(L+1)} \circ \sigma \circ \cdots \circ \sigma \circ \mathcal{A}^{(1)}$ with
arbitrary hidden widths $H_l$. -/
inductive FeedforwardLayer : ℕ → ℕ → Type
  /-- Output affine layer $\mathcal{A}^{(L+1)} : \mathbb{R}^m \to \mathbb{R}^n$. -/
  | output {m n : ℕ} (layer : AffineLayer m n) : FeedforwardLayer m n
  /-- Hidden affine layer $\mathcal{A} : \mathbb{R}^m \to \mathbb{R}^k$ followed by componentwise
  activation $\sigma$ and the remaining feedforward network. -/
  | hidden {m k n : ℕ} (layer : AffineLayer m k) (rest : FeedforwardLayer k n) :
      FeedforwardLayer m n

/-- Evaluation of a variable-width feedforward network `FeedforwardLayer m n` under scalar
activation `σ`, computing
$\mathcal{A}^{(L+1)} \circ \sigma \circ \cdots \circ \sigma \circ \mathcal{A}^{(1)}(x)$. -/
noncomputable def feedforwardEval {m n : ℕ} (σ : ℝ → ℝ) :
    FeedforwardLayer m n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  | .output L, x => L.eval x
  | .hidden L rest, x =>
    feedforwardEval σ rest (WithLp.toLp 2 (fun i ↦ σ (L.eval x i)))

/-- Evaluation of a single-layer feedforward output node `FeedforwardLayer.output L`. -/
@[simp, grind =]
theorem feedforwardEval_output {m n : ℕ} (σ : ℝ → ℝ) (L : AffineLayer m n)
    (x : EuclideanSpace ℝ (Fin m)) :
    feedforwardEval σ (.output L) x = L.eval x := rfl

/-- Evaluation step of a hidden layer `FeedforwardLayer.hidden L rest`. -/
@[simp, grind =]
theorem feedforwardEval_hidden {m k n : ℕ} (σ : ℝ → ℝ) (L : AffineLayer m k)
    (rest : FeedforwardLayer k n) (x : EuclideanSpace ℝ (Fin m)) :
    feedforwardEval σ (.hidden L rest) x =
      feedforwardEval σ rest (WithLp.toLp 2 (fun i ↦ σ (L.eval x i))) := rfl

namespace FeedforwardLayer

/-- Total scalar parameter count $\sum_{l=1}^{L+1} (H_{l-1} + 1) H_l$ of a variable-width
feedforward network. -/
def paramCount : {m n : ℕ} → FeedforwardLayer m n → ℕ
  | m, n, .output _ => AffineLayer.paramCount m n
  | m, _, .hidden (k := k) _ rest => AffineLayer.paramCount m k + rest.paramCount

/-- Parameter count of a single output layer `FeedforwardLayer.output L`. -/
@[simp, grind =]
theorem paramCount_output {m n : ℕ} (L : AffineLayer m n) :
    (FeedforwardLayer.output L).paramCount = AffineLayer.paramCount m n := rfl

/-- Parameter count recurrence for `FeedforwardLayer.hidden L rest`. -/
@[simp, grind =]
theorem paramCount_hidden {m k n : ℕ} (L : AffineLayer m k) (rest : FeedforwardLayer k n) :
    (FeedforwardLayer.hidden L rest).paramCount =
      AffineLayer.paramCount m k + rest.paramCount := rfl

/-- Construct a `FeedforwardLayer` from a depth `L`, width profile `H : Fin (L + 2) → ℕ`, and
indexed affine layers `A`. -/
def ofChain :
    (L : ℕ) → (H : Fin (L + 2) → ℕ) →
    ((l : Fin (L + 1)) → AffineLayer (H l.castSucc) (H l.succ)) →
    FeedforwardLayer (H 0) (H (Fin.last (L + 1)))
  | 0, _, A => .output (A 0)
  | L + 1, H, A =>
    .hidden (A 0) (ofChain L (fun i ↦ H i.succ) (fun l ↦ A l.succ))

/-- Exact parameter-count formula $N_p = \sum_{l=1}^{L+1} (H_{l-1} + 1) H_l$ for
`FeedforwardLayer.ofChain`. -/
theorem paramCount_ofChain :
    (L : ℕ) → (H : Fin (L + 2) → ℕ) →
    (A : (l : Fin (L + 1)) → AffineLayer (H l.castSucc) (H l.succ)) →
    (ofChain L H A).paramCount = ∑ l : Fin (L + 1), (H l.castSucc + 1) * H l.succ
  | 0, _, _ => by simp [ofChain, AffineLayer.paramCount_def]
  | L + 1, H, A => by
    change AffineLayer.paramCount (H 0) (H (Fin.succ 0)) +
      (ofChain L (fun i ↦ H i.succ) (fun l ↦ A l.succ)).paramCount =
      ∑ l : Fin (L + 2), (H l.castSucc + 1) * H l.succ
    rw [paramCount_ofChain L (fun i ↦ H i.succ) (fun l ↦ A l.succ),
      AffineLayer.paramCount_def]
    conv_rhs => rw [Fin.sum_univ_succ, Fin.castSucc_zero]
    rfl

end FeedforwardLayer

/-- Continuity of `feedforwardEval σ net` for any continuous activation `σ`. -/
@[fun_prop]
theorem continuous_feedforwardEval {m n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (net : FeedforwardLayer m n) : Continuous (feedforwardEval σ net) := by
  induction net with
  | output L => exact L.continuous_eval
  | @hidden m k n L rest ih =>
    have hlayer : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
        WithLp.toLp 2 (fun i : Fin k ↦ σ (L.eval x i))) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      exact hσ.comp ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).comp L.continuous_eval)
    exact ih.comp hlayer

end Architectures

/-! ### 3. Concrete ResNet Instantiations and Section 4 Range Existence -/

section ConcreteResNets

/-- Concrete `d`-dimensional ReLU ResNet of width `1` and depth `1` realizing the first coordinate
projection `x ↦ x 0` via an input projection, a zero residual block, and an identity output
layer. -/
noncomputable def unitBoxIdentityResNet (d : ℕ) [NeZero d] : ResNet d 1 1 where
  inputLayer :=
    { weight := Matrix.of fun _ j ↦ if j = (0 : Fin d) then 1 else 0
      bias := 0 }
  blocks := fun _ ↦ ⟨{ weight := 0, bias := 0 }⟩
  outputLayer := { weight := 1, bias := 0 }

/-- Under ReLU activation, `unitBoxIdentityResNet d` evaluates to `x 0` everywhere on `ℝ^d`. -/
@[simp, grind =]
theorem unitBoxIdentityResNet_eval (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    (unitBoxIdentityResNet d).eval relu x = x 0 := by
  rw [ResNet.eval_def, ResNet.hiddenState_succ_of_lt _ _ _ Nat.zero_lt_one,
    ResNet.hiddenState_zero]
  simp [unitBoxIdentityResNet, ResidualBlock.eval_apply, AffineLayer.eval_apply]

/-- Output range estimation for `unitBoxIdentityResNet d` over the unit hypercube `[0, 1]^d`:
all outputs lie in `[0, 1]` and both endpoints `0` and `1` are attained. -/
theorem isRangeEstimate_unitBoxIdentityResNet (d : ℕ) [NeZero d] :
    IsRangeEstimate ((unitBoxIdentityResNet d).eval relu)
      (boxSet (fun _ ↦ 0) (fun _ ↦ 1)) 0 1 := by
  refine (isRangeEstimate_iff _ _ _ _).mpr ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · rw [unitBoxIdentityResNet_eval]
    exact (mem_boxSet_iff _ _ _).mp hx 0
  · refine ⟨0, (mem_boxSet_iff _ _ _).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [unitBoxIdentityResNet_eval]
  · refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)),
      (mem_boxSet_iff _ _ _).mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp [unitBoxIdentityResNet_eval]

/-- Global minimum of `unitBoxIdentityResNet d` on `[0, 1]^d` is `0`, attained at the origin. -/
theorem unitBoxIdentityResNet_globalMin (d : ℕ) [NeZero d] :
    IsGlobalMinOn ((unitBoxIdentityResNet d).eval relu)
      (boxSet (fun _ ↦ 0) (fun _ ↦ 1)) 0 ∧
      sInf (((unitBoxIdentityResNet d).eval relu) '' boxSet (fun _ ↦ 0) (fun _ ↦ 1)) = 0 := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ boxSet (fun _ ↦ 0) (fun _ ↦ 1) :=
    (mem_boxSet_iff _ _ _).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hmin : IsGlobalMinOn ((unitBoxIdentityResNet d).eval relu)
      (boxSet (fun _ ↦ 0) (fun _ ↦ 1)) 0 := by
    refine (isGlobalMinOn_iff _ _ _).mpr ⟨h0_mem, fun x hx ↦ ?_⟩
    rw [unitBoxIdentityResNet_eval, unitBoxIdentityResNet_eval]
    exact ((mem_boxSet_iff _ _ _).mp hx 0).1
  refine ⟨hmin, le_antisymm ?_ ?_⟩
  · refine csInf_le ⟨0, ?_⟩ ⟨0, h0_mem, by simp⟩
    rintro y ⟨x, hx, rfl⟩
    rw [unitBoxIdentityResNet_eval]
    exact ((mem_boxSet_iff _ _ _).mp hx 0).1
  · refine le_csInf (((nonempty_boxSet_iff _ _).mpr fun _ ↦ zero_le_one).image _) ?_
    rintro y ⟨x, hx, rfl⟩
    rw [unitBoxIdentityResNet_eval]
    exact ((mem_boxSet_iff _ _ _).mp hx 0).1

/-- Concrete 1D ReLU ResNet of width `2` and depth `1` realizing the double-well piecewise-linear
function `x ↦ -6 * relu (x 0 - 1 / 2) + 4 * x 0`, which has global minimum `0` at `x 0 = 0` and a
strictly suboptimal local minimum `1` at `x 0 = 1` on `[0, 1]`. -/
noncomputable def doubleWellReLUResNet : ResNet 1 2 1 where
  inputLayer :=
    { weight := Matrix.of fun _ _ ↦ 1
      bias := 0 }
  blocks := fun _ ↦
    ⟨{ weight := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
       bias := fun i ↦ if i = 0 then -1 / 2 else 0 }⟩
  outputLayer :=
    { weight := Matrix.of fun _ j ↦ if j = 0 then -6 else 10
      bias := 0 }

/-- Under ReLU activation, `doubleWellReLUResNet` evaluates to `-6 * relu (x 0 - 1 / 2) + 4 * x 0`.
-/
@[simp, grind =]
theorem doubleWellReLUResNet_eval (x : EuclideanSpace ℝ (Fin 1)) :
    doubleWellReLUResNet.eval relu x = -6 * relu (x 0 - 1 / 2) + 4 * x 0 := by
  rw [ResNet.eval_def, ResNet.hiddenState_succ_of_lt _ _ _ Nat.zero_lt_one,
    ResNet.hiddenState_zero]
  simp only [doubleWellReLUResNet, ResidualBlock.eval_apply, AffineLayer.eval_apply,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Pi.zero_apply, add_zero, one_mul,
    Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, and_false,
    zero_mul, relu_zero, and_true]
  rw [show x 0 + (-1 : ℝ) / 2 = x 0 - 1 / 2 by ring]
  ring

/-- Global minimum of `doubleWellReLUResNet` on `[0, 1]` is `0`, attained at `0`. -/
theorem doubleWellReLUResNet_globalMin :
    IsGlobalMinOn (doubleWellReLUResNet.eval relu) (boxSet (fun _ ↦ 0) (fun _ ↦ 1)) 0 ∧
      doubleWellReLUResNet.eval relu 0 = 0 := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ boxSet (fun _ ↦ 0) (fun _ ↦ 1) :=
    (mem_boxSet_iff _ _ _).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have h0_val : doubleWellReLUResNet.eval relu 0 = 0 := by
    rw [doubleWellReLUResNet_eval]
    have hneg : (0 : EuclideanSpace ℝ (Fin 1)) 0 - 1 / 2 ≤ 0 := by
      change (0 : ℝ) - 1 / 2 ≤ 0
      norm_num
    rw [relu_of_nonpos hneg]
    simp
  refine ⟨(isGlobalMinOn_iff _ _ _).mpr ⟨h0_mem, fun x hx ↦ ?_⟩, h0_val⟩
  have hx0 := (mem_boxSet_iff _ _ _).mp hx 0
  rw [h0_val, doubleWellReLUResNet_eval]
  rcases le_total (x 0) (1 / 2) with hle | hge
  · rw [relu_of_nonpos (sub_nonpos.mpr hle)]
    linarith [hx0.1]
  · rw [relu_of_nonneg (sub_nonneg.mpr hge)]
    linarith [hx0.2]

/-- On `[0, 1]`, the endpoint `x₁ = (1)` is a local minimum of `doubleWellReLUResNet` with value
`1`, which is strictly above the global minimum `0`. -/
theorem doubleWellReLUResNet_localMin :
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    x₁ ∈ boxSet (fun _ ↦ 0) (fun _ ↦ 1) ∧
      doubleWellReLUResNet.eval relu x₁ = 1 ∧
      IsLocalMinOn (doubleWellReLUResNet.eval relu) (boxSet (fun _ ↦ 0) (fun _ ↦ 1)) x₁ ∧
      ¬ IsGlobalMinOn (doubleWellReLUResNet.eval relu) (boxSet (fun _ ↦ 0) (fun _ ↦ 1)) x₁ := by
  intro x₁
  have hx₁_mem : x₁ ∈ boxSet (fun _ ↦ 0) (fun _ ↦ 1) :=
    (mem_boxSet_iff _ _ _).mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hx₁_val : doubleWellReLUResNet.eval relu x₁ = 1 := by
    rw [doubleWellReLUResNet_eval]
    have hx₁0 : x₁ 0 = 1 := rfl
    rw [hx₁0, relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
    norm_num
  refine ⟨hx₁_mem, hx₁_val, ?_, ?_⟩
  · rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff]
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin (boxSet (fun _ ↦ 0) (fun _ ↦ 1))
        (Metric.ball_mem_nhds x₁ (by norm_num : (0 : ℝ) < 1 / 2))) ?_
    rintro y ⟨hy_box, hy_ball⟩
    have hy_dist : ‖y - x₁‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    have hy0_dist : |y 0 - 1| < 1 / 2 := by
      have hle : ‖(y - x₁) 0‖ ≤ ‖y - x₁‖ := PiLp.norm_apply_le (y - x₁) 0
      have hcoord : (y - x₁) 0 = y 0 - 1 := rfl
      rw [hcoord, Real.norm_eq_abs] at hle
      exact lt_of_le_of_lt hle hy_dist
    have hy0_ge : 1 / 2 ≤ y 0 := by linarith [(abs_lt.mp hy0_dist).1]
    have hy0_le : y 0 ≤ 1 := ((mem_boxSet_iff _ _ _).mp hy_box 0).2
    rw [Set.mem_ofPred_eq, hx₁_val, doubleWellReLUResNet_eval,
      relu_of_nonneg (sub_nonneg.mpr hy0_ge)]
    linarith
  · intro hglob
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ boxSet (fun _ ↦ 0) (fun _ ↦ 1) :=
      (mem_boxSet_iff _ _ _).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
    have hle := ((isGlobalMinOn_iff _ _ _).mp hglob).2 0 h0_mem
    rw [hx₁_val, doubleWellReLUResNet_globalMin.2] at hle
    norm_num at hle

/-- Exact output range `[0, 2]` of `doubleWellReLUResNet` over `[0, 1]`. -/
theorem isRangeEstimate_doubleWellReLUResNet :
    IsRangeEstimate (doubleWellReLUResNet.eval relu) (boxSet (fun _ ↦ 0) (fun _ ↦ 1)) 0 2 := by
  refine (isRangeEstimate_iff _ _ _ _).mpr ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · have hx0 := (mem_boxSet_iff _ _ _).mp hx 0
    rw [doubleWellReLUResNet_eval]
    rcases le_total (x 0) (1 / 2) with hle | hge
    · rw [relu_of_nonpos (sub_nonpos.mpr hle)]
      exact ⟨by linarith [hx0.1], by linarith⟩
    · rw [relu_of_nonneg (sub_nonneg.mpr hge)]
      exact ⟨by linarith [hx0.2], by linarith⟩
  · exact ⟨0, (mem_boxSet_iff _ _ _).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      doubleWellReLUResNet_globalMin.2⟩
  · refine ⟨WithLp.toLp 2 (fun _ ↦ 1 / 2),
      (mem_boxSet_iff _ _ _).mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [doubleWellReLUResNet_eval]
    have hhalf : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) 0 = 1 / 2 := rfl
    rw [hhalf, sub_self, relu_zero]
    norm_num

end ConcreteResNets

section RangeExistence

/-- Existence of a global minimizer (`GlobalMinSet`) for any `ResNet` with a continuous activation
function `σ` on any nonempty hypercube `boxSet l u`. -/
theorem exists_globalMinOn_resNet_boxSet {d width depth : ℕ} (net : ResNet d width depth)
    {σ : ℝ → ℝ} (hσ : Continuous σ) {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j) :
    (GlobalMinSet (net.eval σ) (boxSet l u)).Nonempty :=
  exists_globalMinOn_of_continuousOn (isCompact_boxSet l u)
    ((nonempty_boxSet_iff l u).mpr hlu) (net.continuous_eval hσ).continuousOn

/-- Attainment of the canonical output range interval `[sInf, sSup]` for any `ResNet` with a
continuous activation function `σ` on any nonempty hypercube `boxSet l u`. -/
theorem isRangeEstimate_resNet_boxSet {d width depth : ℕ} (net : ResNet d width depth)
    {σ : ℝ → ℝ} (hσ : Continuous σ) {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j) :
    IsRangeEstimate (net.eval σ) (boxSet l u)
      (sInf (net.eval σ '' boxSet l u)) (sSup (net.eval σ '' boxSet l u)) :=
  isRangeEstimate_boxSet_of_continuous hlu (net.continuous_eval hσ)

/-- Existence of a global minimizer on `boxSet l u` for any ReLU `ResNet`. -/
theorem exists_globalMinOn_resNet_relu_boxSet {d width depth : ℕ} (net : ResNet d width depth)
    {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j) :
    (GlobalMinSet (net.eval relu) (boxSet l u)).Nonempty :=
  exists_globalMinOn_resNet_boxSet net continuous_relu hlu

/-- Attainment of the canonical output range interval on `boxSet l u` for any ReLU `ResNet`. -/
theorem isRangeEstimate_resNet_relu_boxSet {d width depth : ℕ} (net : ResNet d width depth)
    {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j) :
    IsRangeEstimate (net.eval relu) (boxSet l u)
      (sInf (net.eval relu '' boxSet l u)) (sSup (net.eval relu '' boxSet l u)) :=
  isRangeEstimate_resNet_boxSet net continuous_relu hlu

/-- Existence of a global minimizer on `boxSet l u` for any sigmoid `ResNet`. -/
theorem exists_globalMinOn_resNet_sigmoid_boxSet {d width depth : ℕ} (net : ResNet d width depth)
    {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j) :
    (GlobalMinSet (net.eval Real.sigmoid) (boxSet l u)).Nonempty :=
  exists_globalMinOn_resNet_boxSet net continuous_sigmoid hlu

/-- Attainment of the canonical output range interval on `boxSet l u` for any sigmoid `ResNet`. -/
theorem isRangeEstimate_resNet_sigmoid_boxSet {d width depth : ℕ} (net : ResNet d width depth)
    {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j) :
    IsRangeEstimate (net.eval Real.sigmoid) (boxSet l u)
      (sInf (net.eval Real.sigmoid '' boxSet l u))
      (sSup (net.eval Real.sigmoid '' boxSet l u)) :=
  isRangeEstimate_resNet_boxSet net continuous_sigmoid hlu

/-- Existence of a global minimizer on `boxSet l u` for any tanh `ResNet`. -/
theorem exists_globalMinOn_resNet_tanh_boxSet {d width depth : ℕ} (net : ResNet d width depth)
    {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j) :
    (GlobalMinSet (net.eval Real.tanh) (boxSet l u)).Nonempty :=
  exists_globalMinOn_resNet_boxSet net continuous_tanh hlu

/-- Attainment of the canonical output range interval on `boxSet l u` for any tanh `ResNet`. -/
theorem isRangeEstimate_resNet_tanh_boxSet {d width depth : ℕ} (net : ResNet d width depth)
    {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j) :
    IsRangeEstimate (net.eval Real.tanh) (boxSet l u)
      (sInf (net.eval Real.tanh '' boxSet l u)) (sSup (net.eval Real.tanh '' boxSet l u)) :=
  isRangeEstimate_resNet_boxSet net continuous_tanh hlu

/-- Existence of a global minimizer on `boxSet l u` for any scalar-output `FeedforwardLayer` with
continuous activation `σ`. -/
theorem exists_globalMinOn_feedforward_boxSet {d : ℕ} (net : FeedforwardLayer d 1)
    {σ : ℝ → ℝ} (hσ : Continuous σ) {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j) :
    (GlobalMinSet (fun x ↦ feedforwardEval σ net x 0) (boxSet l u)).Nonempty :=
  exists_globalMinOn_of_continuousOn (isCompact_boxSet l u)
    ((nonempty_boxSet_iff l u).mpr hlu)
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      (continuous_feedforwardEval hσ net)).continuousOn

/-- Attainment of the canonical output range interval on `boxSet l u` for any scalar-output
`FeedforwardLayer` with continuous activation `σ`. -/
theorem isRangeEstimate_feedforward_boxSet {d : ℕ} (net : FeedforwardLayer d 1)
    {σ : ℝ → ℝ} (hσ : Continuous σ) {l u : Fin d → ℝ} (hlu : ∀ j, l j ≤ u j) :
    IsRangeEstimate (fun x ↦ feedforwardEval σ net x 0) (boxSet l u)
      (sInf ((fun x ↦ feedforwardEval σ net x 0) '' boxSet l u))
      (sSup ((fun x ↦ feedforwardEval σ net x 0) '' boxSet l u)) :=
  isRangeEstimate_boxSet_of_continuous hlu
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      (continuous_feedforwardEval hσ net))

end RangeExistence

/-! ### 4. Experimental Benchmark Functions -/

section Benchmarks

/-- Two-dimensional Ackley benchmark function:
$$f(x_1, x_2) = -20 \exp\left(-0.2 \sqrt{0.5(x_1^2 + x_2^2)}\right)
  - \exp\left(0.5(\cos 2\pi x_1 + \cos 2\pi x_2)\right) + e + 20.$$ -/
noncomputable def ackleyFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -20 * Real.exp (-0.2 * Real.sqrt (0.5 * (x 0 ^ 2 + x 1 ^ 2))) -
    Real.exp (0.5 * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1))) +
    Real.exp 1 + 20

/-- Definitional unfolding of `ackleyFn`. -/
theorem ackleyFn_def (x : EuclideanSpace ℝ (Fin 2)) :
    ackleyFn x =
      -20 * Real.exp (-0.2 * Real.sqrt (0.5 * (x 0 ^ 2 + x 1 ^ 2))) -
        Real.exp (0.5 * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1))) +
        Real.exp 1 + 20 := rfl

/-- Continuity of the 2D Ackley benchmark function `ackleyFn`. -/
@[fun_prop]
theorem continuous_ackleyFn : Continuous ackleyFn := by
  have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hx1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      -20 * Real.exp (-0.2 * Real.sqrt (0.5 * (x 0 ^ 2 + x 1 ^ 2)))) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.mul ((hx0.pow 2).add (hx1.pow 2))))))
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (0.5 * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1)))) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((Real.continuous_cos.comp (continuous_const.mul hx0)).add
        (Real.continuous_cos.comp (continuous_const.mul hx1))))
  exact ((h1.sub h2).add continuous_const).add continuous_const

/-- Evaluation of the Ackley function at the origin: `ackleyFn 0 = 0`. -/
@[simp, grind =]
theorem ackleyFn_zero : ackleyFn 0 = 0 := by
  rw [ackleyFn_def]
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_zero, Real.sqrt_zero, Real.exp_zero, Real.cos_zero]
  norm_num

/-- Nonnegativity of `ackleyFn` everywhere on `ℝ^2`. -/
theorem ackleyFn_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ackleyFn x := by
  rw [ackleyFn_def]
  have harg1 : -0.2 * Real.sqrt (0.5 * (x 0 ^ 2 + x 1 ^ 2)) ≤ 0 := by
    have hsqrt : 0 ≤ Real.sqrt (0.5 * (x 0 ^ 2 + x 1 ^ 2)) := Real.sqrt_nonneg _
    linarith
  have hexp1 : Real.exp (-0.2 * Real.sqrt (0.5 * (x 0 ^ 2 + x 1 ^ 2))) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr harg1
  have harg2 : 0.5 * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1)) ≤ 1 := by
    have hc0 : Real.cos (2 * Real.pi * x 0) ≤ 1 := Real.cos_le_one _
    have hc1 : Real.cos (2 * Real.pi * x 1) ≤ 1 := Real.cos_le_one _
    linarith
  have hexp2 : Real.exp (0.5 * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1))) ≤
      Real.exp 1 :=
    Real.exp_le_exp.mpr harg2
  linarith

/-- The origin `0` is a global minimizer of `ackleyFn` on the hypercube `[-4, 4]^2`. -/
theorem isGlobalMinOn_ackleyFn_zero :
    IsGlobalMinOn ackleyFn (boxSet (fun _ ↦ -4) (fun _ ↦ 4)) 0 := by
  refine (isGlobalMinOn_iff _ _ _).mpr
    ⟨(mem_boxSet_iff _ _ _).mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, fun x _ ↦ ?_⟩
  rw [ackleyFn_zero]
  exact ackleyFn_nonneg x

/-- Two-dimensional Drop-Wave benchmark function:
$$f(x_1, x_2) = -\frac{1 + \cos\left(12 \sqrt{x_1^2 + x_2^2}\right)}{0.5(x_1^2 + x_2^2) + 2}.$$
-/
noncomputable def dropWaveFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 + Real.cos (12 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2))) / (0.5 * (x 0 ^ 2 + x 1 ^ 2) + 2)

/-- Definitional unfolding of `dropWaveFn`. -/
theorem dropWaveFn_def (x : EuclideanSpace ℝ (Fin 2)) :
    dropWaveFn x =
      -(1 + Real.cos (12 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2))) /
        (0.5 * (x 0 ^ 2 + x 1 ^ 2) + 2) := rfl

/-- Continuity of the 2D Drop-Wave benchmark function `dropWaveFn`. -/
@[fun_prop]
theorem continuous_dropWaveFn : Continuous dropWaveFn := by
  have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hx1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hsq : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2) :=
    (hx0.pow 2).add (hx1.pow 2)
  have hnum : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      -(1 + Real.cos (12 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)))) :=
    (continuous_const.add
      (Real.continuous_cos.comp (continuous_const.mul (Real.continuous_sqrt.comp hsq)))).neg
  have hden : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      0.5 * (x 0 ^ 2 + x 1 ^ 2) + 2) :=
    (continuous_const.mul hsq).add continuous_const
  refine hnum.div hden fun x ↦ ?_
  have hpos : 0 < 0.5 * (x 0 ^ 2 + x 1 ^ 2) + 2 := by positivity
  exact hpos.ne'

/-- Evaluation of the Drop-Wave function at the origin: `dropWaveFn 0 = -1`. -/
@[simp, grind =]
theorem dropWaveFn_zero : dropWaveFn 0 = -1 := by
  rw [dropWaveFn_def]
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_zero, mul_zero, Real.cos_zero, zero_add]
  norm_num

/-- Global lower bound `dropWaveFn x ≥ -1` everywhere on `ℝ^2`. -/
theorem dropWaveFn_ge_neg_one (x : EuclideanSpace ℝ (Fin 2)) : -1 ≤ dropWaveFn x := by
  rw [dropWaveFn_def]
  have hden_pos : 0 < 0.5 * (x 0 ^ 2 + x 1 ^ 2) + 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  have hcos : Real.cos (12 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) ≤ 1 := Real.cos_le_one _
  have hsq : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  linarith

/-- The origin `0` is a global minimizer of `dropWaveFn` on `[-5.12, 5.12]^2`. -/
theorem isGlobalMinOn_dropWaveFn_zero :
    IsGlobalMinOn dropWaveFn (boxSet (fun _ ↦ -5.12) (fun _ ↦ 5.12)) 0 := by
  refine (isGlobalMinOn_iff _ _ _).mpr
    ⟨(mem_boxSet_iff _ _ _).mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, fun x _ ↦ ?_⟩
  rw [dropWaveFn_zero]
  exact dropWaveFn_ge_neg_one x

/-- Three-dimensional benchmark function with eight global minima:
$$f(x_1, x_2, x_3) = (x_1^2 - 1)^2 + (x_2^2 - 1)^2 + (x_3^2 - 1)^2.$$ -/
noncomputable def multiGlobalMinFn (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x 0 ^ 2 - 1) ^ 2 + (x 1 ^ 2 - 1) ^ 2 + (x 2 ^ 2 - 1) ^ 2

/-- Definitional unfolding of `multiGlobalMinFn`. -/
theorem multiGlobalMinFn_def (x : EuclideanSpace ℝ (Fin 3)) :
    multiGlobalMinFn x = (x 0 ^ 2 - 1) ^ 2 + (x 1 ^ 2 - 1) ^ 2 + (x 2 ^ 2 - 1) ^ 2 := rfl

/-- Continuity of the 3D multiple-global-minima benchmark function `multiGlobalMinFn`. -/
@[fun_prop]
theorem continuous_multiGlobalMinFn : Continuous multiGlobalMinFn := by
  have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
  have hx1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
  have hx2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
  exact ((((hx0.pow 2).sub continuous_const).pow 2).add
    (((hx1.pow 2).sub continuous_const).pow 2)).add
    (((hx2.pow 2).sub continuous_const).pow 2)

/-- Nonnegativity of `multiGlobalMinFn` everywhere on `ℝ^3`. -/
theorem multiGlobalMinFn_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ multiGlobalMinFn x := by
  rw [multiGlobalMinFn_def]
  positivity

/-- Exact characterization of the zero level set of `multiGlobalMinFn`: `multiGlobalMinFn x = 0`
if and only if every coordinate equals `1` or `-1`. -/
theorem multiGlobalMinFn_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    multiGlobalMinFn x = 0 ↔ ∀ j : Fin 3, x j = 1 ∨ x j = -1 := by
  rw [multiGlobalMinFn_def]
  have h12 : (x 0 ^ 2 - 1) ^ 2 + (x 1 ^ 2 - 1) ^ 2 + (x 2 ^ 2 - 1) ^ 2 = 0 ↔
      ((x 0 ^ 2 - 1) ^ 2 + (x 1 ^ 2 - 1) ^ 2 = 0) ∧ (x 2 ^ 2 - 1) ^ 2 = 0 :=
    add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)
  have h01 : (x 0 ^ 2 - 1) ^ 2 + (x 1 ^ 2 - 1) ^ 2 = 0 ↔
      (x 0 ^ 2 - 1) ^ 2 = 0 ∧ (x 1 ^ 2 - 1) ^ 2 = 0 :=
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcoord : ∀ t : ℝ, (t ^ 2 - 1) ^ 2 = 0 ↔ t = 1 ∨ t = -1 := fun t ↦ by
    rw [sq_eq_zero_iff, sub_eq_zero, sq_eq_one_iff]
  rw [h12, h01, hcoord, hcoord, hcoord]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  · intro hj
    exact ⟨⟨hj 0, hj 1⟩, hj 2⟩

/-- Each of the 8 sign combinations `(±1, ±1, ±1)` lies in the global minimum set of
`multiGlobalMinFn` on the hypercube `[-3, 3]^3`. -/
theorem mem_globalMinSet_multiGlobalMinFn_sign (s : Fin 3 → Bool) :
    WithLp.toLp 2 (fun j : Fin 3 ↦ if s j then (1 : ℝ) else -1) ∈
      GlobalMinSet multiGlobalMinFn (boxSet (fun _ ↦ -3) (fun _ ↦ 3)) := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j : Fin 3 ↦ if s j then (1 : ℝ) else -1)
  have hx_mem : x ∈ boxSet (fun _ ↦ -3) (fun _ ↦ 3) := by
    refine (mem_boxSet_iff _ _ _).mpr fun j ↦ ?_
    change (-3 : ℝ) ≤ (if s j then (1 : ℝ) else -1) ∧
      (if s j then (1 : ℝ) else -1) ≤ 3
    cases s j <;> norm_num
  have hx_zero : multiGlobalMinFn x = 0 := by
    refine (multiGlobalMinFn_eq_zero_iff x).mpr fun j ↦ ?_
    change (if s j then (1 : ℝ) else -1) = 1 ∨ (if s j then (1 : ℝ) else -1) = -1
    cases s j <;> simp
  rw [mem_globalMinSet_iff, isGlobalMinOn_iff]
  refine ⟨hx_mem, fun y _ ↦ ?_⟩
  rw [hx_zero]
  exact multiGlobalMinFn_nonneg y

/-- Complete characterization of `GlobalMinSet multiGlobalMinFn` on `[-3, 3]^3` as the 8-point
set `{x | ∀ j, x j = 1 ∨ x j = -1}`. -/
theorem mem_globalMinSet_multiGlobalMinFn_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ GlobalMinSet multiGlobalMinFn (boxSet (fun _ ↦ -3) (fun _ ↦ 3)) ↔
      ∀ j : Fin 3, x j = 1 ∨ x j = -1 := by
  constructor
  · intro hx
    have hx' := (isGlobalMinOn_iff _ _ _).mp ((mem_globalMinSet_iff _ _ _).mp hx)
    have hones := (isGlobalMinOn_iff _ _ _).mp ((mem_globalMinSet_iff _ _ _).mp
      (mem_globalMinSet_multiGlobalMinFn_sign (fun _ ↦ true)))
    have hle : multiGlobalMinFn x ≤ 0 := by
      have hmin := hx'.2 _ hones.1
      have hzero : multiGlobalMinFn (WithLp.toLp 2 (fun j : Fin 3 ↦
          if (fun _ : Fin 3 ↦ true) j then (1 : ℝ) else -1)) = 0 := by
        rw [multiGlobalMinFn_eq_zero_iff]
        intro j
        left
        rfl
      linarith
    exact (multiGlobalMinFn_eq_zero_iff x).mp (le_antisymm hle (multiGlobalMinFn_nonneg x))
  · intro hpm
    have hx_mem : x ∈ boxSet (fun _ ↦ -3) (fun _ ↦ 3) := by
      refine (mem_boxSet_iff _ _ _).mpr fun j ↦ ?_
      rcases hpm j with hj | hj <;> rw [hj] <;> norm_num
    rw [mem_globalMinSet_iff, isGlobalMinOn_iff]
    refine ⟨hx_mem, fun y _ ↦ ?_⟩
    rw [(multiGlobalMinFn_eq_zero_iff x).mpr hpm]
    exact multiGlobalMinFn_nonneg y

end Benchmarks

end Papers.arxiv_2407_02700
