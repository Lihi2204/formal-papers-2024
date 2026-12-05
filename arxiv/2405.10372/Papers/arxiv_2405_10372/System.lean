module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianglin Lan, "Efficient model predictive
   control for nonlinear systems modelled by deep neural networks", arXiv:2405.10372 (v1),
   https://arxiv.org/abs/2405.10372. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Neural-Network-Modelled Discrete-Time Systems and Interval Arithmetic Bounds

Formalizes the discrete-time nonlinear dynamic system modelled by a feedforward ReLU neural
network (`\eqref{eq:sys dyn}`–`\eqref{eq:NN}`), box constraints on states and inputs
(`\eqref{constraints}`), and interval arithmetic bound propagation across hidden and output layers
(`\eqref{eq:IA bounds}`), together with the soundness theorem proving that interval arithmetic
bounds enclose all pre-activations, post-activations, and network outputs on `𝒳 × 𝒰`.

## Main declarations

- `Papers.«arxiv-2405.10372».inBox`: coordinatewise box containment `l ≤ v ≤ u`.
- `Papers.«arxiv-2405.10372».concatStateInput`: column-vector concatenation `[xᵀ, uᵀ]ᵀ`.
- `Papers.«arxiv-2405.10372».NNDynamicSystem`: discrete-time control system
  `x(t+1) = A x(t) + B u(t) + D f_nn(x(t), u(t))`, `y(t) = C x(t)` with box constraints.
- `Papers.«arxiv-2405.10372».posPartMatrix`, `Papers.«arxiv-2405.10372».negPartMatrix`:
  elementwise positive and negative matrix parts `W⁺ = max(W, 0)` and `W⁻ = min(W, 0)`.
- `Papers.«arxiv-2405.10372».chainIAOutputBounds`, `Papers.«arxiv-2405.10372».chainPreActBounds`:
  recursive interval arithmetic lower/upper bound propagation for `NeuralNetwork.ANNChain`.
- `Papers.«arxiv-2405.10372».NNDynamicSystem.iaOutputBounds_sound`: soundness of interval arithmetic
  output bounds on `𝒳 × 𝒰`.

## Source correspondence

- `sections/preliminary.tex`, `\eqref{eq:sys dyn}`–`\eqref{eq:IA bounds}` (`arXiv:2405.10372v1`).
-/

public section

namespace Papers.arxiv_2405_10372

open NeuralNetwork

/-! ### Coordinatewise Box Constraints and State-Input Concatenation -/

/-- Coordinatewise box containment `l ≤ v ≤ u` in `ℝ^d`. -/
def inBox {d : ℕ} (l u v : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, l i ≤ v i ∧ v i ≤ u i

lemma inBox_def {d : ℕ} (l u v : Fin d → ℝ) :
    inBox l u v = ∀ i : Fin d, l i ≤ v i ∧ v i ≤ u i := by
  dsimp [inBox]

@[simp, grind =]
lemma inBox_iff {d : ℕ} {l u v : Fin d → ℝ} :
    inBox l u v ↔ ∀ i : Fin d, l i ≤ v i ∧ v i ≤ u i := by
  dsimp [inBox]; exact Iff.rfl

/-- Elementwise minimum of two vectors in `ℝ^d`. -/
def vecMin {d : ℕ} (a b : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ min (a i) (b i)

@[simp, grind =]
lemma vecMin_apply {d : ℕ} (a b : Fin d → ℝ) (i : Fin d) :
    vecMin a b i = min (a i) (b i) := by
  dsimp [vecMin]

lemma vecMin_def {d : ℕ} (a b : Fin d → ℝ) : vecMin a b = fun i ↦ min (a i) (b i) := by
  funext i; exact vecMin_apply a b i

/-- Elementwise maximum of two vectors in `ℝ^d`. -/
def vecMax {d : ℕ} (a b : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ max (a i) (b i)

@[simp, grind =]
lemma vecMax_apply {d : ℕ} (a b : Fin d → ℝ) (i : Fin d) :
    vecMax a b i = max (a i) (b i) := by
  dsimp [vecMax]

lemma vecMax_def {d : ℕ} (a b : Fin d → ℝ) : vecMax a b = fun i ↦ max (a i) (b i) := by
  funext i; exact vecMax_apply a b i

/-- ReLU preserves box containment: `l ≤ v ≤ u` implies `relu(l) ≤ relu(v) ≤ relu(u)`. -/
theorem inBox_multidimAct_relu {d : ℕ} {l u v : Fin d → ℝ} (hv : inBox l u v) :
    inBox (multidimAct relu l) (multidimAct relu u) (multidimAct relu v) := by
  intro i
  rcases hv i with ⟨hlv, hvu⟩
  simp only [multidimAct_apply, relu_def]
  exact ⟨max_le_max_right 0 hlv, max_le_max_right 0 hvu⟩

/-- Concatenation `[xᵀ, uᵀ]ᵀ ∈ ℝ^{n+m}` of state `x ∈ ℝ^n` and control input `u ∈ ℝ^m`. -/
def concatStateInput {n m : ℕ} (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin (n + m) → ℝ :=
  Fin.append x u

lemma concatStateInput_def {n m : ℕ} (x : Fin n → ℝ) (u : Fin m → ℝ) :
    concatStateInput x u = Fin.append x u := by
  dsimp [concatStateInput]

@[simp, grind =]
lemma concatStateInput_castAdd {n m : ℕ} (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) :
    concatStateInput x u (Fin.castAdd m i) = x i := by
  dsimp [concatStateInput]; exact Fin.append_left x u i

@[simp, grind =]
lemma concatStateInput_natAdd {n m : ℕ} (x : Fin n → ℝ) (u : Fin m → ℝ) (j : Fin m) :
    concatStateInput x u (Fin.natAdd n j) = u j := by
  dsimp [concatStateInput]; exact Fin.append_right x u j

/-- Box containment of `[xᵀ, uᵀ]ᵀ` in `[l_x, l_u] × [u_x, u_u]` is equivalent to box containment
of `x` and `u` separately. -/
theorem inBox_concatStateInput_iff {n m : ℕ}
    {lx ux x : Fin n → ℝ} {lu uu u : Fin m → ℝ} :
    inBox (concatStateInput lx lu) (concatStateInput ux uu) (concatStateInput x u) ↔
      inBox lx ux x ∧ inBox lu uu u := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa using h (Fin.castAdd m i)
    · simpa using h (Fin.natAdd n j)
  · rintro ⟨hx, hu⟩ k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using hx i
    · simpa using hu j

/-! ### Discrete-Time NN-Modelled Dynamic System -/

/-- Discrete-time dynamic system `x(t+1) = A x(t) + B u(t) + D f_nn(x(t), u(t))`, `y(t) = C x(t)`
modelled by a feedforward ReLU neural network `net : NeuralNetwork.ANN` subject to state and input
box constraints `x ∈ [xLower, xUpper]` and `u ∈ [uLower, uUpper]`. -/
structure NNDynamicSystem (n m p s : ℕ) where
  /-- State transition matrix `A ∈ ℝ^{n × n}`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Control input matrix `B ∈ ℝ^{n × m}`. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- Nonlinearity coupling matrix `D ∈ ℝ^{n × s}`. -/
  D : Matrix (Fin n) (Fin s) ℝ
  /-- Output measurement matrix `C ∈ ℝ^{p × n}`. -/
  C : Matrix (Fin p) (Fin n) ℝ
  /-- Feedforward neural network modelling the nonlinear dynamics. -/
  net : ANN
  /-- Compatibility of network input dimension with `n + m`. -/
  hin : net.inDim = n + m
  /-- Compatibility of network output dimension with `s`. -/
  hout : net.outDim = s
  /-- Lower bound vector `x̲` of the state constraint box `𝒳`. -/
  xLower : Fin n → ℝ
  /-- Upper bound vector `x̄` of the state constraint box `𝒳`. -/
  xUpper : Fin n → ℝ
  /-- Lower bound vector `u̲` of the control constraint box `𝒰`. -/
  uLower : Fin m → ℝ
  /-- Upper bound vector `ū` of the control constraint box `𝒰`. -/
  uUpper : Fin m → ℝ

namespace NNDynamicSystem

variable {n m p s : ℕ} (sys : NNDynamicSystem n m p s)

/-- Admissible state constraint set `𝒳 = {x ∈ ℝ^n | x̲ ≤ x ≤ x̄}`. -/
def stateConstraintSet : Set (Fin n → ℝ) :=
  {x | inBox sys.xLower sys.xUpper x}

lemma stateConstraintSet_def :
    sys.stateConstraintSet = {x | inBox sys.xLower sys.xUpper x} := by
  dsimp [stateConstraintSet]

@[simp, grind =]
lemma mem_stateConstraintSet_iff {x : Fin n → ℝ} :
    x ∈ sys.stateConstraintSet ↔ inBox sys.xLower sys.xUpper x := by
  dsimp [stateConstraintSet]; exact Iff.rfl

/-- Admissible input constraint set `𝒰 = {u ∈ ℝ^m | u̲ ≤ u ≤ ū}`. -/
def inputConstraintSet : Set (Fin m → ℝ) :=
  {u | inBox sys.uLower sys.uUpper u}

lemma inputConstraintSet_def :
    sys.inputConstraintSet = {u | inBox sys.uLower sys.uUpper u} := by
  dsimp [inputConstraintSet]

@[simp, grind =]
lemma mem_inputConstraintSet_iff {u : Fin m → ℝ} :
    u ∈ sys.inputConstraintSet ↔ inBox sys.uLower sys.uUpper u := by
  dsimp [inputConstraintSet]; exact Iff.rfl

/-- Evaluate the ReLU neural network `f_nn(x, u) ∈ ℝ^s` on `(x, u)`. -/
def nnEval (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin s → ℝ :=
  sys.net.realizeAt relu sys.hin sys.hout (concatStateInput x u)

lemma nnEval_def (x : Fin n → ℝ) (u : Fin m → ℝ) :
    sys.nnEval x u = sys.net.realizeAt relu sys.hin sys.hout (concatStateInput x u) := by
  dsimp [nnEval]

/-- One-step discrete-time state update `A x + B u + D f_nn(x, u)`. -/
def stateStep (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  sys.A.mulVec x + sys.B.mulVec u + sys.D.mulVec (sys.nnEval x u)

lemma stateStep_def (x : Fin n → ℝ) (u : Fin m → ℝ) :
    sys.stateStep x u = sys.A.mulVec x + sys.B.mulVec u + sys.D.mulVec (sys.nnEval x u) := by
  dsimp [stateStep]

/-- Measured system output `y = C x`. -/
def outputAt (x : Fin n → ℝ) : Fin p → ℝ :=
  sys.C.mulVec x

lemma outputAt_def (x : Fin n → ℝ) : sys.outputAt x = sys.C.mulVec x := by
  dsimp [outputAt]

end NNDynamicSystem

/-! ### Interval Arithmetic Bound Propagation -/

/-- Elementwise positive part `W⁺ = max(W, 0)` of a real matrix `W`. -/
def posPartMatrix {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) : Matrix (Fin r) (Fin c) ℝ :=
  Matrix.of fun i j ↦ max (W i j) 0

lemma posPartMatrix_def {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) :
    posPartMatrix W = Matrix.of fun i j ↦ max (W i j) 0 := by
  dsimp [posPartMatrix]

@[simp, grind =]
lemma posPartMatrix_apply {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    posPartMatrix W i j = max (W i j) 0 := by
  dsimp [posPartMatrix]

/-- Elementwise negative part `W⁻ = min(W, 0)` of a real matrix `W`. -/
def negPartMatrix {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) : Matrix (Fin r) (Fin c) ℝ :=
  Matrix.of fun i j ↦ min (W i j) 0

lemma negPartMatrix_def {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) :
    negPartMatrix W = Matrix.of fun i j ↦ min (W i j) 0 := by
  dsimp [negPartMatrix]

@[simp, grind =]
lemma negPartMatrix_apply {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    negPartMatrix W i j = min (W i j) 0 := by
  dsimp [negPartMatrix]

private lemma scalar_interval_mul_bounds {w l u v : ℝ} (hlv : l ≤ v) (hvu : v ≤ u) :
    max w 0 * l + min w 0 * u ≤ w * v ∧ w * v ≤ min w 0 * l + max w 0 * u := by
  rcases le_total 0 w with hw | hw
  · rw [max_eq_left hw, min_eq_right hw, zero_mul, add_zero, zero_mul, zero_add]
    exact ⟨mul_le_mul_of_nonneg_left hlv hw, mul_le_mul_of_nonneg_left hvu hw⟩
  · rw [max_eq_right hw, min_eq_left hw, zero_mul, zero_add, zero_mul, add_zero]
    exact ⟨mul_le_mul_of_nonpos_left hvu hw, mul_le_mul_of_nonpos_left hlv hw⟩

/-- Interval matrix-vector multiplication soundness: if `l ≤ v ≤ u`, then
`W⁺ l + W⁻ u ≤ W v ≤ W⁻ l + W⁺ u`. -/
theorem interval_mulVec_sound {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ)
    {l u v : Fin c → ℝ} (hv : inBox l u v) :
    inBox ((posPartMatrix W).mulVec l + (negPartMatrix W).mulVec u)
      ((negPartMatrix W).mulVec l + (posPartMatrix W).mulVec u) (W.mulVec v) := by
  intro i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, posPartMatrix_apply, negPartMatrix_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
  · exact (scalar_interval_mul_bounds (hv j).1 (hv j).2).1
  · exact (scalar_interval_mul_bounds (hv j).1 (hv j).2).2

/-- Interval affine layer propagation: maps input interval `[l, u]` to
`[W⁺ l + W⁻ u + b, W⁻ l + W⁺ u + b]`. -/
def affineLayerIABounds {m k : ℕ} (L : AffineLayer m k) (l u : Fin m → ℝ) :
    (Fin k → ℝ) × (Fin k → ℝ) :=
  ((posPartMatrix L.weight).mulVec l + (negPartMatrix L.weight).mulVec u + L.bias,
   (negPartMatrix L.weight).mulVec l + (posPartMatrix L.weight).mulVec u + L.bias)

lemma affineLayerIABounds_def {m k : ℕ} (L : AffineLayer m k) (l u : Fin m → ℝ) :
    affineLayerIABounds L l u =
      ((posPartMatrix L.weight).mulVec l + (negPartMatrix L.weight).mulVec u + L.bias,
       (negPartMatrix L.weight).mulVec l + (posPartMatrix L.weight).mulVec u + L.bias) := by
  dsimp [affineLayerIABounds]

/-- Soundness of single-layer affine interval arithmetic propagation. -/
theorem affineLayerIABounds_sound {m k : ℕ} (L : AffineLayer m k)
    {l u v : Fin m → ℝ} (hv : inBox l u v) :
    inBox (affineLayerIABounds L l u).1 (affineLayerIABounds L l u).2 (L.eval v) := by
  intro i
  have hmul := interval_mulVec_sound L.weight hv i
  simp only [affineLayerIABounds, AffineLayer.eval_apply, Pi.add_apply]
  exact ⟨add_le_add_left hmul.1 (L.bias i), add_le_add_left hmul.2 (L.bias i)⟩

/-- Recursive interval arithmetic output bounds `(f̲_nn, f̄_nn)` for an `ANNChain`. -/
def chainIAOutputBounds : {m k : ℕ} → ANNChain m k → (Fin m → ℝ) → (Fin m → ℝ) →
    (Fin k → ℝ) × (Fin k → ℝ)
  | _, _, ANNChain.single L, l, u => affineLayerIABounds L l u
  | _, _, ANNChain.cons head tail, l, u =>
    let pre := affineLayerIABounds head l u
    chainIAOutputBounds tail (multidimAct relu pre.1) (multidimAct relu pre.2)

@[simp, grind =]
lemma chainIAOutputBounds_single {m k : ℕ} (L : AffineLayer m k) (l u : Fin m → ℝ) :
    chainIAOutputBounds (ANNChain.single L) l u = affineLayerIABounds L l u := by
  dsimp [chainIAOutputBounds]

@[simp, grind =]
lemma chainIAOutputBounds_cons {m k r : ℕ} (head : AffineLayer m k) (tail : ANNChain k r)
    (l u : Fin m → ℝ) :
    chainIAOutputBounds (ANNChain.cons head tail) l u =
      chainIAOutputBounds tail
        (multidimAct relu (affineLayerIABounds head l u).1)
        (multidimAct relu (affineLayerIABounds head l u).2) := by
  dsimp [chainIAOutputBounds]

/-- Soundness of recursive interval arithmetic output propagation for an `ANNChain`. -/
theorem chainIAOutputBounds_sound :
    ∀ {m k : ℕ} (c : ANNChain m k) {l u v : Fin m → ℝ},
      inBox l u v →
      inBox (chainIAOutputBounds c l u).1 (chainIAOutputBounds c l u).2 (c.realize relu v)
  | _, _, ANNChain.single L, _, _, _, hv => affineLayerIABounds_sound L hv
  | _, _, ANNChain.cons head tail, _, _, _, hv => by
    rw [chainIAOutputBounds_cons, ANNChain.realize_cons]
    exact chainIAOutputBounds_sound tail
      (inBox_multidimAct_relu (affineLayerIABounds_sound head hv))

/-- Pre-activation interval bounds `(l̂ᵢ, ûᵢ)` at layer index `i` (`0 ≤ i < c.length`) of an
`ANNChain` starting from input box `[l, u]`. -/
def chainPreActBounds : {m k : ℕ} → (c : ANNChain m k) → (l u : Fin m → ℝ) → (i : ℕ) →
    (Fin (c.dimAt (i + 1)) → ℝ) × (Fin (c.dimAt (i + 1)) → ℝ)
  | _, _, ANNChain.single L, l, u, 0 => affineLayerIABounds L l u
  | _, _, ANNChain.single _, _, _, _ + 1 => (0, 0)
  | _, _, ANNChain.cons head _, l, u, 0 => affineLayerIABounds head l u
  | _, _, ANNChain.cons head tail, l, u, i + 1 =>
    let pre := affineLayerIABounds head l u
    chainPreActBounds tail (multidimAct relu pre.1) (multidimAct relu pre.2) i

@[simp, grind =]
lemma chainPreActBounds_single_zero {m k : ℕ} (L : AffineLayer m k) (l u : Fin m → ℝ) :
    chainPreActBounds (ANNChain.single L) l u 0 = affineLayerIABounds L l u := by
  dsimp [chainPreActBounds]

@[simp, grind =]
lemma chainPreActBounds_cons_zero {m k r : ℕ} (head : AffineLayer m k) (tail : ANNChain k r)
    (l u : Fin m → ℝ) :
    chainPreActBounds (ANNChain.cons head tail) l u 0 = affineLayerIABounds head l u := by
  dsimp [chainPreActBounds]

@[simp, grind =]
lemma chainPreActBounds_cons_succ {m k r : ℕ} (head : AffineLayer m k) (tail : ANNChain k r)
    (l u : Fin m → ℝ) (i : ℕ) :
    chainPreActBounds (ANNChain.cons head tail) l u (i + 1) =
      chainPreActBounds tail
        (multidimAct relu (affineLayerIABounds head l u).1)
        (multidimAct relu (affineLayerIABounds head l u).2) i := by
  dsimp [chainPreActBounds]

/-- Exact pre-activation vector `ẑᵢ` at layer index `i` (`0 ≤ i < c.length`) of an `ANNChain`. -/
def chainPreActAt : {m k : ℕ} → (c : ANNChain m k) → (v : Fin m → ℝ) → (i : ℕ) →
    Fin (c.dimAt (i + 1)) → ℝ
  | _, _, ANNChain.single L, v, 0 => L.eval v
  | _, _, ANNChain.single _, _, _ + 1 => 0
  | _, _, ANNChain.cons head _, v, 0 => head.eval v
  | _, _, ANNChain.cons head tail, v, i + 1 =>
    chainPreActAt tail (multidimAct relu (head.eval v)) i

@[simp, grind =]
lemma chainPreActAt_single_zero {m k : ℕ} (L : AffineLayer m k) (v : Fin m → ℝ) :
    chainPreActAt (ANNChain.single L) v 0 = L.eval v := by
  dsimp [chainPreActAt]

@[simp, grind =]
lemma chainPreActAt_cons_zero {m k r : ℕ} (head : AffineLayer m k) (tail : ANNChain k r)
    (v : Fin m → ℝ) :
    chainPreActAt (ANNChain.cons head tail) v 0 = head.eval v := by
  dsimp [chainPreActAt]

@[simp, grind =]
lemma chainPreActAt_cons_succ {m k r : ℕ} (head : AffineLayer m k) (tail : ANNChain k r)
    (v : Fin m → ℝ) (i : ℕ) :
    chainPreActAt (ANNChain.cons head tail) v (i + 1) =
      chainPreActAt tail (multidimAct relu (head.eval v)) i := by
  dsimp [chainPreActAt]

/-- Soundness of pre-activation interval bounds at every layer `i` of an `ANNChain`. -/
theorem chainPreActBounds_sound :
    ∀ {m k : ℕ} (c : ANNChain m k) {l u v : Fin m → ℝ},
      inBox l u v → ∀ i : ℕ,
      inBox (chainPreActBounds c l u i).1 (chainPreActBounds c l u i).2 (chainPreActAt c v i)
  | _, _, ANNChain.single L, _, _, _, hv, 0 => affineLayerIABounds_sound L hv
  | _, _, ANNChain.single _, _, _, _, _, _ + 1 => fun _ ↦ ⟨le_rfl, le_rfl⟩
  | _, _, ANNChain.cons head _, _, _, _, hv, 0 => affineLayerIABounds_sound head hv
  | _, _, ANNChain.cons head tail, _, _, _, hv, i + 1 => by
    rw [chainPreActBounds_cons_succ, chainPreActAt_cons_succ]
    exact chainPreActBounds_sound tail
      (inBox_multidimAct_relu (affineLayerIABounds_sound head hv)) i

namespace NNDynamicSystem

variable {n m p s : ℕ} (sys : NNDynamicSystem n m p s)

/-- Interval arithmetic lower and upper output bounds `(f̲_nn, f̄_nn)` for `sys.nnEval` over
`𝒳 × 𝒰` (`\eqref{eq:IA bounds}`). -/
def iaOutputBounds : (Fin s → ℝ) × (Fin s → ℝ) :=
  let l₀ : Fin sys.net.inDim → ℝ :=
    castVec sys.hin (concatStateInput sys.xLower sys.uLower)
  let u₀ : Fin sys.net.inDim → ℝ :=
    castVec sys.hin (concatStateInput sys.xUpper sys.uUpper)
  let res := chainIAOutputBounds sys.net.chain l₀ u₀
  (castVec sys.hout.symm res.1, castVec sys.hout.symm res.2)

lemma iaOutputBounds_def :
    sys.iaOutputBounds =
      let l₀ : Fin sys.net.inDim → ℝ :=
        castVec sys.hin (concatStateInput sys.xLower sys.uLower)
      let u₀ : Fin sys.net.inDim → ℝ :=
        castVec sys.hin (concatStateInput sys.xUpper sys.uUpper)
      let res := chainIAOutputBounds sys.net.chain l₀ u₀
      (castVec sys.hout.symm res.1, castVec sys.hout.symm res.2) := by
  dsimp [iaOutputBounds]

/-- Pre-activation interval bounds `(l̂ᵢ, ûᵢ)` at layer index `i` of `sys.net` over `𝒳 × 𝒰`. -/
def iaPreActBounds (i : ℕ) :
    (Fin (sys.net.dimAt (i + 1)) → ℝ) × (Fin (sys.net.dimAt (i + 1)) → ℝ) :=
  let l₀ : Fin sys.net.inDim → ℝ :=
    castVec sys.hin (concatStateInput sys.xLower sys.uLower)
  let u₀ : Fin sys.net.inDim → ℝ :=
    castVec sys.hin (concatStateInput sys.xUpper sys.uUpper)
  chainPreActBounds sys.net.chain l₀ u₀ i

/-- Exact pre-activation vector `ẑᵢ(x, u)` at layer index `i` of `sys.net`. -/
def preActAt (x : Fin n → ℝ) (u : Fin m → ℝ) (i : ℕ) :
    Fin (sys.net.dimAt (i + 1)) → ℝ :=
  chainPreActAt sys.net.chain (castVec sys.hin (concatStateInput x u)) i

/-- Soundness of pre-activation interval bounds on `𝒳 × 𝒰`: for all `x ∈ 𝒳`, `u ∈ 𝒰`, and
every layer `i`, the pre-activation `ẑᵢ(x, u)` lies in `[l̂ᵢ, ûᵢ]`. -/
theorem iaPreActBounds_sound {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hx : x ∈ sys.stateConstraintSet) (hu : u ∈ sys.inputConstraintSet) (i : ℕ) :
    inBox (sys.iaPreActBounds i).1 (sys.iaPreActBounds i).2 (sys.preActAt x u i) := by
  have h0 : inBox
      (castVec sys.hin (concatStateInput sys.xLower sys.uLower))
      (castVec sys.hin (concatStateInput sys.xUpper sys.uUpper))
      (castVec sys.hin (concatStateInput x u)) := by
    intro k
    simp only [castVec_apply]
    exact (inBox_concatStateInput_iff.mpr ⟨hx, hu⟩) (k.cast sys.hin)
  exact chainPreActBounds_sound sys.net.chain h0 i

/-- Soundness of interval arithmetic output bounds on `𝒳 × 𝒰`: for all `x ∈ 𝒳` and `u ∈ 𝒰`,
`f̲_nn ≤ f_nn(x, u) ≤ f̄_nn`. -/
theorem iaOutputBounds_sound {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hx : x ∈ sys.stateConstraintSet) (hu : u ∈ sys.inputConstraintSet) :
    inBox sys.iaOutputBounds.1 sys.iaOutputBounds.2 (sys.nnEval x u) := by
  have h0 : inBox
      (castVec sys.hin (concatStateInput sys.xLower sys.uLower))
      (castVec sys.hin (concatStateInput sys.xUpper sys.uUpper))
      (castVec sys.hin (concatStateInput x u)) := by
    intro k
    simp only [castVec_apply]
    exact (inBox_concatStateInput_iff.mpr ⟨hx, hu⟩) (k.cast sys.hin)
  have hout := chainIAOutputBounds_sound sys.net.chain h0
  intro j
  have hj := hout (j.cast sys.hout.symm)
  simp only [iaOutputBounds, nnEval, ANN.realizeAt_apply, castVec_apply]
  exact hj

end NNDynamicSystem

end Papers.arxiv_2405_10372
