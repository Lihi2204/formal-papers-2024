module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Sara Bicego, Michael Herty,
   Yuyang Huang, Dante Kalise, Chiara Segala, "Data/moment-driven approaches for fast predictive
   control of collective dynamics", arXiv:2402.15611, https://arxiv.org/abs/2402.15611. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2402_15611.OptimalControlCollective

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Supervised Learning Model Predictive Control (SL-MPC)

Formalization of Section 3 (`\label{SLMPC}`) of Giacomo Albi, Sara Bicego, Michael Herty,
Yuyang Huang, Dante Kalise, and Chiara Segala,
"Data/moment-driven approaches for fast predictive control of collective dynamics"
(`arXiv:2402.15611`, `main_preprint.tex`).

## Main declarations

- `sdreTargetTriple`: synthetic training sample `(V^(i), ∇V^(i), u^(i))` generated from the
  quadratic SDRE ansatz `V(s) = sᵀ Π(s) s`, `∇V(s) = 2 Π(s) s`, and feedback `u(s)`.
- `FNNLayer`, `FNN`, `FNN.eval`, `FNN.depth`, `FNN.ofANNChain`, `FNN.ofANNChain_eval`:
  fully connected feedforward neural networks `ϕ_θ = l_M ∘ ... ∘ l_1` with per-layer affine
  maps `l_m(z) = σ_m(A_m z + b_m)` and bridge to `NeuralNetwork.ANNChain.realize`.
- `empiricalMSELoss`, `gradientAugmentedLoss`, `empiricalMSELoss_nonneg`,
  `gradientAugmentedLoss_nonneg`, `empiricalMSELoss_eq_zero_iff`,
  `gradientAugmentedLoss_eq_zero_iff`, `gradientAugmentedLoss_le_of_bounds`:
  empirical mean squared error loss `ℒ_0` and gradient-augmented loss `ℒ_1 = ℒ_0 + μ ℒ_0(∇·)`.
- `recedingHorizonStep`, `recedingHorizonTraj`, `recedingHorizonTraj_zero`,
  `recedingHorizonTraj_succ`, `recedingHorizonTraj_eq_zero`: forward-Euler receding-horizon
  closed-loop time-stepping scheme `s^{h+1} = s^h + δ (f(s^h) + g(s^h) ũ(s^h))`.

## Source correspondence

Corresponds to `main_preprint.tex`, Section `\label{SLMPC}`:
- Section 3.1 (lines 303-319): `sdreTargetTriple`.
- Section 3.2, Eqs. (26)-(27) (lines 323-345): `FNNLayer`, `FNN`, `FNN.eval`,
  `FNN.ofANNChain_eval`, `empiricalMSELoss`, `gradientAugmentedLoss`,
  `gradientAugmentedLoss_nonneg`, `gradientAugmentedLoss_eq_zero_iff`.
- Section 3.3, Eq. (28) (lines 346-351): `recedingHorizonStep`, `recedingHorizonTraj`,
  `recedingHorizonTraj_eq_zero`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2402_15611

/-! ### 1. SDRE Training Target Generation -/

/-- Synthetic SDRE training target `(V^(i), ∇V^(i), u^(i))` at state `s`:
`V = s ⬝ᵥ (Pi *ᵥ s)`, `∇V = 2 • (Pi *ᵥ s)`, and `u = sdreFeedback B R Pi s`. -/
noncomputable def sdreTargetTriple {n m : ℕ}
    (B : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Pi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    ℝ × (Fin n → ℝ) × (Fin m → ℝ) :=
  (s ⬝ᵥ (Pi s *ᵥ s), (2 : ℝ) • (Pi s *ᵥ s), sdreFeedback B R Pi s)

/-- Evaluates the value component of `sdreTargetTriple`. -/
@[simp] lemma sdreTargetTriple_val {n m : ℕ}
    (B : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Pi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    (sdreTargetTriple B R Pi s).1 = s ⬝ᵥ (Pi s *ᵥ s) := rfl

/-- Evaluates the gradient component of `sdreTargetTriple`. -/
@[simp] lemma sdreTargetTriple_grad {n m : ℕ}
    (B : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Pi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    (sdreTargetTriple B R Pi s).2.1 = (2 : ℝ) • (Pi s *ᵥ s) := rfl

/-- Evaluates the feedback control component of `sdreTargetTriple`. -/
@[simp] lemma sdreTargetTriple_ctrl {n m : ℕ}
    (B : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Pi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    (sdreTargetTriple B R Pi s).2.2 = sdreFeedback B R Pi s := rfl

/-- Synthetic PMP training target `(V^(i), ∇V^(i), u^(i))` extracted at `t = 0` from an
extremal trajectory `(x*, v*, p*, q*, u*)`: cost-to-go `J(u*)`, initial adjoint
`(p*(0), q*(0))`, and initial optimal control `u*(0)`. -/
noncomputable def pmpTargetTriple {N d : ℕ} (γ T : ℝ)
    (vStar pStar qStar uStar : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    ℝ × ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) ×
      (Fin N → EuclideanSpace ℝ (Fin d)) :=
  (cuckerSmaleConsensusCost N d γ T vStar uStar, (pStar 0, qStar 0), uStar 0)

/-! ### 2. Feedforward Neural Networks with Layerwise Activations -/

/-- Single fully connected layer `l_m(z) = σ_m(A_m z + b_m)` pairing a canonical
`NeuralNetwork.AffineLayer` with a scalar activation `act : ℝ → ℝ`. -/
structure FNNLayer (inDim outDim : ℕ) where
  /-- Underlying affine map `z ↦ A_m z + b_m`. -/
  affine : NeuralNetwork.AffineLayer inDim outDim
  /-- Componentwise scalar activation function `σ_m`. -/
  act : ℝ → ℝ

/-- Forward evaluation `l_m(z) = σ_m(A_m z + b_m)` of a single `FNNLayer`. -/
def FNNLayer.eval {m n : ℕ} (L : FNNLayer m n) (z : Fin m → ℝ) : Fin n → ℝ :=
  NeuralNetwork.multidimAct L.act (L.affine.eval z)

/-- Definitional formula for `FNNLayer.eval`. -/
theorem FNNLayer.eval_def {m n : ℕ} (L : FNNLayer m n) (z : Fin m → ℝ) :
    L.eval z = NeuralNetwork.multidimAct L.act (L.affine.eval z) := rfl

/-- Coordinatewise evaluation of `FNNLayer.eval`. -/
@[simp] lemma FNNLayer.eval_apply {m n : ℕ} (L : FNNLayer m n) (z : Fin m → ℝ) (i : Fin n) :
    L.eval z i = L.act ((L.affine.weight.mulVec z) i + L.affine.bias i) := rfl

/-- Multi-layer fully connected feedforward neural network `l_M ∘ ... ∘ l_1`
with possibly distinct layerwise activations `σ_m`. -/
inductive FNN : ℕ → ℕ → Type
  | single {m n : ℕ} (L : FNNLayer m n) : FNN m n
  | cons {m k n : ℕ} (head : FNNLayer m k) (tail : FNN k n) : FNN m n

/-- Number of layers `M` in an `FNN`. -/
def FNN.depth : {m n : ℕ} → FNN m n → ℕ
  | _, _, .single _ => 1
  | _, _, .cons _ tail => tail.depth + 1

/-- Depth of a single-layer `FNN` is `1`. -/
@[simp] lemma FNN.depth_single {m n : ℕ} (L : FNNLayer m n) : (FNN.single L).depth = 1 := rfl

/-- Depth of a prepended `FNN`. -/
@[simp] lemma FNN.depth_cons {m k n : ℕ} (head : FNNLayer m k) (tail : FNN k n) :
    (FNN.cons head tail).depth = tail.depth + 1 := rfl

/-- Forward realization `ϕ_θ(z) = l_M ∘ ... ∘ l_1(z)` of an `FNN`. -/
def FNN.eval : {m n : ℕ} → FNN m n → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, .single L => L.eval
  | _, _, .cons head tail => fun z ↦ tail.eval (head.eval z)

/-- Forward realization of a single-layer `FNN`. -/
@[simp] lemma FNN.eval_single {m n : ℕ} (L : FNNLayer m n) (z : Fin m → ℝ) :
    (FNN.single L).eval z = L.eval z := rfl

/-- Forward realization of a prepended `FNN`. -/
@[simp] lemma FNN.eval_cons {m k n : ℕ} (head : FNNLayer m k) (tail : FNN k n) (z : Fin m → ℝ) :
    (FNN.cons head tail).eval z = tail.eval (head.eval z) := rfl

/-- Embeds a uniform-activation `NeuralNetwork.ANNChain` into `FNN` (with identity
output activation matching `NeuralNetwork.ANNChain.realize`). -/
def FNN.ofANNChain (σ : ℝ → ℝ) : {m n : ℕ} → NeuralNetwork.ANNChain m n → FNN m n
  | _, _, .single L => .single ⟨L, id⟩
  | _, _, .cons head tail => .cons ⟨head, σ⟩ (FNN.ofANNChain σ tail)

/-- Exact agreement between `FNN.eval` and `NeuralNetwork.ANNChain.realize`. -/
theorem FNN.ofANNChain_eval (σ : ℝ → ℝ) :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (z : Fin m → ℝ),
      (FNN.ofANNChain σ c).eval z = c.realize σ z
  | _, _, .single L, z => by
      simp [FNN.ofANNChain, FNNLayer.eval, NeuralNetwork.ANNChain.realize,
        NeuralNetwork.multidimAct_id]
  | _, _, .cons head tail, z => by
      simp [FNN.ofANNChain, FNNLayer.eval, NeuralNetwork.ANNChain.realize,
        FNN.ofANNChain_eval σ tail]

/-! ### 3. Empirical MSE and Gradient-Augmented Losses -/

/-- Empirical mean squared error loss
`ℒ_0(ϕ, ϕ_θ) = (1 / N_s) ∑_{i=1}^{N_s} ‖ϕ(z^(i)) - ϕ_θ(z^(i))‖^2`. -/
noncomputable def empiricalMSELoss {N_s : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (target pred : Fin N_s → Y) : ℝ :=
  (1 / (N_s : ℝ)) * ∑ i : Fin N_s, ‖target i - pred i‖ ^ 2

/-- Gradient-augmented regression loss
`ℒ_1(ϕ, ϕ_θ) = ℒ_0(ϕ, ϕ_θ) + μ ℒ_0(∇ϕ, ∇ϕ_θ)`. -/
noncomputable def gradientAugmentedLoss {N_s : ℕ} {Y G : Type*}
    [NormedAddCommGroup Y] [NormedAddCommGroup G]
    (μ : ℝ) (target pred : Fin N_s → Y) (gradTarget gradPred : Fin N_s → G) : ℝ :=
  empiricalMSELoss target pred + μ * empiricalMSELoss gradTarget gradPred

/-- Nonnegativity of `empiricalMSELoss`. -/
theorem empiricalMSELoss_nonneg {N_s : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (target pred : Fin N_s → Y) :
    0 ≤ empiricalMSELoss target pred := by
  rw [empiricalMSELoss]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Nonnegativity of `gradientAugmentedLoss` for `0 ≤ μ`. -/
theorem gradientAugmentedLoss_nonneg {N_s : ℕ} {Y G : Type*}
    [NormedAddCommGroup Y] [NormedAddCommGroup G]
    {μ : ℝ} (hμ : 0 ≤ μ) (target pred : Fin N_s → Y) (gradTarget gradPred : Fin N_s → G) :
    0 ≤ gradientAugmentedLoss μ target pred gradTarget gradPred := by
  rw [gradientAugmentedLoss]
  exact add_nonneg (empiricalMSELoss_nonneg target pred)
    (mul_nonneg hμ (empiricalMSELoss_nonneg gradTarget gradPred))

/-- For `0 < N_s`, `empiricalMSELoss target pred = 0` iff `pred = target`. -/
theorem empiricalMSELoss_eq_zero_iff {N_s : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (hN : 0 < N_s) (target pred : Fin N_s → Y) :
    empiricalMSELoss target pred = 0 ↔ pred = target := by
  have hNpos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hN
  rw [empiricalMSELoss, mul_eq_zero, div_eq_zero_iff]
  simp only [one_ne_zero, hNpos.ne', or_self, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    funext_iff, eq_comm]

/-- For `0 < N_s` and `0 < μ`, `gradientAugmentedLoss = 0` iff both values and gradients
match on all training samples. -/
theorem gradientAugmentedLoss_eq_zero_iff {N_s : ℕ} {Y G : Type*}
    [NormedAddCommGroup Y] [NormedAddCommGroup G]
    {μ : ℝ} (hN : 0 < N_s) (hμ : 0 < μ)
    (target pred : Fin N_s → Y) (gradTarget gradPred : Fin N_s → G) :
    gradientAugmentedLoss μ target pred gradTarget gradPred = 0 ↔
      pred = target ∧ gradPred = gradTarget := by
  rw [gradientAugmentedLoss,
    add_eq_zero_iff_of_nonneg (empiricalMSELoss_nonneg target pred)
      (mul_nonneg hμ.le (empiricalMSELoss_nonneg gradTarget gradPred)),
    mul_eq_zero]
  simp only [hμ.ne', false_or, empiricalMSELoss_eq_zero_iff hN]

/-- Pointwise sample error bound implies `gradientAugmentedLoss ≤ ε₀ ^ 2 + μ * ε₁ ^ 2`
for `0 < N_s` and `0 ≤ μ`. -/
theorem gradientAugmentedLoss_le_of_bounds {N_s : ℕ} {Y G : Type*}
    [NormedAddCommGroup Y] [NormedAddCommGroup G]
    {μ ε₀ ε₁ : ℝ} (hN : 0 < N_s) (hμ : 0 ≤ μ)
    {target pred : Fin N_s → Y} {gradTarget gradPred : Fin N_s → G}
    (hv : ∀ i : Fin N_s, ‖target i - pred i‖ ≤ ε₀)
    (hg : ∀ i : Fin N_s, ‖gradTarget i - gradPred i‖ ≤ ε₁) :
    gradientAugmentedLoss μ target pred gradTarget gradPred ≤ ε₀ ^ 2 + μ * ε₁ ^ 2 := by
  have hNpos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hN
  have hmse0 : empiricalMSELoss target pred ≤ ε₀ ^ 2 := by
    rw [empiricalMSELoss]
    calc
      (1 / (N_s : ℝ)) * ∑ i : Fin N_s, ‖target i - pred i‖ ^ 2
        ≤ (1 / (N_s : ℝ)) * ∑ _i : Fin N_s, ε₀ ^ 2 := by
            gcongr with i _; exact hv i
      _ = ε₀ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
  have hmse1 : empiricalMSELoss gradTarget gradPred ≤ ε₁ ^ 2 := by
    rw [empiricalMSELoss]
    calc
      (1 / (N_s : ℝ)) * ∑ i : Fin N_s, ‖gradTarget i - gradPred i‖ ^ 2
        ≤ (1 / (N_s : ℝ)) * ∑ _i : Fin N_s, ε₁ ^ 2 := by
            gcongr with i _; exact hg i
      _ = ε₁ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
  rw [gradientAugmentedLoss]
  exact add_le_add hmse0 (mul_le_mul_of_nonneg_left hmse1 hμ)

/-! ### 4. Forward-Euler Receding-Horizon Trajectory with Learned Feedback -/

/-- Single forward-Euler receding-horizon update
`s^{h+1} = s^h + δ (f(s^h) + g(s^h) ũ(s^h))`. -/
noncomputable def recedingHorizonStep {n m : ℕ}
    (f : (Fin n → ℝ) → Fin n → ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (uTilde : (Fin n → ℝ) → Fin m → ℝ)
    (δ : ℝ) (s : Fin n → ℝ) : Fin n → ℝ :=
  s + δ • (f s + g s *ᵥ uTilde s)

/-- Discrete receding-horizon trajectory `h ↦ s^h` starting from `s₀`. -/
noncomputable def recedingHorizonTraj {n m : ℕ}
    (f : (Fin n → ℝ) → Fin n → ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (uTilde : (Fin n → ℝ) → Fin m → ℝ)
    (δ : ℝ) (s₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => s₀
  | h + 1 => recedingHorizonStep f g uTilde δ (recedingHorizonTraj f g uTilde δ s₀ h)

/-- Initial state of `recedingHorizonTraj`. -/
@[simp] lemma recedingHorizonTraj_zero {n m : ℕ}
    (f : (Fin n → ℝ) → Fin n → ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (uTilde : (Fin n → ℝ) → Fin m → ℝ)
    (δ : ℝ) (s₀ : Fin n → ℝ) :
    recedingHorizonTraj f g uTilde δ s₀ 0 = s₀ := rfl

/-- Step recurrence of `recedingHorizonTraj`. -/
@[simp] lemma recedingHorizonTraj_succ {n m : ℕ}
    (f : (Fin n → ℝ) → Fin n → ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (uTilde : (Fin n → ℝ) → Fin m → ℝ)
    (δ : ℝ) (s₀ : Fin n → ℝ) (h : ℕ) :
    recedingHorizonTraj f g uTilde δ s₀ (h + 1) =
      recedingHorizonStep f g uTilde δ (recedingHorizonTraj f g uTilde δ s₀ h) := rfl

/-- Equilibrium invariance of `recedingHorizonTraj` at the origin when `f 0 = 0` and `g 0 = 0`. -/
theorem recedingHorizonTraj_eq_zero {n m : ℕ}
    {f : (Fin n → ℝ) → Fin n → ℝ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (uTilde : (Fin n → ℝ) → Fin m → ℝ)
    (hf : f 0 = 0) (hg : g 0 = 0) (δ : ℝ) (h : ℕ) :
    recedingHorizonTraj f g uTilde δ 0 h = 0 := by
  induction h with
  | zero => rfl
  | succ k ih =>
      simp [recedingHorizonStep, ih, hf, hg]

end Papers.arxiv_2402_15611
