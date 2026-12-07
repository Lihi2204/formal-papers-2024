module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carmine Delle Femine, "KKT-Informed Neural
Network: A Parallel Solver for Parametric Convex Optimization Problems", arXiv:2409.09087 (v1),
https://arxiv.org/abs/2409.09087v1. Original paper copyright (c) 2024 Carmine Delle Femine, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.Optimization.FirstOrder.Adam
public import PaperLib.Optimization.Multiobjective.JacobianDescent

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# KINN Neural Architectures, UPGrad Jacobian Descent, and Scheduled Adam Training

Formalization of the neural architectures and multi-objective training algorithms of Carmine Delle
Femine, *"KKT-Informed Neural Network: A Parallel Solver for Parametric Convex Optimization
Problems"* (`arXiv:2409.09087v1`), Sections 3 and 4.2:

1. **Feedforward KINN with ReLU dual branch (`Section 3`)**: `reluScalar`, output head splitter
   `splitKINNHead`, bundled networks `KINNNetwork k n m p` over `NeuralNetwork.ANN`, single and
   batched evaluations (`evalPrimal`, `evalLambda`, `evalNu`, `batchPrimal`, `batchLambda`,
   `batchNu`), dual nonnegativity, continuity, and a multi-layer positive-multiplier witness.
2. **Jacobian descent and UPGrad update (`Section 3`)**: `lossJacobian` (`J ∈ ℝ^{P × r}`),
   `upgradAggregator`, `upgradUpdateDir`, `jacobianDescentStep`, non-conflicting componentwise
   non-ascendancy, weak-dominating vanishing characterization, strict componentwise descent, and an
   explicit `r = 4` separation witness where `∇ L_3 = 0` (`L_C`) stalls MGDA while
   `upgradUpdateDir ≠ 0`.
3. **Residual LeakyReLU(`0.01`) MLP (`Section 4.2`)**: `leakyRelu`, `paperLeakySlope = 1 / 100`,
   skip block `skipEval`, `ResMLP`, `ResKINN`, and `CaseStudyResKINN` (`7 → 512 × 3 → 2 + 7`,
   `796,681` parameters), with dual nonnegativity, continuity, and global Lipschitzness.
4. **Scheduled Adam and patience-`5000` early stopping (`Section 4.2.1`)**: `expScheduledLr`
   (`η_0 = 10^{-3}`, `γ = 0.99986`), `scheduledAdamParams`, `paperScheduledAdamParams`, and
   multi-term `TriggersEarlyStopping` (`3583 < 5000`).

## Main declarations

- **Feedforward KINN**: `Papers.arxiv_2409_09087.reluScalar`,
  `Papers.arxiv_2409_09087.splitKINNHead`, `Papers.arxiv_2409_09087.KINNNetwork`,
  `Papers.arxiv_2409_09087.KINNNetwork.eval`,
  `Papers.arxiv_2409_09087.KINNNetwork.batchPrimal`,
  `Papers.arxiv_2409_09087.KINNNetwork.batchLambda`,
  `Papers.arxiv_2409_09087.KINNNetwork.batchNu`,
  `Papers.arxiv_2409_09087.exists_multiLayer_kinnNetwork_pos_lambda`.
- **UPGrad Jacobian descent**: `Papers.arxiv_2409_09087.lossJacobian`,
  `Papers.arxiv_2409_09087.upgradAggregator`,
  `Papers.arxiv_2409_09087.upgradUpdateDir`,
  `Papers.arxiv_2409_09087.jacobianDescentStep`,
  `Papers.arxiv_2409_09087.upgradUpdateDir_eq_zero_iff`,
  `Papers.arxiv_2409_09087.exists_jacobianDescentStep_strict_descent`,
  `Papers.arxiv_2409_09087.kinnFourTermUpgradVsMgda_witness`.
- **Residual LeakyReLU KINN**: `Papers.arxiv_2409_09087.leakyRelu`,
  `Papers.arxiv_2409_09087.paperLeakySlope`, `Papers.arxiv_2409_09087.skipEval`,
  `Papers.arxiv_2409_09087.ResMLP`, `Papers.arxiv_2409_09087.ResKINN`,
  `Papers.arxiv_2409_09087.CaseStudyResKINN`,
  `Papers.arxiv_2409_09087.caseStudyResKINN_paramCount`,
  `Papers.arxiv_2409_09087.exists_caseStudyResKINN_pos_lambda`.
- **Scheduled Adam & early stopping**: `Papers.arxiv_2409_09087.expScheduledLr`,
  `Papers.arxiv_2409_09087.paperInitLr`, `Papers.arxiv_2409_09087.paperLrGamma`,
  `Papers.arxiv_2409_09087.paperPatience`, `Papers.arxiv_2409_09087.paperTrainSteps`,
  `Papers.arxiv_2409_09087.scheduledAdamParams`,
  `Papers.arxiv_2409_09087.paperScheduledAdamParams`,
  `Papers.arxiv_2409_09087.TriggersEarlyStopping`,
  `Papers.arxiv_2409_09087.not_triggersEarlyStopping_at_paperTrainSteps`.

## Source correspondence

Anchored to `Preprint.tex`:
- Section 3 (Proposed method, lines 268–280): `reluScalar`, `splitKINNHead`, `KINNNetwork`,
  `KINNNetwork.evalLambda_nonneg`, `KINNNetwork.batchLambda_nonneg`,
  `KINNNetwork.continuous_eval`, `exists_multiLayer_kinnNetwork_pos_lambda`.
- Section 3 (Proposed method, lines 298–306): `lossJacobian`, `upgradAggregator`, `upgradUpdateDir`,
  `jacobianDescentStep`, `inner_gradient_upgradUpdateDir_nonneg`,
  `inner_gradient_jacobianDescentStep_sub_nonpos`, `upgradUpdateDir_eq_zero_iff`,
  `exists_jacobianDescentStep_strict_descent`, `kinnFourTermUpgradVsMgda_witness`.
- Section 4.2 (Experimental results, lines 427–439): `leakyRelu`, `paperLeakySlope`, `skipEval`,
  `ResMLP`, `ResKINN`, `CaseStudyResKINN`, `caseStudyResKINN_paramCount`,
  `exists_caseStudyResKINN_pos_lambda`.
- Section 4.2.1 (Training, lines 469–479): `expScheduledLr`, `paperInitLr`, `paperLrGamma`,
  `paperPatience`, `paperTrainSteps`, `scheduledAdamParams`, `paperScheduledAdamParams`,
  `isAdmissible_scheduledAdamParams`, `TriggersEarlyStopping`,
  `not_triggersEarlyStopping_of_lt`, `not_triggersEarlyStopping_at_paperTrainSteps`,
  `triggersEarlyStopping_const`.

## Formalization Notes

- **Nonnegative matrix notation (Section 3, line 278; Section 4.2, line 434)**:
  `\mathbb{R}^{0^{B \times m}}_+` and `\mathbb{R}_+^{0^{B \times 7}}` denote entrywise
  nonnegative `B × m` matrices (`(\mathbb{R}_0^+)^{B \times m}` under `\mathbb{R}_0^+ = [0, \infty)`
  of line 321), formalized via `0 ≤ M.batchLambda Θ i j`.
- **Uniform-average UPGrad normalization (Section 3, lines 304–306)**:
  `upgradAggregator` rescales `Multiobjective.upgradMatrixAggregator` by `1 / r` (`0` when `r = 0`),
  matching the uniform-average UPGrad aggregator `\frac{1}{r} \sum_c \Pi_K(g_c)` of Quinton & Rey
  (2024).
- **Residual input projection (Section 4.2, lines 437–439)**: because the input
  dimension is `k = 7` while the three skip-connected hidden layers have width `512` and output
  dimension `9`, `ResMLP inDim width depth outDim` makes explicit the affine input stem
  `inLayer : AffineLayer inDim width` before `depth` residual blocks and `outLayer`.
- **Early-stopping patience vs. step count (Section 4.2.1, lines 473–478)**: the reported
  `3583` training steps are strictly fewer than the `5000`-step no-progress patience window
  (`not_triggersEarlyStopping_at_paperTrainSteps`).
-/

public section

namespace Papers.arxiv_2409_09087

open Filter Topology
open scoped RealInnerProductSpace

/-! ### Section 3: Batched KINN Feedforward Architecture with ReLU Dual Branch -/

section FeedforwardKINN

/-- Scalar ReLU `t ↦ max 0 t`, applied entrywise to enforce dual feasibility `λ̂ ≥ 0`. -/
@[expose] def reluScalar (t : ℝ) : ℝ := max 0 t
theorem reluScalar_def (t : ℝ) : reluScalar t = max 0 t := rfl
/-- Nonnegativity `0 ≤ reluScalar t` for all `t : ℝ`. -/
@[simp] theorem reluScalar_nonneg (t : ℝ) : 0 ≤ reluScalar t := le_max_left 0 t
/-- Identity `reluScalar t = t` on `[0, ∞)`. -/
theorem reluScalar_of_nonneg {t : ℝ} (ht : 0 ≤ t) : reluScalar t = t := max_eq_right ht
/-- Vanishing `reluScalar t = 0` on `(-∞, 0]`. -/
theorem reluScalar_of_nonpos {t : ℝ} (ht : t ≤ 0) : reluScalar t = 0 := max_eq_left ht
@[simp, grind =] theorem reluScalar_zero : reluScalar 0 = 0 := max_self 0
@[simp, grind =] theorem reluScalar_idem (t : ℝ) : reluScalar (reluScalar t) = reluScalar t :=
  reluScalar_of_nonneg (reluScalar_nonneg t)
/-- Continuity of `reluScalar` on `ℝ`. -/
theorem continuous_reluScalar : Continuous reluScalar := continuous_const.max continuous_id

/-- `reluScalar` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_reluScalar : LipschitzWith 1 reluScalar := by
  have h : reluScalar = fun x : ℝ ↦ max 0 x := funext reluScalar_def
  rw [h]; simpa using (LipschitzWith.const (0 : ℝ)).max LipschitzWith.id

/-- Split a raw KINN output `y : Fin (n + m + p) → ℝ` into primal `x̂ ∈ ℝ^n`, ReLU-activated
inequality multipliers `λ̂ ∈ ℝ_{\ge 0}^m`, and equality multipliers `ν̂ ∈ ℝ^p`. -/
@[expose] def splitKINNHead {n m p : ℕ} (y : Fin (n + m + p) → ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) :=
  (WithLp.toLp 2 (fun j : Fin n ↦ y (Fin.castAdd p (Fin.castAdd m j))),
   WithLp.toLp 2 (fun j : Fin m ↦ reluScalar (y (Fin.castAdd p (Fin.natAdd n j)))),
   WithLp.toLp 2 (fun j : Fin p ↦ y (Fin.natAdd (n + m) j)))

theorem splitKINNHead_def {n m p : ℕ} (y : Fin (n + m + p) → ℝ) :
    splitKINNHead y =
      (WithLp.toLp 2 (fun j : Fin n ↦ y (Fin.castAdd p (Fin.castAdd m j))),
       WithLp.toLp 2 (fun j : Fin m ↦ reluScalar (y (Fin.castAdd p (Fin.natAdd n j)))),
       WithLp.toLp 2 (fun j : Fin p ↦ y (Fin.natAdd (n + m) j))) := rfl
@[simp, grind =] theorem splitKINNHead_fst_apply {n m p : ℕ} (y : Fin (n + m + p) → ℝ)
    (j : Fin n) : (splitKINNHead y).1 j = y (Fin.castAdd p (Fin.castAdd m j)) := rfl
@[simp, grind =] theorem splitKINNHead_snd_fst_apply {n m p : ℕ} (y : Fin (n + m + p) → ℝ)
    (j : Fin m) :
    (splitKINNHead y).2.1 j = reluScalar (y (Fin.castAdd p (Fin.natAdd n j))) := rfl
@[simp, grind =] theorem splitKINNHead_snd_snd_apply {n m p : ℕ} (y : Fin (n + m + p) → ℝ)
    (j : Fin p) : (splitKINNHead y).2.2 j = y (Fin.natAdd (n + m) j) := rfl

/-- Continuity of `splitKINNHead`. -/
theorem continuous_splitKINNHead {n m p : ℕ} :
    Continuous (splitKINNHead (n := n) (m := m) (p := p)) :=
  Continuous.prodMk
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ continuous_apply (Fin.castAdd p (Fin.castAdd m j))))
    (Continuous.prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        continuous_reluScalar.comp (continuous_apply (Fin.castAdd p (Fin.natAdd n j)))))
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun j ↦ continuous_apply (Fin.natAdd (n + m) j))))

/-- General KKT-Informed Neural Network (`KINNNetwork k n m p`) mapping parameters in `ℝ^k` to
`(x̂, λ̂, ν̂) ∈ ℝ^n × ℝ_{\ge 0}^m × ℝ^p` via an underlying `NeuralNetwork.ANN` with hidden
activation `act` and ReLU post-activation on the `λ̂` branch. -/
@[ext]
structure KINNNetwork (k n m p : ℕ) where
  /-- Underlying feedforward artificial neural network. -/
  net : NeuralNetwork.ANN
  /-- Scalar hidden-layer activation function. -/
  act : ℝ → ℝ
  /-- Input dimension matches parameter dimension `k`. -/
  inDim_eq : net.inDim = k
  /-- Output dimension matches combined primal-dual dimension `n + m + p`. -/
  outDim_eq : net.outDim = n + m + p

namespace KINNNetwork

variable {k n m p : ℕ} (M : KINNNetwork k n m p)

/-- Single-instance primal-dual prediction `(x̂, λ̂, ν̂)` of `M` at parameter `θ ∈ ℝ^k`. -/
@[expose] def eval (θ : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) :=
  splitKINNHead (M.net.realizeAt M.act M.inDim_eq M.outDim_eq θ.ofLp)
theorem eval_def (θ : EuclideanSpace ℝ (Fin k)) :
    M.eval θ = splitKINNHead (M.net.realizeAt M.act M.inDim_eq M.outDim_eq θ.ofLp) := rfl

/-- Predicted primal vector `x̂ ∈ ℝ^n` at parameter `θ`. -/
@[expose] def evalPrimal (θ : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) := (M.eval θ).1
theorem evalPrimal_def (θ : EuclideanSpace ℝ (Fin k)) : M.evalPrimal θ = (M.eval θ).1 := rfl
@[simp, grind =] theorem evalPrimal_apply (θ : EuclideanSpace ℝ (Fin k)) (j : Fin n) :
    M.evalPrimal θ j =
      M.net.realizeAt M.act M.inDim_eq M.outDim_eq θ.ofLp (Fin.castAdd p (Fin.castAdd m j)) := rfl

/-- Predicted inequality dual multiplier vector `λ̂ ∈ ℝ_{\ge 0}^m` at parameter `θ`. -/
@[expose] def evalLambda (θ : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin m) := (M.eval θ).2.1
theorem evalLambda_def (θ : EuclideanSpace ℝ (Fin k)) : M.evalLambda θ = (M.eval θ).2.1 := rfl
@[simp, grind =] theorem evalLambda_apply (θ : EuclideanSpace ℝ (Fin k)) (j : Fin m) :
    M.evalLambda θ j = reluScalar (M.net.realizeAt M.act M.inDim_eq M.outDim_eq θ.ofLp
      (Fin.castAdd p (Fin.natAdd n j))) := rfl

/-- Predicted equality dual multiplier vector `ν̂ ∈ ℝ^p` at parameter `θ`. -/
@[expose] def evalNu (θ : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin p) := (M.eval θ).2.2
theorem evalNu_def (θ : EuclideanSpace ℝ (Fin k)) : M.evalNu θ = (M.eval θ).2.2 := rfl
@[simp, grind =] theorem evalNu_apply (θ : EuclideanSpace ℝ (Fin k)) (j : Fin p) :
    M.evalNu θ j =
      M.net.realizeAt M.act M.inDim_eq M.outDim_eq θ.ofLp (Fin.natAdd (n + m) j) := rfl

/-- Batched primal output `X̂ ∈ (Fin B → ℝ^n)` on `Θ : Fin B → ℝ^k`. -/
@[expose]
def batchPrimal {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k)) : Fin B → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ M.evalPrimal (Θ i)
@[simp, grind =] theorem batchPrimal_apply {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k))
    (i : Fin B) : M.batchPrimal Θ i = M.evalPrimal (Θ i) := rfl

/-- Batched inequality multiplier output `Λ̂ ∈ (Fin B → ℝ_{\ge 0}^m)` on `Θ : Fin B → ℝ^k`. -/
@[expose]
def batchLambda {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k)) : Fin B → EuclideanSpace ℝ (Fin m) :=
  fun i ↦ M.evalLambda (Θ i)
@[simp, grind =] theorem batchLambda_apply {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k))
    (i : Fin B) : M.batchLambda Θ i = M.evalLambda (Θ i) := rfl

/-- Batched equality multiplier output `N̂ ∈ (Fin B → ℝ^p)` on `Θ : Fin B → ℝ^k`. -/
@[expose]
def batchNu {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k)) : Fin B → EuclideanSpace ℝ (Fin p) :=
  fun i ↦ M.evalNu (Θ i)
@[simp, grind =] theorem batchNu_apply {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k))
    (i : Fin B) : M.batchNu Θ i = M.evalNu (Θ i) := rfl

/-- Dual feasibility guarantee: every coordinate of `M.evalLambda θ` is nonnegative. -/
theorem evalLambda_nonneg (θ : EuclideanSpace ℝ (Fin k)) (j : Fin m) : 0 ≤ M.evalLambda θ j :=
  reluScalar_nonneg _
/-- Batched dual feasibility guarantee: every entry of `M.batchLambda Θ` is nonnegative. -/
theorem batchLambda_nonneg {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k)) (i : Fin B) (j : Fin m) :
    0 ≤ M.batchLambda Θ i j := M.evalLambda_nonneg (Θ i) j

/-- Continuity of `M.eval` whenever `M.act` is continuous. -/
theorem continuous_eval (ha : Continuous M.act) : Continuous M.eval :=
  continuous_splitKINNHead.comp
    ((M.net.continuous_realizeAt ha M.inDim_eq M.outDim_eq).comp (PiLp.continuous_ofLp 2 _))
/-- Continuity of `M.evalPrimal` whenever `M.act` is continuous. -/
theorem continuous_evalPrimal (ha : Continuous M.act) : Continuous M.evalPrimal :=
  continuous_fst.comp (M.continuous_eval ha)
/-- Continuity of `M.evalLambda` whenever `M.act` is continuous. -/
theorem continuous_evalLambda (ha : Continuous M.act) : Continuous M.evalLambda :=
  continuous_fst.comp (continuous_snd.comp (M.continuous_eval ha))
/-- Continuity of `M.evalNu` whenever `M.act` is continuous. -/
theorem continuous_evalNu (ha : Continuous M.act) : Continuous M.evalNu :=
  continuous_snd.comp (continuous_snd.comp (M.continuous_eval ha))
/-- Continuity of batched primal evaluation when `M.act` is continuous. -/
theorem continuous_batchPrimal {B : ℕ} (ha : Continuous M.act) :
    Continuous (M.batchPrimal (B := B)) :=
  continuous_pi fun i ↦ (M.continuous_evalPrimal ha).comp (continuous_apply i)
/-- Continuity of batched inequality-multiplier evaluation when `M.act` is continuous. -/
theorem continuous_batchLambda {B : ℕ} (ha : Continuous M.act) :
    Continuous (M.batchLambda (B := B)) :=
  continuous_pi fun i ↦ (M.continuous_evalLambda ha).comp (continuous_apply i)
/-- Continuity of batched equality-multiplier evaluation when `M.act` is continuous. -/
theorem continuous_batchNu {B : ℕ} (ha : Continuous M.act) :
    Continuous (M.batchNu (B := B)) :=
  continuous_pi fun i ↦ (M.continuous_evalNu ha).comp (continuous_apply i)

end KINNNetwork

/-- Explicit multi-layer (`length = 2`, hidden width `3`, `HasPosDims`) `KINNNetwork 2 2 2 1`
witness producing strictly positive inequality dual multipliers `0 < M.evalLambda θ j`. -/
theorem exists_multiLayer_kinnNetwork_pos_lambda :
    ∃ (M : KINNNetwork 2 2 2 1) (θ : EuclideanSpace ℝ (Fin 2)),
      M.net.length = 2 ∧ M.net.HasPosDims ∧ Continuous M.act ∧
      ∀ j : Fin 2, 0 < M.evalLambda θ j := by
  let L₁ : NeuralNetwork.AffineLayer 2 3 := { weight := 0, bias := fun _ ↦ 1 }
  let L₂ : NeuralNetwork.AffineLayer 3 5 := { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 2 }
  let net : NeuralNetwork.ANN :=
    ⟨2, 5, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩
  let M : KINNNetwork 2 2 2 1 := ⟨net, reluScalar, rfl, rfl⟩
  have hpos : M.net.HasPosDims :=
    (NeuralNetwork.ANN.hasPosDims_mk 2 5 _).mpr ((NeuralNetwork.ANNChain.hasPosDims_cons L₁ _).mpr
      ⟨by omega, (NeuralNetwork.ANNChain.hasPosDims_single L₂).mpr ⟨by omega, by omega⟩⟩)
  refine ⟨M, 0, rfl, hpos, continuous_reluScalar, fun j ↦ ?_⟩
  have h1 : L₁.eval (0 : EuclideanSpace ℝ (Fin 2)).ofLp = fun _ ↦ 1 := by ext i; simp [L₁]
  have hraw : M.net.realizeAt M.act M.inDim_eq M.outDim_eq (0 : EuclideanSpace ℝ (Fin 2)).ofLp
      (Fin.castAdd 1 (Fin.natAdd 2 j)) = 5 := by
    simp only [M, net, L₂, NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single, h1,
      NeuralNetwork.multidimAct_apply, reluScalar_of_nonneg zero_le_one,
      NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    norm_num
  rw [KINNNetwork.evalLambda_apply, hraw, reluScalar_of_nonneg (by norm_num)]; norm_num

end FeedforwardKINN

/-! ### Section 3: Jacobian Descent and `A_UPGrad` Parameter Update -/

section JacobianDescentKINN

section LossJacobianAPI

variable {P_net r : ℕ} (L : EuclideanSpace ℝ (Fin P_net) → EuclideanSpace ℝ (Fin r))
  (w : EuclideanSpace ℝ (Fin P_net))

/-- Parameter-to-loss Jacobian matrix `J ∈ ℝ^{P_net × r}` whose `(p, c)` entry is the `p`-th
coordinate of `gradient (fun u ↦ (L u) c) w` (`0` if not differentiable at `w`). -/
@[expose] noncomputable def lossJacobian : Matrix (Fin P_net) (Fin r) ℝ :=
  Matrix.of fun p c ↦ (gradient (fun u ↦ (L u) c) w) p

theorem lossJacobian_def :
    lossJacobian L w = Matrix.of fun p c ↦ (gradient (fun u ↦ (L u) c) w) p := rfl
@[simp, grind =] theorem lossJacobian_apply (p : Fin P_net) (c : Fin r) :
    lossJacobian L w p c = (gradient (fun u ↦ (L u) c) w) p := rfl

/-- Column `c` of `lossJacobian L w` equals `gradient (fun u ↦ (L u) c) w`. -/
theorem lossJacobian_col_eq_gradient (c : Fin r) :
    (WithLp.toLp 2 fun p : Fin P_net ↦ lossJacobian L w p c) =
      gradient (fun u ↦ (L u) c) w := by ext p; rfl

/-- Uniform-average UPGrad aggregator `A_{UPGrad}(J) = (1 / r) • ∑ c, Π_K(J_c)` (Quinton &
Rey, 2024; `0` when `r = 0`), rescaling `Multiobjective.upgradMatrixAggregator` by `1 / r`. -/
@[expose] noncomputable def upgradAggregator {P_net r : ℕ} (J : Matrix (Fin P_net) (Fin r) ℝ) :
    EuclideanSpace ℝ (Fin P_net) :=
  (1 / (r : ℝ)) • Multiobjective.upgradMatrixAggregator J

theorem upgradAggregator_def {P_net r : ℕ} (J : Matrix (Fin P_net) (Fin r) ℝ) :
    upgradAggregator J = (1 / (r : ℝ)) • Multiobjective.upgradMatrixAggregator J := rfl

/-- Aggregated UPGrad parameter update vector `A_{UPGrad}(J) ∈ ℝ^{P_net}` for loss `L` at `w`. -/
@[expose] noncomputable def upgradUpdateDir : EuclideanSpace ℝ (Fin P_net) :=
  upgradAggregator (lossJacobian L w)
theorem upgradUpdateDir_def :
    upgradUpdateDir L w = upgradAggregator (lossJacobian L w) := rfl

/-- Identification of `upgradUpdateDir L w` with `(1 / r) • Multiobjective.upgradDir` on
component gradients. -/
theorem upgradUpdateDir_eq_upgradDir :
    upgradUpdateDir L w =
      (1 / (r : ℝ)) • Multiobjective.upgradDir (fun c : Fin r ↦ gradient (fun u ↦ (L u) c) w) := by
  rw [upgradUpdateDir_def, upgradAggregator_def, Multiobjective.upgradMatrixAggregator_def,
    show (fun c : Fin r ↦ WithLp.toLp 2 fun p : Fin P_net ↦ lossJacobian L w p c) =
      fun c : Fin r ↦ gradient (fun u ↦ (L u) c) w from funext (lossJacobian_col_eq_gradient L w)]

/-- Non-conflicting inner-product property on every loss component `c : Fin r`. -/
theorem inner_gradient_upgradUpdateDir_nonneg (c : Fin r) :
    0 ≤ ⟪gradient (fun u ↦ (L u) c) w, upgradUpdateDir L w⟫ := by
  rw [upgradUpdateDir_eq_upgradDir, inner_smul_right]
  exact mul_nonneg (by positivity)
    (Multiobjective.inner_upgradDir_nonneg (fun j : Fin r ↦ gradient (fun u ↦ (L u) j) w) c)

/-- Exact vanishing characterization of `upgradUpdateDir L w` via absence of any weak-dominating
first-order descent direction `d ∈ ℝ^{P_net}`. -/
theorem upgradUpdateDir_eq_zero_iff :
    upgradUpdateDir L w = 0 ↔
      ¬ ∃ d : EuclideanSpace ℝ (Fin P_net),
        (∀ j : Fin r, ⟪gradient (fun u ↦ (L u) j) w, d⟫ ≤ 0) ∧
          ∃ c : Fin r, ⟪gradient (fun u ↦ (L u) c) w, d⟫ < 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [upgradUpdateDir_eq_upgradDir]
  · have hinv : (1 / (r : ℝ)) ≠ 0 := by positivity
    rw [upgradUpdateDir_eq_upgradDir, smul_eq_zero, or_iff_right hinv,
      Multiobjective.upgradDir_eq_zero_iff_no_dominating_dir]

end LossJacobianAPI

variable {P_net r : ℕ}

/-- Under componentwise `HasGradientAt`,
`upgradUpdateDir L w = (1 / r) • Multiobjective.upgradDir g`. -/
theorem upgradUpdateDir_of_hasGradientAt
    {L : EuclideanSpace ℝ (Fin P_net) → EuclideanSpace ℝ (Fin r)}
    {g : Fin r → EuclideanSpace ℝ (Fin P_net)} {w : EuclideanSpace ℝ (Fin P_net)}
    (hgrad : ∀ c : Fin r, HasGradientAt (fun u ↦ (L u) c) (g c) w) :
    upgradUpdateDir L w = (1 / (r : ℝ)) • Multiobjective.upgradDir g := by
  rw [upgradUpdateDir_eq_upgradDir, show (fun c : Fin r ↦ gradient (fun u ↦ (L u) c) w) = g from
    funext fun c ↦ (hgrad c).gradient]

/-- Single Jacobian descent update `w - η • A_{UPGrad}(J)` for step size `η : ℝ`. -/
@[expose] noncomputable def jacobianDescentStep (η : ℝ)
    (L : EuclideanSpace ℝ (Fin P_net) → EuclideanSpace ℝ (Fin r))
    (w : EuclideanSpace ℝ (Fin P_net)) : EuclideanSpace ℝ (Fin P_net) :=
  Multiobjective.jacobianDescentUpdate upgradAggregator η w (lossJacobian L w)

theorem jacobianDescentStep_def (η : ℝ)
    (L : EuclideanSpace ℝ (Fin P_net) → EuclideanSpace ℝ (Fin r))
    (w : EuclideanSpace ℝ (Fin P_net)) :
    jacobianDescentStep η L w =
      Multiobjective.jacobianDescentUpdate upgradAggregator η w (lossJacobian L w) := rfl

/-- Vector subtraction form `jacobianDescentStep η L w = w - η • upgradUpdateDir L w`. -/
theorem jacobianDescentStep_eq_sub (η : ℝ)
    (L : EuclideanSpace ℝ (Fin P_net) → EuclideanSpace ℝ (Fin r))
    (w : EuclideanSpace ℝ (Fin P_net)) :
    jacobianDescentStep η L w = w - η • upgradUpdateDir L w := by
  rw [jacobianDescentStep_def, Multiobjective.jacobianDescentUpdate_def, upgradUpdateDir_def]

@[simp, grind =] theorem jacobianDescentStep_apply (η : ℝ)
    (L : EuclideanSpace ℝ (Fin P_net) → EuclideanSpace ℝ (Fin r))
    (w : EuclideanSpace ℝ (Fin P_net)) (p : Fin P_net) :
    jacobianDescentStep η L w p = w p - η * upgradUpdateDir L w p := by
  rw [jacobianDescentStep_def, Multiobjective.jacobianDescentUpdate_apply, upgradUpdateDir_def]

@[simp, grind =] theorem jacobianDescentStep_zero_lr
    (L : EuclideanSpace ℝ (Fin P_net) → EuclideanSpace ℝ (Fin r))
    (w : EuclideanSpace ℝ (Fin P_net)) : jacobianDescentStep 0 L w = w := by
  rw [jacobianDescentStep_def, Multiobjective.jacobianDescentUpdate_zero_step]

/-- Unconflicting non-ascendancy: for `0 ≤ η`, `jacobianDescentStep η L w - w` has nonpositive
inner product with every component gradient `gradient (fun u ↦ (L u) c) w`. -/
theorem inner_gradient_jacobianDescentStep_sub_nonpos {η : ℝ} (hη : 0 ≤ η)
    (L : EuclideanSpace ℝ (Fin P_net) → EuclideanSpace ℝ (Fin r))
    (w : EuclideanSpace ℝ (Fin P_net)) (c : Fin r) :
    ⟪gradient (fun u ↦ (L u) c) w, jacobianDescentStep η L w - w⟫ ≤ 0 := by
  rw [jacobianDescentStep_eq_sub, sub_sub_cancel_left, ← neg_smul, inner_smul_right]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη)
    (inner_gradient_upgradUpdateDir_nonneg L w c)

/-- Strict componentwise descent along `jacobianDescentStep η L w` when `HasGradientAt` holds on
all components and `Multiobjective.upgradComponent g c ≠ 0`. -/
theorem exists_jacobianDescentStep_strict_descent
    {L : EuclideanSpace ℝ (Fin P_net) → EuclideanSpace ℝ (Fin r)}
    {g : Fin r → EuclideanSpace ℝ (Fin P_net)} {w : EuclideanSpace ℝ (Fin P_net)} {c : Fin r}
    (hgrad : ∀ j : Fin r, HasGradientAt (fun u ↦ (L u) j) (g j) w)
    (hc : Multiobjective.upgradComponent g c ≠ 0) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀, (L (jacobianDescentStep η L w)) c < (L w) c := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (Fin.pos c)
  rcases Multiobjective.exists_upgrad_strict_descent
      (L := fun j u ↦ (L u) j) hgrad hc with ⟨η₀, hη₀, hlt⟩
  refine ⟨(r : ℝ) * η₀, mul_pos hr hη₀, fun η hη ↦ ?_⟩
  have hdiv : η / (r : ℝ) ∈ Set.Ioo (0 : ℝ) η₀ :=
    ⟨div_pos hη.1 hr, (div_lt_iff₀ hr).mpr (by simpa [mul_comm] using hη.2)⟩
  rw [jacobianDescentStep_eq_sub, upgradUpdateDir_of_hasGradientAt hgrad, smul_smul,
    mul_one_div]
  exact hlt (η / (r : ℝ)) hdiv

private lemma hasGradientAt_coord {d : ℕ} (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) (EuclideanSpace.single i 1) w := by
  have hfun : (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) =
      fun u ↦ ⟪EuclideanSpace.single i (1 : ℝ), u⟫ := by funext u; simp [PiLp.inner_apply]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace.single i 1)).hasFDerivAt

/-- Four-component (`r = 4`) KINN separation witness modeling `(L_S, L_I, L_E, L_C)` when `L_C`
(index `3`) has zero gradient while `L_S` (index `0`) has nonzero gradient: MGDA stalls
(`steepestDescentDir = 0`), whereas `upgradUpdateDir L 0 = (1 / 4, 1 / 4) ≠ 0` strictly decreases
`L_S`. -/
theorem kinnFourTermUpgradVsMgda_witness :
    let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
      fun u ↦ WithLp.toLp 2 ![u 0, u 1, 0, 0]
    let w : EuclideanSpace ℝ (Fin 2) := 0
    gradient (fun u ↦ (L u) 3) w = 0 ∧
      gradient (fun u ↦ (L u) 0) w ≠ 0 ∧
      upgradUpdateDir L w = WithLp.toLp 2 ![1 / 4, 1 / 4] ∧
      upgradUpdateDir L w ≠ 0 ∧
      Multiobjective.steepestDescentDir (fun c : Fin 4 ↦ gradient (fun u ↦ (L u) c) w) = 0 ∧
      ∀ η : ℝ, 0 < η → (L (jacobianDescentStep η L w)) 0 < (L w) 0 := by
  intro L w
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hg0 : HasGradientAt (fun u ↦ (L u) 0) e₀ w := hasGradientAt_coord 0 w
  have hg1 : HasGradientAt (fun u ↦ (L u) 1) e₁ w := hasGradientAt_coord 1 w
  have hg2 : HasGradientAt (fun u ↦ (L u) 2) 0 w := hasGradientAt_const w (0 : ℝ)
  have hg3 : HasGradientAt (fun u ↦ (L u) 3) 0 w := hasGradientAt_const w (0 : ℝ)
  let g : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁, 0, 0]
  have hgrad : ∀ c : Fin 4, HasGradientAt (fun u ↦ (L u) c) (g c) w := fun c ↦ by
    fin_cases c
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
  have hg0_ne : gradient (fun u ↦ (L u) 0) w ≠ 0 := by
    rw [hg0.gradient]; intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [e₀] at hc
  have hpair : ∀ j i : Fin 4, 0 ≤ ⟪g j, g i⟫ := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> simp [g, e₀, e₁, PiLp.inner_apply]
  have hup : upgradUpdateDir L w = WithLp.toLp 2 ![1 / 4, 1 / 4] := by
    rw [upgradUpdateDir_of_hasGradientAt hgrad,
      Multiobjective.upgradDir_eq_sum_of_pairwise_nonneg hpair, Fin.sum_univ_four]
    ext k; fin_cases k <;> norm_num [g, e₀, e₁]
  have hup_ne : upgradUpdateDir L w ≠ 0 := by
    rw [hup]; intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num at hc
  have hmgda :
      Multiobjective.steepestDescentDir (fun c : Fin 4 ↦ gradient (fun u ↦ (L u) c) w) = 0 := by
    rw [show (fun c : Fin 4 ↦ gradient (fun u ↦ (L u) c) w) = g from
      funext fun c ↦ (hgrad c).gradient, Multiobjective.steepestDescentDir_eq_zero_iff_simplex]
    refine ⟨![0, 0, 0, 1], fun c ↦ by fin_cases c <;> norm_num, ?_, ?_⟩ <;>
      rw [Fin.sum_univ_four] <;> simp [g]
  refine ⟨hg3.gradient, hg0_ne, hup, hup_ne, hmgda, fun η hη ↦ ?_⟩
  have hstep0 : (jacobianDescentStep η L w) 0 = -(η / 4) := by
    rw [jacobianDescentStep_apply, hup]; simp [w]; ring
  change (jacobianDescentStep η L w) 0 < 0; linarith [hstep0]

end JacobianDescentKINN

/-! ### Section 4.2: Residual MLP with LeakyReLU(`0.01`) and Skip Connections (`ResKINN`) -/

section ResidualKINN

/-- Scalar LeakyReLU activation with negative-branch slope `α : ℝ`. -/
@[expose] noncomputable def leakyRelu (α : ℝ) (t : ℝ) : ℝ := if 0 ≤ t then t else α * t
/-- Negative slope `0.01 = 1 / 100` used for LeakyReLU in Section 4.2. -/
@[expose] noncomputable def paperLeakySlope : ℝ := 1 / 100
theorem leakyRelu_def (α t : ℝ) : leakyRelu α t = if 0 ≤ t then t else α * t := rfl
theorem paperLeakySlope_def : paperLeakySlope = 1 / 100 := rfl

/-- For `0 ≤ t`, `leakyRelu α t = t`. -/
theorem leakyRelu_of_nonneg {α t : ℝ} (ht : 0 ≤ t) : leakyRelu α t = t := by
  simp [leakyRelu_def, ht]
/-- For `t < 0`, `leakyRelu α t = α * t`. -/
theorem leakyRelu_of_neg {α t : ℝ} (ht : t < 0) : leakyRelu α t = α * t := by
  simp [leakyRelu_def, not_le.mpr ht]

/-- At zero negative slope (`α = 0`), `leakyRelu` coincides with `reluScalar`. -/
@[simp, grind =] theorem leakyRelu_zero_slope : leakyRelu 0 = reluScalar := by
  funext t; by_cases ht : 0 ≤ t
  · rw [leakyRelu_of_nonneg ht, reluScalar_of_nonneg ht]
  · rw [leakyRelu_of_neg (lt_of_not_ge ht), zero_mul, reluScalar_of_nonpos (le_of_not_ge ht)]

/-- At unit slope (`α = 1`), `leakyRelu` is the identity on `ℝ`. -/
@[simp, grind =] theorem leakyRelu_one_slope : leakyRelu 1 = id := by
  funext t; by_cases ht : 0 ≤ t <;> simp [leakyRelu_def, ht]

/-- Whenever `α ≤ 1` (including `0 ≤ α ≤ 1`), `leakyRelu α t = max t (α * t)`. -/
theorem leakyRelu_eq_max {α : ℝ} (hα : α ≤ 1) (t : ℝ) : leakyRelu α t = max t (α * t) := by
  by_cases ht : 0 ≤ t
  · rw [leakyRelu_of_nonneg ht, eq_comm, max_eq_left_iff]; nlinarith
  · rw [leakyRelu_of_neg (lt_of_not_ge ht), eq_comm, max_eq_right_iff]; nlinarith

/-- Continuity of `leakyRelu α` on `ℝ` for every slope `α : ℝ`. -/
theorem continuous_leakyRelu (α : ℝ) : Continuous (leakyRelu α) :=
  continuous_if_le continuous_const continuous_id continuousOn_id
    (continuous_const.mul continuous_id).continuousOn fun _ hx ↦ by rw [← hx, mul_zero]

private lemma abs_leakyRelu_sub_le (α x y : ℝ) :
    |leakyRelu α x - leakyRelu α y| ≤ max 1 |α| * |x - y| := by
  set K := max 1 |α|
  have h1 : 1 ≤ K := le_max_left 1 |α|
  have hα : |α| ≤ K := le_max_right 1 |α|
  have cross : ∀ {u v : ℝ}, 0 ≤ u → v < 0 → |leakyRelu α u - leakyRelu α v| ≤ K * |u - v| := by
    intro u v hu hv
    rw [leakyRelu_of_nonneg hu, leakyRelu_of_neg hv]
    calc
      |u - α * v| = |u + α * (-v)| := by ring_nf
      _ ≤ |u| + |α * (-v)| := abs_add_le _ _
      _ = 1 * u + |α| * (-v) := by
        rw [abs_of_nonneg hu, abs_mul, abs_of_pos (neg_pos.mpr hv), one_mul]
      _ ≤ K * u + K * (-v) := add_le_add (mul_le_mul_of_nonneg_right h1 hu)
        (mul_le_mul_of_nonneg_right hα (neg_nonneg.mpr hv.le))
      _ = K * |u - v| := by rw [abs_of_nonneg (by linarith : 0 ≤ u - v)]; ring
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [leakyRelu_of_nonneg hx, leakyRelu_of_nonneg hy]
      simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (x - y))
    · exact cross hx (lt_of_not_ge hy)
  · by_cases hy : 0 ≤ y
    · rw [abs_sub_comm, abs_sub_comm x y]; exact cross hy (lt_of_not_ge hx)
    · rw [leakyRelu_of_neg (lt_of_not_ge hx), leakyRelu_of_neg (lt_of_not_ge hy), ← mul_sub,
        abs_mul]
      exact mul_le_mul_of_nonneg_right hα (abs_nonneg _)

/-- `leakyRelu α` is globally Lipschitz on `ℝ` with Lipschitz constant `max 1 |α|`. -/
theorem lipschitzWith_leakyRelu (α : ℝ) :
    LipschitzWith (Real.toNNReal (max 1 |α|)) (leakyRelu α) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [Real.dist_eq, Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left 1 |α|))]
      using abs_leakyRelu_sub_le α x y

/-- For `0 < α`, `leakyRelu α` is strictly increasing on `ℝ`. -/
theorem strictMono_leakyRelu {α : ℝ} (hα : 0 < α) : StrictMono (leakyRelu α) := fun x y hxy ↦ by
  by_cases hx : 0 ≤ x
  · rw [leakyRelu_of_nonneg hx, leakyRelu_of_nonneg (le_trans hx hxy.le)]; exact hxy
  · have hx_neg : x < 0 := lt_of_not_ge hx
    rw [leakyRelu_of_neg hx_neg]
    by_cases hy : 0 ≤ y
    · rw [leakyRelu_of_nonneg hy]; exact lt_of_lt_of_le (mul_neg_of_pos_of_neg hα hx_neg) hy
    · rw [leakyRelu_of_neg (lt_of_not_ge hy)]; exact mul_lt_mul_of_pos_left hxy hα

/-- For `0 < α`, `leakyRelu α` is bijective on `ℝ`. -/
theorem bijective_leakyRelu {α : ℝ} (hα : 0 < α) : Function.Bijective (leakyRelu α) := by
  refine ⟨(strictMono_leakyRelu hα).injective, fun y ↦ ?_⟩
  by_cases hy : 0 ≤ y
  · exact ⟨y, leakyRelu_of_nonneg hy⟩
  · exact ⟨y / α, by
      rw [leakyRelu_of_neg (div_neg_of_neg_of_pos (lt_of_not_ge hy) hα),
        mul_div_cancel₀ y hα.ne']⟩

/-- Residual hidden block `z ↦ z + LeakyReLU_α(L z)` placing an identity skip connection around a
width-preserving hidden affine layer `L : AffineLayer width width`. -/
@[expose] noncomputable def skipEval (α : ℝ) {width : ℕ} (L : NeuralNetwork.AffineLayer width width)
    (z : Fin width → ℝ) : Fin width → ℝ :=
  z + NeuralNetwork.multidimAct (leakyRelu α) (L.eval z)

theorem skipEval_def (α : ℝ) {width : ℕ} (L : NeuralNetwork.AffineLayer width width)
    (z : Fin width → ℝ) :
    skipEval α L z = z + NeuralNetwork.multidimAct (leakyRelu α) (L.eval z) := rfl
@[simp, grind =] theorem skipEval_apply (α : ℝ) {width : ℕ}
    (L : NeuralNetwork.AffineLayer width width) (z : Fin width → ℝ) (i : Fin width) :
    skipEval α L z i = z i + leakyRelu α (L.eval z i) := rfl

/-- Continuity of `skipEval α L`. -/
theorem continuous_skipEval (α : ℝ) {width : ℕ} (L : NeuralNetwork.AffineLayer width width) :
    Continuous (skipEval α L) :=
  continuous_id.add
    ((NeuralNetwork.continuous_multidimAct (continuous_leakyRelu α)).comp L.continuous_eval)

/-- Explicit `NNReal` Lipschitz constant `∑ i, ∑ j, |W_{i,j}|` of `L.eval` on `(Fin m → ℝ)`. -/
@[expose]
noncomputable def affineLipschitzConst {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : NNReal :=
  Real.toNNReal (∑ i : Fin n, ∑ j : Fin m, |L.weight i j|)

/-- Global Lipschitzness of `NeuralNetwork.AffineLayer.eval` on `(Fin m → ℝ) → (Fin n → ℝ)`. -/
theorem lipschitzWith_affineLayer_eval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    LipschitzWith (affineLipschitzConst L) L.eval := by
  let C : ℝ := ∑ i : Fin n, ∑ j : Fin m, |L.weight i j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  dsimp only [affineLipschitzConst]
  rw [Real.coe_toNNReal C hC, dist_pi_le_iff (mul_nonneg hC dist_nonneg)]
  intro i
  rw [Real.dist_eq, NeuralNetwork.AffineLayer.eval_apply, NeuralNetwork.AffineLayer.eval_apply,
    add_sub_add_right_eq_sub, ← Pi.sub_apply, ← Matrix.mulVec_sub]
  have hrow : |(L.weight.mulVec (x - y)) i| ≤ (∑ j : Fin m, |L.weight i j|) * dist x y := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (abs_nonneg _)
  have hsum : ∑ j : Fin m, |L.weight i j| ≤ C :=
    Finset.single_le_sum (f := fun k : Fin n ↦ ∑ j : Fin m, |L.weight k j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact hrow.trans (mul_le_mul_of_nonneg_right hsum dist_nonneg)

private lemma lipschitzWith_multidimAct {a : ℝ → ℝ} {K : NNReal} (ha : LipschitzWith K a)
    {d : ℕ} : LipschitzWith K (NeuralNetwork.multidimAct a (d := d)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦
    (dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)).mpr fun i ↦
      (ha.dist_le_mul (x i) (y i)).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) K.coe_nonneg)

/-- Global Lipschitzness of `skipEval α L`. -/
theorem lipschitzWith_skipEval (α : ℝ) {width : ℕ} (L : NeuralNetwork.AffineLayer width width) :
    LipschitzWith (1 + Real.toNNReal (max 1 |α|) * affineLipschitzConst L) (skipEval α L) :=
  LipschitzWith.id.add ((lipschitzWith_multidimAct (lipschitzWith_leakyRelu α)).comp
    (lipschitzWith_affineLayer_eval L))

/-- Residual multi-layer perceptron (`ResMLP inDim width depth outDim`) with LeakyReLU slope
`slope`, input stem `inLayer : AffineLayer inDim width`, `depth` skip-connected hidden layers
`hiddenLayers : Fin depth → AffineLayer width width`, and output head `outLayer`. -/
@[ext]
structure ResMLP (inDim width depth outDim : ℕ) where
  /-- Negative slope of the LeakyReLU hidden activations. -/
  slope : ℝ
  /-- Input affine projection from `ℝ^inDim` into the residual width `ℝ^width`. -/
  inLayer : NeuralNetwork.AffineLayer inDim width
  /-- Family of `depth` hidden affine layers of width `width`, wrapped in `skipEval slope`. -/
  hiddenLayers : Fin depth → NeuralNetwork.AffineLayer width width
  /-- Output affine projection from `ℝ^width` to `ℝ^outDim`. -/
  outLayer : NeuralNetwork.AffineLayer width outDim

namespace ResMLP

/-- Sequential composition of `d` skip-connected LeakyReLU hidden layers on `Fin width → ℝ`. -/
@[expose] noncomputable def evalHiddenChain (α : ℝ) {width : ℕ} :
    {d : ℕ} → (Fin d → NeuralNetwork.AffineLayer width width) → (Fin width → ℝ) → (Fin width → ℝ)
  | 0, _, z => z
  | _ + 1, Ls, z => evalHiddenChain α (fun i ↦ Ls i.succ) (skipEval α (Ls 0) z)

@[simp, grind =] theorem evalHiddenChain_zero (α : ℝ) {width : ℕ}
    (Ls : Fin 0 → NeuralNetwork.AffineLayer width width) (z : Fin width → ℝ) :
    evalHiddenChain α Ls z = z := rfl
@[simp, grind =] theorem evalHiddenChain_succ (α : ℝ) {width d : ℕ}
    (Ls : Fin (d + 1) → NeuralNetwork.AffineLayer width width) (z : Fin width → ℝ) :
    evalHiddenChain α Ls z = evalHiddenChain α (fun i ↦ Ls i.succ) (skipEval α (Ls 0) z) := rfl

private theorem continuous_evalHiddenChain (α : ℝ) {width d : ℕ}
    (Ls : Fin d → NeuralNetwork.AffineLayer width width) : Continuous (evalHiddenChain α Ls) := by
  induction d with
  | zero => exact continuous_id
  | succ _ ih => exact (ih (fun i ↦ Ls i.succ)).comp (continuous_skipEval α (Ls 0))

/-- Recursive `NNReal` Lipschitz constant of `evalHiddenChain α Ls`. -/
@[expose] noncomputable def hiddenChainLipschitzConst (α : ℝ) {width : ℕ} :
    {d : ℕ} → (Fin d → NeuralNetwork.AffineLayer width width) → NNReal
  | 0, _ => 1
  | _ + 1, Ls => hiddenChainLipschitzConst α (fun i ↦ Ls i.succ) *
      (1 + Real.toNNReal (max 1 |α|) * affineLipschitzConst (Ls 0))

private theorem lipschitzWith_evalHiddenChain (α : ℝ) {width d : ℕ}
    (Ls : Fin d → NeuralNetwork.AffineLayer width width) :
    LipschitzWith (hiddenChainLipschitzConst α Ls) (evalHiddenChain α Ls) := by
  induction d with
  | zero => exact LipschitzWith.id
  | succ _ ih => exact (ih (fun i ↦ Ls i.succ)).comp (lipschitzWith_skipEval α (Ls 0))

variable {inDim width depth outDim : ℕ} (M : ResMLP inDim width depth outDim)

/-- Forward evaluation `(Fin inDim → ℝ) → (Fin outDim → ℝ)` of a `ResMLP`. -/
@[expose] noncomputable def eval (x : Fin inDim → ℝ) : Fin outDim → ℝ :=
  M.outLayer.eval (evalHiddenChain M.slope M.hiddenLayers (M.inLayer.eval x))
theorem eval_def (x : Fin inDim → ℝ) :
    M.eval x = M.outLayer.eval (evalHiddenChain M.slope M.hiddenLayers (M.inLayer.eval x)) := rfl

/-- Total scalar parameter count of a `ResMLP`. -/
@[expose] def paramCount : ℕ :=
  M.inLayer.paramCount + (∑ i : Fin depth, (M.hiddenLayers i).paramCount) + M.outLayer.paramCount
theorem paramCount_def : M.paramCount =
    M.inLayer.paramCount + (∑ i : Fin depth, (M.hiddenLayers i).paramCount) +
      M.outLayer.paramCount := rfl

/-- Exact closed-form parameter count formula for `ResMLP inDim width depth outDim`. -/
@[simp, grind =] theorem paramCount_eq :
    M.paramCount =
      width * (inDim + 1) + depth * (width * (width + 1)) + outDim * (width + 1) := by
  simp [paramCount_def]

/-- Continuity of `ResMLP.eval` on `(Fin inDim → ℝ) → (Fin outDim → ℝ)`. -/
theorem continuous_eval : Continuous M.eval :=
  M.outLayer.continuous_eval.comp
    ((continuous_evalHiddenChain M.slope M.hiddenLayers).comp M.inLayer.continuous_eval)

/-- Explicit `NNReal` global Lipschitz constant for `M.eval`. -/
@[expose] noncomputable def lipschitzConst : NNReal :=
  affineLipschitzConst M.outLayer *
    (hiddenChainLipschitzConst M.slope M.hiddenLayers * affineLipschitzConst M.inLayer)

/-- Every `ResMLP` defines a globally Lipschitz map `(Fin inDim → ℝ) → (Fin outDim → ℝ)`. -/
theorem lipschitzWith_eval : LipschitzWith M.lipschitzConst M.eval :=
  (lipschitzWith_affineLayer_eval M.outLayer).comp
    ((lipschitzWith_evalHiddenChain M.slope M.hiddenLayers).comp
      (lipschitzWith_affineLayer_eval M.inLayer))

end ResMLP

private lemma lipschitzWith_toLp_comp {N d : ℕ} {g : ℝ → ℝ} (hg : LipschitzWith 1 g)
    (idx : Fin d → Fin N) :
    LipschitzWith (Real.toNNReal (Real.sqrt d))
      (fun y : Fin N → ℝ ↦ WithLp.toLp 2 fun j : Fin d ↦ g (y (idx j))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg d), dist_eq_norm, PiLp.norm_eq_of_L2]
  have hsq : ∑ j : Fin d, ‖g (x (idx j)) - g (y (idx j))‖ ^ 2 ≤ (d : ℝ) * dist x y ^ 2 := by
    have hterm : ∀ j : Fin d, ‖g (x (idx j)) - g (y (idx j))‖ ^ 2 ≤ dist x y ^ 2 := fun j ↦ by
      have h1 := hg.dist_le_mul (x (idx j)) (y (idx j))
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1; rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (h1.trans (by simpa only [Real.dist_eq] using dist_le_pi_dist x y (idx j))) 2
    exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp)
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq dist_nonneg])

/-- Residual KKT-Informed Neural Network (`ResKINN k width depth n m`) wrapping a `ResMLP` and
applying `(id, ReLU)` to predict `(x̂, λ̂) ∈ ℝ^n × ℝ_{\ge 0}^m`. -/
@[ext]
structure ResKINN (k width depth n m : ℕ) where
  /-- Underlying skip-connected residual MLP mapping `ℝ^k` to `ℝ^{n + m}`. -/
  mlp : ResMLP k width depth (n + m)

namespace ResKINN

variable {k width depth n m : ℕ} (M : ResKINN k width depth n m)

/-- Total scalar parameter count of `M.mlp`. -/
@[expose] def paramCount : ℕ := M.mlp.paramCount
theorem paramCount_def : M.paramCount = M.mlp.paramCount := rfl
@[simp, grind =] theorem paramCount_eq :
    M.paramCount =
      width * (k + 1) + depth * (width * (width + 1)) + (n + m) * (width + 1) :=
  M.mlp.paramCount_eq

/-- Predicted primal vector `x̂ ∈ ℝ^n` at `θ ∈ ℝ^k`. -/
@[expose] noncomputable def evalPrimal (θ : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ M.mlp.eval θ.ofLp (Fin.castAdd m j)
@[simp, grind =] theorem evalPrimal_apply (θ : EuclideanSpace ℝ (Fin k)) (j : Fin n) :
    M.evalPrimal θ j = M.mlp.eval θ.ofLp (Fin.castAdd m j) := rfl

/-- Predicted inequality multiplier vector `λ̂ ∈ ℝ_{\ge 0}^m` at `θ ∈ ℝ^k`. -/
@[expose] noncomputable def evalLambda (θ : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ reluScalar (M.mlp.eval θ.ofLp (Fin.natAdd n j))
@[simp, grind =] theorem evalLambda_apply (θ : EuclideanSpace ℝ (Fin k)) (j : Fin m) :
    M.evalLambda θ j = reluScalar (M.mlp.eval θ.ofLp (Fin.natAdd n j)) := rfl

/-- Single-instance primal-dual prediction `(x̂, λ̂)` at parameter `θ ∈ ℝ^k`. -/
@[expose] noncomputable def eval (θ : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) := (M.evalPrimal θ, M.evalLambda θ)
theorem eval_def (θ : EuclideanSpace ℝ (Fin k)) : M.eval θ = (M.evalPrimal θ, M.evalLambda θ) :=
  rfl

/-- Batched primal output `X̂ ∈ (Fin B → ℝ^n)` on `Θ : Fin B → ℝ^k`. -/
@[expose] noncomputable def batchPrimal {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k)) :
    Fin B → EuclideanSpace ℝ (Fin n) := fun i ↦ M.evalPrimal (Θ i)
@[simp, grind =] theorem batchPrimal_apply {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k))
    (i : Fin B) : M.batchPrimal Θ i = M.evalPrimal (Θ i) := rfl

/-- Batched inequality multiplier output `Λ̂ ∈ (Fin B → ℝ_{\ge 0}^m)` on `Θ : Fin B → ℝ^k`. -/
@[expose] noncomputable def batchLambda {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k)) :
    Fin B → EuclideanSpace ℝ (Fin m) := fun i ↦ M.evalLambda (Θ i)
@[simp, grind =] theorem batchLambda_apply {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k))
    (i : Fin B) : M.batchLambda Θ i = M.evalLambda (Θ i) := rfl

/-- Dual feasibility guarantee: every coordinate of `M.evalLambda θ` is nonnegative. -/
theorem evalLambda_nonneg (θ : EuclideanSpace ℝ (Fin k)) (j : Fin m) : 0 ≤ M.evalLambda θ j :=
  reluScalar_nonneg _
/-- Batched dual feasibility guarantee: every entry of `M.batchLambda Θ` is nonnegative. -/
theorem batchLambda_nonneg {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k)) (i : Fin B) (j : Fin m) :
    0 ≤ M.batchLambda Θ i j := M.evalLambda_nonneg (Θ i) j

/-- Continuity of `M.evalPrimal` on `EuclideanSpace ℝ (Fin k)`. -/
theorem continuous_evalPrimal : Continuous M.evalPrimal :=
  (PiLp.continuous_toLp 2 _).comp ((continuous_pi fun j ↦ continuous_apply (Fin.castAdd m j)).comp
    (M.mlp.continuous_eval.comp (PiLp.continuous_ofLp 2 _)))

/-- Continuity of `M.evalLambda` on `EuclideanSpace ℝ (Fin k)`. -/
theorem continuous_evalLambda : Continuous M.evalLambda :=
  (PiLp.continuous_toLp 2 _).comp
    ((continuous_pi fun j ↦ continuous_reluScalar.comp (continuous_apply (Fin.natAdd n j))).comp
      (M.mlp.continuous_eval.comp (PiLp.continuous_ofLp 2 _)))

/-- Continuity of `M.eval` on `EuclideanSpace ℝ (Fin k)`. -/
theorem continuous_eval : Continuous M.eval :=
  M.continuous_evalPrimal.prodMk M.continuous_evalLambda

/-- Continuity of `M.batchPrimal` on `Fin B → EuclideanSpace ℝ (Fin k)`. -/
theorem continuous_batchPrimal {B : ℕ} : Continuous (M.batchPrimal (B := B)) :=
  continuous_pi fun i ↦ M.continuous_evalPrimal.comp (continuous_apply i)
/-- Continuity of `M.batchLambda` on `Fin B → EuclideanSpace ℝ (Fin k)`. -/
theorem continuous_batchLambda {B : ℕ} : Continuous (M.batchLambda (B := B)) :=
  continuous_pi fun i ↦ M.continuous_evalLambda.comp (continuous_apply i)

/-- Global Lipschitzness of `M.eval` between Euclidean spaces. -/
theorem exists_lipschitzWith_eval : ∃ K : NNReal, LipschitzWith K M.eval := by
  have hofLp : LipschitzWith 1 (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg, dist_eq_norm]
    intro i; simpa [Real.dist_eq] using PiLp.norm_apply_le (x - y) i
  have hp := (lipschitzWith_toLp_comp LipschitzWith.id (Fin.castAdd m)).comp
    (M.mlp.lipschitzWith_eval.comp hofLp)
  have hl := (lipschitzWith_toLp_comp lipschitzWith_one_reluScalar (Fin.natAdd n)).comp
    (M.mlp.lipschitzWith_eval.comp hofLp)
  exact ⟨_, hp.prodMk hl⟩

end ResKINN

/-- Case-study residual KINN architecture from Section 4.2 (`7 → 512 × 3 → 2 + 7`). -/
abbrev CaseStudyResKINN : Type := ResKINN 7 512 3 2 7

/-- Every `CaseStudyResKINN` instance has `512 * 8 + 3 * (512 * 513) + 9 * 513 = 796,681` scalar
parameters. -/
theorem caseStudyResKINN_paramCount (M : CaseStudyResKINN) : M.paramCount = 796681 :=
  M.paramCount_eq

/-- Explicit `CaseStudyResKINN` witness with `slope = paperLeakySlope` (`0.01`) and strictly
positive dual predictions across all `7` constraints. -/
theorem exists_caseStudyResKINN_pos_lambda :
    ∃ (M : CaseStudyResKINN) (θ : EuclideanSpace ℝ (Fin 7)),
      M.mlp.slope = paperLeakySlope ∧ M.paramCount = 796681 ∧
      ∀ j : Fin 7, 0 < M.evalLambda θ j := by
  let M : CaseStudyResKINN :=
    { mlp := { slope := paperLeakySlope, inLayer := { weight := 0, bias := fun _ ↦ 1 },
               hiddenLayers := fun _ ↦ { weight := 0, bias := 0 },
               outLayer := { weight := 0, bias := fun _ ↦ 1 } } }
  refine ⟨M, 0, rfl, caseStudyResKINN_paramCount M, fun j ↦ ?_⟩
  have hraw : M.mlp.eval (0 : EuclideanSpace ℝ (Fin 7)).ofLp (Fin.natAdd 2 j) = 1 := by
    simp [ResMLP.eval_def, M]
  rw [ResKINN.evalLambda_apply, hraw, reluScalar_of_nonneg zero_le_one]; exact zero_lt_one

end ResidualKINN

/-! ### Section 4.2.1: Scheduled Adam Optimizer and Multi-Term Patience Early Stopping -/

section ScheduledAdamAndEarlyStopping

/-- Exponential learning-rate schedule `t ↦ η₀ * γ ^ t`. -/
@[expose] noncomputable def expScheduledLr (η₀ γ : ℝ) (t : ℕ) : ℝ := η₀ * γ ^ t
/-- Initial Adam learning rate `10^{-3} = 1 / 1000` in Section 4.2.1. -/
@[expose] noncomputable def paperInitLr : ℝ := 1 / 1000
/-- Exponential decay factor `γ = 0.99986 = 99986 / 100000` in Section 4.2.1. -/
@[expose] noncomputable def paperLrGamma : ℝ := 99986 / 100000
/-- Multi-term early-stopping patience `5000` steps in Section 4.2.1. -/
@[expose] def paperPatience : ℕ := 5000
/-- Reported training step count `3583` in Section 4.2.1. -/
@[expose] def paperTrainSteps : ℕ := 3583

theorem expScheduledLr_def (η₀ γ : ℝ) (t : ℕ) : expScheduledLr η₀ γ t = η₀ * γ ^ t := rfl
theorem paperInitLr_def : paperInitLr = 1 / 1000 := rfl
theorem paperLrGamma_def : paperLrGamma = 99986 / 100000 := rfl
theorem paperPatience_def : paperPatience = 5000 := rfl
theorem paperTrainSteps_def : paperTrainSteps = 3583 := rfl

/-- Agreement between `paperInitLr` (`10^{-3}`) and `Optimization.adamDefaultParams.lr`. -/
theorem paperInitLr_eq_adamDefaultParams_lr :
    paperInitLr = Optimization.adamDefaultParams.lr := by
  rw [paperInitLr_def, Optimization.adamDefaultParams_lr]

@[simp, grind =] theorem expScheduledLr_zero (η₀ γ : ℝ) : expScheduledLr η₀ γ 0 = η₀ := by
  simp [expScheduledLr_def]

/-- Multiplicative step recurrence `expScheduledLr η₀ γ (t + 1) = expScheduledLr η₀ γ t * γ`. -/
theorem expScheduledLr_succ (η₀ γ : ℝ) (t : ℕ) :
    expScheduledLr η₀ γ (t + 1) = expScheduledLr η₀ γ t * γ := by
  rw [expScheduledLr_def, expScheduledLr_def, pow_succ, mul_assoc]

/-- Strict positivity of `expScheduledLr η₀ γ t` when `0 < η₀` and `0 < γ`. -/
theorem expScheduledLr_pos {η₀ γ : ℝ} (hη₀ : 0 < η₀) (hγ : 0 < γ) (t : ℕ) :
    0 < expScheduledLr η₀ γ t := mul_pos hη₀ (pow_pos hγ t)

/-- Strict antitone decay of `expScheduledLr η₀ γ` when `0 < η₀` and `γ ∈ (0, 1)`. -/
theorem expScheduledLr_strictAnti {η₀ γ : ℝ} (hη₀ : 0 < η₀) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    StrictAnti (expScheduledLr η₀ γ) := fun _ _ hst ↦ by
  rw [expScheduledLr_def, expScheduledLr_def]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hγ₀ hγ₁ hst) hη₀

/-- Convergence `expScheduledLr η₀ γ t → 0` as `t → ∞` whenever `|γ| < 1`. -/
theorem tendsto_expScheduledLr_atTop_zero (η₀ : ℝ) {γ : ℝ} (hγ : |γ| < 1) :
    Tendsto (expScheduledLr η₀ γ) atTop (𝓝 0) := by
  have h : expScheduledLr η₀ γ = fun t : ℕ ↦ η₀ * γ ^ t := funext (expScheduledLr_def η₀ γ)
  rw [h]; simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hγ).const_mul η₀

/-- Adam hyperparameters at step `t` scaling `cfg.lr` via `expScheduledLr cfg.lr γ t`. -/
@[expose] noncomputable def scheduledAdamParams (cfg : Optimization.AdamParams) (γ : ℝ) (t : ℕ) :
    Optimization.AdamParams := { cfg with lr := expScheduledLr cfg.lr γ t }

theorem scheduledAdamParams_def (cfg : Optimization.AdamParams) (γ : ℝ) (t : ℕ) :
    scheduledAdamParams cfg γ t = { cfg with lr := expScheduledLr cfg.lr γ t } := rfl
@[simp, grind =] theorem scheduledAdamParams_lr (cfg : Optimization.AdamParams) (γ : ℝ) (t : ℕ) :
    (scheduledAdamParams cfg γ t).lr = expScheduledLr cfg.lr γ t := rfl
@[simp, grind =] theorem scheduledAdamParams_beta1 (cfg : Optimization.AdamParams) (γ : ℝ)
    (t : ℕ) : (scheduledAdamParams cfg γ t).beta1 = cfg.beta1 := rfl
@[simp, grind =] theorem scheduledAdamParams_beta2 (cfg : Optimization.AdamParams) (γ : ℝ)
    (t : ℕ) : (scheduledAdamParams cfg γ t).beta2 = cfg.beta2 := rfl
@[simp, grind =] theorem scheduledAdamParams_eps (cfg : Optimization.AdamParams) (γ : ℝ) (t : ℕ) :
    (scheduledAdamParams cfg γ t).eps = cfg.eps := rfl
@[simp, grind =] theorem scheduledAdamParams_zero (cfg : Optimization.AdamParams) (γ : ℝ) :
    scheduledAdamParams cfg γ 0 = cfg := by ext <;> simp

/-- Exponential scheduling with `0 < γ` preserves `Optimization.AdamParams.IsAdmissible`. -/
theorem isAdmissible_scheduledAdamParams {cfg : Optimization.AdamParams} {γ : ℝ}
    (hcfg : cfg.IsAdmissible) (hγ : 0 < γ) (t : ℕ) :
    (scheduledAdamParams cfg γ t).IsAdmissible := by
  rw [Optimization.AdamParams.isAdmissible_iff] at hcfg ⊢
  rcases hcfg with ⟨hlr, hb1₀, hb1₁, hb2₀, hb2₁, heps⟩
  exact ⟨expScheduledLr_pos hlr hγ t, hb1₀, hb1₁, hb2₀, hb2₁, heps⟩

/-- Section 4.2.1 scheduled Adam parameters (`Optimization.adamDefaultParams` + `paperLrGamma`). -/
@[expose] noncomputable def paperScheduledAdamParams (t : ℕ) : Optimization.AdamParams :=
  scheduledAdamParams Optimization.adamDefaultParams paperLrGamma t

theorem paperScheduledAdamParams_def (t : ℕ) :
    paperScheduledAdamParams t =
      scheduledAdamParams Optimization.adamDefaultParams paperLrGamma t := rfl
@[simp, grind =] theorem paperScheduledAdamParams_zero :
    paperScheduledAdamParams 0 = Optimization.adamDefaultParams := by
  simp [paperScheduledAdamParams_def]
@[simp, grind =] theorem paperScheduledAdamParams_lr (t : ℕ) :
    (paperScheduledAdamParams t).lr = expScheduledLr paperInitLr paperLrGamma t := by
  rw [paperScheduledAdamParams_def, scheduledAdamParams_lr, paperInitLr_eq_adamDefaultParams_lr]

/-- Admissibility of `paperScheduledAdamParams t` at every training step `t : ℕ`. -/
theorem isAdmissible_paperScheduledAdamParams (t : ℕ) :
    (paperScheduledAdamParams t).IsAdmissible := by
  rw [paperScheduledAdamParams_def]
  exact isAdmissible_scheduledAdamParams Optimization.adamDefaultParams_isAdmissible
    (by norm_num [paperLrGamma_def]) t

/-- Multi-objective patience-`W` early stopping criterion at step `T`: `W ≤ T` and across all `W`
steps `s ∈ (T - W, T]` no constituent loss term `c : Fin r` improved strictly below its prior
minimum over `[0, T - W]`. -/
@[expose] def TriggersEarlyStopping {r : ℕ} (W : ℕ) (hist : ℕ → Fin r → ℝ) (T : ℕ) : Prop :=
  W ≤ T ∧ ∀ c : Fin r, ∀ s ∈ Finset.Ioc (T - W) T,
    (Finset.Icc 0 (T - W)).inf' (Finset.nonempty_Icc.mpr (Nat.zero_le (T - W)))
      (fun u ↦ hist u c) ≤ hist s c

@[simp, grind =] theorem triggersEarlyStopping_iff {r : ℕ} (W : ℕ) (hist : ℕ → Fin r → ℝ)
    (T : ℕ) : TriggersEarlyStopping W hist T ↔ W ≤ T ∧ ∀ c : Fin r, ∀ s ∈ Finset.Ioc (T - W) T,
      (Finset.Icc 0 (T - W)).inf' (Finset.nonempty_Icc.mpr (Nat.zero_le (T - W)))
        (fun u ↦ hist u c) ≤ hist s c := Iff.rfl

/-- Patience-`W` early stopping cannot trigger at any step `T < W`. -/
theorem not_triggersEarlyStopping_of_lt {r : ℕ} {W T : ℕ} (hT : T < W) (hist : ℕ → Fin r → ℝ) :
    ¬ TriggersEarlyStopping W hist T := by
  rw [triggersEarlyStopping_iff]; rintro ⟨hWT, _⟩; omega

/-- The reported training run length `paperTrainSteps = 3583` is strictly shorter than
`paperPatience = 5000`. -/
theorem paperTrainSteps_lt_paperPatience : paperTrainSteps < paperPatience := by
  norm_num [paperTrainSteps_def, paperPatience_def]

/-- Specialization to Section 4.2.1: `TriggersEarlyStopping paperPatience hist paperTrainSteps`
(`W = 5000`, `T = 3583`) never holds for any loss history `hist`. -/
theorem not_triggersEarlyStopping_at_paperTrainSteps {r : ℕ} (hist : ℕ → Fin r → ℝ) :
    ¬ TriggersEarlyStopping paperPatience hist paperTrainSteps :=
  not_triggersEarlyStopping_of_lt paperTrainSteps_lt_paperPatience hist

/-- Any constant multi-objective loss trajectory triggers patience-`W` early stopping once
`W ≤ T`. -/
theorem triggersEarlyStopping_const {r : ℕ} {W T : ℕ} (hWT : W ≤ T) (v : Fin r → ℝ) :
    TriggersEarlyStopping W (fun _ ↦ v) T := by
  rw [triggersEarlyStopping_iff]
  exact ⟨hWT, fun c _ _ ↦
    Finset.inf'_le (f := fun _ : ℕ ↦ v c) (Finset.left_mem_Icc.mpr (Nat.zero_le (T - W)))⟩

end ScheduledAdamAndEarlyStopping

end Papers.arxiv_2409_09087
