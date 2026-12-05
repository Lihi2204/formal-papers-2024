module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Decentralized Neural
   Networks for Robust and Scalable Eigenvalue Computation", arXiv:2409.06746 (v1),
   https://arxiv.org/abs/2409.06746. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06746.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Backpropagation

import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Neural Network Submatrix Loss and Gradient Descent Training (`arXiv:2409.06746v1`, §§2.2.1, 3.1)

This module formalizes the neural network training loss, exact Fréchet derivative gradient,
gradient-descent parameter update, and parameterized `NeuralNetwork.ANN` instantiation on
partitioned principal submatrices from Sections 2.2.1 and 3.1 of Ronald Katende,
*"Decentralized Neural Networks for Robust and Scalable Eigenvalue Computation"*
(`arXiv:2409.06746v1`).

All neural network architectures and losses reuse canonical `PaperLib` carriers:
- `NeuralNetwork.AffineLayer`, `NeuralNetwork.ANNChain`, `NeuralNetwork.ANN`, `ANN.realize`,
  `ANN.realizeAt`, `ANN.HasPosDims` (`PaperLib.NumericalAnalysis.NeuralNetwork.Defs`);
- `NeuralNetwork.sqErrorLoss`, `NeuralNetwork.dotCLM`, `NeuralNetwork.hasFDerivAt_sqErrorLoss`,
  `Real.softplus`, `Real.differentiable_softplus`
  (`PaperLib.NumericalAnalysis.NeuralNetwork.Backpropagation` and
  `PaperLib.Analysis.Matrix.DissipativeExponential`).

## Main declarations

- **Loss function and true Fréchet gradient (§2.2.1 eq. 95, §3.1 eq. 142)**:
  - `submatrixEigenLoss`, `submatrixEigenLoss_eq`, `submatrixEigenLoss_nonneg`,
    `submatrixEigenLoss_eq_zero_iff`: squared-error loss
    $\mathcal{L}(\theta_i) = \sum_{j=1}^{k_i}
    (f_{\theta_i}(\mathbf{A}^{(i)})_j - \lambda_j^{(i)})^2$,
    defined directly as `2 * NeuralNetwork.sqErrorLoss target pred`.
  - `lossGradient`, `dotCLM_lossGradient_eq_of_hasFDerivAt`,
    `hasFDerivAt_submatrixEigenLoss`, `hasFDerivAt_submatrixEigenLoss_comp`,
    `lossGradient_submatrixEigenLoss_comp`: exact Fréchet derivative gradient
    $\nabla_\theta \mathcal{L}(\theta)$ derived via Mathlib `fderiv`.
- **Gradient descent fine-tuning (§2.2.1 eq. 101)**:
  - `gradDescentStep`, `gradDescentIterate`, `submatrixEigenLoss_gradDescentStep_lt`,
    `submatrixEigenLoss_gradDescentStep_id`: parameter fine-tuning update
    $\theta^{(t+1)} = \theta^{(t)} - \eta \nabla_\theta \mathcal{L}(\theta^{(t)})$ and descent
    guarantee for small learning rate $\eta > 0$.
- **Parameterized two-layer `Real.softplus` `ANN` on partitioned submatrices (§2.2.1, §3.1)**:
  - `twoLayerParamDim`, `twoLayerEigenANN`, `submatrixANNPred`,
    `differentiable_twoLayerEigenANN_realize`, `differentiable_submatrixANNLoss_twoLayer`:
    concrete two-layer `NeuralNetwork.ANN` acting on flattened `RowPartition.principalSubmatrix`
    vectors with verified parameter differentiability and exact loss-descent compatibility.

## Source correspondence

Corresponds to `Distributed_NN_Eigen_Paper.tex`
(`arXiv:2409.06746v1`):
- §2.2.1 & §3.1 (`lines 84–103, 136–144`): `submatrixEigenLoss`, `lossGradient`,
  `gradDescentStep`, `gradDescentIterate`, `twoLayerEigenANN`, `submatrixANNPred`.
-/

public section

namespace Papers.arxiv_2409_06746

open Matrix
open scoped BigOperators

/-! ### 1. Submatrix Squared-Error Loss and Exact Fréchet Gradient -/

section LossAndGradient

/-- **Loss Function for Neural Network Training (§2.2.1 eq. 95, §3.1 eq. 142)**:
$$\mathcal{L} = \sum_{j=1}^{k_i}
\left(f_{\theta_i}(\mathbf{A}^{(i)})_j - \lambda_j^{(i)}\right)^2,$$
defined as `2 * NeuralNetwork.sqErrorLoss target pred`. -/
noncomputable def submatrixEigenLoss {k : ℕ} (target y : Fin k → ℝ) : ℝ :=
  2 * NeuralNetwork.sqErrorLoss target y

/-- Definitional expansion of `submatrixEigenLoss`. -/
theorem submatrixEigenLoss_def {k : ℕ} (target y : Fin k → ℝ) :
    submatrixEigenLoss target y = 2 * NeuralNetwork.sqErrorLoss target y := by
  rfl

/-- Explicit sum-of-squares expansion of `submatrixEigenLoss`. -/
theorem submatrixEigenLoss_eq {k : ℕ} (target y : Fin k → ℝ) :
    submatrixEigenLoss target y = ∑ j : Fin k, (y j - target j) ^ 2 := by
  rw [submatrixEigenLoss_def, NeuralNetwork.sqErrorLoss_def]
  ring

/-- `submatrixEigenLoss` is always non-negative. -/
theorem submatrixEigenLoss_nonneg {k : ℕ} (target y : Fin k → ℝ) :
    0 ≤ submatrixEigenLoss target y := by
  rw [submatrixEigenLoss_def]
  exact mul_nonneg (by norm_num) (NeuralNetwork.sqErrorLoss_nonneg target y)

/-- `submatrixEigenLoss target y = 0` iff the prediction vector matches `target` componentwise. -/
@[simp, grind =]
theorem submatrixEigenLoss_eq_zero_iff {k : ℕ} (target y : Fin k → ℝ) :
    submatrixEigenLoss target y = 0 ↔ y = target := by
  rw [submatrixEigenLoss_def, mul_eq_zero]
  simp [NeuralNetwork.sqErrorLoss_eq_zero_iff]

/-- Exact Fréchet derivative of `submatrixEigenLoss target` at `y`:
$D(\mathcal{L}_{\mathrm{sub}})_y(h) = 2 (y - \mathrm{target}) \cdot h$. -/
theorem hasFDerivAt_submatrixEigenLoss {k : ℕ} (target y : Fin k → ℝ) :
    HasFDerivAt (submatrixEigenLoss target) ((2 : ℝ) • NeuralNetwork.dotCLM (y - target)) y := by
  change HasFDerivAt (fun z ↦ (2 : ℝ) • NeuralNetwork.sqErrorLoss target z)
    ((2 : ℝ) • NeuralNetwork.dotCLM (y - target)) y
  exact (NeuralNetwork.hasFDerivAt_sqErrorLoss target y).const_smul (2 : ℝ)

/-- Euclidean gradient vector $\nabla_\theta L(\theta) \in \mathbb{R}^P$ extracted from the
Fréchet derivative `fderiv ℝ L θ` along standard basis directions `Pi.single m 1`. -/
noncomputable def lossGradient {P : ℕ} (L : (Fin P → ℝ) → ℝ) (θ : Fin P → ℝ) : Fin P → ℝ :=
  fun m ↦ fderiv ℝ L θ (Pi.single m 1)

/-- Definitional expansion of `lossGradient`. -/
theorem lossGradient_def {P : ℕ} (L : (Fin P → ℝ) → ℝ) (θ : Fin P → ℝ) :
    lossGradient L θ = fun m ↦ fderiv ℝ L θ (Pi.single m 1) := by
  rfl

/-- Any continuous linear functional `φ : (Fin P → ℝ) →L[ℝ] ℝ` coinciding with `fderiv ℝ L θ`
equals `NeuralNetwork.dotCLM (lossGradient L θ)`. -/
theorem dotCLM_lossGradient_eq_of_hasFDerivAt {P : ℕ} {L : (Fin P → ℝ) → ℝ}
    {φ : (Fin P → ℝ) →L[ℝ] ℝ} {θ : Fin P → ℝ} (hL : HasFDerivAt L φ θ) :
    NeuralNetwork.dotCLM (lossGradient L θ) = φ := by
  ext h
  rw [NeuralNetwork.dotCLM_apply, dotProduct]
  have hdecomp : h = ∑ m : Fin P, h m • Pi.single m (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hphi : φ h = ∑ m : Fin P, h m * φ (Pi.single m 1) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [hphi]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [lossGradient_def, hL.fderiv, mul_comm]

/-- Chain rule for `submatrixEigenLoss target (pred ·)` when each output component `pred · j`
has Fréchet derivative `D j` at `θ`. -/
theorem hasFDerivAt_submatrixEigenLoss_comp {P k : ℕ} (target : Fin k → ℝ)
    (pred : (Fin P → ℝ) → (Fin k → ℝ)) (D : Fin k → (Fin P → ℝ) →L[ℝ] ℝ) (θ : Fin P → ℝ)
    (hD : ∀ j : Fin k, HasFDerivAt (fun θ' ↦ pred θ' j) (D j) θ) :
    HasFDerivAt (fun θ' ↦ submatrixEigenLoss target (pred θ'))
      ((2 : ℝ) • ((NeuralNetwork.dotCLM (pred θ - target)).comp (ContinuousLinearMap.pi D)))
      θ := by
  have hpred : HasFDerivAt pred (ContinuousLinearMap.pi D) θ := hasFDerivAt_pi.mpr hD
  have hcomp := (hasFDerivAt_submatrixEigenLoss target (pred θ)).comp θ hpred
  have heq :
      ((2 : ℝ) • NeuralNetwork.dotCLM (pred θ - target)).comp (ContinuousLinearMap.pi D) =
        (2 : ℝ) • ((NeuralNetwork.dotCLM (pred θ - target)).comp (ContinuousLinearMap.pi D)) := by
    ext v
    simp
  exact heq ▸ hcomp

/-- Exact component formula for the loss gradient of a differentiable eigenvalue predictor:
$$\left(\nabla_\theta \mathcal{L}(\theta)\right)_m =
  \sum_{j=1}^k 2 \left(f_\theta(\mathbf{A}^{(i)})_j - \lambda_j^{(i)}\right)
  \frac{\partial f_\theta(\mathbf{A}^{(i)})_j}{\partial \theta_m}.$$ -/
theorem lossGradient_submatrixEigenLoss_comp {P k : ℕ} (target : Fin k → ℝ)
    (pred : (Fin P → ℝ) → (Fin k → ℝ)) (D : Fin k → (Fin P → ℝ) →L[ℝ] ℝ) (θ : Fin P → ℝ)
    (hD : ∀ j : Fin k, HasFDerivAt (fun θ' ↦ pred θ' j) (D j) θ) (m : Fin P) :
    lossGradient (fun θ' ↦ submatrixEigenLoss target (pred θ')) θ m =
      ∑ j : Fin k, 2 * (pred θ j - target j) * D j (Pi.single m 1) := by
  have hL := hasFDerivAt_submatrixEigenLoss_comp target pred D θ hD
  rw [lossGradient_def]
  dsimp only
  rw [hL.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, NeuralNetwork.dotCLM_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.pi_apply, Pi.sub_apply]
  ring

/-- When a differentiable predictor matches `target`, the loss gradient vanishes identically. -/
theorem lossGradient_submatrixEigenLoss_eq_zero_of_eq {P k : ℕ} (target : Fin k → ℝ)
    (pred : (Fin P → ℝ) → (Fin k → ℝ)) {θ : Fin P → ℝ}
    (hpred : DifferentiableAt ℝ pred θ) (heq : pred θ = target) :
    lossGradient (fun θ' ↦ submatrixEigenLoss target (pred θ')) θ = 0 := by
  ext m
  have hD : ∀ j : Fin k, HasFDerivAt (fun θ' ↦ pred θ' j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).comp
        (fderiv ℝ pred θ)) θ :=
    fun j ↦ hasFDerivAt_pi'.mp hpred.hasFDerivAt j
  rw [lossGradient_submatrixEigenLoss_comp target pred _ θ hD m, heq]
  simp

end LossAndGradient

/-! ### 2. Gradient Descent Parameter Fine-Tuning (§2.2.1 eq. 101) -/

section GradientDescent

/-- **Parameter Fine-Tuning via Gradient Descent (§2.2.1 eq. 101)**:
$$\theta_i^{(t+1)} = \theta_i^{(t)} - \eta \nabla_{\theta_i} \mathcal{L}(\theta_i^{(t)}),$$
using the exact Fréchet gradient `lossGradient L θ`. -/
noncomputable def gradDescentStep {P : ℕ} (η : ℝ) (L : (Fin P → ℝ) → ℝ) (θ : Fin P → ℝ) :
    Fin P → ℝ :=
  θ - η • lossGradient L θ

/-- Definitional expansion of `gradDescentStep`. -/
theorem gradDescentStep_def {P : ℕ} (η : ℝ) (L : (Fin P → ℝ) → ℝ) (θ : Fin P → ℝ) :
    gradDescentStep η L θ = θ - η • lossGradient L θ := by
  rfl

/-- $t$-step gradient descent parameter trajectory $\theta^{(t)}$ from $\theta^{(0)}$. -/
noncomputable def gradDescentIterate {P : ℕ} (η : ℝ) (L : (Fin P → ℝ) → ℝ)
    (θ₀ : Fin P → ℝ) (t : ℕ) : Fin P → ℝ :=
  (gradDescentStep η L)^[t] θ₀

/-- Base case $t = 0$ of `gradDescentIterate`. -/
@[simp, grind =]
theorem gradDescentIterate_zero {P : ℕ} (η : ℝ) (L : (Fin P → ℝ) → ℝ) (θ₀ : Fin P → ℝ) :
    gradDescentIterate η L θ₀ 0 = θ₀ := by
  rfl

/-- Successor step $t + 1$ of `gradDescentIterate`. -/
@[simp, grind =]
theorem gradDescentIterate_succ {P : ℕ} (η : ℝ) (L : (Fin P → ℝ) → ℝ)
    (θ₀ : Fin P → ℝ) (t : ℕ) :
    gradDescentIterate η L θ₀ (t + 1) = gradDescentStep η L (gradDescentIterate η L θ₀ t) :=
  Function.iterate_succ_apply' (gradDescentStep η L) t θ₀

/-- **First-Order Descent Guarantee (§2.2.1 lines 98–103)**:
For any differentiable loss function `L` with non-zero gradient `lossGradient L θ ≠ 0`,
sufficiently small positive learning rates `0 < η < η₀` strictly decrease the loss
`L (gradDescentStep η L θ) < L θ`. -/
theorem gradDescentStep_strictDecrease {P : ℕ} {L : (Fin P → ℝ) → ℝ}
    {φ : (Fin P → ℝ) →L[ℝ] ℝ} {θ : Fin P → ℝ} (hL : HasFDerivAt L φ θ)
    (hg : lossGradient L θ ≠ 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → L (gradDescentStep η L θ) < L θ := by
  set g : Fin P → ℝ := lossGradient L θ
  have hφ : NeuralNetwork.dotCLM g = φ := dotCLM_lossGradient_eq_of_hasFDerivAt hL
  have hL' : HasFDerivAt L (NeuralNetwork.dotCLM g) θ := hφ ▸ hL
  have hline : HasDerivAt (fun t : ℝ ↦ θ - t • g) (-g) 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • g) ((1 : ℝ) • g) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const g
    simpa [one_smul] using hsmul.const_sub θ
  have hL0 : HasFDerivAt L (NeuralNetwork.dotCLM g) (θ - (0 : ℝ) • g) := by
    simpa only [zero_smul, sub_zero] using hL'
  have hcomp : HasDerivAt (fun t : ℝ ↦ L (θ - t • g)) (NeuralNetwork.dotCLM g (-g)) 0 :=
    hL0.comp_hasDerivAt 0 hline
  have hval : NeuralNetwork.dotCLM g (-g) = -∑ m : Fin P, g m ^ 2 := by
    rw [NeuralNetwork.dotCLM_apply, dotProduct]
    simp [sq]
  have hsq_pos : 0 < ∑ m : Fin P, g m ^ 2 := by
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hg
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨m₀, Finset.mem_univ m₀, sq_pos_of_ne_zero hm₀⟩
  have hderiv_neg : NeuralNetwork.dotCLM g (-g) < 0 := by linarith
  have htend := hasDerivAt_iff_tendsto_slope.mp hcomp
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      (t - 0)⁻¹ • (L (θ - t • g) - L (θ - (0 : ℝ) • g)) < 0 :=
    htend.eventually (Iio_mem_nhds hderiv_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η₀, hη₀, hball⟩ := hev
  refine ⟨η₀, hη₀, fun η hη_pos hη_lt ↦ ?_⟩
  have hdist : dist η 0 < η₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact hη_lt
  have hslope := hball hdist (ne_of_gt hη_pos)
  simp only [sub_zero, zero_smul, smul_eq_mul] at hslope
  have hdiff_neg : L (θ - η • g) - L θ < 0 := by
    by_contra h
    push Not at h
    have hnn : 0 ≤ η⁻¹ * (L (θ - η • g) - L θ) := mul_nonneg (inv_nonneg.mpr hη_pos.le) h
    linarith
  rw [gradDescentStep_def]
  linarith

/-- For the direct identity parameterization `pred = id`, the Fréchet gradient computes to
`2 * (θ j - target j)` and one gradient descent step contracts `submatrixEigenLoss` by
`(1 - 2 * η) ^ 2`. -/
theorem submatrixEigenLoss_gradDescentStep_id {k : ℕ} (target θ : Fin k → ℝ) (η : ℝ) :
    lossGradient (submatrixEigenLoss target) θ = (fun j ↦ 2 * (θ j - target j)) ∧
    submatrixEigenLoss target (gradDescentStep η (submatrixEigenLoss target) θ) =
      (1 - 2 * η) ^ 2 * submatrixEigenLoss target θ := by
  have hgrad : lossGradient (submatrixEigenLoss target) θ = fun j ↦ 2 * (θ j - target j) := by
    ext j
    rw [lossGradient_def]
    dsimp only
    rw [(hasFDerivAt_submatrixEigenLoss target θ).fderiv, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, NeuralNetwork.dotCLM_apply_single]
    simp [Pi.sub_apply]
  refine ⟨hgrad, ?_⟩
  rw [gradDescentStep_def, hgrad, submatrixEigenLoss_eq, submatrixEigenLoss_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end GradientDescent

/-! ### 3. Parameterized Two-Layer Softplus ANN on Partitioned Submatrices -/

section ParameterizedANN

/-- Total parameter count `d_hid * d_in + d_hid + d_out * d_hid + d_out` of a two-layer
feedforward neural network `ℝ^{d_in} → ℝ^{d_hid} → ℝ^{d_out}`. -/
@[expose] def twoLayerParamDim (d_in d_hid d_out : ℕ) : ℕ :=
  d_hid * d_in + d_hid + d_out * d_hid + d_out

/-- First-layer weight matrix extracted from flat parameter vector `θ`. -/
@[expose] def paramW1 (d_in d_hid d_out : ℕ) (θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ) :
    Matrix (Fin d_hid) (Fin d_in) ℝ :=
  Matrix.of fun r c ↦
    θ ⟨r.1 * d_in + c.1, by
      have hr : r.1 < d_hid := r.isLt
      have hc : c.1 < d_in := c.isLt
      have hmul : r.1 * d_in + c.1 < d_hid * d_in := by
        calc r.1 * d_in + c.1 < r.1 * d_in + d_in := Nat.add_lt_add_left hc _
          _ = (r.1 + 1) * d_in := by ring
          _ ≤ d_hid * d_in := Nat.mul_le_mul_right d_in hr
      have : twoLayerParamDim d_in d_hid d_out = d_hid * d_in + d_hid + d_out * d_hid + d_out := by
        rfl
      omega⟩

/-- First-layer bias vector extracted from flat parameter vector `θ`. -/
@[expose] def paramB1 (d_in d_hid d_out : ℕ) (θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ) :
    Fin d_hid → ℝ :=
  fun r ↦
    θ ⟨d_hid * d_in + r.1, by
      have hr : r.1 < d_hid := r.isLt
      have : twoLayerParamDim d_in d_hid d_out = d_hid * d_in + d_hid + d_out * d_hid + d_out := by
        rfl
      omega⟩

/-- Second-layer weight matrix extracted from flat parameter vector `θ`. -/
@[expose] def paramW2 (d_in d_hid d_out : ℕ) (θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ) :
    Matrix (Fin d_out) (Fin d_hid) ℝ :=
  Matrix.of fun r c ↦
    θ ⟨d_hid * d_in + d_hid + (r.1 * d_hid + c.1), by
      have hr : r.1 < d_out := r.isLt
      have hc : c.1 < d_hid := c.isLt
      have hmul : r.1 * d_hid + c.1 < d_out * d_hid := by
        calc r.1 * d_hid + c.1 < r.1 * d_hid + d_hid := Nat.add_lt_add_left hc _
          _ = (r.1 + 1) * d_hid := by ring
          _ ≤ d_out * d_hid := Nat.mul_le_mul_right d_hid hr
      have : twoLayerParamDim d_in d_hid d_out = d_hid * d_in + d_hid + d_out * d_hid + d_out := by
        rfl
      omega⟩

/-- Second-layer bias vector extracted from flat parameter vector `θ`. -/
@[expose] def paramB2 (d_in d_hid d_out : ℕ) (θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ) :
    Fin d_out → ℝ :=
  fun r ↦
    θ ⟨d_hid * d_in + d_hid + d_out * d_hid + r.1, by
      have hr : r.1 < d_out := r.isLt
      have : twoLayerParamDim d_in d_hid d_out = d_hid * d_in + d_hid + d_out * d_hid + d_out := by
        rfl
      omega⟩

/-- Two-layer feedforward `NeuralNetwork.ANN` `ℝ^{d_in} → ℝ^{d_hid} → ℝ^{d_out}` built from
parameter vector `θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ`. -/
@[expose] def twoLayerEigenANN (d_in d_hid d_out : ℕ)
    (θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ) : NeuralNetwork.ANN :=
  ⟨d_in, d_out,
    NeuralNetwork.ANNChain.cons
      ⟨paramW1 d_in d_hid d_out θ, paramB1 d_in d_hid d_out θ⟩
      (NeuralNetwork.ANNChain.single
        ⟨paramW2 d_in d_hid d_out θ, paramB2 d_in d_hid d_out θ⟩)⟩

/-- Layer length of `twoLayerEigenANN` is `2`. -/
@[simp, grind =]
theorem twoLayerEigenANN_length (d_in d_hid d_out : ℕ)
    (θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ) :
    (twoLayerEigenANN d_in d_hid d_out θ).length = 2 := by
  rfl

/-- Input dimension of `twoLayerEigenANN` is `d_in`. -/
@[simp, grind =]
theorem twoLayerEigenANN_inDim (d_in d_hid d_out : ℕ)
    (θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ) :
    (twoLayerEigenANN d_in d_hid d_out θ).inDim = d_in := by
  rfl

/-- Output dimension of `twoLayerEigenANN` is `d_out`. -/
@[simp, grind =]
theorem twoLayerEigenANN_outDim (d_in d_hid d_out : ℕ)
    (θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ) :
    (twoLayerEigenANN d_in d_hid d_out θ).outDim = d_out := by
  rfl

/-- Explicit `NeuralNetwork.ANN.mk` representation of `twoLayerEigenANN`. -/
theorem twoLayerEigenANN_eq (d_in d_hid d_out : ℕ)
    (θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ) :
    twoLayerEigenANN d_in d_hid d_out θ =
      NeuralNetwork.ANN.mk d_in d_out
        (NeuralNetwork.ANNChain.cons
          ⟨paramW1 d_in d_hid d_out θ, paramB1 d_in d_hid d_out θ⟩
          (NeuralNetwork.ANNChain.single
            ⟨paramW2 d_in d_hid d_out θ, paramB2 d_in d_hid d_out θ⟩)) := by
  rfl

/-- Positive layer dimensions hold whenever `0 < d_in`, `0 < d_hid`, and `0 < d_out`. -/
theorem twoLayerEigenANN_hasPosDims {d_in d_hid d_out : ℕ}
    (hin : 0 < d_in) (hhid : 0 < d_hid) (hout : 0 < d_out)
    (θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ) :
    (twoLayerEigenANN d_in d_hid d_out θ).HasPosDims := by
  simp [twoLayerEigenANN, NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
    NeuralNetwork.ANNChain.hasPosDims_single, hin, hhid, hout]

/-- Explicit closed-form forward pass of `(twoLayerEigenANN d_in d_hid d_out θ).realize a x`. -/
theorem twoLayerEigenANN_realize_apply (d_in d_hid d_out : ℕ)
    (θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ)
    (a : ℝ → ℝ) (x : Fin d_in → ℝ) (j : Fin d_out) :
    (twoLayerEigenANN d_in d_hid d_out θ).realize a x j =
      (∑ l : Fin d_hid, paramW2 d_in d_hid d_out θ j l *
        a ((∑ r : Fin d_in, paramW1 d_in d_hid d_out θ l r * x r) +
          paramB1 d_in d_hid d_out θ l)) +
        paramB2 d_in d_hid d_out θ j := by
  simp only [twoLayerEigenANN, NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
    NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct]

/-- Neural network eigenvalue prediction on agent `i`'s principal block submatrix
$\mathbf{A}^{(i)}_{\mathrm{prin}}$ flattened into $\mathbb{R}^{k_i^2}$. -/
def submatrixANNPred (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {V n : Type*} [Fintype V] [Fintype n]
    (P : RowPartition V n) (A : Matrix n n ℝ) (i : V)
    (hin : Φ.inDim = P.blockSize i * P.blockSize i) (hout : Φ.outDim = P.blockSize i) :
    Fin (P.blockSize i) → ℝ :=
  Φ.realizeAt a hin hout (P.flattenPrincipalSubmatrix A i)

/-- Definitional expansion of `submatrixANNPred`. -/
theorem submatrixANNPred_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {V n : Type*}
    [Fintype V] [Fintype n] (P : RowPartition V n) (A : Matrix n n ℝ) (i : V)
    (hin : Φ.inDim = P.blockSize i * P.blockSize i) (hout : Φ.outDim = P.blockSize i) :
    submatrixANNPred Φ a P A i hin hout =
      Φ.realizeAt a hin hout (P.flattenPrincipalSubmatrix A i) := by
  rfl

/-- Parameter differentiability of `θ ↦ (twoLayerEigenANN d_in d_hid d_out θ).realizeAt` for
any differentiable hidden activation `a : ℝ → ℝ` (including `Real.softplus`). -/
theorem differentiable_twoLayerEigenANN_realize (d_in d_hid d_out : ℕ)
    {a : ℝ → ℝ} (ha : Differentiable ℝ a) (x : Fin d_in → ℝ) :
    Differentiable ℝ
      (fun θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ ↦
        (twoLayerEigenANN d_in d_hid d_out θ).realizeAt a
          (twoLayerEigenANN_inDim d_in d_hid d_out θ)
          (twoLayerEigenANN_outDim d_in d_hid d_out θ) x) := by
  refine differentiable_pi.mpr fun j ↦ ?_
  have hfun :
      (fun θ : Fin (twoLayerParamDim d_in d_hid d_out) → ℝ ↦
        (twoLayerEigenANN d_in d_hid d_out θ).realizeAt a
          (twoLayerEigenANN_inDim d_in d_hid d_out θ)
          (twoLayerEigenANN_outDim d_in d_hid d_out θ) x j) =
      fun θ ↦
        (∑ l : Fin d_hid, paramW2 d_in d_hid d_out θ j l *
          a ((∑ r : Fin d_in, paramW1 d_in d_hid d_out θ l r * x r) +
            paramB1 d_in d_hid d_out θ l)) +
          paramB2 d_in d_hid d_out θ j := by
    ext θ
    rw [NeuralNetwork.ANN.realizeAt_apply]
    have hx : NeuralNetwork.castVec (twoLayerEigenANN_inDim d_in d_hid d_out θ) x =
        (x : Fin (twoLayerEigenANN d_in d_hid d_out θ).inDim → ℝ) := by
      funext r
      rw [NeuralNetwork.castVec_apply]
      exact congrArg x (Fin.ext (Fin.val_cast _ _))
    have hj : j.cast (twoLayerEigenANN_outDim d_in d_hid d_out θ).symm =
        (j : Fin (twoLayerEigenANN d_in d_hid d_out θ).outDim) :=
      Fin.ext (Fin.val_cast _ _)
    rw [hx, hj]
    exact twoLayerEigenANN_realize_apply d_in d_hid d_out θ a x j
  rw [hfun]
  have hw1 : ∀ l r, Differentiable ℝ (fun θ ↦ paramW1 d_in d_hid d_out θ l r) := fun l r ↦
    differentiable_apply _
  have hb1 : ∀ l, Differentiable ℝ (fun θ ↦ paramB1 d_in d_hid d_out θ l) := fun l ↦
    differentiable_apply _
  have hw2 : ∀ l, Differentiable ℝ (fun θ ↦ paramW2 d_in d_hid d_out θ j l) := fun l ↦
    differentiable_apply _
  have hb2 : Differentiable ℝ (fun θ ↦ paramB2 d_in d_hid d_out θ j) :=
    differentiable_apply _
  have hsum_terms :
      Differentiable ℝ (fun θ ↦ ∑ l : Fin d_hid, paramW2 d_in d_hid d_out θ j l *
        a ((∑ r : Fin d_in, paramW1 d_in d_hid d_out θ l r * x r) +
          paramB1 d_in d_hid d_out θ l)) := by
    refine Differentiable.fun_sum fun l _ ↦ ?_
    have hinner : Differentiable ℝ (fun θ ↦
        (∑ r : Fin d_in, paramW1 d_in d_hid d_out θ l r * x r) +
          paramB1 d_in d_hid d_out θ l) := by
      refine Differentiable.add ?_ (hb1 l)
      exact Differentiable.fun_sum fun r _ ↦ (hw1 l r).mul_const (x r)
    exact (hw2 l).mul (ha.comp hinner)
  exact hsum_terms.add hb2

/-- Parameter differentiability of the `Real.softplus`-activated two-layer neural network training
loss on any agent's partitioned principal submatrix `P.principalSubmatrix A i`. -/
theorem differentiable_submatrixANNLoss_twoLayer {V n : Type*} [Fintype V] [Fintype n]
    (P : RowPartition V n) (A : Matrix n n ℝ) (i : V) (d_hid : ℕ)
    (target : Fin (P.blockSize i) → ℝ) :
    Differentiable ℝ
      (fun θ : Fin (twoLayerParamDim (P.blockSize i * P.blockSize i) d_hid (P.blockSize i)) → ℝ ↦
        submatrixEigenLoss target
          (submatrixANNPred
            (twoLayerEigenANN (P.blockSize i * P.blockSize i) d_hid (P.blockSize i) θ)
            Real.softplus P A i
            (twoLayerEigenANN_inDim _ _ _ θ) (twoLayerEigenANN_outDim _ _ _ θ))) := by
  intro θ
  let pred :
      (Fin (twoLayerParamDim (P.blockSize i * P.blockSize i) d_hid (P.blockSize i)) → ℝ) →
        Fin (P.blockSize i) → ℝ :=
    fun θ' ↦ submatrixANNPred
      (twoLayerEigenANN (P.blockSize i * P.blockSize i) d_hid (P.blockSize i) θ')
      Real.softplus P A i
      (twoLayerEigenANN_inDim _ _ _ θ') (twoLayerEigenANN_outDim _ _ _ θ')
  have hpred : DifferentiableAt ℝ pred θ :=
    differentiable_twoLayerEigenANN_realize (P.blockSize i * P.blockSize i) d_hid
      (P.blockSize i) Real.differentiable_softplus (P.flattenPrincipalSubmatrix A i) θ
  have hloss : DifferentiableAt ℝ (submatrixEigenLoss target) (pred θ) :=
    (hasFDerivAt_submatrixEigenLoss target (pred θ)).differentiableAt
  exact hloss.comp θ hpred

end ParameterizedANN

end Papers.arxiv_2409_06746
