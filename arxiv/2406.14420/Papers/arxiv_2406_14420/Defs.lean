module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Valdeira, João Xavier, Cláudia
   Soares, Yuejie Chi, "Communication-efficient Vertical Federated Learning via Compressed Error
   Feedback", arXiv:2406.14420 (v3), https://arxiv.org/abs/2406.14420. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Problem Setup, Tensor Derivative Norms, and EF-VFL Algorithm Definitions

Core problem formulation, third-order Jacobian Frobenius norms, error-feedback operators,
public-label and private-label surrogate gradients, mini-batch objectives and surrogates,
additive-aggregation broadcast equivalence, compression distortion functionals, and recursive
stochastic trajectories for Vertical Federated Learning with Compressed Error Feedback
(`arXiv:2406.14420v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.14420».ParamBlock`, `Papers.«arxiv-2406.14420».ParamSpace`,
  `Papers.«arxiv-2406.14420».SampleEmbed`, `Papers.«arxiv-2406.14420».BlockEmbed`,
  `Papers.«arxiv-2406.14420».JointEmbed`: Euclidean block and product spaces for parameters,
  per-sample embeddings, and full-dataset representation matrices.
* `Papers.«arxiv-2406.14420».sampleMap`, `Papers.«arxiv-2406.14420».withServerId`,
  `Papers.«arxiv-2406.14420».blockMap`, `Papers.«arxiv-2406.14420».jointMap`,
  `Papers.«arxiv-2406.14420».sampleRow`, `Papers.«arxiv-2406.14420».vflObj`,
  `Papers.«arxiv-2406.14420».fusionObj`, `Papers.«arxiv-2406.14420».vflObj_eq_fusionObj_jointMap`:
  split-network objective and lifted fusion objective.
* `Papers.«arxiv-2406.14420».tensorFrobNorm`, `Papers.«arxiv-2406.14420».opNorm_le_tensorFrobNorm`,
  `Papers.«arxiv-2406.14420».HasBoundedTensorDeriv`,
  `Papers.«arxiv-2406.14420».adjoint_apply_coord`, `Papers.«arxiv-2406.14420».exactGrad`,
  `Papers.«arxiv-2406.14420».hasFDerivAt_comp_jointMap`: third-order Jacobian Frobenius norm,
  bounded-derivative assumption, global Lipschitzness, and exact VFL Fréchet chain rule.
* `Papers.«arxiv-2406.14420».ef21Update`, `Papers.«arxiv-2406.14420».surrogateInput`,
  `Papers.«arxiv-2406.14420».surrogateGrad`, `Papers.«arxiv-2406.14420».privateSurrogateInput`,
  `Papers.«arxiv-2406.14420».privateSurrogateGrad`: EF21 surrogate update and public/private
  surrogate gradients with uncompressed recovery.
* `Papers.«arxiv-2406.14420».miniBatchObj`, `Papers.«arxiv-2406.14420».miniBatchSurrogateGrad`,
  `Papers.«arxiv-2406.14420».miniBatchPrivateSurrogateGrad`, `Papers.«arxiv-2406.14420».blockDeriv`,
  `Papers.«arxiv-2406.14420».fusionGrad`: mini-batch objectives, mini-batch surrogate gradients,
  and full-batch equivalence with `fusionObj`.
* `Papers.«arxiv-2406.14420».clientSum`, `Papers.«arxiv-2406.14420».clientSum_surrogateInput_succ`:
  additive client-representation aggregation and downlink broadcast equivalence.
* `Papers.«arxiv-2406.14420».blockDistortion`, `Papers.«arxiv-2406.14420».totalDistortion`,
  `Papers.«arxiv-2406.14420».efvflTraj`, `Papers.«arxiv-2406.14420».efvflParam`,
  `Papers.«arxiv-2406.14420».efvflSurrogate`: block/total compression distortion and recursive
  EF-VFL stochastic trajectory.

## Source correspondence

* `introduction.tex:10-21` (`\label{eq:splitnn}`), `setup.tex:38-65`:
  `ParamBlock`, `ParamSpace`, `SampleEmbed`, `BlockEmbed`, `JointEmbed`, `sampleMap`,
  `withServerId`, `blockMap`, `jointMap`, `sampleRow`, `vflObj`, `fusionObj`,
  `vflObj_eq_fusionObj_jointMap`.
* `setup.tex:5-35` (`\label{def:contractive_compressor}`, `\label{eq:error_feedback}`),
  `setup.tex:70-99` (`\label{ass:smoothness}`, `\label{ass:bounded_embedding}`):
  `ef21Update`, `ef21Update_sub_eq`, `norm_ef21Update_sub_sq_le`,
  `integral_norm_ef21Update_sub_sq_le`, `condExp_norm_ef21Update_sub_sq_ae_le`,
  `tensorFrobNorm`, `opNorm_le_tensorFrobNorm`, `HasBoundedTensorDeriv`.
* `training_method.tex:6-186` (`\label{eq:grad_surrogate}`, `\label{alg:efvfl}`,
  `\label{eq:private_label_surrogate}`, `\label{alg:efvfl_private_labels}`):
  `adjoint_apply_coord`, `exactGrad`, `hasFDerivAt_comp_jointMap`, `surrogateInput`,
  `surrogateGrad`, `privateSurrogateInput`, `privateSurrogateGrad`, `miniBatchObj`,
  `miniBatchSurrogateGrad`, `miniBatchPrivateSurrogateGrad`, `efvflTraj`, `efvflParam`,
  `efvflSurrogate`, `efvflSurrogate_id`, `efvflParam_succ_id_surrogateGrad`.
* `convergence_guarantees.tex:45`, `proof.tex:5-55` (`\label{eq:lipschitz}`,
  `\label{eq:young_ineq}`): `HasBoundedTensorDeriv.norm_sub_le`, `norm_add_sq_le_one_add`,
  `norm_sub_sq_le_one_add`, `blockDistortion`, `totalDistortion`,
  `totalDistortion_eq_norm_sub_sq`.
* `pl_proof.tex:207-235` (`\label{app:downlink_schemes}`):
  `clientSum`, `clientSum_surrogateInput_succ`, `clientSum_surrogateInput_zero`,
  `approach3_fusion_surrogateInput_succ`, `approach3_surrogateGrad_succ`.
-/

public section

namespace Papers.arxiv_2406_14420

open Filter MeasureTheory Metric Set Topology WithLp
open scoped RealInnerProductSpace

/-! ### Canonical VFL spaces and split-network objective -/

/-- Parameter space $\mathbb{R}^{d_k}$ of a single VFL block. -/
abbrev ParamBlock (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Joint parameter space $\mathbb{R}^d = \prod_{k=0}^K \mathbb{R}^{d_k}$ equipped with the
$\ell_2$ product inner product. -/
abbrev ParamSpace (K : ℕ) (d : Fin (K + 1) → ℕ) : Type :=
  PiLp 2 (fun k : Fin (K + 1) ↦ ParamBlock (d k))

/-- Concatenated per-sample representation space $\prod_{k=0}^K \mathbb{R}^{E_k}$ with the $\ell_2$
product inner product. -/
abbrev SampleEmbed (K : ℕ) (E : Fin (K + 1) → ℕ) : Type :=
  PiLp 2 (fun k : Fin (K + 1) ↦ EuclideanSpace ℝ (Fin (E k)))

/-- Full-dataset representation matrix space $\mathbb{R}^{N \times E_k}$ for block $k$, equipped
with the Frobenius ($\ell_2$) inner product over `Fin N × Fin E_k`. -/
abbrev BlockEmbed (N E_k : ℕ) : Type := EuclideanSpace ℝ (Fin N × Fin E_k)

/-- Joint dataset representation space $\prod_{k=0}^K \mathbb{R}^{N \times E_k}$ equipped with the
$\ell_2$ product Frobenius norm. -/
abbrev JointEmbed (K N : ℕ) (E : Fin (K + 1) → ℕ) : Type :=
  PiLp 2 (fun k : Fin (K + 1) ↦ BlockEmbed N (E k))

section SplitObjective

variable {K N : ℕ} {d E : Fin (K + 1) → ℕ}

/-- Concatenated per-sample representation map
$\bm{h}_n(\bm{x}) = (\bm{h}_{0n}(\bm{x}_0), \dots, \bm{h}_{Kn}(\bm{x}_K))$. -/
def sampleMap
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (n : Fin N) (x : ParamSpace K d) : SampleEmbed K E :=
  WithLp.toLp 2 fun k ↦ h k n (x k)

theorem sampleMap_def
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (n : Fin N) (x : ParamSpace K d) :
    sampleMap h n x = WithLp.toLp 2 fun k ↦ h k n (x k) := by rfl

@[simp, grind =]
theorem sampleMap_apply
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (n : Fin N) (x : ParamSpace K d) (k : Fin (K + 1)) :
    sampleMap h n x k = h k n (x k) := by rfl

/-- Extension of client sample-representation maps $\{\bm{h}_{kn}\}_{k=1}^K$ by the server
identity representation $\bm{h}_{0n}(\bm{x}_0) = \bm{x}_0$. -/
def withServerId {E_client : Fin K → ℕ}
    (h_client : ∀ j : Fin K, Fin N → ParamBlock (d j.succ) → EuclideanSpace ℝ (Fin (E_client j))) :
    ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) →
        EuclideanSpace ℝ (Fin (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client k)) :=
  Fin.cases (fun _ x₀ ↦ x₀) h_client

theorem withServerId_def {E_client : Fin K → ℕ}
    (h_client : ∀ j : Fin K, Fin N → ParamBlock (d j.succ) → EuclideanSpace ℝ (Fin (E_client j))) :
    withServerId h_client = Fin.cases (fun _ x₀ ↦ x₀) h_client := by rfl

@[simp, grind =]
theorem withServerId_zero {E_client : Fin K → ℕ}
    (h_client : ∀ j : Fin K, Fin N → ParamBlock (d j.succ) → EuclideanSpace ℝ (Fin (E_client j)))
    (n : Fin N) (x₀ : ParamBlock (d 0)) :
    withServerId h_client 0 n x₀ = x₀ := by rfl

@[simp, grind =]
theorem withServerId_succ {E_client : Fin K → ℕ}
    (h_client : ∀ j : Fin K, Fin N → ParamBlock (d j.succ) → EuclideanSpace ℝ (Fin (E_client j)))
    (j : Fin K) :
    withServerId h_client j.succ = h_client j := by
  dsimp only [withServerId]
  exact Fin.cases_succ j

/-- Block-level dataset representation matrix $\bm{H}_k(\bm{x}_k) \in \mathbb{R}^{N \times E_k}$
stacking the sample representations $\bm{h}_{kn}(\bm{x}_k)$ across $n \in \{0, \dots, N - 1\}$. -/
def blockMap
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (k : Fin (K + 1)) (x_k : ParamBlock (d k)) : BlockEmbed N (E k) :=
  WithLp.toLp 2 fun p : Fin N × Fin (E k) ↦ h k p.1 x_k p.2

theorem blockMap_def
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (k : Fin (K + 1)) (x_k : ParamBlock (d k)) :
    blockMap h k x_k = WithLp.toLp 2 fun p : Fin N × Fin (E k) ↦ h k p.1 x_k p.2 := by rfl

@[simp, grind =]
theorem blockMap_apply
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (k : Fin (K + 1)) (x_k : ParamBlock (d k)) (p : Fin N × Fin (E k)) :
    blockMap h k x_k p = h k p.1 x_k p.2 := by rfl

/-- Joint dataset representation map
$\bm{H}(\bm{x}) = (\bm{H}_0(\bm{x}_0), \dots, \bm{H}_K(\bm{x}_K))$. -/
def jointMap (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) : JointEmbed K N E :=
  WithLp.toLp 2 fun k ↦ H k (x k)

theorem jointMap_def (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) :
    jointMap H x = WithLp.toLp 2 fun k ↦ H k (x k) := by rfl

@[simp, grind =]
theorem jointMap_apply (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (k : Fin (K + 1)) :
    jointMap H x k = H k (x k) := by rfl

/-- Extraction of the $n$-th sample row across all $K + 1$ blocks of a joint representation
matrix $\bm{Z}$. -/
def sampleRow (Z : JointEmbed K N E) (n : Fin N) : SampleEmbed K E :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun j ↦ Z k (n, j)

theorem sampleRow_def (Z : JointEmbed K N E) (n : Fin N) :
    sampleRow Z n = WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun j ↦ Z k (n, j) := by rfl

theorem sampleRow_apply (Z : JointEmbed K N E) (n : Fin N) (k : Fin (K + 1)) :
    sampleRow Z n k = WithLp.toLp 2 fun j ↦ Z k (n, j) := by rfl

@[simp, grind =]
theorem sampleRow_apply_apply (Z : JointEmbed K N E) (n : Fin N) (k : Fin (K + 1))
    (j : Fin (E k)) :
    sampleRow Z n k j = Z k (n, j) := by rfl

/-- Extracting the $n$-th sample row of `jointMap (blockMap h) x` recovers `sampleMap h n x`. -/
@[simp, grind =]
theorem sampleRow_jointMap_blockMap
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (x : ParamSpace K d) (n : Fin N) :
    sampleRow (jointMap (blockMap h) x) n = sampleMap h n x := by
  ext k j
  simp

/-- Empirical split-network VFL objective
$f(\bm{x}) = \frac{1}{N} \sum_{n=1}^N \phi_n(\bm{h}_n(\bm{x}))$. -/
noncomputable def vflObj (φ : Fin N → SampleEmbed K E → ℝ)
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (x : ParamSpace K d) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, φ n (sampleMap h n x)

theorem vflObj_def (φ : Fin N → SampleEmbed K E → ℝ)
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k))) :
    vflObj φ h = fun x ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, φ n (sampleMap h n x) := by rfl

@[simp, grind =]
theorem vflObj_apply (φ : Fin N → SampleEmbed K E → ℝ)
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (x : ParamSpace K d) :
    vflObj φ h x = (N : ℝ)⁻¹ * ∑ n : Fin N, φ n (sampleMap h n x) := by rfl

/-- Lifted fusion objective $\Phi(\bm{Z}) = \frac{1}{N} \sum_{n=1}^N \phi_n(\bm{Z}_{:,n})$ on the
joint representation space. -/
noncomputable def fusionObj (φ : Fin N → SampleEmbed K E → ℝ) (Z : JointEmbed K N E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, φ n (sampleRow Z n)

theorem fusionObj_def (φ : Fin N → SampleEmbed K E → ℝ) :
    fusionObj φ = fun Z ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, φ n (sampleRow Z n) := by rfl

@[simp, grind =]
theorem fusionObj_apply (φ : Fin N → SampleEmbed K E → ℝ) (Z : JointEmbed K N E) :
    fusionObj φ Z = (N : ℝ)⁻¹ * ∑ n : Fin N, φ n (sampleRow Z n) := by rfl

/-- Factorization identity $f(\bm{x}) = \Phi(\bm{H}(\bm{x}))$ relating the split-network VFL
objective to the lifted fusion objective composed with `jointMap (blockMap h)`. -/
theorem vflObj_eq_fusionObj_jointMap (φ : Fin N → SampleEmbed K E → ℝ)
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (x : ParamSpace K d) :
    vflObj φ h x = fusionObj φ (jointMap (blockMap h) x) := by
  simp

end SplitObjective

/-! ### Third-order Jacobian tensor norm, bounded derivatives, Lipschitzness, and chain rule -/

section TensorNorm

variable {p₁ p₂ p₃ : ℕ}

/-- Euclidean (Frobenius) norm of a linear map
$A : \mathbb{R}^{p_1} \to \mathbb{R}^{p_2 \times p_3}$ viewed as a third-order tensor in
$\mathbb{R}^{p_2 \times p_3 \times p_1}$. -/
noncomputable def tensorFrobNorm
    (A : EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃)) : ℝ :=
  Real.sqrt (∑ ij : Fin p₂ × Fin p₃, ∑ m : Fin p₁, (A (EuclideanSpace.single m 1) ij) ^ 2)

theorem tensorFrobNorm_def
    (A : EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃)) :
    tensorFrobNorm A =
      Real.sqrt (∑ ij : Fin p₂ × Fin p₃, ∑ m : Fin p₁, (A (EuclideanSpace.single m 1) ij) ^ 2) := by
  rfl

/-- The third-order tensor Frobenius norm is nonnegative. -/
theorem tensorFrobNorm_nonneg
    (A : EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃)) :
    0 ≤ tensorFrobNorm A := by
  rw [tensorFrobNorm_def]
  exact Real.sqrt_nonneg _

/-- Square of `tensorFrobNorm` as the sum of squared partial-derivative entries. -/
theorem tensorFrobNorm_sq
    (A : EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃)) :
    tensorFrobNorm A ^ 2 =
      ∑ ij : Fin p₂ × Fin p₃, ∑ m : Fin p₁, (A (EuclideanSpace.single m 1) ij) ^ 2 := by
  rw [tensorFrobNorm_def]
  exact Real.sq_sqrt <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Columnwise decomposition of `tensorFrobNorm A ^ 2` across standard basis vectors. -/
theorem tensorFrobNorm_sq_eq_sum_norm_sq
    (A : EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃)) :
    tensorFrobNorm A ^ 2 = ∑ m : Fin p₁, ‖A (EuclideanSpace.single m 1)‖ ^ 2 := by
  rw [tensorFrobNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin p₁)) :
    v = ∑ m : Fin p₁, v m • EuclideanSpace.single m (1 : ℝ) := by
  ext k
  change v.ofLp k = (WithLp.ofLp (∑ m : Fin p₁, v m • EuclideanSpace.single m (1 : ℝ))) k
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- Operator-norm domination `‖A‖ ≤ tensorFrobNorm A` proved via the Cauchy–Schwarz inequality on
each output coordinate. -/
theorem opNorm_le_tensorFrobNorm
    (A : EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃)) :
    ‖A‖ ≤ tensorFrobNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound A (tensorFrobNorm_nonneg A) fun v ↦ ?_
  have hAv : ∀ ij : Fin p₂ × Fin p₃,
      (A v ij) ^ 2 ≤ ‖v‖ ^ 2 * ∑ m : Fin p₁, (A (EuclideanSpace.single m 1) ij) ^ 2 := by
    intro ij
    have hcoord : A v ij = ∑ m : Fin p₁, v m * A (EuclideanSpace.single m 1) ij := by
      conv_lhs => rw [euclideanSpace_eq_sum_single v, map_sum]
      change (WithLp.ofLp (∑ m : Fin p₁, A (v m • EuclideanSpace.single m (1 : ℝ)))) ij = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul]
      rfl
    rw [hcoord, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ v m)
      (fun m ↦ A (EuclideanSpace.single m 1) ij)
  have hsq : ‖A v‖ ^ 2 ≤ (tensorFrobNorm A * ‖v‖) ^ 2 := by
    calc
      ‖A v‖ ^ 2 = ∑ ij : Fin p₂ × Fin p₃, (A v ij) ^ 2 := EuclideanSpace.real_norm_sq_eq (A v)
      _ ≤ ∑ ij : Fin p₂ × Fin p₃,
            ‖v‖ ^ 2 * ∑ m : Fin p₁, (A (EuclideanSpace.single m 1) ij) ^ 2 :=
          Finset.sum_le_sum fun ij _ ↦ hAv ij
      _ = ‖v‖ ^ 2 *
            ∑ ij : Fin p₂ × Fin p₃, ∑ m : Fin p₁, (A (EuclideanSpace.single m 1) ij) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (tensorFrobNorm A * ‖v‖) ^ 2 := by
          rw [mul_pow, tensorFrobNorm_sq, mul_comm]
  have hrhs : 0 ≤ tensorFrobNorm A * ‖v‖ := mul_nonneg (tensorFrobNorm_nonneg A) (norm_nonneg v)
  nlinarith [norm_nonneg (A v)]

/-- Bounded third-order tensor derivative condition on a matrix-valued representation map
$F : \mathbb{R}^{p_1} \to \mathbb{R}^{p_2 \times p_3}$: $H_{\mathrm{bound}} > 0$, global Fréchet
differentiability with derivative $DF$, and uniform Frobenius bound
$\|\nabla F(x)\| \le H_{\mathrm{bound}}$. -/
def HasBoundedTensorDeriv
    (F : EuclideanSpace ℝ (Fin p₁) → EuclideanSpace ℝ (Fin p₂ × Fin p₃))
    (DF : EuclideanSpace ℝ (Fin p₁) →
      (EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃)))
    (H_bound : ℝ) : Prop :=
  0 < H_bound ∧ (∀ x, HasFDerivAt F (DF x) x) ∧ ∀ x, tensorFrobNorm (DF x) ≤ H_bound

theorem hasBoundedTensorDeriv_def
    (F : EuclideanSpace ℝ (Fin p₁) → EuclideanSpace ℝ (Fin p₂ × Fin p₃))
    (DF : EuclideanSpace ℝ (Fin p₁) →
      (EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃)))
    (H_bound : ℝ) :
    HasBoundedTensorDeriv F DF H_bound =
      (0 < H_bound ∧ (∀ x, HasFDerivAt F (DF x) x) ∧ ∀ x, tensorFrobNorm (DF x) ≤ H_bound) := by
  rfl

@[simp, grind =]
theorem hasBoundedTensorDeriv_iff
    {F : EuclideanSpace ℝ (Fin p₁) → EuclideanSpace ℝ (Fin p₂ × Fin p₃)}
    {DF : EuclideanSpace ℝ (Fin p₁) →
      (EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃))}
    {H_bound : ℝ} :
    HasBoundedTensorDeriv F DF H_bound ↔
      0 < H_bound ∧ (∀ x, HasFDerivAt F (DF x) x) ∧ ∀ x, tensorFrobNorm (DF x) ≤ H_bound := by
  rfl

/-- Coordinate formula for the adjoint of a matrix-valued linear operator:
`(A.adjoint v) m = ∑ i, ∑ j, v (i, j) * A (e_m) (i, j)`. -/
theorem adjoint_apply_coord
    (A : EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃))
    (v : EuclideanSpace ℝ (Fin p₂ × Fin p₃)) (m : Fin p₁) :
    A.adjoint v m =
      ∑ i : Fin p₂, ∑ j : Fin p₃, v (i, j) * A (EuclideanSpace.single m 1) (i, j) := by
  have hsingle : ⟪A.adjoint v, EuclideanSpace.single m (1 : ℝ)⟫ = A.adjoint v m := by
    simpa using EuclideanSpace.inner_single_right m (1 : ℝ) (A.adjoint v)
  rw [← hsingle, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

end TensorNorm

namespace HasBoundedTensorDeriv

section

variable {p₁ p₂ p₃ : ℕ}
  {F : EuclideanSpace ℝ (Fin p₁) → EuclideanSpace ℝ (Fin p₂ × Fin p₃)}
  {DF : EuclideanSpace ℝ (Fin p₁) →
    (EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₂ × Fin p₃))}
  {H_bound : ℝ}

/-- Strict positivity of the derivative bound $H_{\mathrm{bound}}$. -/
theorem pos (hF : HasBoundedTensorDeriv F DF H_bound) : 0 < H_bound := by exact hF.1

/-- Nonnegativity of the derivative bound $H_{\mathrm{bound}}$. -/
theorem nonneg (hF : HasBoundedTensorDeriv F DF H_bound) : 0 ≤ H_bound := by exact hF.1.le

/-- Pointwise Fréchet differentiability of $F$ with derivative $DF(x)$. -/
theorem hasFDerivAt (hF : HasBoundedTensorDeriv F DF H_bound)
    (x : EuclideanSpace ℝ (Fin p₁)) : HasFDerivAt F (DF x) x := by exact hF.2.1 x

/-- Pointwise third-order tensor Frobenius bound `tensorFrobNorm (DF x) ≤ H_bound`. -/
theorem tensorFrobNorm_le (hF : HasBoundedTensorDeriv F DF H_bound)
    (x : EuclideanSpace ℝ (Fin p₁)) : tensorFrobNorm (DF x) ≤ H_bound := by exact hF.2.2 x

/-- Monotonicity of `HasBoundedTensorDeriv` in the upper bound `H_bound ≤ H_bound'`. -/
theorem mono {H_bound' : ℝ} (hF : HasBoundedTensorDeriv F DF H_bound)
    (hH : H_bound ≤ H_bound') : HasBoundedTensorDeriv F DF H_bound' := by
  exact ⟨hF.pos.trans_le hH, hF.hasFDerivAt, fun x ↦ (hF.tensorFrobNorm_le x).trans hH⟩

/-- Uniform operator-norm bound `‖DF x‖ ≤ H_bound`. -/
theorem opNorm_le (hF : HasBoundedTensorDeriv F DF H_bound)
    (x : EuclideanSpace ℝ (Fin p₁)) : ‖DF x‖ ≤ H_bound :=
  (opNorm_le_tensorFrobNorm (DF x)).trans (hF.tensorFrobNorm_le x)

/-- Adjoint operator bound `‖(DF x).adjoint v‖ ≤ H_bound * ‖v‖` used in backpropagation bounds. -/
theorem norm_adjoint_apply_le (hF : HasBoundedTensorDeriv F DF H_bound)
    (x : EuclideanSpace ℝ (Fin p₁)) (v : EuclideanSpace ℝ (Fin p₂ × Fin p₃)) :
    ‖(DF x).adjoint v‖ ≤ H_bound * ‖v‖ := by
  calc
    ‖(DF x).adjoint v‖ ≤ ‖(DF x).adjoint‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
    _ = ‖DF x‖ * ‖v‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ H_bound * ‖v‖ := mul_le_mul_of_nonneg_right (hF.opNorm_le x) (norm_nonneg v)

/-- Global $H_{\mathrm{bound}}$-Lipschitz continuity `‖F x - F y‖ ≤ H_bound * ‖x - y‖` derived
from `HasBoundedTensorDeriv` via the mean-value inequality on `Set.univ`. -/
theorem norm_sub_le (hF : HasBoundedTensorDeriv F DF H_bound)
    (x y : EuclideanSpace ℝ (Fin p₁)) : ‖F x - F y‖ ≤ H_bound * ‖x - y‖ := by
  have hdiff : DifferentiableOn ℝ F Set.univ := fun z _ ↦
    (hF.hasFDerivAt z).differentiableAt.differentiableWithinAt
  have hbound : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin p₁))),
      ‖fderivWithin ℝ F Set.univ z‖ ≤ H_bound := by
    intro z _
    rw [fderivWithin_univ, (hF.hasFDerivAt z).fderiv]
    exact hF.opNorm_le z
  exact Convex.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbound convex_univ
    (Set.mem_univ y) (Set.mem_univ x)

end

end HasBoundedTensorDeriv

section ChainRule

variable {K N : ℕ} {d E : Fin (K + 1) → ℕ}

/-- Exact blockwise gradient $\nabla f(\bm{x})$ formed by backpropagating the fusion gradient
$\nabla \Phi(\bm{H}(\bm{x}))$ through the local representation derivatives `DH`. -/
noncomputable def exactGrad
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) : ParamSpace K d :=
  WithLp.toLp 2 fun k ↦ (DH k (x k)).adjoint (grad_Φ (jointMap H x) k)

theorem exactGrad_def
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) :
    exactGrad H DH grad_Φ x =
      WithLp.toLp 2 fun k ↦ (DH k (x k)).adjoint (grad_Φ (jointMap H x) k) := by rfl

@[simp, grind =]
theorem exactGrad_apply
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) (k : Fin (K + 1)) :
    exactGrad H DH grad_Φ x k = (DH k (x k)).adjoint (grad_Φ (jointMap H x) k) := by rfl

/-- Scalar coordinate expansion of `exactGrad` matching the tensor contraction
$\sum_{i,j} [\nabla_k \Phi(\bm{H}(\bm{x}))]_{ij} [\nabla \bm{H}_k(\bm{x}_k)]_{ijm}$. -/
theorem exactGrad_apply_coord
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) (k : Fin (K + 1)) (m : Fin (d k)) :
    exactGrad H DH grad_Φ x k m =
      ∑ i : Fin N, ∑ j : Fin (E k),
        grad_Φ (jointMap H x) k (i, j) * DH k (x k) (EuclideanSpace.single m 1) (i, j) := by
  rw [exactGrad_apply, adjoint_apply_coord]

/-- Exact VFL Fréchet chain rule: composing a differentiable fusion functional $\Phi$ with the
blockwise representation map `jointMap H` yields gradient `exactGrad H DH grad_Φ x`. -/
theorem hasFDerivAt_comp_jointMap
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {x : ParamSpace K d}
    (hΦ : HasFDerivAt Φ (innerSL ℝ (grad_Φ (jointMap H x))) (jointMap H x))
    (hH : ∀ k : Fin (K + 1), HasFDerivAt (H k) (DH k (x k)) (x k)) :
    HasFDerivAt (fun y ↦ Φ (jointMap H y)) (innerSL ℝ (exactGrad H DH grad_Φ x)) x := by
  let e : (∀ k : Fin (K + 1), BlockEmbed N (E k)) →L[ℝ] JointEmbed K N E :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun k : Fin (K + 1) ↦ BlockEmbed N (E k))).symm.toContinuousLinearMap
  let pr := fun k : Fin (K + 1) ↦ PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin (K + 1) ↦ ParamBlock (d j)) k
  let Djoint : ParamSpace K d →L[ℝ] JointEmbed K N E :=
    e.comp (ContinuousLinearMap.pi fun k ↦ (DH k (x k)).comp (pr k))
  have hpi : HasFDerivAt (fun (y : ParamSpace K d) k ↦ H k (y k))
      (ContinuousLinearMap.pi fun k ↦ (DH k (x k)).comp (pr k)) x :=
    hasFDerivAt_pi.mpr fun k ↦ (hH k).comp x (pr k).hasFDerivAt
  have hJoint : HasFDerivAt (jointMap H) Djoint x := e.hasFDerivAt.comp x hpi
  have hcomp : HasFDerivAt (fun y ↦ Φ (jointMap H y))
      ((innerSL ℝ (grad_Φ (jointMap H x))).comp Djoint) x := hΦ.comp x hJoint
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Djoint, e, pr,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
    ContinuousLinearMap.pi_apply, PiLp.proj_apply, PiLp.inner_apply,
    exactGrad_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Specialization of `hasFDerivAt_comp_jointMap` when $\Phi$ satisfies `TauCeti.HasLipschitzGrad`
and each $\bm{H}_k$ satisfies `HasBoundedTensorDeriv`. -/
theorem hasFDerivAt_comp_jointMap_of_smooth {L_Φ H_bound : ℝ}
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    (hΦ : TauCeti.HasLipschitzGrad L_Φ Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (x : ParamSpace K d) :
    HasFDerivAt (fun y ↦ Φ (jointMap H y)) (innerSL ℝ (exactGrad H DH grad_Φ x)) x :=
  hasFDerivAt_comp_jointMap (hΦ.hasFDerivAt (jointMap H x)) (fun k ↦ (hH k).hasFDerivAt (x k))

end ChainRule

/-! ### Error feedback, Young's inequality, and public/private surrogate gradients -/

/-- Parameterized Young's inequality `‖x + y‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2 + (1 + ε⁻¹) * ‖y‖ ^ 2`
for `ε > 0`. -/
theorem norm_add_sq_le_one_add {E : Type*} [SeminormedAddCommGroup E] {ε : ℝ} (hε : 0 < ε)
    (x y : E) : ‖x + y‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2 + (1 + ε⁻¹) * ‖y‖ ^ 2 := by
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have hdiff : 0 ≤ ε * ((1 + ε) * ‖x‖ ^ 2 + (1 + ε⁻¹) * ‖y‖ ^ 2 - (‖x‖ + ‖y‖) ^ 2) := by
    have hε0 : ε ≠ 0 := hε.ne'
    have hid :
        ε * ((1 + ε) * ‖x‖ ^ 2 + (1 + ε⁻¹) * ‖y‖ ^ 2 - (‖x‖ + ‖y‖) ^ 2) =
          (ε * ‖x‖ - ‖y‖) ^ 2 := by
      field_simp [hε0]
      ring
    rw [hid]
    exact sq_nonneg _
  have hstep : (‖x‖ + ‖y‖) ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2 + (1 + ε⁻¹) * ‖y‖ ^ 2 := by
    nlinarith [nonneg_of_mul_nonneg_right hdiff hε]
  exact hsq.trans hstep

/-- Difference form of parameterized Young's inequality:
`‖x - y‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2 + (1 + ε⁻¹) * ‖y‖ ^ 2` for `ε > 0`. -/
theorem norm_sub_sq_le_one_add {E : Type*} [SeminormedAddCommGroup E] {ε : ℝ} (hε : 0 < ε)
    (x y : E) : ‖x - y‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2 + (1 + ε⁻¹) * ‖y‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_one_add hε x (-y)

/-- One-step EF21 error-feedback update
$\bm{s}^{t+1} = \bm{s}^t + \mathcal{C}(\bm{v}^{t+1} - \bm{s}^t)$. -/
def ef21Update {V : Type*} [AddGroup V] (s vNext : V) (C : V → V) : V :=
  s + C (vNext - s)

theorem ef21Update_def {V : Type*} [AddGroup V] (s vNext : V) (C : V → V) :
    ef21Update s vNext C = s + C (vNext - s) := by rfl

@[simp, grind =]
theorem ef21Update_apply {V : Type*} [AddGroup V] (s vNext : V) (C : V → V) :
    ef21Update s vNext C = s + C (vNext - s) := by rfl

/-- Error-residual identity `ef21Update s vNext C - vNext = C (vNext - s) - (vNext - s)` in any
additive commutative group. -/
theorem ef21Update_sub_eq {V : Type*} [AddCommGroup V] (s vNext : V) (C : V → V) :
    ef21Update s vNext C - vNext = C (vNext - s) - (vNext - s) := by
  simp only [ef21Update_apply]
  abel

/-- Under the identity compressor, `ef21Update` recovers `vNext` exactly. -/
theorem ef21Update_id {V : Type*} [AddCommGroup V] (s vNext : V) :
    ef21Update s vNext (fun u ↦ u) = vNext := by
  simp only [ef21Update_apply, add_sub_cancel]

/-- Deterministic one-step contraction of `ef21Update` under
`Optimization.IsDetContractiveCompressor`. -/
theorem norm_ef21Update_sub_sq_le {H : Type*} [NormedAddCommGroup H]
    {C : H → H} {α : ℝ} (hC : Optimization.IsDetContractiveCompressor C α) (s vNext : H) :
    ‖ef21Update s vNext C - vNext‖ ^ 2 ≤ (1 - α) * ‖vNext - s‖ ^ 2 := by
  rw [ef21Update_sub_eq]
  exact hC.apply (vNext - s)

/-- Stochastic one-step contraction of `ef21Update` under `Optimization.IsContractiveCompressor`. -/
theorem integral_norm_ef21Update_sub_sq_le {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] {C : Ξ → H → H} {μ : Measure Ξ} {α : ℝ}
    (hC : Optimization.IsContractiveCompressor C μ α) (s vNext : H) :
    ∫ ξ, ‖ef21Update s vNext (C ξ) - vNext‖ ^ 2 ∂μ ≤ (1 - α) * ‖vNext - s‖ ^ 2 := by
  simp_rw [ef21Update_sub_eq]
  exact hC.integral_norm_sub_sq_le (vNext - s)

/-- Conditional one-step contraction of `ef21Update` under
`Optimization.IsCondContractiveCompressor`. -/
theorem condExp_norm_ef21Update_sub_sq_ae_le {Ω H : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} [NormedAddCommGroup H] {C : Ω → H → H} {α : ℝ}
    (hC : Optimization.IsCondContractiveCompressor 𝒢 ℙ C α)
    {s vNext : Ω → H} (hs_sm : StronglyMeasurable[𝒢] s) (hs_mem : MemLp s 2 ℙ)
    (hv_sm : StronglyMeasurable[𝒢] vNext) (hv_mem : MemLp vNext 2 ℙ) :
    ℙ[fun ω ↦ ‖ef21Update (s ω) (vNext ω) (C ω) - vNext ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ]
      fun ω ↦ (1 - α) * ‖vNext ω - s ω‖ ^ 2 := by
  simp_rw [ef21Update_sub_eq]
  exact hC.condExp_norm_sub_sq_ae_le (hv_sm.sub hs_sm) (hv_mem.sub hs_mem)

section SurrogateGradients

variable {K N : ℕ} {d E : Fin (K + 1) → ℕ}

/-- Public-label surrogate input vector
$(\bm{G}_0, \dots, \bm{G}_{k-1}, \bm{H}_k(\bm{x}_k), \bm{G}_{k+1}, \dots, \bm{G}_K)$ formed by
substituting the exact local representation at block $k$ into the compression state $\bm{G}$. -/
def surrogateInput (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (G : JointEmbed K N E) (x : ParamSpace K d) (k : Fin (K + 1)) : JointEmbed K N E :=
  WithLp.toLp 2 (Function.update (fun j ↦ G j) k (H k (x k)))

theorem surrogateInput_def (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (G : JointEmbed K N E) (x : ParamSpace K d) (k : Fin (K + 1)) :
    surrogateInput H G x k = WithLp.toLp 2 (Function.update (fun j ↦ G j) k (H k (x k))) := by
  rfl

theorem surrogateInput_apply (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (G : JointEmbed K N E) (x : ParamSpace K d) (k j : Fin (K + 1)) :
    surrogateInput H G x k j = Function.update (fun i ↦ G i) k (H k (x k)) j := by rfl

@[simp, grind =]
theorem surrogateInput_same (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (G : JointEmbed K N E) (x : ParamSpace K d) (k : Fin (K + 1)) :
    surrogateInput H G x k k = H k (x k) := by
  simp [surrogateInput_def]

@[simp]
theorem surrogateInput_ne (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (G : JointEmbed K N E) (x : ParamSpace K d) {k j : Fin (K + 1)} (hjk : j ≠ k) :
    surrogateInput H G x k j = G j := by
  simp [surrogateInput_def, hjk]

/-- When the compression state equals `jointMap H x`, `surrogateInput` equals `jointMap H x`. -/
@[simp, grind =]
theorem surrogateInput_jointMap (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (k : Fin (K + 1)) :
    surrogateInput H (jointMap H x) x k = jointMap H x := by
  refine PiLp.ext fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp [hjk]

/-- Full-batch public-label surrogate gradient $\bm{g}^t = (\bm{g}_0^t, \dots, \bm{g}_K^t)$
where block $k$ backpropagates $\nabla_k \Phi$ evaluated at `surrogateInput H G x k`. -/
noncomputable def surrogateGrad
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) (G : JointEmbed K N E) : ParamSpace K d :=
  WithLp.toLp 2 fun k ↦ (DH k (x k)).adjoint (grad_Φ (surrogateInput H G x k) k)

theorem surrogateGrad_def
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    surrogateGrad H DH grad_Φ x G =
      WithLp.toLp 2 fun k ↦ (DH k (x k)).adjoint (grad_Φ (surrogateInput H G x k) k) := by rfl

@[simp, grind =]
theorem surrogateGrad_apply
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) (G : JointEmbed K N E) (k : Fin (K + 1)) :
    surrogateGrad H DH grad_Φ x G k =
      (DH k (x k)).adjoint (grad_Φ (surrogateInput H G x k) k) := by rfl

/-- Scalar coordinate formula for `surrogateGrad` matching the tensor sum
$\sum_{i,j} [\tilde{\nabla}_k \Phi]_{ij} [\nabla \bm{H}_k(\bm{x}_k)]_{ijm}$. -/
theorem surrogateGrad_apply_coord
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) (G : JointEmbed K N E) (k : Fin (K + 1)) (m : Fin (d k)) :
    surrogateGrad H DH grad_Φ x G k m =
      ∑ i : Fin N, ∑ j : Fin (E k),
        grad_Φ (surrogateInput H G x k) k (i, j) *
          DH k (x k) (EuclideanSpace.single m 1) (i, j) := by
  rw [surrogateGrad_apply, adjoint_apply_coord]

/-- Uncompressed recovery: evaluating `surrogateGrad` at `G = jointMap H x` recovers `exactGrad`. -/
@[simp, grind =]
theorem surrogateGrad_jointMap
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) :
    surrogateGrad H DH grad_Φ x (jointMap H x) = exactGrad H DH grad_Φ x :=
  PiLp.ext fun k ↦ by simp

/-- Private-label surrogate input vector $(\bm{H}_0(\bm{x}_0), \bm{G}_1, \dots, \bm{G}_K)$ in
which only the server holds its exact parameters $\bm{x}_0$ while all client representations use
their error-feedback surrogates. -/
def privateSurrogateInput (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (G : JointEmbed K N E) (x : ParamSpace K d) : JointEmbed K N E :=
  WithLp.toLp 2 (Function.update (fun j ↦ G j) 0 (H 0 (x 0)))

theorem privateSurrogateInput_def (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (G : JointEmbed K N E) (x : ParamSpace K d) :
    privateSurrogateInput H G x = WithLp.toLp 2 (Function.update (fun j ↦ G j) 0 (H 0 (x 0))) := by
  rfl

theorem privateSurrogateInput_eq_surrogateInput_zero
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (G : JointEmbed K N E) (x : ParamSpace K d) :
    privateSurrogateInput H G x = surrogateInput H G x 0 := by rfl

@[simp, grind =]
theorem privateSurrogateInput_zero (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (G : JointEmbed K N E) (x : ParamSpace K d) :
    privateSurrogateInput H G x 0 = H 0 (x 0) := by
  simp [privateSurrogateInput_def]

@[simp]
theorem privateSurrogateInput_ne_zero
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (G : JointEmbed K N E) (x : ParamSpace K d) {k : Fin (K + 1)} (hk : k ≠ 0) :
    privateSurrogateInput H G x k = G k := by
  simp [privateSurrogateInput_def, hk]

/-- When `G = jointMap H x`, `privateSurrogateInput` equals `jointMap H x`. -/
@[simp, grind =]
theorem privateSurrogateInput_jointMap
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)) (x : ParamSpace K d) :
    privateSurrogateInput H (jointMap H x) x = jointMap H x := by
  rw [privateSurrogateInput_eq_surrogateInput_zero, surrogateInput_jointMap]

/-- Full-batch private-label surrogate gradient $\bm{\nabla}^t = (\bm{\nabla}_0^t, \dots,
\bm{\nabla}_K^t)$ computed at the server input $(\bm{H}_0(\bm{x}_0), \bm{G}_1, \dots, \bm{G}_K)$. -/
noncomputable def privateSurrogateGrad
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) (G : JointEmbed K N E) : ParamSpace K d :=
  WithLp.toLp 2 fun k ↦ (DH k (x k)).adjoint (grad_Φ (privateSurrogateInput H G x) k)

theorem privateSurrogateGrad_def
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    privateSurrogateGrad H DH grad_Φ x G =
      WithLp.toLp 2 fun k ↦ (DH k (x k)).adjoint (grad_Φ (privateSurrogateInput H G x) k) := by
  rfl

@[simp, grind =]
theorem privateSurrogateGrad_apply
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) (G : JointEmbed K N E) (k : Fin (K + 1)) :
    privateSurrogateGrad H DH grad_Φ x G k =
      (DH k (x k)).adjoint (grad_Φ (privateSurrogateInput H G x) k) := by rfl

/-- Scalar coordinate expansion of `privateSurrogateGrad`. -/
theorem privateSurrogateGrad_apply_coord
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) (G : JointEmbed K N E) (k : Fin (K + 1)) (m : Fin (d k)) :
    privateSurrogateGrad H DH grad_Φ x G k m =
      ∑ i : Fin N, ∑ j : Fin (E k),
        grad_Φ (privateSurrogateInput H G x) k (i, j) *
          DH k (x k) (EuclideanSpace.single m 1) (i, j) := by
  rw [privateSurrogateGrad_apply, adjoint_apply_coord]

/-- Uncompressed recovery for `privateSurrogateGrad` at `G = jointMap H x`. -/
@[simp, grind =]
theorem privateSurrogateGrad_jointMap
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) :
    privateSurrogateGrad H DH grad_Φ x (jointMap H x) = exactGrad H DH grad_Φ x :=
  PiLp.ext fun k ↦ by simp

/-- At server block $0$, `privateSurrogateGrad` and `surrogateGrad` coincide. -/
theorem privateSurrogateGrad_zero_eq_surrogateGrad_zero
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    privateSurrogateGrad H DH grad_Φ x G 0 = surrogateGrad H DH grad_Φ x G 0 := by
  simp [privateSurrogateInput_eq_surrogateInput_zero]

end SurrogateGradients

/-! ### Mini-batch objectives, mini-batch surrogate gradients, and full-batch agreement -/

section MiniBatch

variable {K N : ℕ} {d E : Fin (K + 1) → ℕ}

/-- Mini-batch VFL objective
$f_{\mathcal{B}}(\bm{x}) = |\mathcal{B}|^{-1} \sum_{n \in \mathcal{B}} \phi_n(\bm{h}_n(\bm{x}))$. -/
noncomputable def miniBatchObj (φ : Fin N → SampleEmbed K E → ℝ)
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (B_set : Finset (Fin N)) (x : ParamSpace K d) : ℝ :=
  (B_set.card : ℝ)⁻¹ * ∑ n ∈ B_set, φ n (sampleMap h n x)

theorem miniBatchObj_def (φ : Fin N → SampleEmbed K E → ℝ)
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (B_set : Finset (Fin N)) (x : ParamSpace K d) :
    miniBatchObj φ h B_set x = (B_set.card : ℝ)⁻¹ * ∑ n ∈ B_set, φ n (sampleMap h n x) := by rfl

/-- Over the full dataset `B_set = Finset.univ`, `miniBatchObj` equals `vflObj`. -/
@[simp, grind =]
theorem miniBatchObj_univ (φ : Fin N → SampleEmbed K E → ℝ)
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (x : ParamSpace K d) :
    miniBatchObj φ h Finset.univ x = vflObj φ h x := by
  simp [miniBatchObj_def]

/-- Mini-batch public-label surrogate gradient $\tilde{\bm{g}}^t$ averaged over a shared sample
batch `B_set ⊆ Fin N`. -/
noncomputable def miniBatchSurrogateGrad
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (B_set : Finset (Fin N)) (x : ParamSpace K d) (G : JointEmbed K N E) : ParamSpace K d :=
  WithLp.toLp 2 fun k ↦
    (B_set.card : ℝ)⁻¹ • ∑ n ∈ B_set,
      (dh k n (x k)).adjoint (grad_φ n (sampleRow (surrogateInput (blockMap h) G x k) n) k)

theorem miniBatchSurrogateGrad_def
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (B_set : Finset (Fin N)) (x : ParamSpace K d) (G : JointEmbed K N E) :
    miniBatchSurrogateGrad dh h grad_φ B_set x G =
      WithLp.toLp 2 fun k ↦
        (B_set.card : ℝ)⁻¹ • ∑ n ∈ B_set,
          (dh k n (x k)).adjoint
            (grad_φ n (sampleRow (surrogateInput (blockMap h) G x k) n) k) := by rfl

@[simp, grind =]
theorem miniBatchSurrogateGrad_apply
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (B_set : Finset (Fin N)) (x : ParamSpace K d) (G : JointEmbed K N E) (k : Fin (K + 1)) :
    miniBatchSurrogateGrad dh h grad_φ B_set x G k =
      (B_set.card : ℝ)⁻¹ • ∑ n ∈ B_set,
        (dh k n (x k)).adjoint
          (grad_φ n (sampleRow (surrogateInput (blockMap h) G x k) n) k) := by rfl

/-- Mini-batch private-label surrogate gradient $\tilde{\bm{\nabla}}^t$ averaged over a shared
sample batch `B_set ⊆ Fin N`. -/
noncomputable def miniBatchPrivateSurrogateGrad
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (B_set : Finset (Fin N)) (x : ParamSpace K d) (G : JointEmbed K N E) : ParamSpace K d :=
  WithLp.toLp 2 fun k ↦
    (B_set.card : ℝ)⁻¹ • ∑ n ∈ B_set,
      (dh k n (x k)).adjoint (grad_φ n (sampleRow (privateSurrogateInput (blockMap h) G x) n) k)

theorem miniBatchPrivateSurrogateGrad_def
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (B_set : Finset (Fin N)) (x : ParamSpace K d) (G : JointEmbed K N E) :
    miniBatchPrivateSurrogateGrad dh h grad_φ B_set x G =
      WithLp.toLp 2 fun k ↦
        (B_set.card : ℝ)⁻¹ • ∑ n ∈ B_set,
          (dh k n (x k)).adjoint
            (grad_φ n (sampleRow (privateSurrogateInput (blockMap h) G x) n) k) := by rfl

@[simp, grind =]
theorem miniBatchPrivateSurrogateGrad_apply
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (B_set : Finset (Fin N)) (x : ParamSpace K d) (G : JointEmbed K N E) (k : Fin (K + 1)) :
    miniBatchPrivateSurrogateGrad dh h grad_φ B_set x G k =
      (B_set.card : ℝ)⁻¹ • ∑ n ∈ B_set,
        (dh k n (x k)).adjoint
          (grad_φ n (sampleRow (privateSurrogateInput (blockMap h) G x) n) k) := by rfl

/-- Canonical Fréchet derivative operator of `blockMap h k` assembled row-by-row from per-sample
derivatives `dh k n`. -/
noncomputable def blockDeriv
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (k : Fin (K + 1)) (x_k : ParamBlock (d k)) : ParamBlock (d k) →L[ℝ] BlockEmbed N (E k) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin (E k) ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p : Fin N × Fin (E k) ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (E k) ↦ ℝ) p.2).comp (dh k p.1 x_k))

theorem blockDeriv_def
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (k : Fin (K + 1)) (x_k : ParamBlock (d k)) :
    blockDeriv dh k x_k =
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin N × Fin (E k) ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun p : Fin N × Fin (E k) ↦
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (E k) ↦ ℝ) p.2).comp (dh k p.1 x_k)) := by rfl

@[simp, grind =]
theorem blockDeriv_apply
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (k : Fin (K + 1)) (x_k u : ParamBlock (d k)) (p : Fin N × Fin (E k)) :
    blockDeriv dh k x_k u p = dh k p.1 x_k u p.2 := by rfl

/-- Fréchet derivative of `blockMap h k` from per-sample Fréchet derivatives `dh k n`. -/
theorem hasFDerivAt_blockMap
    {h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k))}
    {dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k)))}
    {k : Fin (K + 1)} {x_k : ParamBlock (d k)}
    (hh : ∀ n : Fin N, HasFDerivAt (h k n) (dh k n x_k) x_k) :
    HasFDerivAt (blockMap h k) (blockDeriv dh k x_k) x_k := by
  let e : (Fin N × Fin (E k) → ℝ) →L[ℝ] BlockEmbed N (E k) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin (E k) ↦ ℝ)).symm.toContinuousLinearMap
  let pr := fun j : Fin (E k) ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (E k) ↦ ℝ) j
  have hpi : HasFDerivAt (fun (y : ParamBlock (d k)) (p : Fin N × Fin (E k)) ↦ h k p.1 y p.2)
      (ContinuousLinearMap.pi fun p : Fin N × Fin (E k) ↦ (pr p.2).comp (dh k p.1 x_k)) x_k :=
    hasFDerivAt_pi.mpr fun p ↦ (pr p.2).hasFDerivAt.comp x_k (hh p.1)
  exact e.hasFDerivAt.comp x_k hpi

/-- Canonical Euclidean gradient field of `fusionObj φ` assembled from per-sample gradients
`grad_φ n`. -/
noncomputable def fusionGrad
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (Z : JointEmbed K N E) : JointEmbed K N E :=
  WithLp.toLp 2 fun k ↦
    WithLp.toLp 2 fun p : Fin N × Fin (E k) ↦ (N : ℝ)⁻¹ * grad_φ p.1 (sampleRow Z p.1) k p.2

theorem fusionGrad_def (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (Z : JointEmbed K N E) :
    fusionGrad grad_φ Z =
      WithLp.toLp 2 fun k ↦
        WithLp.toLp 2 fun p : Fin N × Fin (E k) ↦
          (N : ℝ)⁻¹ * grad_φ p.1 (sampleRow Z p.1) k p.2 := by rfl

@[simp, grind =]
theorem fusionGrad_apply_apply (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (Z : JointEmbed K N E) (k : Fin (K + 1)) (p : Fin N × Fin (E k)) :
    fusionGrad grad_φ Z k p = (N : ℝ)⁻¹ * grad_φ p.1 (sampleRow Z p.1) k p.2 := by rfl

private noncomputable def sampleRowCLM (n : Fin N) :
    JointEmbed K N E →L[ℝ] SampleEmbed K E :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun k : Fin (K + 1) ↦ EuclideanSpace ℝ (Fin (E k)))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (E k) ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j ↦
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N × Fin (E k) ↦ ℝ) (n, j)).comp
            (PiLp.proj (𝕜 := ℝ) 2 (fun m : Fin (K + 1) ↦ BlockEmbed N (E m)) k)))

/-- Fréchet derivative of `fusionObj φ` given per-sample gradients `grad_φ n`. -/
theorem hasFDerivAt_fusionObj
    {φ : Fin N → SampleEmbed K E → ℝ}
    {grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E}
    {Z : JointEmbed K N E}
    (hφ : ∀ n : Fin N, HasFDerivAt (φ n) (innerSL ℝ (grad_φ n (sampleRow Z n))) (sampleRow Z n)) :
    HasFDerivAt (fusionObj φ) (innerSL ℝ (fusionGrad grad_φ Z)) Z := by
  have hsum : HasFDerivAt (fun W : JointEmbed K N E ↦ ∑ n : Fin N, φ n (sampleRow W n))
      (∑ n : Fin N, (innerSL ℝ (grad_φ n (sampleRow Z n))).comp (sampleRowCLM n)) Z :=
    HasFDerivAt.fun_sum fun n _ ↦ (hφ n).comp Z (sampleRowCLM n).hasFDerivAt
  have hmul : HasFDerivAt (fusionObj φ)
      ((N : ℝ)⁻¹ •
        ∑ n : Fin N, (innerSL ℝ (grad_φ n (sampleRow Z n))).comp (sampleRowCLM n)) Z := by
    simpa [fusionObj_def, smul_eq_mul] using hsum.const_mul (N : ℝ)⁻¹
  convert hmul using 1
  ext V
  simp only [innerSL_apply_apply, FunLike.coe_smul, FunLike.coe_sum,
    Pi.smul_apply, Finset.sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    PiLp.inner_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change V k (n, j) * ((N : ℝ)⁻¹ * grad_φ n (sampleRow Z n) k j) =
    (N : ℝ)⁻¹ * (V k (n, j) * grad_φ n (sampleRow Z n) k j)
  ring

/-- Full-batch agreement: over `Finset.univ`, `miniBatchSurrogateGrad` coincides with
`surrogateGrad` evaluated with `blockDeriv dh` and `fusionGrad grad_φ`. -/
@[simp, grind =]
theorem miniBatchSurrogateGrad_univ
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    miniBatchSurrogateGrad dh h grad_φ Finset.univ x G =
      surrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) x G := by
  refine PiLp.ext fun k ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [miniBatchSurrogateGrad_apply, surrogateGrad_apply, Finset.card_univ, Fintype.card_fin,
    inner_smul_left, ContinuousLinearMap.adjoint_inner_left, sum_inner, PiLp.inner_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.conj_to_real, fusionGrad_apply_apply, blockDeriv_apply]
  change (N : ℝ)⁻¹ * (dh k n (x k) v j *
      grad_φ n (sampleRow (surrogateInput (blockMap h) G x k) n) k j) =
    dh k n (x k) v j *
      ((N : ℝ)⁻¹ * grad_φ n (sampleRow (surrogateInput (blockMap h) G x k) n) k j)
  ring

/-- Full-batch agreement of `miniBatchSurrogateGrad` with `surrogateGrad` for any derivative
witnesses `DH` of `blockMap h` and gradient field `grad_Φ` of `fusionObj φ`. -/
theorem miniBatchSurrogateGrad_univ_eq_surrogateGrad
    {φ : Fin N → SampleEmbed K E → ℝ}
    {grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E}
    {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k))}
    {dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k)))}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {x : ParamSpace K d} {G : JointEmbed K N E}
    (hh : ∀ k n, HasFDerivAt (h k n) (dh k n (x k)) (x k))
    (hH : ∀ k, HasFDerivAt (blockMap h k) (DH k (x k)) (x k))
    (hφ : ∀ k n,
      HasFDerivAt (φ n)
        (innerSL ℝ (grad_φ n (sampleRow (surrogateInput (blockMap h) G x k) n)))
        (sampleRow (surrogateInput (blockMap h) G x k) n))
    (hΦ : ∀ k,
      HasFDerivAt (fusionObj φ)
        (innerSL ℝ (grad_Φ (surrogateInput (blockMap h) G x k)))
        (surrogateInput (blockMap h) G x k)) :
    miniBatchSurrogateGrad dh h grad_φ Finset.univ x G =
      surrogateGrad (blockMap h) DH grad_Φ x G := by
  rw [miniBatchSurrogateGrad_univ]
  refine PiLp.ext fun k ↦ ?_
  have hDH_eq : blockDeriv dh k (x k) = DH k (x k) :=
    (hasFDerivAt_blockMap (hh k)).unique (hH k)
  have hΦ_eq : fusionGrad grad_φ (surrogateInput (blockMap h) G x k) =
      grad_Φ (surrogateInput (blockMap h) G x k) :=
    innerSL_inj.mp <| (hasFDerivAt_fusionObj (hφ k)).unique (hΦ k)
  simp [hDH_eq, hΦ_eq]

/-- Full-batch agreement: over `Finset.univ`, `miniBatchPrivateSurrogateGrad` coincides with
`privateSurrogateGrad` evaluated with `blockDeriv dh` and `fusionGrad grad_φ`. -/
@[simp, grind =]
theorem miniBatchPrivateSurrogateGrad_univ
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    miniBatchPrivateSurrogateGrad dh h grad_φ Finset.univ x G =
      privateSurrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) x G := by
  refine PiLp.ext fun k ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [miniBatchPrivateSurrogateGrad_apply, privateSurrogateGrad_apply, Finset.card_univ,
    Fintype.card_fin, inner_smul_left, ContinuousLinearMap.adjoint_inner_left, sum_inner,
    PiLp.inner_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.conj_to_real, fusionGrad_apply_apply, blockDeriv_apply]
  change (N : ℝ)⁻¹ * (dh k n (x k) v j *
      grad_φ n (sampleRow (privateSurrogateInput (blockMap h) G x) n) k j) =
    dh k n (x k) v j *
      ((N : ℝ)⁻¹ * grad_φ n (sampleRow (privateSurrogateInput (blockMap h) G x) n) k j)
  ring

/-- Full-batch agreement of `miniBatchPrivateSurrogateGrad` with `privateSurrogateGrad` for any
derivative witnesses `DH` of `blockMap h` and gradient field `grad_Φ` of `fusionObj φ`. -/
theorem miniBatchPrivateSurrogateGrad_univ_eq_privateSurrogateGrad
    {φ : Fin N → SampleEmbed K E → ℝ}
    {grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E}
    {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k))}
    {dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k)))}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {x : ParamSpace K d} {G : JointEmbed K N E}
    (hh : ∀ k n, HasFDerivAt (h k n) (dh k n (x k)) (x k))
    (hH : ∀ k, HasFDerivAt (blockMap h k) (DH k (x k)) (x k))
    (hφ : ∀ n,
      HasFDerivAt (φ n)
        (innerSL ℝ (grad_φ n (sampleRow (privateSurrogateInput (blockMap h) G x) n)))
        (sampleRow (privateSurrogateInput (blockMap h) G x) n))
    (hΦ :
      HasFDerivAt (fusionObj φ)
        (innerSL ℝ (grad_Φ (privateSurrogateInput (blockMap h) G x)))
        (privateSurrogateInput (blockMap h) G x)) :
    miniBatchPrivateSurrogateGrad dh h grad_φ Finset.univ x G =
      privateSurrogateGrad (blockMap h) DH grad_Φ x G := by
  rw [miniBatchPrivateSurrogateGrad_univ]
  refine PiLp.ext fun k ↦ ?_
  have hDH_eq : blockDeriv dh k (x k) = DH k (x k) :=
    (hasFDerivAt_blockMap (hh k)).unique (hH k)
  have hΦ_eq : fusionGrad grad_φ (privateSurrogateInput (blockMap h) G x) =
      grad_Φ (privateSurrogateInput (blockMap h) G x) :=
    innerSL_inj.mp <| (hasFDerivAt_fusionObj hφ).unique hΦ
  simp [hDH_eq, hΦ_eq]

end MiniBatch

/-! ### Additive client-representation aggregation and downlink broadcast equivalence -/

section AdditiveAggregation

variable {K N d₀ E_bar : ℕ} {d : Fin (K + 1) → ℕ}

/-- Sum of client representation blocks $\sum_{k=1}^K \bm{Z}_k \in \mathbb{R}^{N \times \bar{E}}$
when all $K$ clients share a common embedding dimension $\bar{E}$. -/
noncomputable def clientSum
    (Z : JointEmbed K N (Fin.cons d₀ fun _ : Fin K ↦ E_bar)) : BlockEmbed N E_bar :=
  ∑ j : Fin K, Z j.succ

theorem clientSum_def (Z : JointEmbed K N (Fin.cons d₀ fun _ : Fin K ↦ E_bar)) :
    clientSum Z = ∑ j : Fin K, Z j.succ := by rfl

@[simp, grind =]
theorem clientSum_apply (Z : JointEmbed K N (Fin.cons d₀ fun _ : Fin K ↦ E_bar))
    (p : Fin N × Fin E_bar) :
    clientSum Z p = ∑ j : Fin K, Z j.succ p := by
  rw [clientSum_def]
  exact map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N × Fin E_bar ↦ ℝ) p)
    (fun j : Fin K ↦ (Z j.succ : BlockEmbed N E_bar)) Finset.univ

/-- Updating the server coordinate $0$ in `surrogateInput` leaves `clientSum` unchanged. -/
@[simp, grind =]
theorem clientSum_surrogateInput_zero
    (H : ∀ k : Fin (K + 1),
      ParamBlock (d k) → BlockEmbed N (Fin.cons (α := fun _ ↦ ℕ) d₀ (fun _ : Fin K ↦ E_bar) k))
    (G : JointEmbed K N (Fin.cons d₀ fun _ : Fin K ↦ E_bar))
    (x : ParamSpace K d) :
    clientSum (surrogateInput H G x 0) = clientSum G := by
  simp only [clientSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact surrogateInput_ne H G x (Fin.succ_ne_zero j)

/-- Additive downlink broadcast identity: client `j` reconstructs the aggregated representation of
`surrogateInput H G x j.succ` locally from the broadcast sum `clientSum G`, its own compressed
surrogate `G j.succ`, and its exact representation `H j.succ (x j.succ)`. -/
@[simp, grind =]
theorem clientSum_surrogateInput_succ
    (H : ∀ k : Fin (K + 1),
      ParamBlock (d k) → BlockEmbed N (Fin.cons (α := fun _ ↦ ℕ) d₀ (fun _ : Fin K ↦ E_bar) k))
    (G : JointEmbed K N (Fin.cons d₀ fun _ : Fin K ↦ E_bar))
    (x : ParamSpace K d) (j : Fin K) :
    clientSum (surrogateInput H G x j.succ) =
      HAdd.hAdd (α := BlockEmbed N E_bar) (β := BlockEmbed N E_bar)
        (HSub.hSub (α := BlockEmbed N E_bar) (β := BlockEmbed N E_bar) (clientSum G) (G j.succ))
        (H j.succ (x j.succ)) := by
  ext p
  rw [clientSum_apply]
  change ∑ i : Fin K, (surrogateInput H G x j.succ i.succ : BlockEmbed N E_bar) p =
    clientSum G p - (G j.succ : BlockEmbed N E_bar) p +
      (H j.succ (x j.succ) : BlockEmbed N E_bar) p
  rw [clientSum_apply,
    ← Finset.add_sum_erase Finset.univ
      (fun i : Fin K ↦ (surrogateInput H G x j.succ i.succ : BlockEmbed N E_bar) p)
      (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ
      (fun i : Fin K ↦ (G i.succ : BlockEmbed N E_bar) p) (Finset.mem_univ j)]
  have herase :
      ∑ i ∈ Finset.univ.erase j,
          (surrogateInput H G x j.succ i.succ : BlockEmbed N E_bar) p =
        ∑ i ∈ Finset.univ.erase j, (G i.succ : BlockEmbed N E_bar) p := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i.succ ≠ j.succ := (Fin.succ_injective K).ne (Finset.ne_of_mem_erase hi)
    exact congrArg (fun v : BlockEmbed N E_bar ↦ v p) (surrogateInput_ne H G x hij)
  have hsame :
      (surrogateInput H G x j.succ j.succ : BlockEmbed N E_bar) p =
        (H j.succ (x j.succ) : BlockEmbed N E_bar) p :=
    congrArg (fun v : BlockEmbed N E_bar ↦ v p) (surrogateInput_same H G x j.succ)
  rw [hsame, herase]
  ring

/-- Under additive client aggregation `Φ Z = Ψ (Z 0) (clientSum Z)`, client `j`'s local surrogate
objective depends on `{G_ℓ}_{ℓ ≠ j.succ}` solely through the broadcast pair `(G 0, clientSum G)`. -/
theorem approach3_fusion_surrogateInput_succ
    {Φ : JointEmbed K N (Fin.cons d₀ fun _ : Fin K ↦ E_bar) → ℝ}
    {Ψ : BlockEmbed N d₀ → BlockEmbed N E_bar → ℝ}
    (hΦ : ∀ Z, Φ Z = Ψ (Z 0) (clientSum Z))
    (H : ∀ k : Fin (K + 1),
      ParamBlock (d k) → BlockEmbed N (Fin.cons (α := fun _ ↦ ℕ) d₀ (fun _ : Fin K ↦ E_bar) k))
    (G : JointEmbed K N (Fin.cons d₀ fun _ : Fin K ↦ E_bar))
    (x : ParamSpace K d) (j : Fin K) :
    Φ (surrogateInput H G x j.succ) =
      Ψ (G 0)
        (HAdd.hAdd (α := BlockEmbed N E_bar) (β := BlockEmbed N E_bar)
          (HSub.hSub (α := BlockEmbed N E_bar) (β := BlockEmbed N E_bar) (clientSum G) (G j.succ))
          (H j.succ (x j.succ))) := by
  rw [hΦ, surrogateInput_ne H G x (Fin.succ_ne_zero j).symm, clientSum_surrogateInput_succ]

/-- Under additive client aggregation `Φ Z = Ψ (Z 0) (clientSum Z)`, the server surrogate objective
at block $0$ depends on client surrogates solely through `clientSum G`. -/
theorem approach3_fusion_surrogateInput_zero
    {Φ : JointEmbed K N (Fin.cons d₀ fun _ : Fin K ↦ E_bar) → ℝ}
    {Ψ : BlockEmbed N d₀ → BlockEmbed N E_bar → ℝ}
    (hΦ : ∀ Z, Φ Z = Ψ (Z 0) (clientSum Z))
    (H : ∀ k : Fin (K + 1),
      ParamBlock (d k) → BlockEmbed N (Fin.cons (α := fun _ ↦ ℕ) d₀ (fun _ : Fin K ↦ E_bar) k))
    (G : JointEmbed K N (Fin.cons d₀ fun _ : Fin K ↦ E_bar))
    (x : ParamSpace K d) :
    Φ (surrogateInput H G x 0) = Ψ (H 0 (x 0)) (clientSum G) := by
  rw [hΦ, surrogateInput_same, clientSum_surrogateInput_zero]

/-- Mathematical equivalence of downlink broadcast schemes for client updates: when
`grad_Φ Z j.succ = grad_Ψ₁ (Z 0) (clientSum Z)`, client `j`'s `surrogateGrad` update is computed
exclusively from `(G 0, clientSum G)` and local `(x j.succ, G j.succ)`. -/
theorem approach3_surrogateGrad_succ
    {grad_Φ : JointEmbed K N (Fin.cons d₀ fun _ : Fin K ↦ E_bar) →
      JointEmbed K N (Fin.cons d₀ fun _ : Fin K ↦ E_bar)}
    {grad_Ψ₁ : BlockEmbed N d₀ → BlockEmbed N E_bar → BlockEmbed N E_bar}
    (H : ∀ k : Fin (K + 1),
      ParamBlock (d k) → BlockEmbed N (Fin.cons (α := fun _ ↦ ℕ) d₀ (fun _ : Fin K ↦ E_bar) k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) →
      (ParamBlock (d k) →L[ℝ]
        BlockEmbed N (Fin.cons (α := fun _ ↦ ℕ) d₀ (fun _ : Fin K ↦ E_bar) k)))
    (G : JointEmbed K N (Fin.cons d₀ fun _ : Fin K ↦ E_bar))
    (x : ParamSpace K d) (j : Fin K)
    (hgrad : ∀ Z, grad_Φ Z j.succ = grad_Ψ₁ (Z 0) (clientSum Z)) :
    surrogateGrad H DH grad_Φ x G j.succ =
      (DH j.succ (x j.succ)).adjoint
        (grad_Ψ₁ (G 0)
          (HAdd.hAdd (α := BlockEmbed N E_bar) (β := BlockEmbed N E_bar)
            (HSub.hSub (α := BlockEmbed N E_bar) (β := BlockEmbed N E_bar)
              (clientSum G) (G j.succ))
            (H j.succ (x j.succ)))) := by
  rw [surrogateGrad_apply, hgrad, surrogateInput_ne H G x (Fin.succ_ne_zero j).symm,
    clientSum_surrogateInput_succ]

end AdditiveAggregation

/-! ### Compression distortion and recursive EF-VFL stochastic trajectory -/

section Distortion

variable {K N : ℕ} {d E : Fin (K + 1) → ℕ}

/-- Squared Frobenius compression distortion $D_k = \|\bm{G}_k - \bm{H}_k(\bm{x}_k)\|^2$ for
block $k$. -/
noncomputable def blockDistortion (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (G : JointEmbed K N E) (k : Fin (K + 1)) : ℝ :=
  ‖G k - H k (x k)‖ ^ 2

theorem blockDistortion_def (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (G : JointEmbed K N E) (k : Fin (K + 1)) :
    blockDistortion H x G k = ‖G k - H k (x k)‖ ^ 2 := by rfl

@[simp, grind =]
theorem blockDistortion_apply (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (G : JointEmbed K N E) (k : Fin (K + 1)) :
    blockDistortion H x G k = ‖G k - H k (x k)‖ ^ 2 := by rfl

/-- Nonnegativity of `blockDistortion`. -/
theorem blockDistortion_nonneg (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (G : JointEmbed K N E) (k : Fin (K + 1)) :
    0 ≤ blockDistortion H x G k := by
  rw [blockDistortion_def]
  exact sq_nonneg _

/-- Total compression distortion $D = \sum_{k=0}^K \|\bm{G}_k - \bm{H}_k(\bm{x}_k)\|^2$ across
all $K + 1$ blocks. -/
noncomputable def totalDistortion (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (G : JointEmbed K N E) : ℝ :=
  ∑ k : Fin (K + 1), blockDistortion H x G k

theorem totalDistortion_def (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    totalDistortion H x G = ∑ k : Fin (K + 1), blockDistortion H x G k := by rfl

@[simp, grind =]
theorem totalDistortion_apply (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    totalDistortion H x G = ∑ k : Fin (K + 1), blockDistortion H x G k := by rfl

/-- Nonnegativity of `totalDistortion`. -/
theorem totalDistortion_nonneg (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    0 ≤ totalDistortion H x G := by
  rw [totalDistortion_def]
  exact Finset.sum_nonneg fun k _ ↦ blockDistortion_nonneg H x G k

/-- `totalDistortion H x G` equals the squared joint-space distance `‖G - jointMap H x‖ ^ 2`. -/
theorem totalDistortion_eq_norm_sub_sq
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    totalDistortion H x G = ‖G - jointMap H x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, totalDistortion_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Squared distance from `surrogateInput H G x k` to `jointMap H x` equals the sum of block
distortions over all blocks $j \ne k$. -/
theorem norm_surrogateInput_sub_jointMap_sq
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (G : JointEmbed K N E) (k : Fin (K + 1)) :
    ‖surrogateInput H G x k - jointMap H x‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase k, blockDistortion H x G j := by
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [PiLp.sub_apply, surrogateInput_same, jointMap_apply, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [surrogateInput_ne H G x (Finset.ne_of_mem_erase hj), blockDistortion_apply]

/-- Squared distance from `privateSurrogateInput H G x` to `jointMap H x` equals the sum of
client block distortions over `j : Fin K`. -/
theorem norm_privateSurrogateInput_sub_jointMap_sq
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : ParamSpace K d) (G : JointEmbed K N E) :
    ‖privateSurrogateInput H G x - jointMap H x‖ ^ 2 =
      ∑ j : Fin K, blockDistortion H x G j.succ := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp

end Distortion

section Trajectory

variable {Ω : Type*} {K N : ℕ} {d E : Fin (K + 1) → ℕ}
  (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
  (x₀ : ParamSpace K d) (η : ℝ)
  (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
  (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
  (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))

/-- Coupled stochastic EF-VFL trajectory $(\bm{x}^t(\omega), \bm{G}^t(\omega))$ parameterized by
initial compressors `initComp`, stochastic update direction `gTilde`, and per-step error-feedback
compressors `stepComp`. -/
noncomputable def efvflTraj : ℕ → Ω → ParamSpace K d × JointEmbed K N E
  | 0, ω => (x₀, WithLp.toLp 2 fun k ↦ initComp k ω (H k (x₀ k)))
  | t + 1, ω =>
    let prev := efvflTraj t ω
    let xNext := prev.1 - η • gTilde t ω prev.1 prev.2
    let gNext := WithLp.toLp 2 fun k ↦ ef21Update (prev.2 k) (H k (xNext k)) (stepComp t k ω)
    (xNext, gNext)

/-- Parameter iterate sequence $\bm{x}^t(\omega)$ generated by EF-VFL. -/
noncomputable def efvflParam (t : ℕ) (ω : Ω) : ParamSpace K d :=
  (efvflTraj H x₀ η initComp gTilde stepComp t ω).1

/-- Error-feedback surrogate sequence $\bm{G}^t(\omega)$ generated by EF-VFL. -/
noncomputable def efvflSurrogate (t : ℕ) (ω : Ω) : JointEmbed K N E :=
  (efvflTraj H x₀ η initComp gTilde stepComp t ω).2

theorem efvflParam_def (t : ℕ) (ω : Ω) :
    efvflParam H x₀ η initComp gTilde stepComp t ω =
      (efvflTraj H x₀ η initComp gTilde stepComp t ω).1 := by rfl

theorem efvflSurrogate_def (t : ℕ) (ω : Ω) :
    efvflSurrogate H x₀ η initComp gTilde stepComp t ω =
      (efvflTraj H x₀ η initComp gTilde stepComp t ω).2 := by rfl

theorem efvflTraj_def (t : ℕ) (ω : Ω) :
    efvflTraj H x₀ η initComp gTilde stepComp t ω =
      (efvflParam H x₀ η initComp gTilde stepComp t ω,
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω) := by rfl

@[simp, grind =]
theorem efvflParam_zero (ω : Ω) :
    efvflParam H x₀ η initComp gTilde stepComp 0 ω = x₀ := by rfl

theorem efvflSurrogate_zero (ω : Ω) :
    efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω =
      WithLp.toLp 2 fun k ↦ initComp k ω (H k (x₀ k)) := by rfl

@[simp, grind =]
theorem efvflSurrogate_zero_apply (ω : Ω) (k : Fin (K + 1)) :
    efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω k = initComp k ω (H k (x₀ k)) := by rfl

@[simp, grind =]
theorem efvflParam_succ (t : ℕ) (ω : Ω) :
    efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω =
      efvflParam H x₀ η initComp gTilde stepComp t ω -
        η • gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω) := by rfl

theorem efvflSurrogate_succ (t : ℕ) (ω : Ω) :
    efvflSurrogate H x₀ η initComp gTilde stepComp (t + 1) ω =
      WithLp.toLp 2 fun k ↦
        ef21Update (efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)
          (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k))
          (stepComp t k ω) := by rfl

@[simp, grind =]
theorem efvflSurrogate_succ_apply (t : ℕ) (ω : Ω) (k : Fin (K + 1)) :
    efvflSurrogate H x₀ η initComp gTilde stepComp (t + 1) ω k =
      ef21Update (efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)
        (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k))
        (stepComp t k ω) := by rfl

end Trajectory

/-- Under the identity compressor, the EF-VFL surrogate tracks `jointMap H (efvflParam ... t ω)`
with zero compression distortion at every step $t$. -/
theorem efvflSurrogate_id {Ω : Type*} {K N : ℕ} {d E : Fin (K + 1) → ℕ}
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x₀ : ParamSpace K d) (η : ℝ)
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (t : ℕ) (ω : Ω) :
    efvflSurrogate H x₀ η (fun _ _ u ↦ u) gTilde (fun _ _ _ u ↦ u) t ω =
      jointMap H (efvflParam H x₀ η (fun _ _ u ↦ u) gTilde (fun _ _ _ u ↦ u) t ω) := by
  induction t with
  | zero =>
    refine PiLp.ext fun k ↦ ?_
    simp
  | succ t _ =>
    refine PiLp.ext fun k ↦ ?_
    rw [efvflSurrogate_succ_apply, ef21Update_id, jointMap_apply]

/-- Uncompressed full-batch recovery: with identity compressors and `surrogateGrad`, EF-VFL reduces
to exact gradient descent $\bm{x}^{t+1} = \bm{x}^t - \eta \nabla f(\bm{x}^t)$. -/
theorem efvflParam_succ_id_surrogateGrad {Ω : Type*} {K N : ℕ} {d E : Fin (K + 1) → ℕ}
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k)))
    (grad_Φ : JointEmbed K N E → JointEmbed K N E)
    (x₀ : ParamSpace K d) (η : ℝ) (t : ℕ) (ω : Ω) :
    efvflParam H x₀ η (fun _ _ u ↦ u) (fun _ _ x G ↦ surrogateGrad H DH grad_Φ x G)
        (fun _ _ _ u ↦ u) (t + 1) ω =
      efvflParam H x₀ η (fun _ _ u ↦ u) (fun _ _ x G ↦ surrogateGrad H DH grad_Φ x G)
          (fun _ _ _ u ↦ u) t ω -
        η • exactGrad H DH grad_Φ
          (efvflParam H x₀ η (fun _ _ u ↦ u) (fun _ _ x G ↦ surrogateGrad H DH grad_Φ x G)
            (fun _ _ _ u ↦ u) t ω) := by
  rw [efvflParam_succ, efvflSurrogate_id, surrogateGrad_jointMap]

end Papers.arxiv_2406_14420
