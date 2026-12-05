module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Jeyakumar, Michael Kraus, Matthew J.
   Hole, David Pfefferlé, "Structure-preserving particle methods for the Landau collision
   operator using the metriplectic framework", arXiv:2404.18432 (v1),
   https://arxiv.org/abs/2404.18432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2404_18432.MetriplecticLandau

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Basis Projection, Discrete Bracket, and Discrete Entropy for Particle Landau

Formalization of Subsections 3.1–3.3 (`\label{sec:particle-discretisation}`) of S. Jeyakumar,
M. Kraus, M. J. Hole, and D. Pfefferlé, *Structure-preserving particle methods for the Landau
collision operator using the metriplectic framework*, `arXiv:2404.18432v1`.

## Main declarations

- **Basis projection (Subsection 3.1)**: `basisMassMatrix`, `basisMassMatrix_transpose`,
  `basisMassMatrix_posSemidef`, `projectedBasisCoeff`, `projectedDist`, `weakL2Projection_eq`,
  `hasFDerivAt_projectedBasisCoeff_update`, `grad_projectedBasisCoeff_update`,
  `grad_projectedBasisCoeff_update_filter_tsupport`.
- **Discrete Landau bracket (Subsection 3.2)**: `discreteLandauBracket`,
  `discreteLandauBracket_symm`, `discreteLandauBracket_self_nonneg`,
  `discreteLandauBilinearForm`, `discreteLandauBracketSystem`,
  `discreteLandauBracket_const_eq_zero`, `discreteLandauBracket_vel_eq_zero`.
- **Discrete entropy & gradient (Subsection 3.3)**: `discreteEntropy`, `entropyDualCoeff`,
  `hasFDerivAt_discreteEntropy`, `hasFDerivAt_discreteEntropy_update`,
  `grad_discreteEntropy_update`.

## Source correspondence

- `body.tex`:
  - Subsection 3.1 (`\eqref{eq:projection_f_general}`–`\eqref{eq:dof_derivatives}`, lines 144–178):
    `basisMassMatrix`, `projectedBasisCoeff`, `projectedDist`, `weakL2Projection_eq`,
    `projectedBasisCoeff_eq_sum_filter_support`, `grad_projectedBasisCoeff_update`.
  - Subsection 3.2 (`\eqref{eq:landau_bracket_discrete}`, lines 180–220):
    `discreteLandauBracket`, `discreteLandauBracket_symm`, `discreteLandauBracket_self_nonneg`,
    `discreteLandauBracketSystem`.
  - Subsection 3.3 (`\eqref{eq:disc_entropy}`–`\eqref{eq:entropy_derivative}`, lines 221–252):
    `discreteEntropy`, `entropyDualCoeff`, `hasFDerivAt_discreteEntropy`,
    `grad_discreteEntropy_update`.
-/

public section

namespace Papers.arxiv_2404_18432

open MeasureTheory
open scoped Matrix Topology ContDiff

/-! ### Coordinate Partial Derivatives and Gradient -/

section CoordinateGradient

/-- Coordinate partial derivative of `f : (Fin d → ℝ) → ℝ` along coordinate `m : Fin d`. -/
@[expose] noncomputable def partialDeriv {d : ℕ} (m : Fin d) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single m (1 : ℝ))

theorem partialDeriv_apply {d : ℕ} (m : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    partialDeriv m f x = fderiv ℝ f x (Pi.single m (1 : ℝ)) := rfl

/-- Coordinate gradient of `f : (Fin d → ℝ) → ℝ`. -/
@[expose] noncomputable def grad {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun m ↦ partialDeriv m f x

theorem grad_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (m : Fin d) :
    grad f x m = partialDeriv m f x := rfl

/-- Action of `fderiv ℝ f x` on a vector `v : Fin d → ℝ` equals `dotProduct (grad f x) v`. -/
theorem fderiv_apply_eq_dotProduct_grad {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x v : Fin d → ℝ) :
    fderiv ℝ f x v = dotProduct (grad f x) v := by
  have hv : v = ∑ m : Fin d, v m • Pi.single m (1 : ℝ) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, grad, partialDeriv]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

end CoordinateGradient

/-! ### Basis Mass Matrix and L² Particle Projection -/

section BasisProjection

/-- The basis mass matrix `\mathbb{M}_{ij} = \int \varphi_i(v) \varphi_j(v)\,dv`. -/
noncomputable def basisMassMatrix {d M : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ ∫ v : Fin d → ℝ, φ i v * φ j v

theorem basisMassMatrix_def {d M : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ) :
    basisMassMatrix φ = Matrix.of fun i j ↦ ∫ v : Fin d → ℝ, φ i v * φ j v := by rfl

@[simp]
theorem basisMassMatrix_apply {d M : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ) (i j : Fin M) :
    basisMassMatrix φ i j = ∫ v : Fin d → ℝ, φ i v * φ j v := by rfl

/-- Symmetry of the basis mass matrix: `\mathbb{M}^T = \mathbb{M}`. -/
theorem basisMassMatrix_transpose {d M : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ) :
    (basisMassMatrix φ).transpose = basisMassMatrix φ := by
  ext i j; simp only [Matrix.transpose_apply, basisMassMatrix_apply, mul_comm]

/-- Hermiticity of the real basis mass matrix. -/
theorem basisMassMatrix_isHermitian {d M : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ) :
    (basisMassMatrix φ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact basisMassMatrix_transpose φ

/-- Positive semi-definiteness of `basisMassMatrix φ` when pairwise products `φ i * φ j` are
integrable. -/
theorem basisMassMatrix_posSemidef {d M : ℕ} {φ : Fin M → (Fin d → ℝ) → ℝ}
    (h_int : ∀ i j, Integrable (fun v : Fin d → ℝ ↦ φ i v * φ j v)) :
    (basisMassMatrix φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨basisMassMatrix_isHermitian φ, fun x ↦ ?_⟩
  rw [star_trivial]
  have h1 : dotProduct x ((basisMassMatrix φ).mulVec x) =
      ∑ i : Fin M, ∑ j : Fin M, ∫ v : Fin d → ℝ, (x i * x j) * (φ i v * φ j v) := by
    simp only [dotProduct, Matrix.mulVec, basisMassMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)
  have h2 : (∑ i : Fin M, ∑ j : Fin M, ∫ v : Fin d → ℝ, (x i * x j) * (φ i v * φ j v)) =
      ∫ v : Fin d → ℝ, ∑ i : Fin M, ∑ j : Fin M, (x i * x j) * (φ i v * φ j v) := by
    have hi : ∀ i : Fin M,
        (∑ j : Fin M, ∫ v : Fin d → ℝ, (x i * x j) * (φ i v * φ j v)) =
          ∫ v : Fin d → ℝ, ∑ j : Fin M, (x i * x j) * (φ i v * φ j v) := fun i ↦
      (integral_finsetSum _ fun j _ ↦ (h_int i j).const_mul (x i * x j)).symm
    simp_rw [hi]
    exact (integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (h_int i j).const_mul (x i * x j)).symm
  have h3 : (fun v : Fin d → ℝ ↦ ∑ i : Fin M, ∑ j : Fin M, (x i * x j) * (φ i v * φ j v)) =
      fun v ↦ (∑ i : Fin M, x i * φ i v) * (∑ j : Fin M, x j * φ j v) := by
    ext v; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, h3]
  exact integral_nonneg fun v ↦ mul_self_nonneg _

/-- Any positive definite basis mass matrix has nonzero determinant. -/
theorem basisMassMatrix_det_ne_zero {d M : ℕ} {φ : Fin M → (Fin d → ℝ) → ℝ}
    (hM : (basisMassMatrix φ).PosDef) : (basisMassMatrix φ).det ≠ 0 :=
  hM.det_pos.ne'

/-- Vector inverse cancellation `M *ᵥ (M⁻¹ *ᵥ b) = b` when `M.det ≠ 0`. -/
theorem basisMassMatrix_mulVec_inv {d M : ℕ} {φ : Fin M → (Fin d → ℝ) → ℝ}
    (hdet : (basisMassMatrix φ).det ≠ 0) (b : Fin M → ℝ) :
    (basisMassMatrix φ).mulVec ((basisMassMatrix φ)⁻¹.mulVec b) = b := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

/-- Projected basis coefficient
`f_i = \sum_k \mathbb{M}^{-1}_{ik} \sum_\alpha w_\alpha \varphi_k(v_\alpha)`
(`\eqref{eq:projection_coeffs}`). -/
noncomputable def projectedBasisCoeff {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (i : Fin M) : ℝ :=
  ∑ k : Fin M, (basisMassMatrix φ)⁻¹ i k * ∑ α : Fin N, w α * φ k (V α)

theorem projectedBasisCoeff_def {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    projectedBasisCoeff φ w V =
      fun i ↦ ∑ k : Fin M, (basisMassMatrix φ)⁻¹ i k * ∑ α : Fin N, w α * φ k (V α) := by rfl

@[simp]
theorem projectedBasisCoeff_apply {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (i : Fin M) :
    projectedBasisCoeff φ w V i =
      ∑ k : Fin M, (basisMassMatrix φ)⁻¹ i k * ∑ α : Fin N, w α * φ k (V α) := by rfl

/-- Normal equation `\mathbb{M} f = (\sum_\alpha w_\alpha \varphi_k(v_\alpha))_k`
when `det \mathbb{M} ≠ 0`. -/
theorem basisMassMatrix_mulVec_projectedBasisCoeff {d M N : ℕ} {φ : Fin M → (Fin d → ℝ) → ℝ}
    (hdet : (basisMassMatrix φ).det ≠ 0) (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    (basisMassMatrix φ).mulVec (projectedBasisCoeff φ w V) =
      fun k : Fin M ↦ ∑ α : Fin N, w α * φ k (V α) := by
  have hvec : projectedBasisCoeff φ w V =
      (basisMassMatrix φ)⁻¹.mulVec (fun k : Fin M ↦ ∑ α : Fin N, w α * φ k (V α)) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [hvec, basisMassMatrix_mulVec_inv hdet]

/-- Support-filtered expression matching `\sum_{\alpha : v_\alpha \in \Omega_{\varphi_k}}`
in `\eqref{eq:projection_coeffs}`. -/
theorem projectedBasisCoeff_eq_sum_filter_support {d M N : ℕ}
    (φ : Fin M → (Fin d → ℝ) → ℝ) (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (i : Fin M)
    [∀ k : Fin M, DecidablePred (fun α : Fin N ↦ V α ∈ Function.support (φ k))] :
    projectedBasisCoeff φ w V i =
      ∑ k : Fin M, (basisMassMatrix φ)⁻¹ i k *
        ∑ α ∈ Finset.univ.filter (fun α : Fin N ↦ V α ∈ Function.support (φ k)),
          w α * φ k (V α) := by
  rw [projectedBasisCoeff_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [Function.mem_support, not_not] at h; simp [h]

/-- Projected distribution function `f_s(v) = \sum_i \varphi_i(v) f_i`
(`\eqref{eq:projection_f_general}`). -/
noncomputable def projectedDist {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin M, φ i v * projectedBasisCoeff φ w V i

theorem projectedDist_def {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    projectedDist φ w V = fun v ↦ ∑ i : Fin M, φ i v * projectedBasisCoeff φ w V i := by rfl

theorem projectedDist_apply {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (v : Fin d → ℝ) :
    projectedDist φ w V v = ∑ i : Fin M, φ i v * projectedBasisCoeff φ w V i := by rfl

/-- Weak `L^2` projection property:
`\int f_s(v) \varphi_j(v)\,dv = \sum_\alpha w_\alpha \varphi_j(v_\alpha)`. -/
theorem weakL2Projection_eq {d M N : ℕ} {φ : Fin M → (Fin d → ℝ) → ℝ}
    (h_int : ∀ i j, Integrable (fun v : Fin d → ℝ ↦ φ i v * φ j v))
    (hdet : (basisMassMatrix φ).det ≠ 0)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (j : Fin M) :
    ∫ v : Fin d → ℝ, projectedDist φ w V v * φ j v = ∑ α : Fin N, w α * φ j (V α) := by
  have h_eq : (fun v : Fin d → ℝ ↦ projectedDist φ w V v * φ j v) =
      fun v ↦ ∑ i : Fin M, projectedBasisCoeff φ w V i * (φ i v * φ j v) := by
    ext v; rw [projectedDist_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h_eq, integral_finsetSum _ fun i _ ↦ (h_int i j).const_mul _]
  have hmul : (∑ i : Fin M, ∫ v : Fin d → ℝ, projectedBasisCoeff φ w V i * (φ i v * φ j v)) =
      ((basisMassMatrix φ).mulVec (projectedBasisCoeff φ w V)) j := by
    simp only [Matrix.mulVec, dotProduct, basisMassMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, mul_comm (projectedBasisCoeff φ w V i)]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ mul_comm _ _)
  rw [hmul, basisMassMatrix_mulVec_projectedBasisCoeff hdet]

/-- Weak `L^2` projection property when `basisMassMatrix φ` is positive definite. -/
theorem weakL2Projection_eq_of_posDef {d M N : ℕ} {φ : Fin M → (Fin d → ℝ) → ℝ}
    (h_int : ∀ i j, Integrable (fun v : Fin d → ℝ ↦ φ i v * φ j v))
    (hM : (basisMassMatrix φ).PosDef)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (j : Fin M) :
    ∫ v : Fin d → ℝ, projectedDist φ w V v * φ j v = ∑ α : Fin N, w α * φ j (V α) :=
  weakL2Projection_eq h_int (basisMassMatrix_det_ne_zero hM) w V j

/-- Fréchet derivative of `u ↦ projectedBasisCoeff φ w (Function.update V β u) i` at `V β`
(cf. `\eqref{eq:dof_derivatives}`). -/
theorem hasFDerivAt_projectedBasisCoeff_update {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (β : Fin N) (i : Fin M) (hφ : ∀ k, DifferentiableAt ℝ (φ k) (V β)) :
    HasFDerivAt
      (fun u : Fin d → ℝ ↦ projectedBasisCoeff φ w (Function.update V β u) i)
      (∑ k : Fin M, ((basisMassMatrix φ)⁻¹ i k * w β) • fderiv ℝ (φ k) (V β))
      (V β) := by
  have h_sum_term : ∀ k : Fin M,
      HasFDerivAt
        (fun u : Fin d → ℝ ↦
          (basisMassMatrix φ)⁻¹ i k * ∑ α : Fin N, w α * φ k (Function.update V β u α))
        (((basisMassMatrix φ)⁻¹ i k * w β) • fderiv ℝ (φ k) (V β)) (V β) := by
    intro k
    have hα : ∀ α ∈ (Finset.univ : Finset (Fin N)),
        HasFDerivAt (fun u : Fin d → ℝ ↦ w α * φ k (Function.update V β u α))
          (if α = β then w β • fderiv ℝ (φ k) (V β) else 0) (V β) := by
      intro α _
      by_cases hαβ : α = β
      · subst hαβ; simp only [↓reduceIte, Function.update_self]
        exact (hφ k).hasFDerivAt.const_mul (w α)
      · have hconst : (fun u : Fin d → ℝ ↦ w α * φ k (Function.update V β u α)) =
            fun _ ↦ w α * φ k (V α) := funext fun u ↦ by rw [Function.update_of_ne hαβ]
        rw [ite_eq_right hαβ, hconst]; exact hasFDerivAt_const _ (V β)
    have hinner := HasFDerivAt.fun_sum hα
    have hsum_single : (∑ α : Fin N, if α = β then w β • fderiv ℝ (φ k) (V β) else 0) =
        w β • fderiv ℝ (φ k) (V β) := by simp
    rw [hsum_single] at hinner
    simpa only [mul_smul] using hinner.const_mul ((basisMassMatrix φ)⁻¹ i k)
  simpa only [projectedBasisCoeff_def] using HasFDerivAt.fun_sum fun k _ ↦ h_sum_term k

/-- Gradient of `projectedBasisCoeff` w.r.t. particle velocity `v_\beta`:
`\partial f_i / \partial v_\beta = \sum_k \mathbb{M}^{-1}_{ik} w_\beta \nabla\varphi_k(v_\beta)`
(`\eqref{eq:dof_derivatives}`). -/
theorem grad_projectedBasisCoeff_update {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (β : Fin N) (i : Fin M) (hφ : ∀ k, DifferentiableAt ℝ (φ k) (V β)) :
    grad (fun u : Fin d → ℝ ↦ projectedBasisCoeff φ w (Function.update V β u) i) (V β) =
      ∑ k : Fin M, ((basisMassMatrix φ)⁻¹ i k * w β) • grad (φ k) (V β) := by
  have hf := (hasFDerivAt_projectedBasisCoeff_update w V β i hφ).fderiv
  ext m
  rw [grad_apply, partialDeriv_apply, hf]
  simp [Finset.sum_apply, grad_apply, partialDeriv_apply]

/-- Support-restricted form of `\eqref{eq:dof_derivatives}` over `k` with
`v_\beta ∈ tsupport (φ k)`. -/
theorem grad_projectedBasisCoeff_update_filter_tsupport {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (β : Fin N) (i : Fin M) (hφ : ∀ k, DifferentiableAt ℝ (φ k) (V β))
    [DecidablePred (fun k : Fin M ↦ V β ∈ tsupport (φ k))] :
    grad (fun u : Fin d → ℝ ↦ projectedBasisCoeff φ w (Function.update V β u) i) (V β) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ V β ∈ tsupport (φ k)),
        ((basisMassMatrix φ)⁻¹ i k * w β) • grad (φ k) (V β) := by
  rw [grad_projectedBasisCoeff_update w V β i hφ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h
  · rfl
  · have hzero : φ k =ᶠ[𝓝 (V β)] 0 := notMem_tsupport_iff_eventuallyEq.mp h
    have hg : grad (φ k) (V β) = 0 := by
      ext m; rw [grad_apply, partialDeriv_apply, hzero.fderiv_eq]; simp
    rw [hg, smul_zero]

end BasisProjection

/-! ### Discrete Landau Metric Bracket -/

section DiscreteBracket

/-- Semi-discrete Landau metric bracket on particle velocity gradients
(`\eqref{eq:landau_bracket_discrete}`). -/
noncomputable def discreteLandauBracket {d N : ℕ} (w : Fin N → ℝ)
    (V dA dB : Fin N → Fin d → ℝ) : ℝ :=
  (2⁻¹ : ℝ) * ∑ α : Fin N, ∑ β : Fin N,
    w α * w β *
      dotProduct ((w α)⁻¹ • dA α - (w β)⁻¹ • dA β)
        ((landauTensor (V α - V β)).mulVec ((w α)⁻¹ • dB α - (w β)⁻¹ • dB β))

theorem discreteLandauBracket_def {d N : ℕ} (w : Fin N → ℝ)
    (V dA dB : Fin N → Fin d → ℝ) :
    discreteLandauBracket w V dA dB =
      (1 / 2 : ℝ) * ∑ α : Fin N, ∑ β : Fin N,
        w α * w β *
          dotProduct ((w α)⁻¹ • dA α - (w β)⁻¹ • dA β)
            ((landauTensor (V α - V β)).mulVec ((w α)⁻¹ • dB α - (w β)⁻¹ • dB β)) := by
  rw [one_div]; rfl

@[simp]
theorem discreteLandauBracket_apply {d N : ℕ} (w : Fin N → ℝ)
    (V dA dB : Fin N → Fin d → ℝ) :
    discreteLandauBracket w V dA dB =
      (2⁻¹ : ℝ) * ∑ α : Fin N, ∑ β : Fin N,
        w α * w β *
          dotProduct ((w α)⁻¹ • dA α - (w β)⁻¹ • dA β)
            ((landauTensor (V α - V β)).mulVec ((w α)⁻¹ • dB α - (w β)⁻¹ • dB β)) := by rfl

/-- Symmetry `(A, B)_h = (B, A)_h` of the discrete Landau bracket. -/
theorem discreteLandauBracket_symm {d N : ℕ} (w : Fin N → ℝ)
    (V dA dB : Fin N → Fin d → ℝ) :
    discreteLandauBracket w V dA dB = discreteLandauBracket w V dB dA := by
  simp only [discreteLandauBracket_apply]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, landauTensor_transpose, dotProduct_comm]

/-- Positive semi-definiteness `0 ≤ (A, A)_h` of the discrete Landau bracket for `w ≥ 0`. -/
theorem discreteLandauBracket_self_nonneg {d N : ℕ} {w : Fin N → ℝ} (hw : ∀ α, 0 ≤ w α)
    (V dA : Fin N → Fin d → ℝ) :
    0 ≤ discreteLandauBracket w V dA dA := by
  rw [discreteLandauBracket_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (hw α) (hw β))
    (dotProduct_landauTensor_mulVec_nonneg (V α - V β) ((w α)⁻¹ • dA α - (w β)⁻¹ • dA β))

/-- Left additivity of the discrete Landau bracket. -/
theorem discreteLandauBracket_add_left {d N : ℕ} (w : Fin N → ℝ)
    (V dA₁ dA₂ dB : Fin N → Fin d → ℝ) :
    discreteLandauBracket w V (dA₁ + dA₂) dB =
      discreteLandauBracket w V dA₁ dB + discreteLandauBracket w V dA₂ dB := by
  simp only [discreteLandauBracket_apply, Pi.add_apply, smul_add, add_sub_add_comm,
    add_dotProduct, mul_add, Finset.sum_add_distrib]

/-- Left scalar linearity of the discrete Landau bracket. -/
theorem discreteLandauBracket_smul_left {d N : ℕ} (w : Fin N → ℝ)
    (V : Fin N → Fin d → ℝ) (r : ℝ) (dA dB : Fin N → Fin d → ℝ) :
    discreteLandauBracket w V (r • dA) dB = r * discreteLandauBracket w V dA dB := by
  simp only [discreteLandauBracket_apply, Pi.smul_apply]
  have hterm : ∀ α β : Fin N,
      (w α)⁻¹ • (r • dA α) - (w β)⁻¹ • (r • dA β) =
        r • ((w α)⁻¹ • dA α - (w β)⁻¹ • dA β) := fun α β ↦ by
    rw [smul_sub, smul_comm (w α)⁻¹ r (dA α), smul_comm (w β)⁻¹ r (dA β)]
  simp_rw [hterm, smul_dotProduct, smul_eq_mul]
  have hpull : ∀ α β : Fin N,
      w α * w β * (r * dotProduct ((w α)⁻¹ • dA α - (w β)⁻¹ • dA β)
        ((landauTensor (V α - V β)).mulVec ((w α)⁻¹ • dB α - (w β)⁻¹ • dB β))) =
      r * (w α * w β * dotProduct ((w α)⁻¹ • dA α - (w β)⁻¹ • dA β)
        ((landauTensor (V α - V β)).mulVec ((w α)⁻¹ • dB α - (w β)⁻¹ • dB β))) :=
    fun α β ↦ by ring
  simp_rw [hpull, ← Finset.mul_sum]; ring

/-- Bilinear form packaging `discreteLandauBracket w V`. -/
noncomputable def discreteLandauBilinearForm {d N : ℕ} (w : Fin N → ℝ)
    (V : Fin N → Fin d → ℝ) :
    (Fin N → Fin d → ℝ) →ₗ[ℝ] (Fin N → Fin d → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (discreteLandauBracket w V) (discreteLandauBracket_add_left w V)
    (fun r dA dB ↦ by rw [discreteLandauBracket_smul_left, smul_eq_mul])
    (fun dA dB₁ dB₂ ↦ by
      rw [discreteLandauBracket_symm, discreteLandauBracket_add_left,
        discreteLandauBracket_symm w V dB₁ dA, discreteLandauBracket_symm w V dB₂ dA])
    (fun r dA dB ↦ by
      rw [discreteLandauBracket_symm, discreteLandauBracket_smul_left,
        discreteLandauBracket_symm w V dB dA, smul_eq_mul])

theorem discreteLandauBilinearForm_def {d N : ℕ} (w : Fin N → ℝ)
    (V dA dB : Fin N → Fin d → ℝ) :
    discreteLandauBilinearForm w V dA dB = discreteLandauBracket w V dA dB := by rfl

@[simp]
theorem discreteLandauBilinearForm_apply {d N : ℕ} (w : Fin N → ℝ)
    (V dA dB : Fin N → Fin d → ℝ) :
    discreteLandauBilinearForm w V dA dB =
      (2⁻¹ : ℝ) * ∑ α : Fin N, ∑ β : Fin N,
        w α * w β *
          dotProduct ((w α)⁻¹ • dA α - (w β)⁻¹ • dA β)
            ((landauTensor (V α - V β)).mulVec ((w α)⁻¹ • dB α - (w β)⁻¹ • dB β)) := by rfl

/-- Bundling `discreteLandauBracket` as a `MetriplecticBracketSystem ℝ (Fin N → Fin d → ℝ)`. -/
noncomputable def discreteLandauBracketSystem {d N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ α, 0 ≤ w α) (V : Fin N → Fin d → ℝ) :
    MetriplecticBracketSystem ℝ (Fin N → Fin d → ℝ) where
  poisson := 0
  metric :=
    LinearMap.mk₂ ℝ
      (fun dA dB : Fin N → Fin d → ℝ ↦
        (discreteLandauBracket w V dA dB) • (fun (_ : Fin N) (_ : Fin d) ↦ (1 : ℝ)))
      (fun dA₁ dA₂ dB ↦ by rw [discreteLandauBracket_add_left, add_smul])
      (fun r dA dB ↦ by rw [discreteLandauBracket_smul_left, mul_smul])
      (fun dA dB₁ dB₂ ↦ by
        have h := (discreteLandauBilinearForm w V dA).map_add dB₁ dB₂
        simp only [discreteLandauBilinearForm_def] at h
        rw [h, add_smul])
      (fun r dA dB ↦ by
        have h := (discreteLandauBilinearForm w V dA).map_smul r dB
        simp only [discreteLandauBilinearForm_def, smul_eq_mul] at h
        rw [h, mul_smul])
  poisson_antisymm _ _ := by simp
  metric_symm dA dB := by simp only [LinearMap.mk₂_apply]; rw [discreteLandauBracket_symm]
  metric_self_nonneg dA γ i := by
    simp only [LinearMap.mk₂_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    exact discreteLandauBracket_self_nonneg hw V dA

theorem discreteLandauBracketSystem_metric_apply {d N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ α, 0 ≤ w α) (V dA dB : Fin N → Fin d → ℝ) (γ : Fin N) (i : Fin d) :
    (discreteLandauBracketSystem hw V).metric dA dB γ i = discreteLandauBracket w V dA dB := by
  change (discreteLandauBracket w V dA dB • (fun (_ : Fin N) (_ : Fin d) ↦ (1 : ℝ))) γ i = _
  simp

/-- Momentum Casimir: `discreteLandauBracket w V dA (fun α ↦ w α • c) = 0` for `w ≠ 0`. -/
theorem discreteLandauBracket_const_eq_zero {d N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ α, w α ≠ 0) (V dA : Fin N → Fin d → ℝ) (c : Fin d → ℝ) :
    discreteLandauBracket w V dA (fun α ↦ w α • c) = 0 := by
  simp only [discreteLandauBracket_apply]
  have hzero : ∀ α β : Fin N, (w α)⁻¹ • (w α • c) - (w β)⁻¹ • (w β • c) = 0 := fun α β ↦ by
    rw [inv_smul_smul₀ (hw α), inv_smul_smul₀ (hw β), sub_self]
  simp [hzero]

/-- Energy Casimir: `discreteLandauBracket w V dA (fun α ↦ w α • V α) = 0` for `w ≠ 0`. -/
theorem discreteLandauBracket_vel_eq_zero {d N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ α, w α ≠ 0) (V dA : Fin N → Fin d → ℝ) :
    discreteLandauBracket w V dA (fun α ↦ w α • V α) = 0 := by
  simp only [discreteLandauBracket_apply]
  have hzero : ∀ α β : Fin N,
      (landauTensor (V α - V β)).mulVec ((w α)⁻¹ • (w α • V α) - (w β)⁻¹ • (w β • V β)) = 0 :=
    fun α β ↦ by rw [inv_smul_smul₀ (hw α), inv_smul_smul₀ (hw β), landauTensor_mulVec_self]
  simp [hzero]

end DiscreteBracket

/-! ### Discrete Entropy and Exact Particle Gradient -/

section DiscreteEntropy

/-- Discrete entropy functional `S_h = -\int f_s(v) \log f_s(v)\,dv` (`\eqref{eq:disc_entropy}`). -/
noncomputable def discreteEntropy {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) : ℝ :=
  -∫ v : Fin d → ℝ, projectedDist φ w V v * Real.log (projectedDist φ w V v)

theorem discreteEntropy_def {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    discreteEntropy φ w V =
      -∫ v : Fin d → ℝ, projectedDist φ w V v * Real.log (projectedDist φ w V v) := by rfl

/-- `discreteEntropy` equals `continuousEntropy` evaluated on `projectedDist φ w V`. -/
theorem discreteEntropy_eq_continuousEntropy {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    discreteEntropy φ w V = continuousEntropy (projectedDist φ w V) := by rfl

/-- Auxiliary dual entropy coefficient
`\mathbb{L}_k = \sum_i \mathbb{M}^{-1}_{ik} \int \varphi_i(v) (1 + \log f_s(v))\,dv`
(`\eqref{eq:defn_Lk}`). -/
noncomputable def entropyDualCoeff {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (k : Fin M) : ℝ :=
  ∑ i : Fin M, (basisMassMatrix φ)⁻¹ i k *
    ∫ v : Fin d → ℝ, φ i v * (1 + Real.log (projectedDist φ w V v))

theorem entropyDualCoeff_def {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    entropyDualCoeff φ w V = fun k ↦
      ∑ i : Fin M, (basisMassMatrix φ)⁻¹ i k *
        ∫ v : Fin d → ℝ, φ i v * (1 + Real.log (projectedDist φ w V v)) := by rfl

theorem entropyDualCoeff_apply {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (k : Fin M) :
    entropyDualCoeff φ w V k =
      ∑ i : Fin M, (basisMassMatrix φ)⁻¹ i k *
        ∫ v : Fin d → ℝ, φ i v * (1 + Real.log (projectedDist φ w V v)) := by rfl

private lemma hasFDerivAt_projectedBasisCoeff_full {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (i : Fin M)
    (hφ : ∀ k β, DifferentiableAt ℝ (φ k) (V β)) :
    HasFDerivAt (fun V' : Fin N → Fin d → ℝ ↦ projectedBasisCoeff φ w V' i)
      (∑ k : Fin M, (basisMassMatrix φ)⁻¹ i k •
        ∑ β : Fin N, w β • (fderiv ℝ (φ k) (V β)).comp (ContinuousLinearMap.proj β)) V := by
  have hk : ∀ k : Fin M,
      HasFDerivAt (fun V' : Fin N → Fin d → ℝ ↦
        (basisMassMatrix φ)⁻¹ i k * ∑ β : Fin N, w β * φ k (V' β))
        ((basisMassMatrix φ)⁻¹ i k •
          ∑ β : Fin N, w β • (fderiv ℝ (φ k) (V β)).comp (ContinuousLinearMap.proj β)) V := by
    intro k
    have hβ : ∀ β ∈ (Finset.univ : Finset (Fin N)),
        HasFDerivAt (fun V' : Fin N → Fin d → ℝ ↦ w β * φ k (V' β))
          (w β • (fderiv ℝ (φ k) (V β)).comp (ContinuousLinearMap.proj β)) V := fun β _ ↦
      ((hφ k β).hasFDerivAt.comp V (hasFDerivAt_apply (𝕜 := ℝ) β V)).const_mul (w β)
    exact (HasFDerivAt.fun_sum hβ).const_mul ((basisMassMatrix φ)⁻¹ i k)
  simpa only [projectedBasisCoeff_def] using HasFDerivAt.fun_sum fun k _ ↦ hk k

/-- Continuity of `V ↦ projectedBasisCoeff φ w V i` when all basis functions `φ` are continuous. -/
theorem continuous_projectedBasisCoeff {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} (w : Fin N → ℝ)
    (hφ : ∀ k, Continuous (φ k)) (i : Fin M) :
    Continuous (fun V' : Fin N → Fin d → ℝ ↦ projectedBasisCoeff φ w V' i) := by
  simp_rw [projectedBasisCoeff_def]
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun β _ ↦ continuous_const.mul ((hφ k).comp (continuous_apply β)))

private lemma hasCompactSupport_of_union_tsupport {d M : ℕ} {φ : Fin M → (Fin d → ℝ) → ℝ}
    (hφ_supp : ∀ i, HasCompactSupport (φ i)) {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ v, (∀ i, φ i v = 0) → f v = 0) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion fun i ↦ (hφ_supp i).isCompact) fun v hv ↦ ?_
  contrapose hv
  exact Function.notMem_support.mpr (hf v fun i ↦ notMem_tsupport_iff_eventuallyEq.mp
    (fun hi ↦ hv (Set.mem_iUnion.mpr ⟨i, hi⟩)) |>.eq_of_nhds)

private lemma one_add_abs_log_projectedDist_le {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} {w : Fin N → ℝ} (V' : Fin N → Fin d → ℝ)
    (hφ_nonneg : ∀ i v, 0 ≤ φ i v) {δ Λ : ℝ} (hδ : 0 < δ)
    (hc_lo : ∀ i, δ ≤ projectedBasisCoeff φ w V' i)
    (hc_hi : ∀ i, projectedBasisCoeff φ w V' i ≤ Λ)
    {v : Fin d → ℝ} (hSv : 0 < ∑ i : Fin M, φ i v) :
    0 < projectedDist φ w V' v ∧
      |1 + Real.log (projectedDist φ w V' v)| * (∑ i : Fin M, φ i v) ≤
        (1 + |Real.log δ| + |Real.log Λ|) * (∑ i : Fin M, φ i v) +
          |(∑ i : Fin M, φ i v) * Real.log (∑ i : Fin M, φ i v)| := by
  set S : ℝ := ∑ i : Fin M, φ i v
  have hlo : δ * S ≤ projectedDist φ w V' v := by
    rw [projectedDist_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [mul_comm δ (φ i v)]; exact mul_le_mul_of_nonneg_left (hc_lo i) (hφ_nonneg i v)
  have hhi : projectedDist φ w V' v ≤ Λ * S := by
    rw [projectedDist_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [mul_comm Λ (φ i v)]; exact mul_le_mul_of_nonneg_left (hc_hi i) (hφ_nonneg i v)
  have hx : 0 < projectedDist φ w V' v := lt_of_lt_of_le (mul_pos hδ hSv) hlo
  have hΛ : 0 < Λ := pos_of_mul_pos_left (lt_of_lt_of_le hx hhi) hSv.le
  have h1 : Real.log δ + Real.log S ≤ Real.log (projectedDist φ w V' v) := by
    rw [← Real.log_mul hδ.ne' hSv.ne']; exact Real.log_le_log (mul_pos hδ hSv) hlo
  have h2 : Real.log (projectedDist φ w V' v) ≤ Real.log Λ + Real.log S := by
    rw [← Real.log_mul hΛ.ne' hSv.ne']; exact Real.log_le_log hx hhi
  have hlog : |Real.log (projectedDist φ w V' v)| ≤
      |Real.log δ| + |Real.log Λ| + |Real.log S| := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log δ), neg_abs_le (Real.log S), abs_nonneg (Real.log Λ)],
      by linarith [le_abs_self (Real.log Λ), le_abs_self (Real.log S), abs_nonneg (Real.log δ)]⟩
  have h1log : |1 + Real.log (projectedDist φ w V' v)| ≤
      1 + |Real.log δ| + |Real.log Λ| + |Real.log S| := by
    have ha := abs_add_le (1 : ℝ) (Real.log (projectedDist φ w V' v))
    rw [abs_one] at ha; linarith
  refine ⟨hx, ?_⟩
  have hm := mul_le_mul_of_nonneg_right h1log hSv.le
  have habs : S * |Real.log S| = |S * Real.log S| := by rw [abs_mul, abs_of_nonneg hSv.le]
  calc |1 + Real.log (projectedDist φ w V' v)| * S
      ≤ (1 + |Real.log δ| + |Real.log Λ| + |Real.log S|) * S := hm
    _ = (1 + |Real.log δ| + |Real.log Λ|) * S + S * |Real.log S| := by ring
    _ = (1 + |Real.log δ| + |Real.log Λ|) * S + |S * Real.log S| := by rw [habs]

private lemma integrable_basis_mul_one_add_log {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (hφ_cont : ∀ i, Continuous (φ i)) (hφ_supp : ∀ i, HasCompactSupport (φ i))
    (hφ_nonneg : ∀ i v, 0 ≤ φ i v) (hf_pos : ∀ i, 0 < projectedBasisCoeff φ w V i)
    (i : Fin M) :
    Integrable (fun v : Fin d → ℝ ↦ φ i v * (1 + Real.log (projectedDist φ w V v))) := by
  let S : (Fin d → ℝ) → ℝ := fun v ↦ ∑ j : Fin M, φ j v
  have hS_cont : Continuous S := continuous_finsetSum _ fun j _ ↦ hφ_cont j
  have hM_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let δ : ℝ := Finset.inf' Finset.univ hM_ne (fun j ↦ projectedBasisCoeff φ w V j)
  let Λ : ℝ := ∑ j : Fin M, projectedBasisCoeff φ w V j
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hM_ne).mpr fun j _ ↦ hf_pos j
  let B : (Fin d → ℝ) → ℝ := fun v ↦
    (1 + |Real.log δ| + |Real.log Λ|) * S v + |S v * Real.log (S v)|
  have hB_cont : Continuous B :=
    (continuous_const.mul hS_cont).add (Real.continuous_mul_log.comp hS_cont).abs
  have hB_supp : HasCompactSupport B := hasCompactSupport_of_union_tsupport hφ_supp fun v hv ↦ by
    have hS0 : S v = 0 := by simp [S, hv]
    simp [B, hS0]
  have hf_cont : Continuous (projectedDist φ w V) := by
    simp_rw [projectedDist_def]
    exact continuous_finsetSum _ fun j _ ↦ (hφ_cont j).mul continuous_const
  have hmeas : AEStronglyMeasurable
      (fun v : Fin d → ℝ ↦ φ i v * (1 + Real.log (projectedDist φ w V v))) :=
    ((hφ_cont i).measurable.mul
      (measurable_const.add (Real.measurable_log.comp hf_cont.measurable))).aestronglyMeasurable
  refine (hB_cont.integrable_of_hasCompactSupport hB_supp).mono' hmeas
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg i v)]
  have hS_nonneg : 0 ≤ S v := Finset.sum_nonneg fun j _ ↦ hφ_nonneg j v
  by_cases hSv : S v = 0
  · have hφi0 : φ i v = 0 := by
      linarith [Finset.single_le_sum (fun j _ ↦ hφ_nonneg j v) (Finset.mem_univ i), hφ_nonneg i v]
    simpa [hφi0] using add_nonneg (mul_nonneg (by positivity) hS_nonneg) (abs_nonneg _)
  · have hSv_pos : 0 < S v := lt_of_le_of_ne hS_nonneg (Ne.symm hSv)
    have hbound := (one_add_abs_log_projectedDist_le V hφ_nonneg hδ_pos
      (fun j ↦ Finset.inf'_le _ (Finset.mem_univ j))
      (fun j ↦ Finset.single_le_sum (fun k _ ↦ (hf_pos k).le) (Finset.mem_univ j)) hSv_pos).2
    have hi_le : φ i v ≤ S v :=
      Finset.single_le_sum (fun j _ ↦ hφ_nonneg j v) (Finset.mem_univ i)
    calc φ i v * |1 + Real.log (projectedDist φ w V v)|
        = |1 + Real.log (projectedDist φ w V v)| * φ i v := mul_comm _ _
      _ ≤ |1 + Real.log (projectedDist φ w V v)| * S v :=
          mul_le_mul_of_nonneg_left hi_le (abs_nonneg _)
      _ ≤ B v := hbound

/-- Full Fréchet derivative of `discreteEntropy φ w` with respect to all particle velocities
`V : Fin N → Fin d → ℝ` (`\eqref{eq:entropy_derivative}`). -/
theorem hasFDerivAt_discreteEntropy {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i))
    (hφ_supp : ∀ i, HasCompactSupport (φ i))
    (hφ_nonneg : ∀ i v, 0 ≤ φ i v)
    (hf_pos : ∀ i, 0 < projectedBasisCoeff φ w V i) :
    HasFDerivAt (fun V' : Fin N → Fin d → ℝ ↦ discreteEntropy φ w V')
      (-∑ α : Fin N, ∑ k : Fin M,
        (w α * entropyDualCoeff φ w V k) •
          (fderiv ℝ (φ k) (V α)).comp (ContinuousLinearMap.proj α))
      V := by
  by_cases hM : (Finset.univ : Finset (Fin M)).Nonempty
  · have hφ_cont : ∀ i, Continuous (φ i) := fun i ↦ (hφ_c1 i).continuous
    have hφ_diff : ∀ i, Differentiable ℝ (φ i) := fun i ↦ (hφ_c1 i).differentiable one_ne_zero
    let S : (Fin d → ℝ) → ℝ := fun v ↦ ∑ i : Fin M, φ i v
    have hS_cont : Continuous S := continuous_finsetSum _ fun i _ ↦ hφ_cont i
    let c : (Fin N → Fin d → ℝ) → Fin M → ℝ := fun V' i ↦ projectedBasisCoeff φ w V' i
    let L : (Fin N → Fin d → ℝ) → Fin M → (Fin N → Fin d → ℝ) →L[ℝ] ℝ := fun V' i ↦
      ∑ k : Fin M, (basisMassMatrix φ)⁻¹ i k •
        ∑ β : Fin N, w β • (fderiv ℝ (φ k) (V' β)).comp (ContinuousLinearMap.proj β)
    have hL_cont : ∀ i, Continuous (fun V' ↦ L V' i) := fun i ↦
      continuous_finsetSum _ fun k _ ↦
        Continuous.const_smul
          (continuous_finsetSum _ fun β _ ↦
            Continuous.const_smul
              (Continuous.clm_comp_const
                (((hφ_c1 k).continuous_fderiv one_ne_zero).comp (continuous_apply β))
                (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin d → ℝ) β))
              (w β))
          ((basisMassMatrix φ)⁻¹ i k)
    have hc_nhds : ∀ᶠ V' in 𝓝 V, ∀ i : Fin M, c V i / 2 ≤ c V' i ∧ c V' i ≤ 2 * c V i :=
      Filter.eventually_all.mpr fun i ↦
        have hpos_i : 0 < c V i := hf_pos i
        ((continuous_projectedBasisCoeff w hφ_cont i).continuousAt.eventually
          (Ioo_mem_nhds (by linarith) (by linarith))).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
    let C_L : ℝ := 1 + ∑ i : Fin M, ‖L V i‖
    have hL_nhds : ∀ᶠ V' in 𝓝 V, ∀ i : Fin M, ‖L V' i‖ ≤ C_L :=
      Filter.eventually_all.mpr fun i ↦
        ((hL_cont i).norm.continuousAt.eventually
          (Iio_mem_nhds (lt_add_one (‖L V i‖)))).mono fun V' h ↦ (le_of_lt h).trans <| by
            linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (L V j)) (Finset.mem_univ i)]
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp (hc_nhds.and hL_nhds)
    let δ : ℝ := Finset.inf' Finset.univ hM (fun i ↦ c V i / 2)
    let Λ : ℝ := ∑ i : Fin M, 2 * c V i
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hM).mpr fun i _ ↦ half_pos (hf_pos i)
    let F : (Fin N → Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
      fun V' v ↦ projectedDist φ w V' v * Real.log (projectedDist φ w V' v)
    let F' : (Fin N → Fin d → ℝ) → (Fin d → ℝ) → (Fin N → Fin d → ℝ) →L[ℝ] ℝ :=
      fun V' v ↦ (1 + Real.log (projectedDist φ w V' v)) • (∑ i : Fin M, φ i v • L V' i)
    let bound : (Fin d → ℝ) → ℝ := fun v ↦
      C_L * ((1 + |Real.log δ| + |Real.log Λ|) * S v + |S v * Real.log (S v)|)
    have hf_cont : ∀ V', Continuous (projectedDist φ w V') := fun V' ↦ by
      simp_rw [projectedDist_def]
      exact continuous_finsetSum _ fun i _ ↦ (hφ_cont i).mul continuous_const
    have hF_meas : ∀ᶠ V' in 𝓝 V, AEStronglyMeasurable (F V') volume :=
      Filter.Eventually.of_forall fun V' ↦
        (Real.continuous_mul_log.comp (hf_cont V')).aestronglyMeasurable
    have hF_int : Integrable (F V) volume :=
      (Real.continuous_mul_log.comp (hf_cont V)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_union_tsupport hφ_supp fun v hv ↦ by
          have hfs0 : projectedDist φ w V v = 0 := by simp [projectedDist_apply, hv]
          simp [hfs0])
    have hF'_meas : AEStronglyMeasurable (F' V) volume :=
      ((measurable_const.add
        (Real.measurable_log.comp (hf_cont V).measurable)).aestronglyMeasurable).smul
        (continuous_finsetSum _ fun i _ ↦ (hφ_cont i).smul continuous_const).aestronglyMeasurable
    have hbound_int : Integrable bound volume :=
      (continuous_const.mul ((continuous_const.mul hS_cont).add
        (Real.continuous_mul_log.comp hS_cont).abs)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_union_tsupport hφ_supp fun v hv ↦ by
          have hSv0 : S v = 0 := by simp [S, hv]
          simp [hSv0])
    have hS_nonneg : ∀ v, 0 ≤ S v := fun v ↦ Finset.sum_nonneg fun i _ ↦ hφ_nonneg i v
    have hc_bounds : ∀ V' ∈ Metric.ball V r, (∀ i, δ ≤ c V' i) ∧ (∀ i, c V' i ≤ Λ) :=
      fun V' hV' ↦ ⟨fun i ↦ (Finset.inf'_le _ (Finset.mem_univ i)).trans ((hr V' hV').1 i).1,
        fun i ↦ ((hr V' hV').1 i).2.trans (Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (by norm_num) (hf_pos j).le) (Finset.mem_univ i))⟩
    have h_bound : ∀ᵐ v ∂volume, ∀ V' ∈ Metric.ball V r, ‖F' V' v‖ ≤ bound v :=
      Filter.Eventually.of_forall fun v V' hV' ↦ by
        have hCL : 0 ≤ C_L := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        have hvec_norm : ‖∑ i : Fin M, φ i v • L V' i‖ ≤ C_L * S v := by
          calc ‖∑ i : Fin M, φ i v • L V' i‖
              ≤ ∑ i : Fin M, ‖φ i v • L V' i‖ := norm_sum_le _ _
            _ = ∑ i : Fin M, φ i v * ‖L V' i‖ :=
                Finset.sum_congr rfl fun i _ ↦ by
                  rw [norm_smul, Real.norm_of_nonneg (hφ_nonneg i v)]
            _ ≤ ∑ i : Fin M, φ i v * C_L :=
                Finset.sum_le_sum fun i _ ↦
                  mul_le_mul_of_nonneg_left ((hr V' hV').2 i) (hφ_nonneg i v)
            _ = C_L * S v := by rw [← Finset.sum_mul, mul_comm]
        by_cases hSv : S v = 0
        · have hi0 : ∀ i : Fin M, φ i v = 0 := fun i ↦ by
            linarith [Finset.single_le_sum (fun j _ ↦ hφ_nonneg j v) (Finset.mem_univ i),
              hφ_nonneg i v]
          simp [F', bound, hi0, hSv]
        · have hSv_pos : 0 < S v := lt_of_le_of_ne (hS_nonneg v) (Ne.symm hSv)
          have hb := (one_add_abs_log_projectedDist_le V' hφ_nonneg hδ_pos
            (hc_bounds V' hV').1 (hc_bounds V' hV').2 hSv_pos).2
          rw [norm_smul, Real.norm_eq_abs]
          calc |1 + Real.log (projectedDist φ w V' v)| * ‖∑ i : Fin M, φ i v • L V' i‖
              ≤ |1 + Real.log (projectedDist φ w V' v)| * (C_L * S v) :=
                mul_le_mul_of_nonneg_left hvec_norm (abs_nonneg _)
            _ = C_L * (|1 + Real.log (projectedDist φ w V' v)| * S v) := by ring
            _ ≤ bound v := mul_le_mul_of_nonneg_left hb hCL
    have h_diff : ∀ᵐ v ∂volume, ∀ V' ∈ Metric.ball V r,
        HasFDerivAt (fun x ↦ F x v) (F' V' v) V' :=
      Filter.Eventually.of_forall fun v V' hV' ↦ by
        by_cases hSv : S v = 0
        · have hi0 : ∀ i : Fin M, φ i v = 0 := fun i ↦ by
            linarith [Finset.single_le_sum (fun j _ ↦ hφ_nonneg j v) (Finset.mem_univ i),
              hφ_nonneg i v]
          have hF0 : (fun x ↦ F x v) = fun _ ↦ 0 := funext fun x ↦ by
            simp [F, projectedDist_apply, hi0]
          have hF'0 : F' V' v = 0 := by simp [F', hi0]
          rw [hF0, hF'0]; exact hasFDerivAt_const 0 V'
        · have hSv_pos : 0 < S v := lt_of_le_of_ne (hS_nonneg v) (Ne.symm hSv)
          have hfs_pos := (one_add_abs_log_projectedDist_le V' hφ_nonneg hδ_pos
            (hc_bounds V' hV').1 (hc_bounds V' hV').2 hSv_pos).1
          have hfs_deriv : HasFDerivAt (fun x ↦ projectedDist φ w x v)
              (∑ i : Fin M, φ i v • L V' i) V' := by
            simpa only [projectedDist_def] using HasFDerivAt.fun_sum fun i _ ↦
              (hasFDerivAt_projectedBasisCoeff_full w V' i (fun k β ↦ hφ_diff k (V' β))).const_mul
                (φ i v)
          have hmul_log : HasDerivAt (fun y : ℝ ↦ y * Real.log y)
              (1 + Real.log (projectedDist φ w V' v)) (projectedDist φ w V' v) := by
            rw [add_comm]; exact Real.hasDerivAt_mul_log hfs_pos.ne'
          have hcomp_v := hmul_log.hasFDerivAt.comp V' hfs_deriv
          have heq_f : ContinuousLinearMap.toSpanSingleton ℝ
              (1 + Real.log (projectedDist φ w V' v)) ∘L (∑ i : Fin M, φ i v • L V' i) =
              F' V' v := by
            ext H
            simp only [F', ContinuousLinearMap.comp_apply, sum_apply, smul_apply, smul_eq_mul,
              map_sum, ContinuousLinearMap.toSpanSingleton_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rwa [heq_f] at hcomp_v
    have hint_deriv := (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds V hr_pos) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).fun_neg
    have hint_id : (∫ v : Fin d → ℝ, F' V v) =
        ∑ α : Fin N, ∑ k : Fin M, (w α * entropyDualCoeff φ w V k) •
          (fderiv ℝ (φ k) (V α)).comp (ContinuousLinearMap.proj α) := by
      have h_expand : ∀ v : Fin d → ℝ, F' V v =
          ∑ α : Fin N, ∑ k : Fin M,
            (∑ i : Fin M, (basisMassMatrix φ)⁻¹ i k *
              (φ i v * (1 + Real.log (projectedDist φ w V v)))) •
                (w α • (fderiv ℝ (φ k) (V α)).comp (ContinuousLinearMap.proj α)) := by
        intro v; ext H
        simp only [F', L, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hswap2 : (∑ y : Fin M, ∑ x : Fin M, ∑ i : Fin N,
            (1 + Real.log (projectedDist φ w V v)) *
              (φ x v * ((basisMassMatrix φ)⁻¹ x y * (w i * (fderiv ℝ (φ y) (V i)) (H i))))) =
            ∑ i : Fin N, ∑ y : Fin M, ∑ x : Fin M,
              (1 + Real.log (projectedDist φ w V v)) *
                (φ x v * ((basisMassMatrix φ)⁻¹ x y * (w i * (fderiv ℝ (φ y) (V i)) (H i)))) := by
          have h1 : ∀ y : Fin M, (∑ x : Fin M, ∑ i : Fin N,
              (1 + Real.log (projectedDist φ w V v)) *
                (φ x v * ((basisMassMatrix φ)⁻¹ x y * (w i * (fderiv ℝ (φ y) (V i)) (H i))))) =
              ∑ i : Fin N, ∑ x : Fin M,
                (1 + Real.log (projectedDist φ w V v)) *
                  (φ x v * ((basisMassMatrix φ)⁻¹ x y * (w i * (fderiv ℝ (φ y) (V i)) (H i)))) :=
            fun _ ↦ Finset.sum_comm
          simp_rw [h1]; exact Finset.sum_comm
        rw [hswap2]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun x _ ↦ by ring
      have hint_term : ∀ (α : Fin N) (k : Fin M),
          Integrable (fun v : Fin d → ℝ ↦
            (∑ i : Fin M, (basisMassMatrix φ)⁻¹ i k *
              (φ i v * (1 + Real.log (projectedDist φ w V v)))) •
                (w α • (fderiv ℝ (φ k) (V α)).comp
                  (ContinuousLinearMap.proj
                    (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin d → ℝ) α))) := by
        intro α k
        let T : (Fin N → Fin d → ℝ) →L[ℝ] ℝ :=
          w α • (fderiv ℝ (φ k) (V α)).comp
            (ContinuousLinearMap.proj
              (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin d → ℝ) α)
        exact (integrable_finsetSum _ fun i _ ↦
          (integrable_basis_mul_one_add_log w V hφ_cont hφ_supp hφ_nonneg hf_pos i).const_mul
            _).smul_const T
      simp_rw [h_expand]
      rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun k _ ↦ hint_term α k]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hint_term α k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_smul_const, smul_smul]; congr 1
      rw [integral_finsetSum _ fun i _ ↦
        (integrable_basis_mul_one_add_log w V hφ_cont hφ_supp hφ_nonneg hf_pos i).const_mul _]
      simp_rw [integral_const_mul, entropyDualCoeff_apply, Finset.mul_sum]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simpa only [discreteEntropy_def, hint_id] using hint_deriv
  · have hne : IsEmpty (Fin M) := ⟨fun k ↦ hM ⟨k, Finset.mem_univ k⟩⟩
    have hE0 : (fun V' : Fin N → Fin d → ℝ ↦ discreteEntropy φ w V') = fun _ ↦ 0 :=
      funext fun V' ↦ by simp [discreteEntropy_def, projectedDist_apply]
    have hD0 : (-∑ α : Fin N, ∑ k : Fin M,
        (w α * entropyDualCoeff φ w V k) •
          (fderiv ℝ (φ k) (V α)).comp
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin d → ℝ) α)) = 0 := by
      simp
    rw [hE0, hD0]; exact hasFDerivAt_const 0 V

/-- Fréchet derivative of `u ↦ discreteEntropy φ w (Function.update V α u)` at `V α`
(`\eqref{eq:entropy_derivative}`). -/
theorem hasFDerivAt_discreteEntropy_update {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (α : Fin N)
    (hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i))
    (hφ_supp : ∀ i, HasCompactSupport (φ i))
    (hφ_nonneg : ∀ i v, 0 ≤ φ i v)
    (hf_pos : ∀ i, 0 < projectedBasisCoeff φ w V i) :
    HasFDerivAt (fun u : Fin d → ℝ ↦ discreteEntropy φ w (Function.update V α u))
      (-∑ k : Fin M, (w α * entropyDualCoeff φ w V k) • fderiv ℝ (φ k) (V α)) (V α) := by
  have hS : HasFDerivAt (fun V' : Fin N → Fin d → ℝ ↦ discreteEntropy φ w V')
      (-∑ γ : Fin N, ∑ k : Fin M,
        (w γ * entropyDualCoeff φ w V k) •
          (fderiv ℝ (φ k) (V γ)).comp (ContinuousLinearMap.proj γ))
      (Function.update V α (V α)) := by
    rw [Function.update_eq_self]
    exact hasFDerivAt_discreteEntropy w V hφ_c1 hφ_supp hφ_nonneg hf_pos
  have hcomp := hS.comp (V α) (hasFDerivAt_update (𝕜 := ℝ) (i := α) V (V α))
  have heq : ((-∑ γ : Fin N, ∑ k : Fin M,
        (w γ * entropyDualCoeff φ w V k) •
          (fderiv ℝ (φ k) (V γ)).comp (ContinuousLinearMap.proj γ)).comp
      (ContinuousLinearMap.pi (Pi.single α (ContinuousLinearMap.id ℝ (Fin d → ℝ))))) =
      -∑ k : Fin M, (w α * entropyDualCoeff φ w V k) • fderiv ℝ (φ k) (V α) := by
    ext u
    simp only [neg_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_pi', Pi.single_apply, smul_eq_mul]
    congr 1
    have hsum : (∑ x : Fin N, ∑ k : Fin M,
        w x * entropyDualCoeff φ w V k *
          (fderiv ℝ (φ k) (V x))
            ((if x = α then ContinuousLinearMap.id ℝ (Fin d → ℝ) else 0) u)) =
        ∑ x : Fin N, if x = α then
          ∑ k : Fin M, w α * entropyDualCoeff φ w V k * (fderiv ℝ (φ k) (V α)) u else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x = α
      · subst hx; simp
      · simp [hx]
    rw [hsum, Finset.sum_ite_eq']
    simp
  simpa only [Function.comp_def, heq] using hcomp

/-- Gradient of `discreteEntropy` w.r.t. the `α`-th particle velocity:
`\partial S_h / \partial v_\alpha = -\sum_k w_\alpha \mathbb{L}_k \nabla \varphi_k(v_\alpha)`
(`\eqref{eq:entropy_derivative}`). -/
theorem grad_discreteEntropy_update {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (α : Fin N)
    (hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i))
    (hφ_supp : ∀ i, HasCompactSupport (φ i))
    (hφ_nonneg : ∀ i v, 0 ≤ φ i v)
    (hf_pos : ∀ i, 0 < projectedBasisCoeff φ w V i) :
    grad (fun u : Fin d → ℝ ↦ discreteEntropy φ w (Function.update V α u)) (V α) =
      -∑ k : Fin M, (w α * entropyDualCoeff φ w V k) • grad (φ k) (V α) := by
  have hf := (hasFDerivAt_discreteEntropy_update w V α hφ_c1 hφ_supp hφ_nonneg hf_pos).fderiv
  ext m
  rw [grad_apply, partialDeriv_apply, hf]
  simp [Finset.sum_apply, grad_apply, partialDeriv_apply]

end DiscreteEntropy

end Papers.arxiv_2404_18432
