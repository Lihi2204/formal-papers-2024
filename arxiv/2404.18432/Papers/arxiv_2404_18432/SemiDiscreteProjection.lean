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
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Basis Projection, Discrete Bracket, and Discrete Entropy for Particle Landau

Formalization of Section 3, Subsections 3.1–3.3 of S. Jeyakumar,
M. Kraus, M. J. Hole, and D. Pfefferlé, *Structure-preserving particle methods for the Landau
collision operator using the metriplectic framework*, `arXiv:2404.18432v1`.

## Main declarations

- **Basis projection (Subsection 3.1)**: `basisMassMatrix`, `basisMassMatrix_transpose`,
  `basisMassMatrix_posSemidef`, `projectedBasisCoeff`, `projectedDist`, `weakL2Projection_eq`,
  `hasFDerivAt_projectedBasisCoeff_update`, `grad_projectedBasisCoeff_update`,
  `grad_projectedBasisCoeff_update_filter_tsupport`.
- **Discrete Landau bracket (Subsection 3.2)**: `discreteLandauBracket`,
  `discreteLandauBracket_symm`, `discreteLandauBracket_self_nonneg`,
  `discreteLandauBilinearForm`, `collisionlessVelDomain`, `CollisionlessSmoothObservable`,
  `particleGrad`, `discreteLandauBracketSystem`, `discreteLandauBracket_const_eq_zero`,
  `discreteLandauBracket_vel_eq_zero`.
- **Discrete entropy & gradient (Subsection 3.3)**: `discreteEntropy`, `entropyDualCoeff`,
  `hasFDerivAt_discreteEntropy`, `hasFDerivAt_discreteEntropy_update`,
  `grad_discreteEntropy_update`.

## Source correspondence

- `body.tex`:
  - Subsection 3.1 (Eqs. 23–26, lines 144–178):
    `basisMassMatrix`, `projectedBasisCoeff`, `projectedDist`, `weakL2Projection_eq`,
    `projectedBasisCoeff_eq_sum_filter_support`, `grad_projectedBasisCoeff_update`.
  - Subsection 3.2 (Eq. 32, lines 180–220):
    `discreteLandauBracket`, `discreteLandauBracket_symm`, `discreteLandauBracket_self_nonneg`,
    `discreteLandauBracketSystem`.
  - Subsection 3.3 (Eqs. 33–37, lines 221–252):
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
`f_i = \sum_k \mathbb{M}^{-1}_{ik} \sum_\alpha w_\alpha \varphi_k(v_\alpha)` (Eq. 25). -/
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
in Eq. (25). -/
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

/-- Projected distribution function `f_s(v) = \sum_i \varphi_i(v) f_i` (Eq. 23). -/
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
(cf. Eq. 26). -/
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
(Eq. 26). -/
theorem grad_projectedBasisCoeff_update {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (β : Fin N) (i : Fin M) (hφ : ∀ k, DifferentiableAt ℝ (φ k) (V β)) :
    grad (fun u : Fin d → ℝ ↦ projectedBasisCoeff φ w (Function.update V β u) i) (V β) =
      ∑ k : Fin M, ((basisMassMatrix φ)⁻¹ i k * w β) • grad (φ k) (V β) := by
  have hf := (hasFDerivAt_projectedBasisCoeff_update w V β i hφ).fderiv
  ext m
  rw [grad_apply, partialDeriv_apply, hf]
  simp [Finset.sum_apply, grad_apply, partialDeriv_apply]

/-- Support-restricted form of Eq. (26) over `k` with `v_\beta ∈ tsupport (φ k)`. -/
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

/-- Semi-discrete Landau metric bracket on particle velocity gradients (Eq. 32). -/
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

/-- Open collisionless velocity domain `{V | ∀ α β, α ≠ β → V α ≠ V β}` where all pairs of
distinct particles have distinct velocities. -/
@[expose] def collisionlessVelDomain (d N : ℕ) : Set (Fin N → Fin d → ℝ) :=
  {V | ∀ α β : Fin N, α ≠ β → V α ≠ V β}

theorem mem_collisionlessVelDomain {d N : ℕ} {V : Fin N → Fin d → ℝ} :
    V ∈ collisionlessVelDomain d N ↔ ∀ α β : Fin N, α ≠ β → V α ≠ V β := Iff.rfl

/-- `collisionlessVelDomain d N` is an open subset of particle velocity space. -/
theorem isOpen_collisionlessVelDomain (d N : ℕ) : IsOpen (collisionlessVelDomain d N) := by
  have heq : collisionlessVelDomain d N =
      ⋂ p : {p : Fin N × Fin N // p.1 ≠ p.2},
        {V : Fin N → Fin d → ℝ | V p.1.1 - V p.1.2 ≠ 0} := by
    ext V
    simp [mem_collisionlessVelDomain, sub_ne_zero]
  rw [heq]
  refine isOpen_iInter_of_finite fun p ↦ ?_
  exact isOpen_ne.preimage ((continuous_apply p.1.1).sub (continuous_apply p.1.2))

/-- Smooth (`C^∞`) observables on the collisionless velocity domain `collisionlessVelDomain d N`. -/
structure CollisionlessSmoothObservable (d N : ℕ) where
  /-- Underlying scalar function on particle velocity space. -/
  toFun : (Fin N → Fin d → ℝ) → ℝ
  /-- `C^∞` smoothness on the open collisionless domain `collisionlessVelDomain d N`. -/
  contDiffOn : ContDiffOn ℝ ∞ toFun (collisionlessVelDomain d N)

instance {d N : ℕ} : FunLike (CollisionlessSmoothObservable d N) (Fin N → Fin d → ℝ) ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem CollisionlessSmoothObservable.ext {d N : ℕ}
    {f g : CollisionlessSmoothObservable d N} (h : ∀ V, f V = g V) : f = g :=
  DFunLike.ext f g h

instance {d N : ℕ} : Zero (CollisionlessSmoothObservable d N) := ⟨⟨0, contDiffOn_const⟩⟩
instance {d N : ℕ} : One (CollisionlessSmoothObservable d N) := ⟨⟨1, contDiffOn_const⟩⟩
instance {d N : ℕ} : Add (CollisionlessSmoothObservable d N) :=
  ⟨fun f g ↦ ⟨fun V ↦ f V + g V, ContDiffOn.add f.contDiffOn g.contDiffOn⟩⟩
instance {d N : ℕ} : Sub (CollisionlessSmoothObservable d N) :=
  ⟨fun f g ↦ ⟨fun V ↦ f V - g V, ContDiffOn.sub f.contDiffOn g.contDiffOn⟩⟩
instance {d N : ℕ} : Neg (CollisionlessSmoothObservable d N) :=
  ⟨fun f ↦ ⟨fun V ↦ -f V, ContDiffOn.neg f.contDiffOn⟩⟩
instance {d N : ℕ} : Mul (CollisionlessSmoothObservable d N) :=
  ⟨fun f g ↦ ⟨fun V ↦ f V * g V, ContDiffOn.mul f.contDiffOn g.contDiffOn⟩⟩
instance {d N : ℕ} : SMul ℝ (CollisionlessSmoothObservable d N) :=
  ⟨fun r f ↦ ⟨fun V ↦ r * f V, ContDiffOn.mul contDiffOn_const f.contDiffOn⟩⟩

@[simp] theorem CollisionlessSmoothObservable.coe_zero {d N : ℕ} :
    ((0 : CollisionlessSmoothObservable d N) : (Fin N → Fin d → ℝ) → ℝ) = 0 := rfl
@[simp] theorem CollisionlessSmoothObservable.coe_one {d N : ℕ} :
    ((1 : CollisionlessSmoothObservable d N) : (Fin N → Fin d → ℝ) → ℝ) = 1 := rfl
@[simp] theorem CollisionlessSmoothObservable.coe_add {d N : ℕ}
    (f g : CollisionlessSmoothObservable d N) :
    ((f + g : CollisionlessSmoothObservable d N) : (Fin N → Fin d → ℝ) → ℝ) =
      fun V ↦ f V + g V := rfl
@[simp] theorem CollisionlessSmoothObservable.coe_sub {d N : ℕ}
    (f g : CollisionlessSmoothObservable d N) :
    ((f - g : CollisionlessSmoothObservable d N) : (Fin N → Fin d → ℝ) → ℝ) =
      fun V ↦ f V - g V := rfl
@[simp] theorem CollisionlessSmoothObservable.coe_neg {d N : ℕ}
    (f : CollisionlessSmoothObservable d N) :
    ((-f : CollisionlessSmoothObservable d N) : (Fin N → Fin d → ℝ) → ℝ) =
      fun V ↦ -f V := rfl
@[simp] theorem CollisionlessSmoothObservable.coe_mul {d N : ℕ}
    (f g : CollisionlessSmoothObservable d N) :
    ((f * g : CollisionlessSmoothObservable d N) : (Fin N → Fin d → ℝ) → ℝ) =
      fun V ↦ f V * g V := rfl
@[simp] theorem CollisionlessSmoothObservable.coe_smul {d N : ℕ}
    (r : ℝ) (f : CollisionlessSmoothObservable d N) :
    ((r • f : CollisionlessSmoothObservable d N) : (Fin N → Fin d → ℝ) → ℝ) =
      fun V ↦ r * f V := rfl
@[simp] theorem CollisionlessSmoothObservable.coe_mk {d N : ℕ}
    (f : (Fin N → Fin d → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f (collisionlessVelDomain d N)) :
    ((⟨f, hf⟩ : CollisionlessSmoothObservable d N) : (Fin N → Fin d → ℝ) → ℝ) = f := rfl

instance {d N : ℕ} : CommRing (CollisionlessSmoothObservable d N) where
  add_assoc a b c := by ext V; simp [add_assoc]
  zero_add a := by ext V; simp
  add_zero a := by ext V; simp
  nsmul := nsmulRec
  add_comm a b := by ext V; simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by ext V; simp
  mul_assoc a b c := by ext V; simp [mul_assoc]
  one_mul a := by ext V; simp
  mul_one a := by ext V; simp
  left_distrib a b c := by ext V; simp [mul_add]
  right_distrib a b c := by ext V; simp [add_mul]
  zero_mul a := by ext V; simp
  mul_zero a := by ext V; simp
  npow := npowRec
  mul_comm a b := by ext V; simp [mul_comm]

instance {d N : ℕ} : Algebra ℝ (CollisionlessSmoothObservable d N) where
  algebraMap :=
    { toFun r := ⟨fun _ ↦ r, contDiffOn_const⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  commutes' _ _ := by ext V; simp [mul_comm]
  smul_def' _ _ := rfl

instance {d N : ℕ} : PartialOrder (CollisionlessSmoothObservable d N) :=
  PartialOrder.lift
    (fun f : CollisionlessSmoothObservable d N ↦ (f : (Fin N → Fin d → ℝ) → ℝ))
    DFunLike.coe_injective

instance {d N : ℕ} : IsOrderedAddMonoid (CollisionlessSmoothObservable d N) where
  add_le_add_left _ _ h c V := add_le_add_left (h V) (c V)

/-- Particle velocity gradient `(\partial A / \partial v_\alpha)_{\alpha}` of a scalar function
`A : (Fin N → Fin d → ℝ) → ℝ`. -/
@[expose] noncomputable def particleGrad {d N : ℕ} (A : (Fin N → Fin d → ℝ) → ℝ)
    (V : Fin N → Fin d → ℝ) (α : Fin N) : Fin d → ℝ :=
  grad (fun u : Fin d → ℝ ↦ A (Function.update V α u)) (V α)

theorem particleGrad_apply {d N : ℕ} (A : (Fin N → Fin d → ℝ) → ℝ)
    (V : Fin N → Fin d → ℝ) (α : Fin N) (m : Fin d) :
    particleGrad A V α m = fderiv ℝ (fun u : Fin d → ℝ ↦ A (Function.update V α u)) (V α)
      (Pi.single m (1 : ℝ)) := rfl

private lemma particleGrad_eq_fderiv {d N : ℕ} {A : (Fin N → Fin d → ℝ) → ℝ}
    {V : Fin N → Fin d → ℝ} (hA : DifferentiableAt ℝ A V) (α : Fin N) (m : Fin d) :
    particleGrad A V α m = fderiv ℝ A V (Pi.single α (Pi.single m (1 : ℝ))) := by
  let ins : (Fin d → ℝ) →L[ℝ] (Fin N → Fin d → ℝ) :=
    ContinuousLinearMap.pi
      (Pi.single (M := fun _ : Fin N ↦ (Fin d → ℝ) →L[ℝ] Fin d → ℝ) α
        (ContinuousLinearMap.id ℝ (Fin d → ℝ)))
  have hupd : HasFDerivAt (fun u : Fin d → ℝ ↦ Function.update V α u) ins (V α) :=
    hasFDerivAt_update (𝕜 := ℝ) V (V α)
  have hcomp : HasFDerivAt (fun u : Fin d → ℝ ↦ A (Function.update V α u))
      ((fderiv ℝ A V).comp ins) (V α) := by
    have hA' : HasFDerivAt A (fderiv ℝ A V) (Function.update V α (V α)) := by
      simpa only [Function.update_eq_self] using hA.hasFDerivAt
    exact hA'.comp (V α) hupd
  rw [particleGrad_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  ext β j
  simp only [ins, ContinuousLinearMap.coe_pi', Pi.single_apply]
  by_cases hβ : β = α
  · subst hβ; simp
  · simp [hβ]

private lemma differentiableAt_of_collisionless {d N : ℕ}
    (A : CollisionlessSmoothObservable d N) {V : Fin N → Fin d → ℝ}
    (hV : V ∈ collisionlessVelDomain d N) :
    DifferentiableAt ℝ (A : (Fin N → Fin d → ℝ) → ℝ) V :=
  (A.contDiffOn.differentiableOn (by simp) V hV).differentiableAt
    ((isOpen_collisionlessVelDomain d N).mem_nhds hV)

private lemma particleGrad_add {d N : ℕ} (A B : CollisionlessSmoothObservable d N)
    {V : Fin N → Fin d → ℝ} (hV : V ∈ collisionlessVelDomain d N) :
    particleGrad (fun V' ↦ A V' + B V') V = particleGrad A V + particleGrad B V := by
  have hA := differentiableAt_of_collisionless A hV
  have hB := differentiableAt_of_collisionless B hV
  have hAB : DifferentiableAt ℝ (fun V' ↦ A V' + B V') V := hA.add hB
  have hf : fderiv ℝ (fun V' ↦ A V' + B V') V = fderiv ℝ A V + fderiv ℝ B V :=
    (hA.hasFDerivAt.add hB.hasFDerivAt).fderiv
  ext α m
  rw [particleGrad_eq_fderiv hAB, Pi.add_apply, Pi.add_apply,
    particleGrad_eq_fderiv hA, particleGrad_eq_fderiv hB, hf, add_apply]

private lemma particleGrad_const_smul {d N : ℕ} (r : ℝ) (A : CollisionlessSmoothObservable d N)
    {V : Fin N → Fin d → ℝ} (hV : V ∈ collisionlessVelDomain d N) :
    particleGrad (fun V' ↦ r * A V') V = r • particleGrad A V := by
  have hA := differentiableAt_of_collisionless A hV
  have hrA : DifferentiableAt ℝ (fun V' ↦ r * A V') V := hA.const_mul r
  have hf : fderiv ℝ (fun V' ↦ r * A V') V = r • fderiv ℝ A V :=
    (hA.hasFDerivAt.const_mul r).fderiv
  ext α m
  rw [particleGrad_eq_fderiv hrA, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    particleGrad_eq_fderiv hA, hf, smul_apply, smul_eq_mul]

private lemma particleGrad_mul {d N : ℕ} (A B : CollisionlessSmoothObservable d N)
    {V : Fin N → Fin d → ℝ} (hV : V ∈ collisionlessVelDomain d N) :
    particleGrad (fun V' ↦ A V' * B V') V =
      A V • particleGrad B V + B V • particleGrad A V := by
  have hA := differentiableAt_of_collisionless A hV
  have hB := differentiableAt_of_collisionless B hV
  have hAB : DifferentiableAt ℝ (fun V' ↦ A V' * B V') V := hA.mul hB
  have hf : fderiv ℝ (fun V' ↦ A V' * B V') V =
      A V • fderiv ℝ B V + B V • fderiv ℝ A V :=
    (hA.hasFDerivAt.mul hB.hasFDerivAt).fderiv
  ext α m
  rw [particleGrad_eq_fderiv hAB, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    particleGrad_eq_fderiv hA, particleGrad_eq_fderiv hB, hf, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

private lemma contDiffOn_particleGrad {d N : ℕ} (A : CollisionlessSmoothObservable d N)
    (α : Fin N) (m : Fin d) :
    ContDiffOn ℝ ∞ (fun V ↦ particleGrad A V α m) (collisionlessVelDomain d N) := by
  have hU := isOpen_collisionlessVelDomain d N
  have hf' : ContDiffOn ℝ ∞ (fderivWithin ℝ (A : (Fin N → Fin d → ℝ) → ℝ)
      (collisionlessVelDomain d N)) (collisionlessVelDomain d N) :=
    A.contDiffOn.fderivWithin hU.uniqueDiffOn le_rfl
  let ev : ((Fin N → Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single α (Pi.single m (1 : ℝ)))
  have hev : ContDiffOn ℝ ∞
      (fun V ↦ fderivWithin ℝ (A : (Fin N → Fin d → ℝ) → ℝ)
        (collisionlessVelDomain d N) V (Pi.single α (Pi.single m (1 : ℝ))))
      (collisionlessVelDomain d N) :=
    ev.contDiff.comp_contDiffOn hf'
  refine hev.congr fun V hV ↦ ?_
  rw [particleGrad_eq_fderiv (differentiableAt_of_collisionless A hV),
    fderivWithin_of_isOpen hU hV]

private lemma contDiffOn_landauTensor_pair {d N : ℕ} (α β : Fin N) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun V : Fin N → Fin d → ℝ ↦ landauTensor (V α - V β) i j)
      (collisionlessVelDomain d N) := by
  by_cases hαβ : α = β
  · subst hαβ
    have hzero : (fun V : Fin N → Fin d → ℝ ↦ landauTensor (V α - V α) i j) = 0 := by
      ext V; simp
    rw [hzero]
    exact contDiffOn_const
  · let diff : (Fin N → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin d → ℝ) α -
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin d → ℝ) β
    let n2 : (Fin N → Fin d → ℝ) → ℝ := fun V ↦ dotProduct (V α - V β) (V α - V β)
    have hn2_cd : ContDiff ℝ ∞ n2 := by
      have hsum : n2 = fun V ↦ ∑ k : Fin d, (V α k - V β k) * (V α k - V β k) := rfl
      rw [hsum]
      refine ContDiff.sum fun k _ ↦ ?_
      have hk : ContDiff ℝ ∞ (fun V : Fin N → Fin d → ℝ ↦ V α k - V β k) :=
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).comp
          diff).contDiff
      exact hk.mul hk
    have hn2_ne : ∀ V ∈ collisionlessVelDomain d N, n2 V ≠ 0 := fun V hV h0 ↦ by
      have hne : V α - V β ≠ 0 := sub_ne_zero.mpr (hV α β hαβ)
      have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin d)), 0 ≤ (V α k - V β k) ^ 2 :=
        fun k _ ↦ sq_nonneg _
      have hsum0 : (∑ k : Fin d, (V α k - V β k) ^ 2) = 0 := by
        simpa [n2, dotProduct, sq] using h0
      have hcomp : ∀ k : Fin d, V α k - V β k = 0 := fun k ↦
        sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 k (Finset.mem_univ k))
      exact hne (funext hcomp)
    have hsqrt_cd : ContDiffOn ℝ ∞ (fun V ↦ Real.sqrt (n2 V)) (collisionlessVelDomain d N) :=
      hn2_cd.contDiffOn.sqrt hn2_ne
    have hsqrt_ne : ∀ V ∈ collisionlessVelDomain d N, Real.sqrt (n2 V) ^ 3 ≠ 0 := fun V hV ↦
      pow_ne_zero 3 (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne
        (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _) (Ne.symm (hn2_ne V hV))))
    have hpref : ContDiffOn ℝ ∞ (fun V ↦ 1 / Real.sqrt (n2 V) ^ 3)
        (collisionlessVelDomain d N) :=
      contDiffOn_const.div (hsqrt_cd.pow 3) hsqrt_ne
    have hwi : ContDiff ℝ ∞ (fun V : Fin N → Fin d → ℝ ↦ V α i - V β i) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) i).comp diff).contDiff
    have hwj : ContDiff ℝ ∞ (fun V : Fin N → Fin d → ℝ ↦ V α j - V β j) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j).comp diff).contDiff
    have hratio : ContDiffOn ℝ ∞
        (fun V ↦ (V α i - V β i) * (V α j - V β j) / n2 V) (collisionlessVelDomain d N) :=
      (hwi.mul hwj).contDiffOn.div hn2_cd.contDiffOn hn2_ne
    simpa only [landauTensor_apply, Pi.sub_apply, n2] using
      hpref.mul (contDiffOn_const.sub hratio)

private noncomputable def discreteLandauMetricVal {d N : ℕ} (w : Fin N → ℝ)
    (A B : CollisionlessSmoothObservable d N) (V : Fin N → Fin d → ℝ) : ℝ := by
  classical
  exact if V ∈ collisionlessVelDomain d N then
    discreteLandauBracket w V (particleGrad A V) (particleGrad B V) else 0

private lemma discreteLandauMetricVal_of_mem {d N : ℕ} (w : Fin N → ℝ)
    (A B : CollisionlessSmoothObservable d N) {V : Fin N → Fin d → ℝ}
    (hV : V ∈ collisionlessVelDomain d N) :
    discreteLandauMetricVal w A B V =
      discreteLandauBracket w V (particleGrad A V) (particleGrad B V) := by
  classical
  simp [discreteLandauMetricVal, hV]

private lemma discreteLandauMetricVal_of_not_mem {d N : ℕ} (w : Fin N → ℝ)
    (A B : CollisionlessSmoothObservable d N) {V : Fin N → Fin d → ℝ}
    (hV : V ∉ collisionlessVelDomain d N) :
    discreteLandauMetricVal w A B V = 0 := by
  classical
  simp [discreteLandauMetricVal, hV]

private lemma contDiffOn_discreteLandauBracket {d N : ℕ} (w : Fin N → ℝ)
    (A B : CollisionlessSmoothObservable d N) :
    ContDiffOn ℝ ∞ (discreteLandauMetricVal w A B) (collisionlessVelDomain d N) := by
  have heq : ContDiffOn ℝ ∞
      (fun V ↦ discreteLandauBracket w V (particleGrad A V) (particleGrad B V))
      (collisionlessVelDomain d N) := by
    simp only [discreteLandauBracket_apply]
    refine contDiffOn_const.mul (ContDiffOn.sum fun α _ ↦ ContDiffOn.sum fun β _ ↦ ?_)
    refine contDiffOn_const.mul ?_
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine ContDiffOn.sum fun i _ ↦ ContDiffOn.mul ?_ (ContDiffOn.sum fun j _ ↦ ?_)
    · exact (contDiffOn_const.mul (contDiffOn_particleGrad A α i)).sub
        (contDiffOn_const.mul (contDiffOn_particleGrad A β i))
    · exact (contDiffOn_landauTensor_pair α β i j).mul
        ((contDiffOn_const.mul (contDiffOn_particleGrad B α j)).sub
          (contDiffOn_const.mul (contDiffOn_particleGrad B β j)))
  exact heq.congr fun V hV ↦ discreteLandauMetricVal_of_mem w A B hV

/-- Bundling `discreteLandauBracket` as a genuine `MetriplecticBracketSystem` on the smooth
collisionless particle-velocity observable algebra `CollisionlessSmoothObservable d N`, with
zero Poisson bracket and the discrete Landau metric bracket `(A, B)_h` (Eq. 32). -/
noncomputable def discreteLandauBracketSystem {d N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ α, 0 ≤ w α) :
    MetriplecticBracketSystem ℝ (CollisionlessSmoothObservable d N) where
  poisson := 0
  metric :=
    LinearMap.mk₂ ℝ
      (fun A B : CollisionlessSmoothObservable d N ↦
        ⟨discreteLandauMetricVal w A B, contDiffOn_discreteLandauBracket w A B⟩)
      (fun A₁ A₂ B ↦ by
        ext V
        simp only [CollisionlessSmoothObservable.coe_add, CollisionlessSmoothObservable.coe_mk]
        by_cases hV : V ∈ collisionlessVelDomain d N
        · simp only [discreteLandauMetricVal_of_mem w _ _ hV]
          change discreteLandauBracket w V (particleGrad (fun V' ↦ A₁ V' + A₂ V') V)
              (particleGrad B V) =
            discreteLandauBracket w V (particleGrad A₁ V) (particleGrad B V) +
              discreteLandauBracket w V (particleGrad A₂ V) (particleGrad B V)
          rw [particleGrad_add A₁ A₂ hV, discreteLandauBracket_add_left]
        · simp [discreteLandauMetricVal_of_not_mem w _ _ hV])
      (fun r A B ↦ by
        ext V
        simp only [CollisionlessSmoothObservable.coe_smul, CollisionlessSmoothObservable.coe_mk]
        by_cases hV : V ∈ collisionlessVelDomain d N
        · simp only [discreteLandauMetricVal_of_mem w _ _ hV]
          change discreteLandauBracket w V (particleGrad (fun V' ↦ r * A V') V)
              (particleGrad B V) =
            r * discreteLandauBracket w V (particleGrad A V) (particleGrad B V)
          rw [particleGrad_const_smul r A hV, discreteLandauBracket_smul_left]
        · simp [discreteLandauMetricVal_of_not_mem w _ _ hV])
      (fun A B₁ B₂ ↦ by
        ext V
        simp only [CollisionlessSmoothObservable.coe_add, CollisionlessSmoothObservable.coe_mk]
        by_cases hV : V ∈ collisionlessVelDomain d N
        · simp only [discreteLandauMetricVal_of_mem w _ _ hV]
          change discreteLandauBracket w V (particleGrad A V)
              (particleGrad (fun V' ↦ B₁ V' + B₂ V') V) =
            discreteLandauBracket w V (particleGrad A V) (particleGrad B₁ V) +
              discreteLandauBracket w V (particleGrad A V) (particleGrad B₂ V)
          rw [particleGrad_add B₁ B₂ hV, discreteLandauBracket_symm, discreteLandauBracket_add_left,
            discreteLandauBracket_symm w V (particleGrad B₁ V),
            discreteLandauBracket_symm w V (particleGrad B₂ V)]
        · simp [discreteLandauMetricVal_of_not_mem w _ _ hV])
      (fun r A B ↦ by
        ext V
        simp only [CollisionlessSmoothObservable.coe_smul, CollisionlessSmoothObservable.coe_mk]
        by_cases hV : V ∈ collisionlessVelDomain d N
        · simp only [discreteLandauMetricVal_of_mem w _ _ hV]
          change discreteLandauBracket w V (particleGrad A V)
              (particleGrad (fun V' ↦ r * B V') V) =
            r * discreteLandauBracket w V (particleGrad A V) (particleGrad B V)
          rw [particleGrad_const_smul r B hV, discreteLandauBracket_symm,
            discreteLandauBracket_smul_left, discreteLandauBracket_symm w V (particleGrad B V)]
        · simp [discreteLandauMetricVal_of_not_mem w _ _ hV])
  poisson_antisymm _ _ := by simp
  poisson_jacobi _ _ _ := by simp
  poisson_leibniz _ _ _ := by simp
  metric_symm A B := by
    ext V
    change discreteLandauMetricVal w A B V = discreteLandauMetricVal w B A V
    by_cases hV : V ∈ collisionlessVelDomain d N
    · simp only [discreteLandauMetricVal_of_mem w _ _ hV]
      exact discreteLandauBracket_symm w V (particleGrad A V) (particleGrad B V)
    · simp [discreteLandauMetricVal_of_not_mem w _ _ hV]
  metric_self_nonneg A V := by
    change 0 ≤ discreteLandauMetricVal w A A V
    by_cases hV : V ∈ collisionlessVelDomain d N
    · rw [discreteLandauMetricVal_of_mem w A A hV]
      exact discreteLandauBracket_self_nonneg hw V (particleGrad A V)
    · rw [discreteLandauMetricVal_of_not_mem w A A hV]
  metric_leibniz A B C := by
    ext V
    change discreteLandauMetricVal w (A * B) C V =
      A V * discreteLandauMetricVal w B C V + B V * discreteLandauMetricVal w A C V
    by_cases hV : V ∈ collisionlessVelDomain d N
    · simp only [discreteLandauMetricVal_of_mem w _ _ hV]
      change discreteLandauBracket w V (particleGrad (fun V' ↦ A V' * B V') V)
          (particleGrad C V) =
        A V * discreteLandauBracket w V (particleGrad B V) (particleGrad C V) +
          B V * discreteLandauBracket w V (particleGrad A V) (particleGrad C V)
      rw [particleGrad_mul A B hV, discreteLandauBracket_add_left,
        discreteLandauBracket_smul_left, discreteLandauBracket_smul_left]
    · simp [discreteLandauMetricVal_of_not_mem w _ _ hV]

theorem discreteLandauBracketSystem_metric_apply {d N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ α, 0 ≤ w α) (A B : CollisionlessSmoothObservable d N)
    {V : Fin N → Fin d → ℝ} (hV : V ∈ collisionlessVelDomain d N) :
    (discreteLandauBracketSystem hw).metric A B V =
      discreteLandauBracket w V (particleGrad A V) (particleGrad B V) := by
  change discreteLandauMetricVal w A B V = _
  exact discreteLandauMetricVal_of_mem w A B hV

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

/-- Discrete entropy functional `S_h = -\int f_s(v) \log f_s(v)\,dv` (Eq. 33). -/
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
`\mathbb{L}_k = \sum_i \mathbb{M}^{-1}_{ik} \int \varphi_i(v) (1 + \log f_s(v))\,dv` (Eq. 36). -/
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
`V : Fin N → Fin d → ℝ` (Eq. 37). -/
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

/-- Fréchet derivative of `u ↦ discreteEntropy φ w (Function.update V α u)` at `V α` (Eq. 37). -/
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
(Eq. 37). -/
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

attribute [nolint defsWithUnderscore]
  partialDeriv
  grad
  basisMassMatrix
  projectedBasisCoeff
  projectedDist
  discreteLandauBracket
  discreteLandauBilinearForm
  collisionlessVelDomain
  CollisionlessSmoothObservable.toFun
  instFunLikeCollisionlessSmoothObservableForallFinForallReal
  instZeroCollisionlessSmoothObservable
  instOneCollisionlessSmoothObservable
  instAddCollisionlessSmoothObservable
  instSubCollisionlessSmoothObservable
  instNegCollisionlessSmoothObservable
  instMulCollisionlessSmoothObservable
  instSMulRealCollisionlessSmoothObservable
  instCommRingCollisionlessSmoothObservable
  instAlgebraRealCollisionlessSmoothObservable
  instPartialOrderCollisionlessSmoothObservable
  particleGrad
  discreteLandauBracketSystem
  discreteEntropy
  entropyDualCoeff

end Papers.arxiv_2404_18432
