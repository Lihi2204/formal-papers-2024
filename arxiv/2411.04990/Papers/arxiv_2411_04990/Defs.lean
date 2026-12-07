module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v2),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.GreatSubsphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Core Definitions for Causal Attention Particle Dynamics

Foundational mathematical definitions for the continuous-time causal self-attention particle
system on the unit sphere $\mathbb{S}^{d-1}$, its two-dimensional polar-coordinate reduction,
its interaction potential, Rényi parking centers, top-spectral subspaces, and the open
conjectures of Karagodin, Polyanskiy, and Rigollet (`arXiv:2411.04990v2`).

## Main declarations

- `Papers.«arxiv-2411.04990».tangentProj`: orthogonal tangent projection
  $\mathbf{P}_x(y) = y - (\langle x, y \rangle / \|x\|^2) x$ onto $x^\perp$.
- `Papers.«arxiv-2411.04990».matrixToCLM`: canonical continuous linear operator on
  `EuclideanSpace ℝ (Fin d)` associated to a real square matrix.
- `Papers.«arxiv-2411.04990».selfAttentionZ`,
  `Papers.«arxiv-2411.04990».selfAttentionField`: full self-attention normalizing factor and
  vector field (`Eq. (SA)`).
- `Papers.«arxiv-2411.04990».causalAttentionZ`,
  `Papers.«arxiv-2411.04990».causalAttentionField`,
  `Papers.«arxiv-2411.04990».IsCausalAttentionSolution`: causally masked normalizing factor,
  vector field, and spherical ODE solution predicate (`Eq. (CSA)`).
- `Papers.«arxiv-2411.04990».interactionH`, `Papers.«arxiv-2411.04990».interactionG`,
  `Papers.«arxiv-2411.04990».causalAttention2DZ`,
  `Papers.«arxiv-2411.04990».causalAttention2DField`: 2D interaction potential $h(x)$
  (`Eq. (IntPot)`), derivative $g(x) = h'(x)$, and polar causal attention
  (`Eq. (CSA-2d)`).
- `Papers.«arxiv-2411.04990».IsRenyiCenterSubseq`,
  `Papers.«arxiv-2411.04990».IsStrongRenyiCenterSubseq`: Rényi and strong Rényi center
  subsequences on $\mathbb{S}^{d-1}$.
- `Papers.«arxiv-2411.04990».topEigenRealPart`,
  `Papers.«arxiv-2411.04990».topRealPartSubspace`,
  `Papers.«arxiv-2411.04990».maxTopJordanBlockSize`,
  `Papers.«arxiv-2411.04990».topJordanBlockSubspace`: spectral subspaces $L' \supseteq L$ of
  $V$.
- `Papers.«arxiv-2411.04990».ConjectureSingleTopEigenvalueClustering`,
  `Papers.«arxiv-2411.04990».ConjectureMultiTopEigenvalueClustering`: open conjectures from Section
  4 encoded as `Prop` predicates.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2411.04990v2`):
- `Eq. (SA)` (Section 2, line 285): `selfAttentionZ`, `selfAttentionField`.
- `Eq. (CSA)` (Section 2, line 300): `causalAttentionZ`, `causalAttentionField`.
- Section 3 (line 393): `topEigenRealPart`, `topRealPartSubspace`,
  `maxTopJordanBlockSize`, `topJordanBlockSubspace`.
- `Conjecture 1` (Section 4, line 454): `ConjectureSingleTopEigenvalueClustering`.
- `Conjecture 2` (Section 4, line 463): `ConjectureMultiTopEigenvalueClustering`.
- `Eq. (CSA-2d)` & `Eq. (IntPot)` (Section 5, lines 575–583): `interactionH`,
  `interactionG`, `causalAttention2DZ`, `causalAttention2DField`.
- Section 5.1 (lines 596–603): `IsRenyiCenterSubseq`, `IsStrongRenyiCenterSubseq`,
  `IsStrongRenyiCenterSubseq.isRenyiCenterSubseq`.

## Formalization notes

- In `Conjecture 2` (`main_arxiv.tex:463`), the formula
  `y_1 := \mathbf{P}_{L^\perp}(x_1(0))` is aligned with the prose
  ("the normalized $L$-component of $x_1(0)$") via `L.starProjection`.
- Further source discrepancies in theorem statements are tracked in `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2411_04990

open MeasureTheory Metric Real Set Topology
open scoped BigOperators InnerProductSpace Matrix

/-! ### Tangent Space Projection and Matrix Linear Operators -/

section GeometryAndMatrices

/-- Orthogonal projection $\mathbf{P}_x(y) = y - \frac{\langle x, y \rangle}{\|x\|^2} x$ onto
the hyperplane orthogonal to $x$ in a real inner product space. -/
noncomputable def tangentProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : E :=
  y - (⟪x, y⟫_ℝ / ‖x‖ ^ 2) • x

/-- Definitional unfolding of `tangentProj`. -/
theorem tangentProj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : tangentProj x y = y - (⟪x, y⟫_ℝ / ‖x‖ ^ 2) • x := by rfl

/-- Evaluation formula for `tangentProj`. -/
@[grind =]
theorem tangentProj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : tangentProj x y = y - (⟪x, y⟫_ℝ / ‖x‖ ^ 2) • x := by rfl

/-- On unit vectors (`‖x‖ = 1`), `tangentProj x y` reduces to `y - ⟪x, y⟫_ℝ • x`. -/
@[simp]
theorem tangentProj_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : ‖x‖ = 1) (y : E) :
    tangentProj x y = y - ⟪x, y⟫_ℝ • x := by
  simp [tangentProj, hx]

/-- The image `tangentProj x y` is always orthogonal to `x`. -/
@[simp]
theorem inner_tangentProj_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    ⟪tangentProj x y, x⟫_ℝ = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [tangentProj]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [tangentProj, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, real_inner_comm x y]
    field_simp [hnx]
    ring

/-- The projection `tangentProj x` annihilates `x`. -/
@[simp]
theorem tangentProj_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :
    tangentProj x x = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [tangentProj]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp [tangentProj, hnx]

/-- Adding a scalar multiple of `x` to `y` leaves `tangentProj x y` unchanged when `x ≠ 0`. -/
theorem tangentProj_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) (y : E) (c : ℝ) :
    tangentProj x (y + c • x) = tangentProj x y := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [tangentProj, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hdiv : (⟪x, y⟫_ℝ + c * ‖x‖ ^ 2) / ‖x‖ ^ 2 = ⟪x, y⟫_ℝ / ‖x‖ ^ 2 + c := by
    field_simp [hnx]
  rw [hdiv, add_smul]
  abel

/-- Continuous linear map on `EuclideanSpace ℝ (Fin d)` induced by a `d × d` real matrix. -/
noncomputable def matrixToCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

/-- Definitional unfolding of `matrixToCLM`. -/
theorem matrixToCLM_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixToCLM A = (Matrix.toEuclideanLin A).toContinuousLinearMap := by rfl

/-- Applying `matrixToCLM A` agrees with `Matrix.toEuclideanLin A`. -/
@[simp, grind =]
theorem matrixToCLM_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matrixToCLM A v = Matrix.toEuclideanLin A v := by rfl

/-- The identity matrix induces the identity continuous linear map. -/
@[simp]
theorem matrixToCLM_one {d : ℕ} :
    matrixToCLM (1 : Matrix (Fin d) (Fin d) ℝ) = ContinuousLinearMap.id ℝ _ := by
  ext v i
  simp [matrixToCLM, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- `matrixToCLM` sends matrix multiplication to operator composition. -/
@[simp]
theorem matrixToCLM_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matrixToCLM (A * B) = (matrixToCLM A).comp (matrixToCLM B) := by
  ext v
  simp only [matrixToCLM_apply, ContinuousLinearMap.comp_apply,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [Matrix.toLin_mul (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  rfl

end GeometryAndMatrices

/-! ### Full and Causal Self-Attention Dynamics -/

section AttentionSystems

/-- Normalizing denominator $Z_k(x) = \sum_{j=1}^n e^{\beta \langle Q x_k, K x_j \rangle}$ for
full self-attention (`Eq. (SA)`). -/
noncomputable def selfAttentionZ {d n : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) : ℝ :=
  ∑ j : Fin n, Real.exp (β * ⟪matrixToCLM Q (x k), matrixToCLM K (x j)⟫_ℝ)

/-- Definitional unfolding of `selfAttentionZ`. -/
theorem selfAttentionZ_def {d n : ℕ} (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    selfAttentionZ β Q K x k =
      ∑ j : Fin n, Real.exp (β * ⟪matrixToCLM Q (x k), matrixToCLM K (x j)⟫_ℝ) := by rfl

/-- The normalizing denominator `selfAttentionZ` is strictly positive. -/
theorem selfAttentionZ_pos {d n : ℕ} (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    0 < selfAttentionZ β Q K x k :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨k, Finset.mem_univ k⟩

/-- Full self-attention vector field (`Eq. (SA)`). -/
noncomputable def selfAttentionField {d n : ℕ} (β : ℝ)
    (Q K V : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  tangentProj (x k)
    ((selfAttentionZ β Q K x k)⁻¹ •
      ∑ j : Fin n, Real.exp (β * ⟪matrixToCLM Q (x k), matrixToCLM K (x j)⟫_ℝ) •
        matrixToCLM V (x j))

/-- Definitional unfolding of `selfAttentionField`. -/
theorem selfAttentionField_def {d n : ℕ} (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    selfAttentionField β Q K V x k =
      tangentProj (x k)
        ((selfAttentionZ β Q K x k)⁻¹ •
          ∑ j : Fin n, Real.exp (β * ⟪matrixToCLM Q (x k), matrixToCLM K (x j)⟫_ℝ) •
            matrixToCLM V (x j)) := by rfl

/-- Causal normalizing denominator $Z_k(x) = \sum_{j \le k} e^{\beta \langle Q x_k, K x_j \rangle}$
for causal self-attention (`Eq. (CSA)`). -/
noncomputable def causalAttentionZ {d n : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic k, Real.exp (β * ⟪matrixToCLM Q (x k), matrixToCLM K (x j)⟫_ℝ)

/-- Definitional unfolding of `causalAttentionZ`. -/
theorem causalAttentionZ_def {d n : ℕ} (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    causalAttentionZ β Q K x k =
      ∑ j ∈ Finset.Iic k, Real.exp (β * ⟪matrixToCLM Q (x k), matrixToCLM K (x j)⟫_ℝ) := by rfl

/-- The causal normalizing denominator `causalAttentionZ` is strictly positive. -/
theorem causalAttentionZ_pos {d n : ℕ} (β : ℝ) (Q K : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    0 < causalAttentionZ β Q K x k :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨k, Finset.mem_Iic.mpr le_rfl⟩

/-- Causal self-attention vector field (`Eq. (CSA)`). -/
noncomputable def causalAttentionField {d n : ℕ} (β : ℝ)
    (Q K V : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  tangentProj (x k)
    ((causalAttentionZ β Q K x k)⁻¹ •
      ∑ j ∈ Finset.Iic k, Real.exp (β * ⟪matrixToCLM Q (x k), matrixToCLM K (x j)⟫_ℝ) •
        matrixToCLM V (x j))

/-- Definitional unfolding of `causalAttentionField`. -/
theorem causalAttentionField_def {d n : ℕ} (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    causalAttentionField β Q K V x k =
      tangentProj (x k)
        ((causalAttentionZ β Q K x k)⁻¹ •
          ∑ j ∈ Finset.Iic k, Real.exp (β * ⟪matrixToCLM Q (x k), matrixToCLM K (x j)⟫_ℝ) •
            matrixToCLM V (x j)) := by rfl

/-- A trajectory `x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` is a global
solution of the causal attention ODE (`Eq. (CSA)`) if for every time `t` and every particle
`k`, `s ↦ (x s k : EuclideanSpace ℝ (Fin d))` has derivative `causalAttentionField β Q K V` at
`t`. -/
def IsCausalAttentionSolution {d n : ℕ} (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ)
    (x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Prop :=
  ∀ (t : ℝ) (k : Fin n),
    HasDerivAt (fun s : ℝ ↦ (x s k : EuclideanSpace ℝ (Fin d)))
      (causalAttentionField β Q K V (fun i ↦ (x t i : EuclideanSpace ℝ (Fin d))) k) t

/-- Definitional unfolding of `IsCausalAttentionSolution`. -/
theorem isCausalAttentionSolution_def {d n : ℕ} (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ)
    (x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsCausalAttentionSolution β Q K V x =
      ∀ (t : ℝ) (k : Fin n),
        HasDerivAt (fun s : ℝ ↦ (x s k : EuclideanSpace ℝ (Fin d)))
          (causalAttentionField β Q K V (fun i ↦ (x t i : EuclideanSpace ℝ (Fin d))) k) t := by rfl

/-- Characterization of `IsCausalAttentionSolution`. -/
@[simp, grind =]
theorem isCausalAttentionSolution_iff {d n : ℕ} (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ)
    (x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsCausalAttentionSolution β Q K V x ↔
      ∀ (t : ℝ) (k : Fin n),
        HasDerivAt (fun s : ℝ ↦ (x s k : EuclideanSpace ℝ (Fin d)))
          (causalAttentionField β Q K V (fun i ↦ (x t i : EuclideanSpace ℝ (Fin d))) k) t :=
  Iff.rfl

end AttentionSystems

/-! ### 2D Polar Dynamics, Interaction Potential, and Rényi Parking -/

section PolarAndRenyi

/-- The interaction potential $h(x) = e^{\beta (\cos x - 1)} \sin x$ (`Eq. (IntPot)`). -/
noncomputable def interactionH (β x : ℝ) : ℝ :=
  Real.exp (β * (Real.cos x - 1)) * Real.sin x

/-- Definitional unfolding of `interactionH`. -/
theorem interactionH_def (β x : ℝ) :
    interactionH β x = Real.exp (β * (Real.cos x - 1)) * Real.sin x := by rfl

/-- Evaluation formula for `interactionH`. -/
@[simp, grind =]
theorem interactionH_apply (β x : ℝ) :
    interactionH β x = Real.exp (β * (Real.cos x - 1)) * Real.sin x := by rfl

/-- The derivative $g(x) = h'(x)$ of the interaction potential (`Eq. (IntPot)`). -/
noncomputable def interactionG (β x : ℝ) : ℝ :=
  deriv (interactionH β) x

/-- Definitional unfolding of `interactionG`. -/
theorem interactionG_def (β x : ℝ) :
    interactionG β x = deriv (interactionH β) x := by rfl

/-- `interactionH β` is differentiable everywhere with explicit derivative formula. -/
theorem hasDerivAt_interactionH (β x : ℝ) :
    HasDerivAt (interactionH β)
      (Real.exp (β * (Real.cos x - 1)) * (Real.cos x - β * Real.sin x ^ 2)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (β * (Real.cos t - 1)))
      (Real.exp (β * (Real.cos x - 1)) * (β * (-Real.sin x))) x :=
    (Real.hasDerivAt_exp _).comp x (((Real.hasDerivAt_cos x).sub_const 1).const_mul β)
  have hmul := hexp.mul (Real.hasDerivAt_sin x)
  refine hmul.congr_deriv ?_
  ring

/-- Closed-form formula $g(x) = e^{\beta(\cos x - 1)} (\cos x - \beta \sin^2 x)$. -/
@[simp]
theorem interactionG_eq (β x : ℝ) :
    interactionG β x = Real.exp (β * (Real.cos x - 1)) * (Real.cos x - β * Real.sin x ^ 2) :=
  (hasDerivAt_interactionH β x).deriv

/-- Alternative polynomial-in-cosine form of $g(x)$:
$g(x) = e^{\beta(\cos x - 1)} (\beta \cos^2 x + \cos x - \beta)$. -/
theorem interactionG_eq_cos (β x : ℝ) :
    interactionG β x =
      Real.exp (β * (Real.cos x - 1)) * (β * Real.cos x ^ 2 + Real.cos x - β) := by
  rw [interactionG_eq]
  have hsc : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := Real.sin_sq x
  rw [hsc]
  ring

/-- Normalizing denominator $Z_k(\phi) = \sum_{j \le k} e^{\beta(\cos(\phi_k - \phi_j) - 1)}$ in
the 2D polar representation (`Eq. (CSA-2d)`). -/
noncomputable def causalAttention2DZ (β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic k, Real.exp (β * (Real.cos (φ k - φ j) - 1))

/-- Definitional unfolding of `causalAttention2DZ`. -/
theorem causalAttention2DZ_def (β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (k : Fin n) :
    causalAttention2DZ β φ k =
      ∑ j ∈ Finset.Iic k, Real.exp (β * (Real.cos (φ k - φ j) - 1)) := by rfl

/-- The 2D causal normalizing factor satisfies $1 \le Z_k(\phi)$ from the $j = k$ term. -/
theorem one_le_causalAttention2DZ (β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (k : Fin n) :
    1 ≤ causalAttention2DZ β φ k := by
  calc
    (1 : ℝ) = Real.exp (β * (Real.cos (φ k - φ k) - 1)) := by simp
    _ ≤ causalAttention2DZ β φ k := by
      rw [causalAttention2DZ_def]
      exact Finset.single_le_sum (f := fun j ↦ Real.exp (β * (Real.cos (φ k - φ j) - 1)))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_Iic.mpr (le_refl k))

/-- Two-dimensional polar causal self-attention vector field (`Eq. (CSA-2d)`). -/
noncomputable def causalAttention2DField (β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (k : Fin n) : ℝ :=
  (causalAttention2DZ β φ k)⁻¹ * ∑ j ∈ Finset.Iic k, interactionH β (φ j - φ k)

/-- Definitional unfolding of `causalAttention2DField`. -/
theorem causalAttention2DField_def (β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (k : Fin n) :
    causalAttention2DField β φ k =
      (causalAttention2DZ β φ k)⁻¹ * ∑ j ∈ Finset.Iic k, interactionH β (φ j - φ k) := by rfl

/-- A strictly increasing subsequence $s : \mathbb{N} \to \mathbb{N}$ selects **Rényi centers**
for $(x_j)_{j \in \mathbb{N}}$ with separation $\delta > 0$ if
$\textsf{dist}(x_{s_j}, x_{s_i}) > \delta$ for all $i < j$. -/
def IsRenyiCenterSubseq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → Metric.sphere (0 : E) 1) (δ : ℝ) (s : ℕ → ℕ) : Prop :=
  StrictMono s ∧ ∀ i j : ℕ, i < j → δ < Metric.sphericalDist 1 (x (s j)) (x (s i))

/-- Definitional unfolding of `IsRenyiCenterSubseq`. -/
theorem isRenyiCenterSubseq_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → Metric.sphere (0 : E) 1) (δ : ℝ) (s : ℕ → ℕ) :
    IsRenyiCenterSubseq x δ s =
      (StrictMono s ∧ ∀ i j : ℕ, i < j → δ < Metric.sphericalDist 1 (x (s j)) (x (s i))) := by rfl

/-- Characterization of `IsRenyiCenterSubseq`. -/
@[simp, grind =]
theorem isRenyiCenterSubseq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℕ → Metric.sphere (0 : E) 1} {δ : ℝ} {s : ℕ → ℕ} :
    IsRenyiCenterSubseq x δ s ↔
      StrictMono s ∧ ∀ i j : ℕ, i < j → δ < Metric.sphericalDist 1 (x (s j)) (x (s i)) :=
  Iff.rfl

/-- A strictly increasing subsequence $s : \mathbb{N} \to \mathbb{N}$ selects **strong Rényi
centers** for $(x_j)_{j \in \mathbb{N}}$ with separation $\delta > 0$ if
$\textsf{dist}(x_{s_j}, x_i) > \delta$ for all $i < s_j$. -/
def IsStrongRenyiCenterSubseq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → Metric.sphere (0 : E) 1) (δ : ℝ) (s : ℕ → ℕ) : Prop :=
  StrictMono s ∧ ∀ j i : ℕ, i < s j → δ < Metric.sphericalDist 1 (x (s j)) (x i)

/-- Definitional unfolding of `IsStrongRenyiCenterSubseq`. -/
theorem isStrongRenyiCenterSubseq_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → Metric.sphere (0 : E) 1) (δ : ℝ) (s : ℕ → ℕ) :
    IsStrongRenyiCenterSubseq x δ s =
      (StrictMono s ∧ ∀ j i : ℕ, i < s j → δ < Metric.sphericalDist 1 (x (s j)) (x i)) := by rfl

/-- Characterization of `IsStrongRenyiCenterSubseq`. -/
@[simp, grind =]
theorem isStrongRenyiCenterSubseq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℕ → Metric.sphere (0 : E) 1} {δ : ℝ} {s : ℕ → ℕ} :
    IsStrongRenyiCenterSubseq x δ s ↔
      StrictMono s ∧ ∀ j i : ℕ, i < s j → δ < Metric.sphericalDist 1 (x (s j)) (x i) :=
  Iff.rfl

/-- Every strong Rényi center subsequence is in particular a Rényi center subsequence. -/
theorem IsStrongRenyiCenterSubseq.isRenyiCenterSubseq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : ℕ → Metric.sphere (0 : E) 1} {δ : ℝ} {s : ℕ → ℕ}
    (hs : IsStrongRenyiCenterSubseq x δ s) :
    IsRenyiCenterSubseq x δ s :=
  ⟨hs.1, fun i j hij ↦ hs.2 j (s i) (hs.1 hij)⟩

end PolarAndRenyi

/-! ### Top-Spectral Subspaces $L' \supseteq L$ and Section 4 Open Conjectures -/

section SpectralAndConjectures

open scoped TensorProduct

/-- Complexified endomorphism on `ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin d)` induced by a real square
matrix `V`. -/
noncomputable def complexEndo {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    Module.End ℂ (ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin d)) :=
  (Matrix.toEuclideanLin V).baseChange ℂ

/-- Definitional unfolding of `complexEndo`. -/
theorem complexEndo_def {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    complexEndo V = (Matrix.toEuclideanLin V).baseChange ℂ := by rfl

/-- Action of `complexEndo V` on a pure tensor `z ⊗ₜ v`. -/
@[simp, grind =]
theorem complexEndo_tmul {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (z : ℂ) (v : EuclideanSpace ℝ (Fin d)) :
    complexEndo V (z ⊗ₜ[ℝ] v) = z ⊗ₜ[ℝ] Matrix.toEuclideanLin V v :=
  LinearMap.baseChange_tmul (Matrix.toEuclideanLin V) z v

/-- Real-linear embedding `v ↦ 1 ⊗ₜ v` of `EuclideanSpace ℝ (Fin d)` into its complexification. -/
noncomputable def realEmbed {d : ℕ} :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := (1 : ℂ) ⊗ₜ[ℝ] v
  map_add' x y := TensorProduct.tmul_add (1 : ℂ) x y
  map_smul' r x := by
    change (1 : ℂ) ⊗ₜ[ℝ] (r • x) = r • ((1 : ℂ) ⊗ₜ[ℝ] x)
    rw [TensorProduct.tmul_smul]

/-- Evaluation formula for `realEmbed`. -/
@[simp, grind =]
theorem realEmbed_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    realEmbed v = (1 : ℂ) ⊗ₜ[ℝ] v := by rfl

/-- Complex roots of the characteristic polynomial of a real $d \times d$ matrix `V`. -/
noncomputable def complexEigenvalues {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) : Finset ℂ :=
  (V.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset

/-- Definitional unfolding of `complexEigenvalues`. -/
theorem complexEigenvalues_def {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    complexEigenvalues V = (V.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset := by rfl

/-- Membership characterization for `complexEigenvalues`. -/
@[simp, grind =]
theorem mem_complexEigenvalues_iff {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) :
    z ∈ complexEigenvalues V ↔ Polynomial.IsRoot (V.charpoly.map (algebraMap ℝ ℂ)) z := by
  have hmonic : (V.charpoly.map (algebraMap ℝ ℂ)).Monic :=
    V.charpoly_monic.map (algebraMap ℝ ℂ)
  rw [complexEigenvalues_def, Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero]

/-- For `0 < d`, `complexEigenvalues V` is nonempty because the characteristic polynomial is monic
of degree `d ≥ 1` over the algebraically closed field `ℂ`. -/
theorem complexEigenvalues_nonempty {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ) :
    (complexEigenvalues V).Nonempty := by
  classical
  have hmonic : (V.charpoly.map (algebraMap ℝ ℂ)).Monic :=
    V.charpoly_monic.map (algebraMap ℝ ℂ)
  have hdeg : 0 < (V.charpoly.map (algebraMap ℝ ℂ)).natDegree := by
    rw [V.charpoly_monic.natDegree_map (algebraMap ℝ ℂ), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
    exact hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (V.charpoly.map (algebraMap ℝ ℂ))
    (ne_of_gt (by
      rw [Polynomial.degree_eq_natDegree hmonic.ne_zero]; exact Nat.cast_pos.mpr hdeg))
  exact ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmonic.ne_zero).mpr hz)⟩

/-- Largest real part $\lambda_{\max}$ among all complex eigenvalues of a $d \times d$ real
matrix `V` (`0 < d`). -/
noncomputable def topEigenRealPart {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (complexEigenvalues V).sup' (complexEigenvalues_nonempty hd V) Complex.re

/-- Definitional unfolding of `topEigenRealPart`. -/
theorem topEigenRealPart_def {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ) :
    topEigenRealPart hd V =
      (complexEigenvalues V).sup' (complexEigenvalues_nonempty hd V) Complex.re := by rfl

/-- Every complex eigenvalue `z` of `V` has `z.re ≤ topEigenRealPart hd V`. -/
theorem re_le_topEigenRealPart {d : ℕ} (hd : 0 < d) {V : Matrix (Fin d) (Fin d) ℝ}
    {z : ℂ} (hz : z ∈ complexEigenvalues V) :
    z.re ≤ topEigenRealPart hd V :=
  Finset.le_sup' Complex.re hz

/-- The subspace $L'$ spanned by all generalized eigenvectors of `V` associated to complex
eigenvalues with real part equal to $\lambda_{\max}$, descended to $\mathbb{R}^d$. -/
noncomputable def topRealPartSubspace {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  ((⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues V ∧ μ.re = topEigenRealPart hd V),
    (complexEndo V).genEigenspace μ ⊤).restrictScalars ℝ).comap realEmbed

/-- Definitional characterization of membership in `topRealPartSubspace hd V`. -/
@[simp, grind =]
theorem mem_topRealPartSubspace_iff {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ topRealPartSubspace hd V ↔
      (1 : ℂ) ⊗ₜ[ℝ] v ∈
        ⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues V ∧ μ.re = topEigenRealPart hd V),
          (complexEndo V).genEigenspace μ ⊤ :=
  Iff.rfl

/-- Jordan index (maximum Jordan block size) of eigenvalue `μ` for `complexEndo V`. -/
noncomputable def jordanHeight {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) : ℕ :=
  Nat.find (p := fun k : ℕ ↦
    (complexEndo V).genEigenspace μ k = (complexEndo V).genEigenspace μ ⊤)
    ⟨Module.finrank ℂ (ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin d)),
      (Module.End.maxGenEigenspace_eq_genEigenspace_finrank (complexEndo V) μ).symm⟩

/-- Definitional unfolding of `jordanHeight`. -/
theorem jordanHeight_def {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) :
    jordanHeight V μ =
      Nat.find (p := fun k : ℕ ↦
        (complexEndo V).genEigenspace μ k = (complexEndo V).genEigenspace μ ⊤)
        ⟨Module.finrank ℂ (ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin d)),
          (Module.End.maxGenEigenspace_eq_genEigenspace_finrank (complexEndo V) μ).symm⟩ := by rfl

/-- At `k = jordanHeight V μ`, the generalized eigenspace stabilizes at `⊤`. -/
theorem genEigenspace_jordanHeight_eq_top {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) :
    (complexEndo V).genEigenspace μ (jordanHeight V μ) = (complexEndo V).genEigenspace μ ⊤ :=
  Nat.find_spec (p := fun k : ℕ ↦
    (complexEndo V).genEigenspace μ k = (complexEndo V).genEigenspace μ ⊤) _

/-- Minimality of `jordanHeight V μ`: any `k` with `genEigenspace μ k = genEigenspace μ ⊤`
satisfies `jordanHeight V μ ≤ k`. -/
theorem jordanHeight_le_of_genEigenspace_eq_top {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} {μ : ℂ}
    {k : ℕ} (hk : (complexEndo V).genEigenspace μ k = (complexEndo V).genEigenspace μ ⊤) :
    jordanHeight V μ ≤ k :=
  Nat.find_min' _ hk

/-- Maximum Jordan block size $m_{\max}$ among eigenvalues of `V` with real part
$\lambda_{\max}$. -/
noncomputable def maxTopJordanBlockSize {d : ℕ} (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℝ) : ℕ :=
  ((complexEigenvalues V).filter (fun μ ↦ μ.re = topEigenRealPart hd V)).sup' (by
    obtain ⟨z, hz, hzmax⟩ :=
      (complexEigenvalues V).exists_mem_eq_sup' (complexEigenvalues_nonempty hd V) Complex.re
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, hzmax.symm⟩⟩) (jordanHeight V)

/-- Definitional unfolding of `maxTopJordanBlockSize`. -/
theorem maxTopJordanBlockSize_def {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ) :
    maxTopJordanBlockSize hd V =
      ((complexEigenvalues V).filter (fun μ ↦ μ.re = topEigenRealPart hd V)).sup' (by
        obtain ⟨z, hz, hzmax⟩ :=
          (complexEigenvalues V).exists_mem_eq_sup' (complexEigenvalues_nonempty hd V) Complex.re
        exact ⟨z, Finset.mem_filter.mpr ⟨hz, hzmax.symm⟩⟩) (jordanHeight V) := by rfl

/-- The subspace $L \subseteq L'$ generated by only the eigenvectors in $L'$ lying at the base of
Jordan blocks of maximum size $m_{\max}$. -/
noncomputable def topJordanBlockSubspace {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  ((⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues V ∧ μ.re = topEigenRealPart hd V),
    (LinearMap.ker (complexEndo V - μ • (1 : Module.End ℂ _)) ⊓
      LinearMap.range
        (((complexEndo V - μ • (1 : Module.End ℂ _)) ^
          (maxTopJordanBlockSize hd V - 1)).domRestrict
          ((complexEndo V).genEigenspace μ ⊤)))).restrictScalars ℝ).comap realEmbed

/-- Definitional characterization of membership in `topJordanBlockSubspace hd V`. -/
@[simp, grind =]
theorem mem_topJordanBlockSubspace_iff {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ topJordanBlockSubspace hd V ↔
      (1 : ℂ) ⊗ₜ[ℝ] v ∈
        ⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues V ∧ μ.re = topEigenRealPart hd V),
          (LinearMap.ker (complexEndo V - μ • (1 : Module.End ℂ _)) ⊓
            LinearMap.range
              (((complexEndo V - μ • (1 : Module.End ℂ _)) ^
                (maxTopJordanBlockSize hd V - 1)).domRestrict
                ((complexEndo V).genEigenspace μ ⊤))) :=
  Iff.rfl

/-- The maximum-Jordan-block subspace $L$ is always contained in $L'$. -/
theorem topJordanBlockSubspace_le_topRealPartSubspace {d : ℕ} (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℝ) :
    topJordanBlockSubspace hd V ≤ topRealPartSubspace hd V := by
  intro v hv
  rw [mem_topRealPartSubspace_iff]
  rw [mem_topJordanBlockSubspace_iff] at hv
  have hle :
      (⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues V ∧ μ.re = topEigenRealPart hd V),
        (LinearMap.ker (complexEndo V - μ • (1 : Module.End ℂ _)) ⊓
          LinearMap.range
            (((complexEndo V - μ • (1 : Module.End ℂ _)) ^
              (maxTopJordanBlockSize hd V - 1)).domRestrict
              ((complexEndo V).genEigenspace μ ⊤)))) ≤
      ⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues V ∧ μ.re = topEigenRealPart hd V),
        (complexEndo V).genEigenspace μ ⊤ := by
    refine iSup_le fun μ ↦ iSup_le fun hμ ↦ ?_
    refine le_iSup_of_le μ (le_iSup_of_le hμ ?_)
    refine inf_le_left.trans ?_
    intro w hw
    rw [Module.End.mem_genEigenspace_top]
    exact ⟨1, by simpa using hw⟩
  exact hle hv

/-- **Conjecture 1** (`Conjecture 1` of Section 4, `arXiv:2411.04990v2`):
for $2 \le d$, $1 \le n$, arbitrary $Q, K$, $\beta \in \mathbb{R}$, and diagonalizable $V$ with
$d$ distinct positive real eigenvalues and top unit eigenvector $\xi$, for almost every initial
configuration on $(\mathbb{S}^{d-1})^n$ under the product uniform spherical measure, the causal
attention trajectory converges to two clusters $\{\xi, -\xi\}$. -/
def ConjectureSingleTopEigenvalueClustering (d n : ℕ) : Prop :=
  2 ≤ d → 1 ≤ n →
  ∀ (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ)
    (eigs : Fin d ↪ ℝ) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
    (∀ i, 0 < eigs i) →
    (∀ i, ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ matrixToCLM V v = eigs i • v) →
    (∃ i₀, (∀ i, eigs i ≤ eigs i₀) ∧ matrixToCLM V (ξ : EuclideanSpace ℝ (Fin d)) =
      eigs i₀ • (ξ : EuclideanSpace ℝ (Fin d))) →
    ∀ᵐ (x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      ∂Measure.pi (fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
      ∀ x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        x 0 = x₀ → IsCausalAttentionSolution β Q K V x →
        ∀ k : Fin n,
          Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 ξ) ∨
            Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 (-ξ))

/-- Definitional unfolding of `ConjectureSingleTopEigenvalueClustering`. -/
theorem conjectureSingleTopEigenvalueClustering_def (d n : ℕ) :
    ConjectureSingleTopEigenvalueClustering d n =
      (2 ≤ d → 1 ≤ n →
      ∀ (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ)
        (eigs : Fin d ↪ ℝ) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        (∀ i, 0 < eigs i) →
        (∀ i, ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ matrixToCLM V v = eigs i • v) →
        (∃ i₀, (∀ i, eigs i ≤ eigs i₀) ∧ matrixToCLM V (ξ : EuclideanSpace ℝ (Fin d)) =
          eigs i₀ • (ξ : EuclideanSpace ℝ (Fin d))) →
        ∀ᵐ (x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
          ∂Measure.pi (fun _ : Fin n ↦
            TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
          ∀ x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            x 0 = x₀ → IsCausalAttentionSolution β Q K V x →
            ∀ k : Fin n,
              Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 ξ) ∨
                Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 (-ξ))) := by rfl

/-- Characterization of `ConjectureSingleTopEigenvalueClustering`. -/
@[simp, grind =]
theorem conjectureSingleTopEigenvalueClustering_iff (d n : ℕ) :
    ConjectureSingleTopEigenvalueClustering d n ↔
      (2 ≤ d → 1 ≤ n →
      ∀ (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ)
        (eigs : Fin d ↪ ℝ) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        (∀ i, 0 < eigs i) →
        (∀ i, ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ matrixToCLM V v = eigs i • v) →
        (∃ i₀, (∀ i, eigs i ≤ eigs i₀) ∧ matrixToCLM V (ξ : EuclideanSpace ℝ (Fin d)) =
          eigs i₀ • (ξ : EuclideanSpace ℝ (Fin d))) →
        ∀ᵐ (x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
          ∂Measure.pi (fun _ : Fin n ↦
            TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
          ∀ x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            x 0 = x₀ → IsCausalAttentionSolution β Q K V x →
            ∀ k : Fin n,
              Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 ξ) ∨
                Filter.Tendsto (fun t : ℝ ↦ x t k) Filter.atTop (𝓝 (-ξ))) :=
  Iff.rfl

/-- **Conjecture 2** (Section 4, `arXiv:2411.04990v2`):
for $2 \le d$, $1 \le n$, arbitrary $Q, K$, $\beta \in \mathbb{R}$, and $V$ whose largest real
eigenvalue $\lambda_{\max} > 0$ has eigenspace $L$ with $\dim L \ge 2$ and $V(L^\perp) \subseteq
L^\perp$ satisfying $\langle V z, z \rangle < \lambda_{\max} \|z\|^2$ for nonzero $z \in L^\perp$,
for almost every initial configuration all tokens converge to the normalized $L$-projection of
$x_0(0)$. -/
def ConjectureMultiTopEigenvalueClustering (d n : ℕ) : Prop :=
  2 ≤ d → ∀ (hn : 1 ≤ n),
  ∀ (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ) (lamMax : ℝ)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
    0 < lamMax →
    2 ≤ Module.finrank ℝ L →
    (L = Module.End.eigenspace (matrixToCLM V : _ →ₗ[ℝ] _) lamMax) →
    (∀ z ∈ Lᗮ, matrixToCLM V z ∈ Lᗮ) →
    (∀ z ∈ Lᗮ, z ≠ 0 → ⟪matrixToCLM V z, z⟫_ℝ < lamMax * ‖z‖ ^ 2) →
    (∀ z : ℂ, Polynomial.aeval z (V.charpoly.map (algebraMap ℝ ℂ)) = 0 → z.re ≤ lamMax) →
    ∀ᵐ (x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      ∂Measure.pi (fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
      ∀ (i₀ : Fin n), i₀ = ⟨0, hn⟩ →
      ∀ (y₁ : EuclideanSpace ℝ (Fin d)), y₁ = L.starProjection (x₀ i₀ : EuclideanSpace ℝ (Fin d)) →
      y₁ ≠ 0 →
      let ξ : EuclideanSpace ℝ (Fin d) := ‖y₁‖⁻¹ • y₁
      ∀ x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        x 0 = x₀ → IsCausalAttentionSolution β Q K V x →
        ∀ k : Fin n,
          Filter.Tendsto (fun t : ℝ ↦ (x t k : EuclideanSpace ℝ (Fin d))) Filter.atTop (𝓝 ξ)

/-- Definitional unfolding of `ConjectureMultiTopEigenvalueClustering`. -/
theorem conjectureMultiTopEigenvalueClustering_def (d n : ℕ) :
    ConjectureMultiTopEigenvalueClustering d n =
      (2 ≤ d → ∀ (hn : 1 ≤ n),
      ∀ (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ) (lamMax : ℝ)
        (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
        0 < lamMax →
        2 ≤ Module.finrank ℝ L →
        (L = Module.End.eigenspace (matrixToCLM V : _ →ₗ[ℝ] _) lamMax) →
        (∀ z ∈ Lᗮ, matrixToCLM V z ∈ Lᗮ) →
        (∀ z ∈ Lᗮ, z ≠ 0 → ⟪matrixToCLM V z, z⟫_ℝ < lamMax * ‖z‖ ^ 2) →
        (∀ z : ℂ, Polynomial.aeval z (V.charpoly.map (algebraMap ℝ ℂ)) = 0 → z.re ≤ lamMax) →
        ∀ᵐ (x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
          ∂Measure.pi (fun _ : Fin n ↦
            TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
          ∀ (i₀ : Fin n), i₀ = ⟨0, hn⟩ →
          ∀ (y₁ : EuclideanSpace ℝ (Fin d)),
            y₁ = L.starProjection (x₀ i₀ : EuclideanSpace ℝ (Fin d)) →
          y₁ ≠ 0 →
          let ξ : EuclideanSpace ℝ (Fin d) := ‖y₁‖⁻¹ • y₁
          ∀ x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            x 0 = x₀ → IsCausalAttentionSolution β Q K V x →
            ∀ k : Fin n,
              Filter.Tendsto (fun t : ℝ ↦ (x t k : EuclideanSpace ℝ (Fin d)))
                Filter.atTop (𝓝 ξ)) := by
  rfl

/-- Characterization of `ConjectureMultiTopEigenvalueClustering`. -/
@[simp, grind =]
theorem conjectureMultiTopEigenvalueClustering_iff (d n : ℕ) :
    ConjectureMultiTopEigenvalueClustering d n ↔
      (2 ≤ d → ∀ (hn : 1 ≤ n),
      ∀ (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ) (lamMax : ℝ)
        (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
        0 < lamMax →
        2 ≤ Module.finrank ℝ L →
        (L = Module.End.eigenspace (matrixToCLM V : _ →ₗ[ℝ] _) lamMax) →
        (∀ z ∈ Lᗮ, matrixToCLM V z ∈ Lᗮ) →
        (∀ z ∈ Lᗮ, z ≠ 0 → ⟪matrixToCLM V z, z⟫_ℝ < lamMax * ‖z‖ ^ 2) →
        (∀ z : ℂ, Polynomial.aeval z (V.charpoly.map (algebraMap ℝ ℂ)) = 0 → z.re ≤ lamMax) →
        ∀ᵐ (x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
          ∂Measure.pi (fun _ : Fin n ↦
            TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
          ∀ (i₀ : Fin n), i₀ = ⟨0, hn⟩ →
          ∀ (y₁ : EuclideanSpace ℝ (Fin d)),
            y₁ = L.starProjection (x₀ i₀ : EuclideanSpace ℝ (Fin d)) →
          y₁ ≠ 0 →
          let ξ : EuclideanSpace ℝ (Fin d) := ‖y₁‖⁻¹ • y₁
          ∀ x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            x 0 = x₀ → IsCausalAttentionSolution β Q K V x →
            ∀ k : Fin n,
              Filter.Tendsto (fun t : ℝ ↦ (x t k : EuclideanSpace ℝ (Fin d))) Filter.atTop (𝓝 ξ)) :=
  Iff.rfl

end SpectralAndConjectures

end Papers.arxiv_2411_04990
