module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Caleb J. Anderson,
   Michael S. Dimitriyev, "Chirality Effects in Molecular Chainmail", arXiv:2406.13590 (v1),
   https://arxiv.org/abs/2406.13590, DOI: https://doi.org/10.1039/D4SM00729H. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Discrete Affine Connection and Plaquette Transport for Chainmail Lattices

This module defines the discrete affine connection $(\mathcal{R}_1, \mathcal{R}_2)$ on a
square lattice of linked rings, its infinitesimal generators in $\mathfrak{so}(3)$, the
four-step plaquette transport and circuit holonomy $\mathcal{R}_\square$, and the ring-center
non-closure (Burgers) vector $\mathbf{u}$ together with exact parity symmetries and elementary
scalar trigonometric Taylor remainder bounds.

## Main declarations

- `rotX`, `rotY`, `connectionR1`, `connectionR2`, `connectionR1_mem_SO3`,
  `connectionR2_mem_SO3`: elementary coordinate rotations and the discrete affine connection in
  `SO(3)`.
- `genA1`, `genA2`, `genA1_mem_so3`, `genA2_mem_so3`, `genA2_lie_genA1`,
  `genA1_lie_genA2`: infinitesimal generators in `so(3)` and their exact Lie brackets via
  `TauCeti.soThreeEquiv`.
- `frameStep0`, `frameStep1`, `frameStep2`, `frameStep3`, `frameStep4`, `circuitHolonomy`,
  `circuitHolonomy_mem_SO3`: four-step plaquette frame transport and holonomy matrix.
- `scaledNonClosure`, `nonClosureVector`, `nonClosureNormSq`, `altNonClosureNormSq`,
  `nonAltNonClosureNormSq`, `altDeltaNonClosureNormSq`: closure defect vector and squared norm
  with exact homogeneity and reflection parity in the bend angle.
- `abs_sin_sub_linear_le`, `abs_cos_sub_quad_le`, `abs_sin_sub_cubic_le`,
  `abs_cos_sub_quartic_le`: uniform quantitative Taylor remainder bounds for `Real.sin` and
  `Real.cos`.

## Source correspondence

Formalizes definitions and algebraic foundations from `main.tex`
(`arXiv:2406.13590v1`):
- `eq:ring_centers`: `scaledNonClosure`, `nonClosureVector`, `nonClosureNormSq`.
- `\label{eq:affine_connection_1}`, `\label{eq:affine_connection_2}` and
  `Appendix: Discrete affine connection`: `connectionR1`, `connectionR2`, `genA1`, `genA2`,
  `circuitHolonomy`, and their `SO(3)` / `so(3)` Lie-bracket properties.
- Alternating / non-alternating lattice symmetry relations and even parity in bend angle
  `θ`: `altNonClosureNormSq`, `nonAltNonClosureNormSq`, `altNonClosureNormSq_neg_left`,
  `nonAltNonClosureNormSq_neg_left`.
-/

public section

namespace Papers.arxiv_2406_13590

open Matrix WithLp
open scoped RealInnerProductSpace

noncomputable section

/-! ### Elementary Coordinate Rotations and Discrete Affine Connection -/

/-- Elementary rotation matrix of angle `ψ` about the first coordinate axis. -/
def rotX (ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1, 0, 0],
      ![0, Real.cos ψ, -Real.sin ψ],
      ![0, Real.sin ψ, Real.cos ψ]]

/-- Elementary rotation matrix of angle `φ` about the second coordinate axis. -/
def rotY (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.cos φ, 0, Real.sin φ],
      ![0, 1, 0],
      ![-Real.sin φ, 0, Real.cos φ]]

/-- Entrywise formula for `rotX`. -/
@[simp]
theorem rotX_apply (ψ : ℝ) (i j : Fin 3) :
    rotX ψ i j =
      (![![1, 0, 0],
        ![0, Real.cos ψ, -Real.sin ψ],
        ![0, Real.sin ψ, Real.cos ψ]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Entrywise formula for `rotY`. -/
@[simp]
theorem rotY_apply (φ : ℝ) (i j : Fin 3) :
    rotY φ i j =
      (![![Real.cos φ, 0, Real.sin φ],
        ![0, 1, 0],
        ![-Real.sin φ, 0, Real.cos φ]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Discrete affine connection matrix `\mathcal{R}_1(\theta_1, \psi_1)` transporting an
orthonormal ring frame in the `+1` lattice direction. -/
def connectionR1 (θ₁ ψ₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.cos θ₁, -Real.sin θ₁ * Real.sin ψ₁, -Real.sin θ₁ * Real.cos ψ₁],
      ![0, Real.cos ψ₁, -Real.sin ψ₁],
      ![Real.sin θ₁, Real.cos θ₁ * Real.sin ψ₁, Real.cos θ₁ * Real.cos ψ₁]]

/-- Discrete affine connection matrix `\mathcal{R}_2(\theta_2, \psi_2)` transporting an
orthonormal ring frame in the `+2` lattice direction. -/
def connectionR2 (θ₂ ψ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.cos ψ₂, 0, Real.sin ψ₂],
      ![Real.sin θ₂ * Real.sin ψ₂, Real.cos θ₂, -Real.sin θ₂ * Real.cos ψ₂],
      ![-Real.cos θ₂ * Real.sin ψ₂, Real.sin θ₂, Real.cos θ₂ * Real.cos ψ₂]]

/-- Entrywise evaluation of `connectionR1`. -/
@[simp]
theorem connectionR1_apply (θ₁ ψ₁ : ℝ) (i j : Fin 3) :
    connectionR1 θ₁ ψ₁ i j =
      (![![Real.cos θ₁, -Real.sin θ₁ * Real.sin ψ₁, -Real.sin θ₁ * Real.cos ψ₁],
        ![0, Real.cos ψ₁, -Real.sin ψ₁],
        ![Real.sin θ₁, Real.cos θ₁ * Real.sin ψ₁, Real.cos θ₁ * Real.cos ψ₁]] :
          Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Entrywise evaluation of `connectionR2`. -/
@[simp]
theorem connectionR2_apply (θ₂ ψ₂ : ℝ) (i j : Fin 3) :
    connectionR2 θ₂ ψ₂ i j =
      (![![Real.cos ψ₂, 0, Real.sin ψ₂],
        ![Real.sin θ₂ * Real.sin ψ₂, Real.cos θ₂, -Real.sin θ₂ * Real.cos ψ₂],
        ![-Real.cos θ₂ * Real.sin ψ₂, Real.sin θ₂, Real.cos θ₂ * Real.cos ψ₂]] :
          Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- `connectionR1 θ₁ ψ₁` factors as `rotY (-θ₁) * rotX ψ₁`. -/
theorem connectionR1_eq_rotY_mul_rotX (θ₁ ψ₁ : ℝ) :
    connectionR1 θ₁ ψ₁ = rotY (-θ₁) * rotX ψ₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_neg, Real.sin_neg]

/-- `connectionR2 θ₂ ψ₂` factors as `rotX θ₂ * rotY ψ₂`. -/
theorem connectionR2_eq_rotX_mul_rotY (θ₂ ψ₂ : ℝ) :
    connectionR2 θ₂ ψ₂ = rotX θ₂ * rotY ψ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Every `rotX ψ` belongs to `SO(3)`. -/
theorem rotX_mem_SO3 (ψ : ℝ) :
    rotX ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.cos_sq_add_sin_sq ψ]
  · simp [Matrix.det_fin_three]
    nlinarith [Real.cos_sq_add_sin_sq ψ]

/-- Every `rotY φ` belongs to `SO(3)`. -/
theorem rotY_mem_SO3 (φ : ℝ) :
    rotY φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.cos_sq_add_sin_sq φ]
  · simp [Matrix.det_fin_three]
    nlinarith [Real.cos_sq_add_sin_sq φ]

/-- `connectionR1 θ₁ ψ₁` lies in `SO(3)` for all angles `θ₁, ψ₁ : ℝ`. -/
theorem connectionR1_mem_SO3 (θ₁ ψ₁ : ℝ) :
    connectionR1 θ₁ ψ₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [connectionR1_eq_rotY_mul_rotX]
  exact (Matrix.specialOrthogonalGroup (Fin 3) ℝ).mul_mem
    (rotY_mem_SO3 (-θ₁)) (rotX_mem_SO3 ψ₁)

/-- `connectionR2 θ₂ ψ₂` lies in `SO(3)` for all angles `θ₂, ψ₂ : ℝ`. -/
theorem connectionR2_mem_SO3 (θ₂ ψ₂ : ℝ) :
    connectionR2 θ₂ ψ₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [connectionR2_eq_rotX_mul_rotY]
  exact (Matrix.specialOrthogonalGroup (Fin 3) ℝ).mul_mem
    (rotX_mem_SO3 θ₂) (rotY_mem_SO3 ψ₂)

private lemma transpose_mem_SO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Mᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hM ⊢
  rw [Matrix.transpose_transpose, Matrix.det_transpose]
  rw [← Matrix.mem_orthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hM
  exact hM

/-- Orthogonality identity `(connectionR1 θ₁ ψ₁)ᵀ * connectionR1 θ₁ ψ₁ = 1`. -/
@[simp]
theorem connectionR1_transpose_mul (θ₁ ψ₁ : ℝ) :
    (connectionR1 θ₁ ψ₁)ᵀ * connectionR1 θ₁ ψ₁ = 1 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp (connectionR1_mem_SO3 θ₁ ψ₁)).1
  rwa [Matrix.mem_orthogonalGroup_iff'] at h

/-- Orthogonality identity `connectionR1 θ₁ ψ₁ * (connectionR1 θ₁ ψ₁)ᵀ = 1`. -/
@[simp]
theorem connectionR1_mul_transpose (θ₁ ψ₁ : ℝ) :
    connectionR1 θ₁ ψ₁ * (connectionR1 θ₁ ψ₁)ᵀ = 1 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp (connectionR1_mem_SO3 θ₁ ψ₁)).1
  rwa [Matrix.mem_orthogonalGroup_iff] at h

/-- Orthogonality identity `(connectionR2 θ₂ ψ₂)ᵀ * connectionR2 θ₂ ψ₂ = 1`. -/
@[simp]
theorem connectionR2_transpose_mul (θ₂ ψ₂ : ℝ) :
    (connectionR2 θ₂ ψ₂)ᵀ * connectionR2 θ₂ ψ₂ = 1 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp (connectionR2_mem_SO3 θ₂ ψ₂)).1
  rwa [Matrix.mem_orthogonalGroup_iff'] at h

/-- Orthogonality identity `connectionR2 θ₂ ψ₂ * (connectionR2 θ₂ ψ₂)ᵀ = 1`. -/
@[simp]
theorem connectionR2_mul_transpose (θ₂ ψ₂ : ℝ) :
    connectionR2 θ₂ ψ₂ * (connectionR2 θ₂ ψ₂)ᵀ = 1 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp (connectionR2_mem_SO3 θ₂ ψ₂)).1
  rwa [Matrix.mem_orthogonalGroup_iff] at h

/-- Matrix inverse of `connectionR1 θ₁ ψ₁` equals its transpose. -/
theorem connectionR1_inv (θ₁ ψ₁ : ℝ) :
    (connectionR1 θ₁ ψ₁)⁻¹ = (connectionR1 θ₁ ψ₁)ᵀ :=
  Matrix.inv_eq_left_inv (connectionR1_transpose_mul θ₁ ψ₁)

/-- Matrix inverse of `connectionR2 θ₂ ψ₂` equals its transpose. -/
theorem connectionR2_inv (θ₂ ψ₂ : ℝ) :
    (connectionR2 θ₂ ψ₂)⁻¹ = (connectionR2 θ₂ ψ₂)ᵀ :=
  Matrix.inv_eq_left_inv (connectionR2_transpose_mul θ₂ ψ₂)

@[simp]
theorem connectionR1_zero_zero : connectionR1 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem connectionR2_zero_zero : connectionR2 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-! ### Infinitesimal Generators in `so(3)` and Exact Lie Bracket -/

/-- Infinitesimal generator `\mathcal{A}_1(\theta_1, \psi_1)` of `connectionR1`. -/
def genA1 (θ₁ ψ₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![0, 0, -θ₁],
      ![0, 0, -ψ₁],
      ![θ₁, ψ₁, 0]]

/-- Infinitesimal generator `\mathcal{A}_2(\theta_2, \psi_2)` of `connectionR2`. -/
def genA2 (θ₂ ψ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![0, 0, ψ₂],
      ![0, 0, -θ₂],
      ![-ψ₂, θ₂, 0]]

/-- Entrywise evaluation of `genA1`. -/
@[simp]
theorem genA1_apply (θ₁ ψ₁ : ℝ) (i j : Fin 3) :
    genA1 θ₁ ψ₁ i j =
      (![![0, 0, -θ₁], ![0, 0, -ψ₁], ![θ₁, ψ₁, 0]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Entrywise evaluation of `genA2`. -/
@[simp]
theorem genA2_apply (θ₂ ψ₂ : ℝ) (i j : Fin 3) :
    genA2 θ₂ ψ₂ i j =
      (![![0, 0, ψ₂], ![0, 0, -θ₂], ![-ψ₂, θ₂, 0]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- `genA1 θ₁ ψ₁` equals `TauCeti.crossProductMatrix ℝ ![ψ₁, -θ₁, 0]`. -/
theorem genA1_eq_crossProductMatrix (θ₁ ψ₁ : ℝ) :
    genA1 θ₁ ψ₁ = TauCeti.crossProductMatrix ℝ ![ψ₁, -θ₁, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.crossProductMatrix_apply]

/-- `genA2 θ₂ ψ₂` equals `TauCeti.crossProductMatrix ℝ ![θ₂, ψ₂, 0]`. -/
theorem genA2_eq_crossProductMatrix (θ₂ ψ₂ : ℝ) :
    genA2 θ₂ ψ₂ = TauCeti.crossProductMatrix ℝ ![θ₂, ψ₂, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.crossProductMatrix_apply]

/-- `genA1 θ₁ ψ₁` lies in `LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
theorem genA1_mem_so3 (θ₁ ψ₁ : ℝ) :
    genA1 θ₁ ψ₁ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [genA1_eq_crossProductMatrix]
  exact TauCeti.crossProductMatrix_mem_so ![ψ₁, -θ₁, 0]

/-- `genA2 θ₂ ψ₂` lies in `LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
theorem genA2_mem_so3 (θ₂ ψ₂ : ℝ) :
    genA2 θ₂ ψ₂ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [genA2_eq_crossProductMatrix]
  exact TauCeti.crossProductMatrix_mem_so ![θ₂, ψ₂, 0]

/-- Exact Lie bracket `[A₂, A₁] = A₂ * A₁ - A₁ * A₂` of the discrete connection generators. -/
theorem genA2_lie_genA1 (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    genA2 θ₂ ψ₂ * genA1 θ₁ ψ₁ - genA1 θ₁ ψ₁ * genA2 θ₂ ψ₂ =
      (θ₁ * θ₂ + ψ₁ * ψ₂) •
        Matrix.of ![![0, (1 : ℝ), 0], ![-1, 0, 0], ![0, 0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Exact opposite Lie bracket `[A₁, A₂] = A₁ * A₂ - A₂ * A₁`, corresponding to the active
frame rotation generator in Eq. (9). -/
theorem genA1_lie_genA2 (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    genA1 θ₁ ψ₁ * genA2 θ₂ ψ₂ - genA2 θ₂ ψ₂ * genA1 θ₁ ψ₁ =
      (θ₁ * θ₂ + ψ₁ * ψ₂) •
        Matrix.of ![![0, (-1 : ℝ), 0], ![1, 0, 0], ![0, 0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `TauCeti.soThreeEquiv` identification of the Lie bracket `[A₂, A₁]` in `so (Fin 3) ℝ`. -/
theorem soThreeEquiv_bracket_genA2_genA1 (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    ((⁅TauCeti.soThreeEquiv ℝ ![θ₂, ψ₂, 0],
        TauCeti.soThreeEquiv ℝ ![ψ₁, -θ₁, 0]⁆ :
          LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      genA2 θ₂ ψ₂ * genA1 θ₁ ψ₁ - genA1 θ₁ ψ₁ * genA2 θ₂ ψ₂ := by
  rw [TauCeti.lie_soThreeEquiv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.coe_soThreeEquiv, TauCeti.crossProductMatrix_apply, crossProduct,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-! ### Four-Step Plaquette Frame Transport, Holonomy, and Non-Closure Vector -/

/-- Initial orthonormal frame `(d₁, d₂, N)` as the rows of the `3 × 3` identity matrix. -/
def frameStep0 : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Frame at `(i+1, j)` after step 1 along `+1`: `R₁(θ₁, ψ₁)`. -/
def frameStep1 (θ₁ ψ₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  connectionR1 θ₁ ψ₁ * frameStep0

/-- Frame at `(i+1, j+1)` after step 2 along `+2`: `R₂(θ₂, ψ₂) * R₁(θ₁, ψ₁)`. -/
def frameStep2 (θ₁ ψ₁ θ₂ ψ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  connectionR2 θ₂ ψ₂ * frameStep1 θ₁ ψ₁

/-- Frame at `(i, j+1)` after step 3 along `-1`: `R₁(θ₁, ψ₁)⁻¹ * R₂(θ₂, ψ₂) * R₁(θ₁, ψ₁)`. -/
def frameStep3 (θ₁ ψ₁ θ₂ ψ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (connectionR1 θ₁ ψ₁)ᵀ * frameStep2 θ₁ ψ₁ θ₂ ψ₂

/-- Frame upon returning to `(i, j)` after step 4 along `-2`. -/
def frameStep4 (θ₁ ψ₁ θ₂ ψ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (connectionR2 θ₂ ψ₂)ᵀ * frameStep3 θ₁ ψ₁ θ₂ ψ₂

/-- Circuit holonomy `\mathcal{R}_\square = \mathcal{R}_2^{-1} \mathcal{R}_1^{-1}
\mathcal{R}_2 \mathcal{R}_1`. -/
def circuitHolonomy (θ₁ ψ₁ θ₂ ψ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (connectionR2 θ₂ ψ₂)⁻¹ * (connectionR1 θ₁ ψ₁)⁻¹ *
    connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁

@[simp]
theorem frameStep0_eq : frameStep0 = 1 := by rfl

@[simp]
theorem frameStep1_eq (θ₁ ψ₁ : ℝ) : frameStep1 θ₁ ψ₁ = connectionR1 θ₁ ψ₁ := by
  simp [frameStep1, frameStep0]

@[simp]
theorem frameStep2_eq (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    frameStep2 θ₁ ψ₁ θ₂ ψ₂ = connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁ := by
  simp [frameStep2]

@[simp]
theorem frameStep3_eq (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    frameStep3 θ₁ ψ₁ θ₂ ψ₂ =
      (connectionR1 θ₁ ψ₁)ᵀ * connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁ := by
  simp [frameStep3, Matrix.mul_assoc]

/-- `frameStep4` coincides with `circuitHolonomy`. -/
@[simp]
theorem frameStep4_eq_circuitHolonomy (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    frameStep4 θ₁ ψ₁ θ₂ ψ₂ = circuitHolonomy θ₁ ψ₁ θ₂ ψ₂ := by
  simp only [frameStep4, frameStep3, frameStep2, frameStep1, frameStep0, circuitHolonomy,
    connectionR1_inv, connectionR2_inv, Matrix.mul_one, Matrix.mul_assoc]

@[simp]
theorem circuitHolonomy_eq (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    circuitHolonomy θ₁ ψ₁ θ₂ ψ₂ =
      (connectionR2 θ₂ ψ₂)ᵀ * (connectionR1 θ₁ ψ₁)ᵀ *
        connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁ := by
  simp only [circuitHolonomy, connectionR1_inv, connectionR2_inv]

/-- `circuitHolonomy` belongs to `SO(3)`. -/
theorem circuitHolonomy_mem_SO3 (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    circuitHolonomy θ₁ ψ₁ θ₂ ψ₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [circuitHolonomy_eq]
  have h1 := connectionR1_mem_SO3 θ₁ ψ₁
  have h2 := connectionR2_mem_SO3 θ₂ ψ₂
  have ht1 := transpose_mem_SO3 h1
  have ht2 := transpose_mem_SO3 h2
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  exact (Matrix.specialOrthogonalGroup (Fin 3) ℝ).mul_mem ht2
    ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).mul_mem ht1
      ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).mul_mem h2 h1))

/-- First frame vector `\hat{d}_1` (row `0`) of a frame matrix `F`. -/
def frameD1 (F : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 (F 0)

/-- Second frame vector `\hat{d}_2` (row `1`) of a frame matrix `F`. -/
def frameD2 (F : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 (F 1)

/-- Normal unit vector `\hat{N}` (row `2`) of a frame matrix `F`. -/
def frameNormal (F : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 (F 2)

@[simp]
theorem frameD1_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    frameD1 F k = F 0 k := by rfl

@[simp]
theorem frameD2_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    frameD2 F k = F 1 k := by rfl

@[simp]
theorem frameNormal_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    frameNormal F k = F 2 k := by rfl

/-- Dimensionless circuit non-closure vector `\mathbf{u} / R` around the four-step plaquette
determined by Eq. (7):
`((d₁⁰ + d₁¹) + (d₂¹ + d₂²) - (d₁² + d₁³) - (d₂³ + d₂⁴)) / 2`. -/
def scaledNonClosure (θ₁ ψ₁ θ₂ ψ₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) •
    ((frameD1 frameStep0 + frameD1 (frameStep1 θ₁ ψ₁)) +
     (frameD2 (frameStep1 θ₁ ψ₁) + frameD2 (frameStep2 θ₁ ψ₁ θ₂ ψ₂)) -
     (frameD1 (frameStep2 θ₁ ψ₁ θ₂ ψ₂) + frameD1 (frameStep3 θ₁ ψ₁ θ₂ ψ₂)) -
     (frameD2 (frameStep3 θ₁ ψ₁ θ₂ ψ₂) + frameD2 (frameStep4 θ₁ ψ₁ θ₂ ψ₂)))

/-- Dimensional non-closure displacement vector `\mathbf{u}` for ring radius `R`. -/
def nonClosureVector (R θ₁ ψ₁ θ₂ ψ₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  R • scaledNonClosure θ₁ ψ₁ θ₂ ψ₂

/-- Dimensionless squared non-closure `|\mathbf{u}|^2 / R^2`. -/
def nonClosureNormSq (θ₁ ψ₁ θ₂ ψ₂ : ℝ) : ℝ :=
  ‖scaledNonClosure θ₁ ψ₁ θ₂ ψ₂‖ ^ 2

/-- Alternating lattice squared non-closure `|\mathbf{u}(\theta, \psi)|^2 / R^2`
(`θ₁ = θ₂ = θ`, `ψ₁ = ψ₂ = ψ`). -/
def altNonClosureNormSq (θ ψ : ℝ) : ℝ :=
  nonClosureNormSq θ ψ θ ψ

/-- Non-alternating lattice squared non-closure `|\mathbf{u}(\theta, \psi)|^2 / R^2`
(`θ₁ = θ, θ₂ = -θ`, `ψ₁ = ψ, ψ₂ = -ψ`). -/
def nonAltNonClosureNormSq (θ ψ : ℝ) : ℝ :=
  nonClosureNormSq θ ψ (-θ) (-ψ)

/-- Alternating degree of non-closure relative to zero bend:
`\Delta|\mathbf{u}(\theta, \psi)|^2 / R^2 = (|\mathbf{u}(\theta,\psi)|^2 -
|\mathbf{u}(0,\psi)|^2) / R^2`. -/
def altDeltaNonClosureNormSq (θ ψ : ℝ) : ℝ :=
  altNonClosureNormSq θ ψ - altNonClosureNormSq 0 ψ

@[simp]
theorem scaledNonClosure_apply (θ₁ ψ₁ θ₂ ψ₂ : ℝ) (k : Fin 3) :
    scaledNonClosure θ₁ ψ₁ θ₂ ψ₂ k =
      (1 / 2 : ℝ) *
        ((frameStep0 0 k + frameStep1 θ₁ ψ₁ 0 k) +
         (frameStep1 θ₁ ψ₁ 1 k + frameStep2 θ₁ ψ₁ θ₂ ψ₂ 1 k) -
         (frameStep2 θ₁ ψ₁ θ₂ ψ₂ 0 k + frameStep3 θ₁ ψ₁ θ₂ ψ₂ 0 k) -
         (frameStep3 θ₁ ψ₁ θ₂ ψ₂ 1 k + frameStep4 θ₁ ψ₁ θ₂ ψ₂ 1 k)) := by
  simp [scaledNonClosure]

theorem nonClosureVector_norm_sq (R θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    ‖nonClosureVector R θ₁ ψ₁ θ₂ ψ₂‖ ^ 2 = R ^ 2 * nonClosureNormSq θ₁ ψ₁ θ₂ ψ₂ := by
  simp only [nonClosureVector, nonClosureNormSq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem nonClosureNormSq_eq_sum (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    nonClosureNormSq θ₁ ψ₁ θ₂ ψ₂ =
      (scaledNonClosure θ₁ ψ₁ θ₂ ψ₂ 0) ^ 2 +
      (scaledNonClosure θ₁ ψ₁ θ₂ ψ₂ 1) ^ 2 +
      (scaledNonClosure θ₁ ψ₁ θ₂ ψ₂ 2) ^ 2 := by
  simp only [nonClosureNormSq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
    sq_abs]

theorem altNonClosureNormSq_def (θ ψ : ℝ) :
    altNonClosureNormSq θ ψ = nonClosureNormSq θ ψ θ ψ := by rfl

theorem nonAltNonClosureNormSq_def (θ ψ : ℝ) :
    nonAltNonClosureNormSq θ ψ = nonClosureNormSq θ ψ (-θ) (-ψ) := by rfl

theorem altDeltaNonClosureNormSq_def (θ ψ : ℝ) :
    altDeltaNonClosureNormSq θ ψ = altNonClosureNormSq θ ψ - altNonClosureNormSq 0 ψ := by rfl

@[simp]
theorem scaledNonClosure_zero : scaledNonClosure 0 0 0 0 = 0 := by
  ext k
  fin_cases k <;> simp

@[simp]
theorem altNonClosureNormSq_zero_zero : altNonClosureNormSq 0 0 = 0 := by
  simp [altNonClosureNormSq, nonClosureNormSq]

@[simp]
theorem nonAltNonClosureNormSq_zero_zero : nonAltNonClosureNormSq 0 0 = 0 := by
  simp [nonAltNonClosureNormSq, nonClosureNormSq]

private def swapNegXY : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, 0], ![-1, 0, 0], ![0, 0, 1]]

private def swapNegXYZ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]]

private lemma swapNegXY_orth : swapNegXY ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapNegXY, Matrix.mul_apply, Fin.sum_univ_three]

private lemma swapNegXY_sq : swapNegXY * swapNegXY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapNegXY, Matrix.mul_apply, Fin.sum_univ_three]

private lemma swapNegXYZ_orth : swapNegXYZ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapNegXYZ, Matrix.mul_apply, Fin.sum_univ_three]

private lemma swapNegXYZ_sq : swapNegXYZ * swapNegXYZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapNegXYZ, Matrix.mul_apply, Fin.sum_univ_three]

private lemma swapNegXY_conj_R1 (θ ψ : ℝ) :
    swapNegXY * connectionR1 θ ψ * swapNegXY = connectionR2 (-θ) ψ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapNegXY, connectionR1, connectionR2, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_neg, Real.sin_neg]

private lemma swapNegXY_conj_R2 (θ ψ : ℝ) :
    swapNegXY * connectionR2 θ ψ * swapNegXY = connectionR1 (-θ) ψ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapNegXY, connectionR1, connectionR2, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_neg, Real.sin_neg]

private lemma swapNegXYZ_conj_R1 (θ ψ : ℝ) :
    swapNegXYZ * connectionR1 θ ψ * swapNegXYZ = connectionR2 θ (-ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapNegXYZ, connectionR1, connectionR2, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_neg, Real.sin_neg]

private lemma swapNegXYZ_conj_R2 (θ ψ : ℝ) :
    swapNegXYZ * connectionR2 θ ψ * swapNegXYZ = connectionR1 θ (-ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapNegXYZ, connectionR1, connectionR2, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_neg, Real.sin_neg]

private lemma norm_sq_vecMulVec_orth (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    ∑ k : Fin 3, (M *ᵥ v) k ^ 2 = ∑ k : Fin 3, v k ^ 2 := by
  have hMT : Mᵀ * M = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hM
  have hdot : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hMT,
      Matrix.vecMul_one]
  simpa [dotProduct, sq] using hdot

private lemma scaledNonClosure_swap_conj (A B A' B' S : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hB : B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hS2 : S * S = 1)
    (hST : Sᵀ = S)
    (hS0 : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, ∀ k : Fin 3,
      (S * M) 0 k = -M 1 k ∧ (S * M) 1 k = -M 0 k)
    (hA' : A' = S * B * S) (hB' : B' = S * A * S) :
    let F0 : Matrix (Fin 3) (Fin 3) ℝ := 1
    let F1 := A
    let F2 := B * A
    let F3 := Aᵀ * B * A
    let F4 := Bᵀ * Aᵀ * B * A
    let G1 := A'
    let G2 := B' * A'
    let G3 := A'ᵀ * B' * A'
    let G4 := B'ᵀ * A'ᵀ * B' * A'
    let u : Fin 3 → ℝ := fun k ↦
      (1 / 2 : ℝ) * ((F0 0 k + F1 0 k) + (F1 1 k + F2 1 k) -
        (F2 0 k + F3 0 k) - (F3 1 k + F4 1 k))
    let u' : Fin 3 → ℝ := fun k ↦
      (1 / 2 : ℝ) * ((F0 0 k + G1 0 k) + (G1 1 k + G2 1 k) -
        (G2 0 k + G3 0 k) - (G3 1 k + G4 1 k))
    u' = (S * F4) *ᵥ u := by
  intro F0 F1 F2 F3 F4 G1 G2 G3 G4 u u'
  have hAA : A * Aᵀ = 1 := by
    have h := (Matrix.mem_specialOrthogonalGroup_iff.mp hA).1
    rwa [Matrix.mem_orthogonalGroup_iff] at h
  have hAT : Aᵀ * A = 1 := by
    have h := (Matrix.mem_specialOrthogonalGroup_iff.mp hA).1
    rwa [Matrix.mem_orthogonalGroup_iff'] at h
  have hBB : B * Bᵀ = 1 := by
    have h := (Matrix.mem_specialOrthogonalGroup_iff.mp hB).1
    rwa [Matrix.mem_orthogonalGroup_iff] at h
  have hBT : Bᵀ * B = 1 := by
    have h := (Matrix.mem_specialOrthogonalGroup_iff.mp hB).1
    rwa [Matrix.mem_orthogonalGroup_iff'] at h
  have hS_conj : ∀ X Y : Matrix (Fin 3) (Fin 3) ℝ,
      (S * X * S) * (S * Y * S) = S * (X * Y) * S := by
    intro X Y
    simp only [Matrix.mul_assoc]
    congr 1; congr 1
    rw [← Matrix.mul_assoc S S (Y * S), hS2, Matrix.one_mul]
  have hG1 : G1 = S * B * S := hA'
  have hG2 : G2 = S * (A * B) * S := by
    simp only [G2, hA', hB', hS_conj]
  have hS_mid : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, S * (S * M) = M := fun M ↦ by
    rw [← Matrix.mul_assoc, hS2, Matrix.one_mul]
  have hG3 : G3 = S * (Bᵀ * A * B) * S := by
    simp only [G3, hA', hB', Matrix.transpose_mul, hST, Matrix.mul_assoc, hS_mid]
  have hG4 : G4 = S * F4ᵀ * S := by
    simp only [G4, F4, hA', hB', Matrix.transpose_mul, Matrix.transpose_transpose, hST,
      Matrix.mul_assoc, hS_mid]
  have hF4_row : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, ∀ i k : Fin 3,
      (M * F4ᵀ) i k = (F4 *ᵥ (M i)) k := by
    intro M i k
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hmul_sum : ∀ v : Fin 3 → ℝ, (S * F4) *ᵥ v = S *ᵥ (F4 *ᵥ v) := by
    intro v; rw [Matrix.mulVec_mulVec]
  have hF4T : F0 * F4ᵀ = F4ᵀ ∧ F1 * F4ᵀ = Bᵀ * A * B ∧ F2 * F4ᵀ = A * B ∧
      F3 * F4ᵀ = B ∧ (F4 * F4ᵀ = F0) := by
    have hAA_m : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, A * (Aᵀ * M) = M := fun M ↦ by
      rw [← Matrix.mul_assoc, hAA, Matrix.one_mul]
    have hAT_m : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ * (A * M) = M := fun M ↦ by
      rw [← Matrix.mul_assoc, hAT, Matrix.one_mul]
    have hBB_m : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, B * (Bᵀ * M) = M := fun M ↦ by
      rw [← Matrix.mul_assoc, hBB, Matrix.one_mul]
    have hBT_m : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, Bᵀ * (B * M) = M := fun M ↦ by
      rw [← Matrix.mul_assoc, hBT, Matrix.one_mul]
    refine ⟨by simp [F0], ?_, ?_, ?_, ?_⟩
    · simp only [F1, F4, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hAA_m]
    · simp only [F2, F4, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        hAA_m, hBB_m]
    · simp only [F3, F4, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        hAA_m, hBB_m, hAT_m]
    · simp only [F4, F0, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        hAA_m, hBB_m, hAT_m, hBT]
  funext k
  have hrowS : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      (S * M * S) 0 k = -(S *ᵥ (M 1)) k ∧ (S * M * S) 1 k = -(S *ᵥ (M 0)) k := by
    intro M
    have hSTk : ∀ j, S j k = S k j := fun j ↦
      (congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ X j k) hST).symm
    refine ⟨?_, ?_⟩
    · calc (S * M * S) 0 k = ∑ j : Fin 3, (S * M) 0 j * S j k := by simp [Matrix.mul_apply]
        _ = ∑ j : Fin 3, (-M 1 j) * S k j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [(hS0 M j).1, hSTk j]
        _ = -(S *ᵥ (M 1)) k := by
            simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, mul_comm]
    · calc (S * M * S) 1 k = ∑ j : Fin 3, (S * M) 1 j * S j k := by simp [Matrix.mul_apply]
        _ = ∑ j : Fin 3, (-M 0 j) * S k j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [(hS0 M j).2, hSTk j]
        _ = -(S *ᵥ (M 0)) k := by
            simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, mul_comm]
  have hF0S : F0 = S * F0 * S := by simp [F0, hS2]
  have hr0 := hrowS F0
  have hF0k : F0 0 k = -(S *ᵥ (F0 1)) k := by
    calc F0 0 k = (S * F0 * S) 0 k := by rw [← hF0S]
      _ = -(S *ᵥ (F0 1)) k := hr0.1
  have hu'k : u' k = (1 / 2 : ℝ) *
      (-(S *ᵥ (F0 1)) k - (S *ᵥ (B 1)) k - (S *ᵥ (B 0)) k - (S *ᵥ ((A * B) 0)) k +
       (S *ᵥ ((A * B) 1)) k + (S *ᵥ ((Bᵀ * A * B) 1)) k +
       (S *ᵥ ((Bᵀ * A * B) 0)) k + (S *ᵥ (F4ᵀ 0)) k) := by
    dsimp only [u']
    rw [hF0k, hG1, (hrowS B).1, (hrowS B).2, hG2, (hrowS (A * B)).1, (hrowS (A * B)).2,
      hG3, (hrowS (Bᵀ * A * B)).1, (hrowS (Bᵀ * A * B)).2, hG4, (hrowS F4ᵀ).2]
    ring
  rw [hu'k, hmul_sum]
  have hlin_u : F4 *ᵥ u = fun m ↦ (1 / 2 : ℝ) *
      ((F4 *ᵥ (F0 0)) m + (F4 *ᵥ (F1 0)) m + (F4 *ᵥ (F1 1)) m + (F4 *ᵥ (F2 1)) m -
       (F4 *ᵥ (F2 0)) m - (F4 *ᵥ (F3 0)) m - (F4 *ᵥ (F3 1)) m - (F4 *ᵥ (F4 1)) m) := by
    funext m
    simp only [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hS_lin : (S *ᵥ (F4 *ᵥ u)) k = (1 / 2 : ℝ) *
      ((S *ᵥ (F4 *ᵥ (F0 0))) k + (S *ᵥ (F4 *ᵥ (F1 0))) k +
       (S *ᵥ (F4 *ᵥ (F1 1))) k + (S *ᵥ (F4 *ᵥ (F2 1))) k -
       (S *ᵥ (F4 *ᵥ (F2 0))) k - (S *ᵥ (F4 *ᵥ (F3 0))) k -
       (S *ᵥ (F4 *ᵥ (F3 1))) k - (S *ᵥ (F4 *ᵥ (F4 1))) k) := by
    rw [hlin_u]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [hS_lin]
  have c0 : F4 *ᵥ (F0 0) = F4ᵀ 0 :=
    funext fun m ↦ (hF4_row F0 0 m).symm.trans (by rw [hF4T.1])
  have c10 : F4 *ᵥ (F1 0) = (Bᵀ * A * B) 0 :=
    funext fun m ↦ (hF4_row F1 0 m).symm.trans (by rw [hF4T.2.1])
  have c11 : F4 *ᵥ (F1 1) = (Bᵀ * A * B) 1 :=
    funext fun m ↦ (hF4_row F1 1 m).symm.trans (by rw [hF4T.2.1])
  have c21 : F4 *ᵥ (F2 1) = (A * B) 1 :=
    funext fun m ↦ (hF4_row F2 1 m).symm.trans (by rw [hF4T.2.2.1])
  have c20 : F4 *ᵥ (F2 0) = (A * B) 0 :=
    funext fun m ↦ (hF4_row F2 0 m).symm.trans (by rw [hF4T.2.2.1])
  have c30 : F4 *ᵥ (F3 0) = B 0 :=
    funext fun m ↦ (hF4_row F3 0 m).symm.trans (by rw [hF4T.2.2.2.1])
  have c31 : F4 *ᵥ (F3 1) = B 1 :=
    funext fun m ↦ (hF4_row F3 1 m).symm.trans (by rw [hF4T.2.2.2.1])
  have c41 : F4 *ᵥ (F4 1) = F0 1 :=
    funext fun m ↦ (hF4_row F4 1 m).symm.trans (by rw [hF4T.2.2.2.2])
  rw [c0, c10, c11, c21, c20, c30, c31, c41]
  ring

private lemma nonClosureNormSq_swap_conj (θ₁ ψ₁ θ₂ ψ₂ θ₁' ψ₁' θ₂' ψ₂' : ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : S ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hS2 : S * S = 1) (hST : Sᵀ = S)
    (hS0 : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, ∀ k : Fin 3,
      (S * M) 0 k = -M 1 k ∧ (S * M) 1 k = -M 0 k)
    (hA' : connectionR1 θ₁' ψ₁' = S * connectionR2 θ₂ ψ₂ * S)
    (hB' : connectionR2 θ₂' ψ₂' = S * connectionR1 θ₁ ψ₁ * S) :
    nonClosureNormSq θ₁' ψ₁' θ₂' ψ₂' = nonClosureNormSq θ₁ ψ₁ θ₂ ψ₂ := by
  have hu := scaledNonClosure_swap_conj
    (connectionR1 θ₁ ψ₁) (connectionR2 θ₂ ψ₂)
    (connectionR1 θ₁' ψ₁') (connectionR2 θ₂' ψ₂')
    S (connectionR1_mem_SO3 θ₁ ψ₁) (connectionR2_mem_SO3 θ₂ ψ₂) hS2 hST hS0 hA' hB'
  have hF4_orth : ((connectionR2 θ₂ ψ₂)ᵀ * (connectionR1 θ₁ ψ₁)ᵀ *
      connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    have hc := circuitHolonomy_mem_SO3 θ₁ ψ₁ θ₂ ψ₂
    rw [circuitHolonomy_eq] at hc
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp hc).1
  have hSF4 : S * ((connectionR2 θ₂ ψ₂)ᵀ * (connectionR1 θ₁ ψ₁)ᵀ *
      connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁) ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.orthogonalGroup (Fin 3) ℝ).mul_mem hS hF4_orth
  have hsq : ∀ a b c d : ℝ, nonClosureNormSq a b c d =
      ∑ k : Fin 3, (scaledNonClosure a b c d k) ^ 2 := by
    intro a b c d; rw [nonClosureNormSq_eq_sum, Fin.sum_univ_three]
  rw [hsq, hsq]
  have h_eq1 : ∀ k : Fin 3, scaledNonClosure θ₁' ψ₁' θ₂' ψ₂' k =
      ((S * ((connectionR2 θ₂ ψ₂)ᵀ * (connectionR1 θ₁ ψ₁)ᵀ *
        connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁)) *ᵥ
        (fun j ↦ scaledNonClosure θ₁ ψ₁ θ₂ ψ₂ j)) k := by
    intro k
    have huk := congrFun hu k
    simpa [scaledNonClosure_apply, frameStep0, frameStep1_eq, frameStep2_eq,
      frameStep3_eq, frameStep4_eq_circuitHolonomy, circuitHolonomy_eq] using huk
  simp_rw [h_eq1]
  exact norm_sq_vecMulVec_orth _ hSF4 _

private lemma swapNegXY_row01 (M : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    (swapNegXY * M) 0 k = -M 1 k ∧ (swapNegXY * M) 1 k = -M 0 k := by
  refine ⟨?_, ?_⟩ <;> simp [swapNegXY, Matrix.mul_apply, Fin.sum_univ_three]

private lemma swapNegXYZ_row01 (M : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    (swapNegXYZ * M) 0 k = -M 1 k ∧ (swapNegXYZ * M) 1 k = -M 0 k := by
  refine ⟨?_, ?_⟩ <;> simp [swapNegXYZ, Matrix.mul_apply, Fin.sum_univ_three]

/-- Alternating squared non-closure is an even function of the bend angle `θ`. -/
theorem altNonClosureNormSq_neg_left (θ ψ : ℝ) :
    altNonClosureNormSq (-θ) ψ = altNonClosureNormSq θ ψ := by
  have hST : swapNegXYᵀ = swapNegXY := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapNegXY]
  exact nonClosureNormSq_swap_conj θ ψ θ ψ (-θ) ψ (-θ) ψ swapNegXY
    swapNegXY_orth swapNegXY_sq hST swapNegXY_row01
    (swapNegXY_conj_R2 θ ψ).symm (swapNegXY_conj_R1 θ ψ).symm

/-- Non-alternating squared non-closure is an even function of the bend angle `θ`. -/
theorem nonAltNonClosureNormSq_neg_left (θ ψ : ℝ) :
    nonAltNonClosureNormSq (-θ) ψ = nonAltNonClosureNormSq θ ψ := by
  have hST : swapNegXYZᵀ = swapNegXYZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapNegXYZ]
  have hA' : connectionR1 (-θ) ψ = swapNegXYZ * connectionR2 (-θ) (-ψ) * swapNegXYZ := by
    rw [swapNegXYZ_conj_R2]; simp
  have hB' : connectionR2 θ (-ψ) = swapNegXYZ * connectionR1 θ ψ * swapNegXYZ :=
    (swapNegXYZ_conj_R1 θ ψ).symm
  simpa [nonAltNonClosureNormSq] using nonClosureNormSq_swap_conj θ ψ (-θ) (-ψ) (-θ) ψ θ (-ψ)
    swapNegXYZ swapNegXYZ_orth swapNegXYZ_sq hST swapNegXYZ_row01 hA' hB'

/-! ### Elementary Scalar Trigonometric Taylor Remainder Bounds -/

/-- First-order Taylor remainder bound for `Real.sin`: `|sin x - x| ≤ |x| ^ 3 / 6`. -/
theorem abs_sin_sub_linear_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rw [abs_sub_comm]
  exact Real.abs_sub_sin_le x

/-- Second-order Taylor remainder bound for `Real.cos`:
`|cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 / 24`. -/
theorem abs_cos_sub_quad_le (x : ℝ) : |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 / 24 := by
  have hsin : |Real.sin (x / 2) - x / 2| ≤ |x / 2| ^ 3 / 6 := abs_sin_sub_linear_le (x / 2)
  have hcos_id : Real.cos x - (1 - x ^ 2 / 2) =
      2 * ((x / 2) ^ 2 - (Real.sin (x / 2)) ^ 2) := by
    have h2 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have hc := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at hc
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    linarith
  have htri : |Real.sin (x / 2) + x / 2| ≤ |x| := by
    calc |Real.sin (x / 2) + x / 2|
        ≤ |Real.sin (x / 2)| + |x / 2| := abs_add_le _ _
      _ ≤ |x / 2| + |x / 2| := add_le_add Real.abs_sin_le_abs le_rfl
      _ = |x| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have hsq : |(x / 2) ^ 2 - (Real.sin (x / 2)) ^ 2| ≤ |x| ^ 4 / 48 := by
    have hfac : (x / 2) ^ 2 - (Real.sin (x / 2)) ^ 2 =
        (x / 2 - Real.sin (x / 2)) * (Real.sin (x / 2) + x / 2) := by ring
    rw [hfac, abs_mul]
    have hsub : |x / 2 - Real.sin (x / 2)| ≤ |x| ^ 3 / 48 := by
      rw [abs_sub_comm]
      calc |Real.sin (x / 2) - x / 2| ≤ |x / 2| ^ 3 / 6 := hsin
        _ = |x| ^ 3 / 48 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    calc |x / 2 - Real.sin (x / 2)| * |Real.sin (x / 2) + x / 2|
        ≤ (|x| ^ 3 / 48) * |x| := mul_le_mul hsub htri (abs_nonneg _) (by positivity)
      _ = |x| ^ 4 / 48 := by ring
  rw [hcos_id, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma deriv_neg_sin : deriv (fun y ↦ -Real.sin y) = fun y ↦ -Real.cos y := by
  funext y; exact (Real.hasDerivAt_sin y).neg.deriv

private lemma deriv_neg_cos : deriv (fun y ↦ -Real.cos y) = Real.sin := by
  funext y; simp

private lemma iteratedDeriv_sin_four : iteratedDeriv 4 Real.sin = Real.sin := by
  funext t
  simp only [iteratedDeriv_succ', iteratedDeriv_zero, Real.deriv_sin,
    show deriv Real.cos = fun y ↦ -Real.sin y from funext fun y ↦ Real.deriv_cos,
    deriv_neg_sin, deriv_neg_cos]

private lemma iteratedDeriv_sin_five (t : ℝ) : iteratedDeriv 5 Real.sin t = Real.cos t := by
  rw [iteratedDeriv_succ, iteratedDeriv_sin_four, Real.deriv_sin]

private lemma iteratedDeriv_cos_four : iteratedDeriv 4 Real.cos = Real.cos := by
  funext t
  simp only [iteratedDeriv_succ', iteratedDeriv_zero,
    show deriv Real.cos = fun y ↦ -Real.sin y from funext fun y ↦ Real.deriv_cos,
    deriv_neg_sin, deriv_neg_cos, Real.deriv_sin]

private lemma iteratedDeriv_cos_six (t : ℝ) : iteratedDeriv 6 Real.cos t = -Real.cos t := by
  have h5 : iteratedDeriv 5 Real.cos = fun y ↦ -Real.sin y := by
    funext y; rw [iteratedDeriv_succ, iteratedDeriv_cos_four, Real.deriv_cos]
  rw [iteratedDeriv_succ, h5, deriv_neg_sin]

/-- Third-order Taylor remainder bound for `Real.sin`:
`|sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 120`. -/
theorem abs_sin_sub_cubic_le (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 120 := by
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := Real.sin) (n := 4) (M := 1)
    (x₀ := 0) (x := x)
    (fun t _ ↦ Real.contDiff_sin.contDiffAt)
    (fun t _ ↦ by rw [iteratedDeriv_sin_five]; exact Real.abs_cos_le_one t)
  have htay : taylorWithinEval Real.sin 4 Set.univ 0 x = x - x ^ 3 / 6 := by
    have h1 : iteratedDeriv 1 Real.sin 0 = 1 := by simp [Real.deriv_sin]
    have h2 : iteratedDeriv 2 Real.sin 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos, Real.sin_zero,
        neg_zero]
    have h3 : iteratedDeriv 3 Real.sin 0 = -1 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin,
        show deriv Real.cos = fun y ↦ -Real.sin y from funext fun y ↦ Real.deriv_cos,
        deriv_neg_sin]
      simp
    have h4 : iteratedDeriv 4 Real.sin 0 = 0 := by
      rw [iteratedDeriv_sin_four, Real.sin_zero]
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ, sub_zero,
      h1, h2, h3, h4, smul_eq_mul, Nat.factorial, Real.sin_zero]
    ring
  rw [htay] at hrem
  simpa [sub_zero, Nat.factorial] using hrem

/-- Fourth-order Taylor remainder bound for `Real.cos`:
`|cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 6 / 720`. -/
theorem abs_cos_sub_quartic_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 6 / 720 := by
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := Real.cos) (n := 5) (M := 1)
    (x₀ := 0) (x := x)
    (fun t _ ↦ Real.contDiff_cos.contDiffAt)
    (fun t _ ↦ by rw [iteratedDeriv_cos_six, abs_neg]; exact Real.abs_cos_le_one t)
  have htay : taylorWithinEval Real.cos 5 Set.univ 0 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    have h1 : iteratedDeriv 1 Real.cos 0 = 0 := by simp [Real.deriv_cos]
    have h2 : iteratedDeriv 2 Real.cos 0 = -1 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv Real.cos = fun y ↦ -Real.sin y from funext fun y ↦ Real.deriv_cos,
        deriv_neg_sin]
      simp
    have h3 : iteratedDeriv 3 Real.cos 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv Real.cos = fun y ↦ -Real.sin y from funext fun y ↦ Real.deriv_cos,
        deriv_neg_sin, deriv_neg_cos, Real.sin_zero]
    have h4 : iteratedDeriv 4 Real.cos 0 = 1 := by
      rw [iteratedDeriv_cos_four, Real.cos_zero]
    have h5 : iteratedDeriv 5 Real.cos 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_cos_four, Real.deriv_cos, Real.sin_zero, neg_zero]
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ, sub_zero,
      h1, h2, h3, h4, h5, smul_eq_mul, Nat.factorial, Real.cos_zero]
    ring
  rw [htay] at hrem
  simpa [sub_zero, Nat.factorial] using hrem

end

end Papers.arxiv_2406_13590
