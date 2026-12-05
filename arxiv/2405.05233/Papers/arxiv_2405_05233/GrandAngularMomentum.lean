module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqi Liang, Jesús Pérez-Ríos,
   "Classical Grand Angular Momentum in N-Body Problems", arXiv:2405.05233,
   https://arxiv.org/abs/2405.05233, DOI: https://doi.org/10.1007/s00601-025-01996-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.ColatitudeChart
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Radial

/-!
# Classical Grand Angular Momentum, Radial-Angular Separation, and Central Scattering

This module formalizes the classical grand angular momentum formalism for reduced `N`-body
dynamics in `EuclideanSpace ℝ ι` from Zhongqi Liang and Jesús Pérez-Ríos, *Classical Grand Angular
Momentum in N-Body Problems* (`arXiv:2405.05233`, DOI `10.1007/s00601-025-01996-8`).

For a reduced virtual body of mass `μ` at position `ρ : EuclideanSpace ℝ ι` with momentum
`P : EuclideanSpace ℝ ι`, we define the skew-symmetric grand angular momentum tensor
`Λ_{ij} = ρ_i P_j - ρ_j P_i` (`grandAngularTensor`), exterior bivector `ρ ∧ P`
(`grandAngularBivector`), and squared magnitude `Λ² = (1 / 2) ∑_{i,j} Λ_{ij}²`
(`grandAngularSq`). We prove Lagrange's identity `Λ² = ‖ρ‖² ‖P‖² - ⟪ρ, P⟫²`, the Gram
determinant bridge, orthogonal invariance, hyperspherical radial-angular separation
`Λ² = μ² r⁴ ‖u'‖²` with planar polar (`Fin 2`), colatitude-azimuthal (`Fin 3`), and `3`D
cross-product specializations, centrifugal barrier decomposition and close-approach avoidance,
hyperplane impact parameter projection `b ∈ (ℝ ∙ P₀)ᗮ` (`Λ₀² = 2 μ E ‖b‖²`), and central-force
conservation of `Λ_{ij}` and `Λ²` on convex time intervals.

## Main declarations (in `Papers.arxiv_2405_05233`)

* `grandAngularTensor`, `grandAngularBivector`, `grandAngularSq`,
  `pairingDual_grandAngularBivector`, `grandAngularBivector_eq_zero_iff`.
* `grandAngularSq_eq_norm_sq_sub_inner_sq`, `grandAngularSq_eq_det_gram`,
  `grandAngularSq_nonneg`, `grandAngularSq_linearIsometry`,
  `grandAngularSq_linearIsometryEquiv`.
* `inner_deriv_eq_zero_of_norm_eq_one`, `hasDerivAt_radial_smul`,
  `deriv_radial_smul`, `norm_deriv_radial_smul_sq`,
  `grandAngularSq_radial_smul_eq_grandAngularSq`, `grandAngularSq_radial_smul`,
  `grandAngularSq_planar_polar`, `grandAngularSq_colatitude`,
  `grandAngularSq_colatitude_yxz`,
  `grandAngularSq_fin_three_eq_norm_crossProduct_sq`.
* `oneBodyHamiltonian`, `oneBodyHamiltonian_eq_radial_add_grandAngularSq`,
  `centrifugal_barrier_pos_and_le_norm_sq`,
  `centrifugal_barrier_eq_norm_sq_iff`.
* `impactParameterVec`, `impactParameterVec_eq_sub`,
  `finrank_orthogonal_span_momentum`, `finrank_orthogonal_span_momentum_jacobi`,
  `grandAngularTensor_impactParameterVec`, `grandAngularSq_impactParameterVec`,
  `grandAngularSq_eq_impactParameter_norm_sq_mul`,
  `grandAngularSq_eq_two_mul_energy_mul_impactParameter_sq`.
* `deriv_grandAngularTensor_apply_eq_zero`, `deriv_grandAngularSq_eq_zero`,
  `grandAngularTensor_eq_of_deriv_centralForce`,
  `grandAngularSq_eq_of_centralForce`,
  `grandAngularTensor_and_sq_eq_of_centralForce`,
  `grandAngularSq_eq_two_mul_energy_mul_impactParameter_sq_of_centralPotential`,
  `exists_sixDim_scattering_benchmark`.

## Source correspondence

* `main.tex`, `\label{grandL}`:
  - Bivector, tensor components, and magnitude (lines 412–423): `grandAngularBivector`,
    `grandAngularTensor`, `pairingDual_grandAngularBivector`, `grandAngularSq`.
  - Lagrange identity and radial-angular separation `\label{gam}` (lines 424–436, 449–461, 530):
    `grandAngularSq_eq_norm_sq_sub_inner_sq`, `grandAngularSq_eq_det_gram`,
    `deriv_radial_smul`, `norm_deriv_radial_smul_sq`,
    `grandAngularSq_radial_smul_eq_grandAngularSq`, `grandAngularSq_radial_smul`,
    `grandAngularSq_planar_polar`, `grandAngularSq_colatitude`,
    `grandAngularSq_colatitude_yxz`, `grandAngularSq_fin_three_eq_norm_crossProduct_sq`.
  - Centrifugal barrier and close-approach avoidance (lines 656–661):
    `oneBodyHamiltonian`, `oneBodyHamiltonian_eq_radial_add_grandAngularSq`,
    `centrifugal_barrier_pos_and_le_norm_sq`.
  - Impact parameter projection and `Λ₀² = 2 μ E b²` (lines 662–665):
    `impactParameterVec`, `finrank_orthogonal_span_momentum`,
    `finrank_orthogonal_span_momentum_jacobi`, `grandAngularSq_impactParameterVec`,
    `grandAngularSq_eq_impactParameter_norm_sq_mul`,
    `grandAngularSq_eq_two_mul_energy_mul_impactParameter_sq`.
  - Central-force conservation laws (lines 667–671):
    `deriv_grandAngularTensor_apply_eq_zero`, `deriv_grandAngularSq_eq_zero`,
    `grandAngularTensor_eq_of_deriv_centralForce`, `grandAngularSq_eq_of_centralForce`,
    `grandAngularSq_eq_two_mul_energy_mul_impactParameter_sq_of_centralPotential`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2405_05233

/-! ### 1. Grand Angular Momentum Tensor and Exterior Bivector -/

section TensorAndBivector

variable {ι : Type*}

/-- Componentwise grand angular momentum tensor `Λ_{ij} = ρ_i P_j - ρ_j P_i` on
`EuclideanSpace ℝ ι`. -/
noncomputable def grandAngularTensor (ρ P : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ρ i * P j - ρ j * P i

theorem grandAngularTensor_def (ρ P : EuclideanSpace ℝ ι) :
    grandAngularTensor ρ P = Matrix.of fun i j ↦ ρ i * P j - ρ j * P i := rfl

@[simp, grind =] theorem grandAngularTensor_apply (ρ P : EuclideanSpace ℝ ι) (i j : ι) :
    grandAngularTensor ρ P i j = ρ i * P j - ρ j * P i := rfl

/-- Skew-symmetry of the grand angular momentum tensor: `Λᵀ = -Λ`. -/
@[simp, grind =] theorem grandAngularTensor_transpose (ρ P : EuclideanSpace ℝ ι) :
    (grandAngularTensor ρ P).transpose = -grandAngularTensor ρ P := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, grandAngularTensor_apply]; ring

@[simp, grind =] theorem grandAngularTensor_self (ρ : EuclideanSpace ℝ ι) :
    grandAngularTensor ρ ρ = 0 := by
  ext i j; simp only [grandAngularTensor_apply, Matrix.zero_apply]; ring

@[simp, grind =] theorem grandAngularTensor_zero_left (P : EuclideanSpace ℝ ι) :
    grandAngularTensor 0 P = 0 := by ext i j; simp

@[simp, grind =] theorem grandAngularTensor_zero_right (ρ : EuclideanSpace ℝ ι) :
    grandAngularTensor ρ 0 = 0 := by ext i j; simp

/-- Left additivity of `grandAngularTensor`. -/
theorem grandAngularTensor_add_left (ρ₁ ρ₂ P : EuclideanSpace ℝ ι) :
    grandAngularTensor (ρ₁ + ρ₂) P = grandAngularTensor ρ₁ P + grandAngularTensor ρ₂ P := by
  ext i j; simp only [grandAngularTensor_apply, PiLp.add_apply, Matrix.add_apply]; ring

/-- Right additivity of `grandAngularTensor`. -/
theorem grandAngularTensor_add_right (ρ P₁ P₂ : EuclideanSpace ℝ ι) :
    grandAngularTensor ρ (P₁ + P₂) = grandAngularTensor ρ P₁ + grandAngularTensor ρ P₂ := by
  ext i j; simp only [grandAngularTensor_apply, PiLp.add_apply, Matrix.add_apply]; ring

/-- Left scalar homogeneity of `grandAngularTensor`. -/
theorem grandAngularTensor_smul_left (c : ℝ) (ρ P : EuclideanSpace ℝ ι) :
    grandAngularTensor (c • ρ) P = c • grandAngularTensor ρ P := by
  ext i j
  simp only [grandAngularTensor_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Right scalar homogeneity of `grandAngularTensor`. -/
theorem grandAngularTensor_smul_right (c : ℝ) (ρ P : EuclideanSpace ℝ ι) :
    grandAngularTensor ρ (c • P) = c • grandAngularTensor ρ P := by
  ext i j
  simp only [grandAngularTensor_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Collinearity invariance: shifting `ρ` along `P` leaves `grandAngularTensor ρ P` unchanged. -/
@[simp, grind =] theorem grandAngularTensor_add_smul_left (c : ℝ) (ρ P : EuclideanSpace ℝ ι) :
    grandAngularTensor (ρ + c • P) P = grandAngularTensor ρ P := by
  rw [grandAngularTensor_add_left, grandAngularTensor_smul_left, grandAngularTensor_self,
    smul_zero, add_zero]

/-- Collinearity invariance: shifting `P` along `ρ` leaves `grandAngularTensor ρ P` unchanged. -/
@[simp, grind =] theorem grandAngularTensor_add_smul_right (c : ℝ) (ρ P : EuclideanSpace ℝ ι) :
    grandAngularTensor ρ (P + c • ρ) = grandAngularTensor ρ P := by
  rw [grandAngularTensor_add_right, grandAngularTensor_smul_right, grandAngularTensor_self,
    smul_zero, add_zero]

/-- Entrywise characterization of vanishing grand angular momentum tensor. -/
theorem grandAngularTensor_eq_zero_iff (ρ P : EuclideanSpace ℝ ι) :
    grandAngularTensor ρ P = 0 ↔ ∀ i j : ι, ρ i * P j = ρ j * P i := by
  simp [← Matrix.ext_iff, sub_eq_zero]

/-- Exterior bivector `Λ = ρ ∧ P ∈ ⋀[ℝ]^2 (EuclideanSpace ℝ ι)` representing the coordinate-free
grand angular momentum tensor. -/
noncomputable def grandAngularBivector (ρ P : EuclideanSpace ℝ ι) :
    ⋀[ℝ]^2 (EuclideanSpace ℝ ι) :=
  exteriorPower.ιMulti ℝ 2 ![ρ, P]

theorem grandAngularBivector_def (ρ P : EuclideanSpace ℝ ι) :
    grandAngularBivector ρ P = exteriorPower.ιMulti ℝ 2 ![ρ, P] := rfl

@[simp, grind =] theorem grandAngularBivector_self (ρ : EuclideanSpace ℝ ι) :
    grandAngularBivector ρ ρ = 0 :=
  (exteriorPower.ιMulti ℝ 2).map_eq_zero_of_eq ![ρ, ρ] (i := 0) (j := 1) rfl (by decide)

/-- Swapping position and momentum negates the grand angular momentum bivector `ρ ∧ P`. -/
theorem grandAngularBivector_swap (ρ P : EuclideanSpace ℝ ι) :
    grandAngularBivector P ρ = -grandAngularBivector ρ P := by
  have hperm : (![P, ρ] : Fin 2 → EuclideanSpace ℝ ι) = ![ρ, P] ∘ Equiv.swap 0 1 := by
    ext k; fin_cases k <;> rfl
  rw [grandAngularBivector_def, grandAngularBivector_def, hperm,
    (exteriorPower.ιMulti ℝ 2).map_perm, Equiv.Perm.sign_swap (by decide)]; simp

/-- Left scalar homogeneity of `grandAngularBivector`. -/
theorem grandAngularBivector_smul_left (c : ℝ) (ρ P : EuclideanSpace ℝ ι) :
    grandAngularBivector (c • ρ) P = c • grandAngularBivector ρ P := by
  have hupd : Function.update (![ρ, P] : Fin 2 → _) 0 (c • ρ) = ![c • ρ, P] := by
    ext k; fin_cases k <;> rfl
  have hself : Function.update (![ρ, P] : Fin 2 → _) 0 ρ = ![ρ, P] := by ext k; fin_cases k <;> rfl
  have h := (exteriorPower.ιMulti ℝ 2).map_update_smul ![ρ, P] 0 c ρ
  rwa [hupd, hself] at h

/-- Coordinate linear functional extracting the `i`-th component on `EuclideanSpace ℝ ι`. -/
noncomputable def euclideanCoordDual (i : ι) : Module.Dual ℝ (EuclideanSpace ℝ ι) :=
  (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

@[simp, grind =] theorem euclideanCoordDual_apply (i : ι) (v : EuclideanSpace ℝ ι) :
    euclideanCoordDual i v = v i := rfl

/-- Pairing `grandAngularBivector ρ P` with `e_i ∧ e_j` recovers `grandAngularTensor ρ P i j`. -/
theorem pairingDual_grandAngularBivector (ρ P : EuclideanSpace ℝ ι) (i j : ι) :
    exteriorPower.pairingDual ℝ (EuclideanSpace ℝ ι) 2
        (exteriorPower.ιMulti ℝ 2 ![euclideanCoordDual i, euclideanCoordDual j])
        (grandAngularBivector ρ P) =
      grandAngularTensor ρ P i j := by
  rw [grandAngularBivector_def, exteriorPower.pairingDual_ιMulti_ιMulti]; simp [Matrix.det_fin_two]

/-- The exterior bivector `ρ ∧ P` vanishes if and only if `grandAngularTensor ρ P` vanishes. -/
theorem grandAngularBivector_eq_zero_iff (ρ P : EuclideanSpace ℝ ι) :
    grandAngularBivector ρ P = 0 ↔ grandAngularTensor ρ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j; rw [← pairingDual_grandAngularBivector, h, map_zero, Matrix.zero_apply]
  · by_cases hP : P = 0
    · rw [hP, ← neg_eq_zero, ← grandAngularBivector_swap]
      simpa using grandAngularBivector_smul_left 0 ρ ρ
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, P j₀ ≠ 0 := by
        by_contra! hall; exact hP (by ext j; exact hall j)
      have hcol : ρ = (ρ j₀ / P j₀) • P := by
        ext i
        have hij := (grandAngularTensor_eq_zero_iff ρ P).mp h i j₀
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hj₀, hij, mul_comm]
      rw [hcol, grandAngularBivector_smul_left, grandAngularBivector_self, smul_zero]

end TensorAndBivector

/-! ### 2. Lagrange's Identity, Gram Determinant Bridge, and Orthogonal Invariance -/

section LagrangeIdentity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Squared magnitude `Λ² = (1 / 2) ∑_{i,j} Λ_{ij}²` of the grand angular momentum tensor. -/
noncomputable def grandAngularSq (ρ P : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (grandAngularTensor ρ P i j) ^ 2

theorem grandAngularSq_def (ρ P : EuclideanSpace ℝ ι) :
    grandAngularSq ρ P = (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (grandAngularTensor ρ P i j) ^ 2 := rfl

/-- Bridge to `TauCeti.angularMomentum` in the coordinate plane of `e_i` and `e_j`. -/
theorem grandAngularTensor_eq_angularMomentum_single [DecidableEq ι]
    (ρ P : EuclideanSpace ℝ ι) (i j : ι) :
    grandAngularTensor ρ P i j =
      TauCeti.angularMomentum (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (ρ, P) := by
  simp [TauCeti.angularMomentum_apply, EuclideanSpace.inner_single_right]

/-- Nonnegativity of the squared grand angular momentum `Λ²`. -/
theorem grandAngularSq_nonneg (ρ P : EuclideanSpace ℝ ι) : 0 ≤ grandAngularSq ρ P := by
  rw [grandAngularSq_def]; positivity

/-- Lagrange's identity for the squared grand angular momentum: `Λ² = ‖ρ‖² ‖P‖² - ⟪ρ, P⟫²`. -/
theorem grandAngularSq_eq_norm_sq_sub_inner_sq (ρ P : EuclideanSpace ℝ ι) :
    grandAngularSq ρ P = ‖ρ‖ ^ 2 * ‖P‖ ^ 2 - ⟪ρ, P⟫_ℝ ^ 2 := by
  rw [grandAngularSq_def, EuclideanSpace.real_norm_sq_eq ρ, EuclideanSpace.real_norm_sq_eq P,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [dotProduct, grandAngularTensor_apply]
  have hexp (i j : ι) : (ρ i * P j - ρ j * P i) ^ 2 =
      (ρ i) ^ 2 * (P j) ^ 2 + (ρ j) ^ 2 * (P i) ^ 2 - 2 * ((P i * ρ i) * (P j * ρ j)) := by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [← Finset.mul_sum]; ring

@[simp, grind =] theorem grandAngularSq_self (ρ : EuclideanSpace ℝ ι) : grandAngularSq ρ ρ = 0 := by
  rw [grandAngularSq_eq_norm_sq_sub_inner_sq, real_inner_self_eq_norm_sq]; ring

@[simp, grind =] theorem grandAngularSq_zero_left (P : EuclideanSpace ℝ ι) :
    grandAngularSq 0 P = 0 := by
  rw [grandAngularSq_eq_norm_sq_sub_inner_sq, norm_zero, inner_zero_left]; ring

@[simp, grind =] theorem grandAngularSq_zero_right (ρ : EuclideanSpace ℝ ι) :
    grandAngularSq ρ 0 = 0 := by
  rw [grandAngularSq_eq_norm_sq_sub_inner_sq, norm_zero, inner_zero_right]; ring

/-- Identification of `grandAngularSq ρ P` with the `2 × 2` Gram determinant of `![ρ, P]`. -/
theorem grandAngularSq_eq_det_gram (ρ P : EuclideanSpace ℝ ι) :
    grandAngularSq ρ P = (Matrix.gram ℝ ![ρ, P]).det := by
  rw [grandAngularSq_eq_norm_sq_sub_inner_sq, Matrix.real_det_gram_fin_two,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Quadratic scaling of `grandAngularSq` in its first argument. -/
theorem grandAngularSq_smul_left (c : ℝ) (ρ P : EuclideanSpace ℝ ι) :
    grandAngularSq (c • ρ) P = c ^ 2 * grandAngularSq ρ P := by
  rw [grandAngularSq_eq_norm_sq_sub_inner_sq, grandAngularSq_eq_norm_sq_sub_inner_sq,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]; ring

/-- Quadratic scaling of `grandAngularSq` in its second argument. -/
theorem grandAngularSq_smul_right (c : ℝ) (ρ P : EuclideanSpace ℝ ι) :
    grandAngularSq ρ (c • P) = c ^ 2 * grandAngularSq ρ P := by
  rw [grandAngularSq_eq_norm_sq_sub_inner_sq, grandAngularSq_eq_norm_sq_sub_inner_sq,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring

@[simp, grind =] theorem grandAngularSq_add_smul_left (c : ℝ) (ρ P : EuclideanSpace ℝ ι) :
    grandAngularSq (ρ + c • P) P = grandAngularSq ρ P := by
  simpa [ grandAngularSq_eq_norm_sq_sub_inner_sq ] using
    TauCeti.sq_sub_inner_sq_smul_add_smul 1 c 0 1 ρ P

@[simp, grind =] theorem grandAngularSq_add_smul_right (c : ℝ) (ρ P : EuclideanSpace ℝ ι) :
    grandAngularSq ρ (P + c • ρ) = grandAngularSq ρ P := by
  simpa [add_comm, grandAngularSq_eq_norm_sq_sub_inner_sq] using
    TauCeti.sq_sub_inner_sq_smul_add_smul 1 0 c 1 ρ P

/-- The squared grand angular momentum `Λ²` vanishes if and only if the tensor `Λ` vanishes. -/
theorem grandAngularSq_eq_zero_iff (ρ P : EuclideanSpace ℝ ι) :
    grandAngularSq ρ P = 0 ↔ grandAngularTensor ρ P = 0 := by
  rw [grandAngularSq_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
  have hsum : ∑ i : ι, ∑ j : ι, (ρ i * P j - ρ j * P i) ^ 2 = 0 := by
    simp only [grandAngularTensor_apply] at h; linarith
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
  simpa [grandAngularTensor_apply] using sq_eq_zero_iff.mp hij

/-- Invariance of `grandAngularSq` under any linear isometric embedding between Euclidean spaces. -/
@[simp, grind =] theorem grandAngularSq_linearIsometry
    (U : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ κ) (ρ P : EuclideanSpace ℝ ι) :
    grandAngularSq (U ρ) (U P) = grandAngularSq ρ P := by
  rw [grandAngularSq_eq_norm_sq_sub_inner_sq, grandAngularSq_eq_norm_sq_sub_inner_sq,
    U.norm_map, U.norm_map, U.inner_map_map]

/-- Orthogonal transformation invariance: any linear isometric equivalence `U` preserves `Λ²`. -/
@[simp, grind =] theorem grandAngularSq_linearIsometryEquiv
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) (ρ P : EuclideanSpace ℝ ι) :
    grandAngularSq (U ρ) (U P) = grandAngularSq ρ P :=
  grandAngularSq_linearIsometry U.toLinearIsometry ρ P

end LagrangeIdentity

/-! ### 3. Hyperspherical Radial-Angular Separation and 2D/3D Coordinate Specializations -/

section RadialAngularSeparation

/-- Leibniz velocity decomposition `(r • u)' = r' • u + r • u'` in `HasDerivAt` form. -/
theorem hasDerivAt_radial_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ → ℝ} {r' : ℝ} {u : ℝ → E} {u' : E} {t : ℝ}
    (hr : HasDerivAt r r' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ r s • u s) (r' • u t + r t • u') t :=
  (hr.smul hu).congr_deriv (add_comm _ _)

/-- Velocity decomposition `(r • u)'(t) = r'(t) • u(t) + r(t) • u'(t)` along differentiable
curves. -/
theorem deriv_radial_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ → ℝ} {u : ℝ → E} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hu : DifferentiableAt ℝ u t) :
    deriv (fun s ↦ r s • u s) t = deriv r t • u t + r t • deriv u t :=
  (hasDerivAt_radial_smul hr.hasDerivAt hu.hasDerivAt).deriv

section GeneralDimension

variable {ι : Type*} [Fintype ι]

/-- Along a curve `u` with derivative `u'` at `t` satisfying `‖u s‖ = 1` near `t`,
`⟪u t, u'⟫ = 0`. -/
theorem inner_eq_zero_of_hasDerivAt_of_norm_eq_one
    {u : ℝ → EuclideanSpace ℝ ι} {u' : EuclideanSpace ℝ ι} {t : ℝ}
    (hu : HasDerivAt u u' t) (hnorm : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1) :
    ⟪u t, u'⟫_ℝ = 0 := by
  have hsq : (fun s ↦ ‖u s‖ ^ 2) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := hnorm.mono fun s hs ↦ by simp [hs]
  linarith [hu.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hsq)]

/-- Along a differentiable curve `u` with `‖u s‖ = 1` near `t`, `⟪u t, deriv u t⟫ = 0`. -/
theorem inner_deriv_eq_zero_of_norm_eq_one {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hnorm : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1) :
    ⟪u t, deriv u t⟫_ℝ = 0 :=
  inner_eq_zero_of_hasDerivAt_of_norm_eq_one hu.hasDerivAt hnorm

/-- Squared speed decomposition `‖(r • u)'(t)‖² = (r'(t))² + (r(t))² ‖u'(t)‖²` when `‖u(t)‖ = 1`
and `⟪u(t), u'(t)⟫ = 0`. -/
theorem norm_deriv_radial_smul_sq {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hu : DifferentiableAt ℝ u t)
    (hunorm : ‖u t‖ = 1) (hortho : ⟪u t, deriv u t⟫_ℝ = 0) :
    ‖deriv (fun s ↦ r s • u s) t‖ ^ 2 = (deriv r t) ^ 2 + (r t) ^ 2 * ‖deriv u t‖ ^ 2 := by
  rw [deriv_radial_smul hr hu, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    hortho, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, hunorm]; ring

/-- First step of radial-angular separation (`HasDerivAt` form):
`Λ²(r u, μ ρ') = μ² r⁴ Λ²(u, u')`. -/
theorem grandAngularSq_radial_smul_eq_grandAngularSq_of_hasDerivAt
    (μ : ℝ) {r : ℝ → ℝ} {r' : ℝ} {u : ℝ → EuclideanSpace ℝ ι} {u' ρ' : EuclideanSpace ℝ ι}
    {t : ℝ} (hr : HasDerivAt r r' t) (hu : HasDerivAt u u' t)
    (hρ : HasDerivAt (fun s ↦ r s • u s) ρ' t) :
    grandAngularSq (r t • u t) (μ • ρ') = μ ^ 2 * (r t) ^ 4 * grandAngularSq (u t) u' := by
  rw [hρ.unique (hasDerivAt_radial_smul hr hu), smul_add, smul_smul, smul_smul, add_comm,
    grandAngularSq_smul_left, grandAngularSq_add_smul_right, grandAngularSq_smul_right]; ring

/-- Full radial-angular separation (`HasDerivAt` form): `Λ²(r u, μ ρ') = μ² r⁴ ‖u'‖²`. -/
theorem grandAngularSq_radial_smul_of_hasDerivAt
    (μ : ℝ) {r : ℝ → ℝ} {r' : ℝ} {u : ℝ → EuclideanSpace ℝ ι} {u' ρ' : EuclideanSpace ℝ ι}
    {t : ℝ} (hr : HasDerivAt r r' t) (hu : HasDerivAt u u' t)
    (hρ : HasDerivAt (fun s ↦ r s • u s) ρ' t) (hnorm : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1) :
    grandAngularSq (r t • u t) (μ • ρ') = μ ^ 2 * (r t) ^ 4 * ‖u'‖ ^ 2 := by
  rw [grandAngularSq_radial_smul_eq_grandAngularSq_of_hasDerivAt μ hr hu hρ,
    grandAngularSq_eq_norm_sq_sub_inner_sq, hnorm.self_of_nhds,
    inner_eq_zero_of_hasDerivAt_of_norm_eq_one hu hnorm]; ring

/-- First step of radial-angular separation (`deriv` form):
`Λ²(r(t) u(t), μ (r • u)'(t)) = μ² r(t)⁴ Λ²(u(t), u'(t))`. -/
theorem grandAngularSq_radial_smul_eq_grandAngularSq
    (μ : ℝ) {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hu : DifferentiableAt ℝ u t) :
    grandAngularSq (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) =
      μ ^ 2 * (r t) ^ 4 * grandAngularSq (u t) (deriv u t) :=
  grandAngularSq_radial_smul_eq_grandAngularSq_of_hasDerivAt μ hr.hasDerivAt hu.hasDerivAt
    (hasDerivAt_radial_smul hr.hasDerivAt hu.hasDerivAt).differentiableAt.hasDerivAt

/-- Full hyperspherical radial-angular separation (`deriv` form): when `‖u s‖ = 1` near `t`,
`Λ²(r(t) u(t), μ (r • u)'(t)) = μ² r(t)⁴ ‖u'(t)‖²`. -/
theorem grandAngularSq_radial_smul (μ : ℝ) {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hu : DifferentiableAt ℝ u t)
    (hnorm : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1) :
    grandAngularSq (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) =
      μ ^ 2 * (r t) ^ 4 * ‖deriv u t‖ ^ 2 :=
  grandAngularSq_radial_smul_of_hasDerivAt μ hr.hasDerivAt hu.hasDerivAt
    (hasDerivAt_radial_smul hr.hasDerivAt hu.hasDerivAt).differentiableAt.hasDerivAt hnorm

/-- Specialization of `grandAngularSq_radial_smul` to curves remaining in
`Metric.sphere (0 : EuclideanSpace ℝ ι) 1` near `t`. -/
theorem grandAngularSq_radial_smul_sphere
    (μ : ℝ) {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hu : DifferentiableAt ℝ u t)
    (hsphere : ∀ᶠ s in 𝓝 t, u s ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    grandAngularSq (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) =
      μ ^ 2 * (r t) ^ 4 * ‖deriv u t‖ ^ 2 :=
  grandAngularSq_radial_smul μ hr hu (hsphere.mono fun _ hs ↦ mem_sphere_zero_iff_norm.mp hs)

end GeneralDimension

section TwoAndThreeDimSpecializations

private lemma hasDerivAt_euclidean_fin_iff {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {u' : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt u u' t ↔ ∀ i : Fin n, HasDerivAt (fun s ↦ u s i) (u' i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt]; rfl

/-- The planar polar vector `(sin θ, cos θ)` has unit norm in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_planar_polar_unit (θ : ℝ) :
    ‖(!₂[Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(!₂[Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; exact Real.sin_sq_add_cos_sq θ
  exact (sq_eq_one_iff.mp hsq).resolve_right (by
    linarith [norm_nonneg (!₂[Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 2))])

/-- Derivative of the planar polar unit vector `s ↦ !₂[sin (θ s), cos (θ s)]` at `t`. -/
theorem hasDerivAt_planar_polar_unit {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ (!₂[Real.sin (θ s), Real.cos (θ s)] : EuclideanSpace ℝ (Fin 2)))
      !₂[θ' * Real.cos (θ t), -(θ' * Real.sin (θ t))] t := by
  rw [hasDerivAt_euclidean_fin_iff]; intro i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact hθ.sin.congr_deriv (by ring)
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hθ.cos.congr_deriv (by ring)

/-- Squared angular speed `‖u'(t)‖² = (θ'(t))²` for `u(s) = !₂[sin (θ s), cos (θ s)]` in `ℝ²`. -/
theorem norm_deriv_planar_polar_sq {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t) :
    ‖deriv (fun s ↦ (!₂[Real.sin (θ s), Real.cos (θ s)] : EuclideanSpace ℝ (Fin 2))) t‖ ^ 2 =
      (deriv θ t) ^ 2 := by
  rw [(hasDerivAt_planar_polar_unit hθ.hasDerivAt).deriv, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (deriv θ t) ^ 2 * Real.sin_sq_add_cos_sq (θ t)

/-- Planar two-body recovery: for `u(s) = !₂[sin (θ s), cos (θ s)]` in `EuclideanSpace ℝ (Fin 2)`,
`Λ² = μ² r(t)⁴ (θ'(t))²`. -/
theorem grandAngularSq_planar_polar (μ : ℝ) {r θ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hθ : DifferentiableAt ℝ θ t) :
    grandAngularSq
        (r t • (!₂[Real.sin (θ t), Real.cos (θ t)] : EuclideanSpace ℝ (Fin 2)))
        (μ • deriv (fun s ↦ r s • (!₂[Real.sin (θ s), Real.cos (θ s)] :
          EuclideanSpace ℝ (Fin 2))) t) =
      μ ^ 2 * (r t) ^ 4 * (deriv θ t) ^ 2 := by
  have hu := (hasDerivAt_planar_polar_unit hθ.hasDerivAt).differentiableAt
  rw [grandAngularSq_radial_smul μ hr hu
    (Filter.Eventually.of_forall fun s ↦ norm_planar_polar_unit (θ s)),
    norm_deriv_planar_polar_sq hθ]

/-- Three-dimensional bridge: `grandAngularSq ρ P = ‖ρ ×₃ P‖²` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem grandAngularSq_fin_three_eq_norm_crossProduct_sq (ρ P : EuclideanSpace ℝ (Fin 3)) :
    grandAngularSq ρ P = ‖WithLp.toLp 2 (WithLp.ofLp ρ ⨯₃ WithLp.ofLp P)‖ ^ 2 := by
  rw [grandAngularSq_def, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three, grandAngularTensor_apply, crossProduct,
    LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Unit norm of `Geometry.Sphere.colatUnitRadial θ φ` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_colatUnitRadial_toLp (θ φ : ℝ) :
    ‖WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial,
      Geometry.Sphere.colatUnitRadial_dot_self]
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ))])

/-- Time derivative of `s ↦ WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial (θ s) (φ s))` expanded
in the orthonormal tangent frame `(colatUnitTheta, colatUnitPhi)`. -/
theorem hasDerivAt_colatUnitRadial_toLp {θ φ : ℝ → ℝ} {θ' φ' t : ℝ}
    (hθ : HasDerivAt θ θ' t) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial (θ s) (φ s)))
      (θ' • WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta (θ t) (φ t)) +
        (φ' * Real.sin (θ t)) • WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi (φ t))) t := by
  rw [hasDerivAt_euclidean_fin_iff]; intro i; fin_cases i
  · simp only [Fin.zero_eta, Geometry.Sphere.colatUnitRadial_def,
      Geometry.Sphere.colatUnitTheta_def, Geometry.Sphere.colatUnitPhi_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    exact (hθ.sin.mul hφ.cos).congr_deriv (by ring)
  · simp only [Fin.mk_one, Geometry.Sphere.colatUnitRadial_def,
      Geometry.Sphere.colatUnitTheta_def, Geometry.Sphere.colatUnitPhi_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (hθ.sin.mul hφ.sin).congr_deriv (by ring)
  · simp only [Fin.reduceFinMk, Geometry.Sphere.colatUnitRadial_def,
      Geometry.Sphere.colatUnitTheta_def, Geometry.Sphere.colatUnitPhi_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    exact hθ.cos.congr_deriv (by ring)

/-- Squared angular speed `‖u'(t)‖² = (θ'(t))² + (φ'(t))² sin²(θ(t))` in colatitude-azimuthal
coordinates `Geometry.Sphere.colatUnitRadial`. -/
theorem norm_deriv_colatUnitRadial_sq {θ φ : ℝ → ℝ} {t : ℝ}
    (hθ : DifferentiableAt ℝ θ t) (hφ : DifferentiableAt ℝ φ t) :
    ‖deriv (fun s ↦ WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial (θ s) (φ s))) t‖ ^ 2 =
      (deriv θ t) ^ 2 + (deriv φ t) ^ 2 * (Real.sin (θ t)) ^ 2 := by
  rw [(hasDerivAt_colatUnitRadial_toLp hθ.hasDerivAt hφ.hasDerivAt).deriv]
  have hortho : ⟪WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta (θ t) (φ t)),
      WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi (φ t))⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hnθ : ‖WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta (θ t) (φ t))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial,
      Geometry.Sphere.colatUnitTheta_dot_self]
  have hnφ : ‖WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi (φ t))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial,
      Geometry.Sphere.colatUnitPhi_dot_self]
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hortho,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, hnθ, hnφ]; ring

/-- Three-dimensional spherical-fork grand angular momentum formula using
`Geometry.Sphere.colatUnitRadial`: `Λ² = μ² r(t)⁴ ((θ'(t))² + (φ'(t))² sin²(θ(t)))`. -/
theorem grandAngularSq_colatitude (μ : ℝ) {r θ φ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hθ : DifferentiableAt ℝ θ t) (hφ : DifferentiableAt ℝ φ t) :
    grandAngularSq
        (r t • WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial (θ t) (φ t)))
        (μ • deriv (fun s ↦ r s •
          WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial (θ s) (φ s))) t) =
      μ ^ 2 * (r t) ^ 4 * ((deriv θ t) ^ 2 + (deriv φ t) ^ 2 * (Real.sin (θ t)) ^ 2) := by
  have hu := (hasDerivAt_colatUnitRadial_toLp hθ.hasDerivAt hφ.hasDerivAt).differentiableAt
  rw [grandAngularSq_radial_smul μ hr hu
    (Filter.Eventually.of_forall fun s ↦ norm_colatUnitRadial_toLp (θ s) (φ s)),
    norm_deriv_colatUnitRadial_sq hθ hφ]

/-- Unit norm of the `(y, x, z)` spherical-fork vector `!₂[sin θ * sin φ, sin θ * cos φ, cos θ]`. -/
theorem norm_colatitude_yxz_unit (θ φ : ℝ) :
    ‖(!₂[Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ, Real.cos θ] :
      EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(!₂[Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ, Real.cos θ] :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ
  exact (sq_eq_one_iff.mp hsq).resolve_right (by
    linarith [norm_nonneg (!₂[Real.sin θ * Real.sin φ,
      Real.sin θ * Real.cos φ, Real.cos θ] : EuclideanSpace ℝ (Fin 3))])

/-- Time derivative of `s ↦ !₂[sin (θ s) * sin (φ s), sin (θ s) * cos (φ s), cos (θ s)]`. -/
theorem hasDerivAt_colatitude_yxz {θ φ : ℝ → ℝ} {θ' φ' t : ℝ}
    (hθ : HasDerivAt θ θ' t) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ (!₂[Real.sin (θ s) * Real.sin (φ s),
        Real.sin (θ s) * Real.cos (φ s), Real.cos (θ s)] : EuclideanSpace ℝ (Fin 3)))
      !₂[θ' * Real.cos (θ t) * Real.sin (φ t) + φ' * Real.sin (θ t) * Real.cos (φ t),
        θ' * Real.cos (θ t) * Real.cos (φ t) - φ' * Real.sin (θ t) * Real.sin (φ t),
        -(θ' * Real.sin (θ t))] t := by
  rw [hasDerivAt_euclidean_fin_iff]; intro i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    exact (hθ.sin.mul hφ.sin).congr_deriv (by ring)
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (hθ.sin.mul hφ.cos).congr_deriv (by ring)
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    exact hθ.cos.congr_deriv (by ring)

/-- Squared angular speed `‖u'(t)‖² = (θ'(t))² + (φ'(t))² sin²(θ(t))` in `(y, x, z)` ordering. -/
theorem norm_deriv_colatitude_yxz_sq {θ φ : ℝ → ℝ} {t : ℝ}
    (hθ : DifferentiableAt ℝ θ t) (hφ : DifferentiableAt ℝ φ t) :
    ‖deriv (fun s ↦ (!₂[Real.sin (θ s) * Real.sin (φ s),
        Real.sin (θ s) * Real.cos (φ s), Real.cos (θ s)] : EuclideanSpace ℝ (Fin 3))) t‖ ^ 2 =
      (deriv θ t) ^ 2 + (deriv φ t) ^ 2 * (Real.sin (θ t)) ^ 2 := by
  rw [(hasDerivAt_colatitude_yxz hθ.hasDerivAt hφ.hasDerivAt).deriv,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    ((deriv θ t * Real.cos (θ t)) ^ 2 + (deriv φ t * Real.sin (θ t)) ^ 2) *
      Real.sin_sq_add_cos_sq (φ t) +
    (deriv θ t) ^ 2 * Real.cos_sq_add_sin_sq (θ t)

/-- Three-dimensional spherical-fork grand angular momentum in `(y, x, z)` ordering:
`Λ² = μ² r(t)⁴ ((θ'(t))² + (φ'(t))² sin²(θ(t)))`. -/
theorem grandAngularSq_colatitude_yxz (μ : ℝ) {r θ φ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hθ : DifferentiableAt ℝ θ t) (hφ : DifferentiableAt ℝ φ t) :
    grandAngularSq
        (r t • (!₂[Real.sin (θ t) * Real.sin (φ t),
          Real.sin (θ t) * Real.cos (φ t), Real.cos (θ t)] : EuclideanSpace ℝ (Fin 3)))
        (μ • deriv (fun s ↦ r s • (!₂[Real.sin (θ s) * Real.sin (φ s),
          Real.sin (θ s) * Real.cos (φ s), Real.cos (θ s)] : EuclideanSpace ℝ (Fin 3))) t) =
      μ ^ 2 * (r t) ^ 4 * ((deriv θ t) ^ 2 + (deriv φ t) ^ 2 * (Real.sin (θ t)) ^ 2) := by
  have hu := (hasDerivAt_colatitude_yxz hθ.hasDerivAt hφ.hasDerivAt).differentiableAt
  rw [grandAngularSq_radial_smul μ hr hu
    (Filter.Eventually.of_forall fun s ↦ norm_colatitude_yxz_unit (θ s) (φ s)),
    norm_deriv_colatitude_yxz_sq hθ hφ]

end TwoAndThreeDimSpecializations

end RadialAngularSeparation

/-! ### 4. Centrifugal Barrier Decomposition and Close-Approach Avoidance -/

section CentrifugalBarrier

variable {ι : Type*} [Fintype ι]

/-- Mass-weighted reduced one-body Hamiltonian `H(ρ, P) = ‖P‖² / (2 μ) + V(ρ)` on
`EuclideanSpace ℝ ι`. -/
noncomputable def oneBodyHamiltonian (μ : ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (ρ P : EuclideanSpace ℝ ι) : ℝ :=
  ‖P‖ ^ 2 / (2 * μ) + V ρ

theorem oneBodyHamiltonian_def (μ : ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (ρ P : EuclideanSpace ℝ ι) :
    oneBodyHamiltonian μ V ρ P = ‖P‖ ^ 2 / (2 * μ) + V ρ := rfl

@[simp, grind =] theorem oneBodyHamiltonian_zero_momentum (μ : ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (ρ : EuclideanSpace ℝ ι) : oneBodyHamiltonian μ V ρ 0 = V ρ := by
  simp [oneBodyHamiltonian_def]

/-- Bridge to `TauCeti.centralForceHamiltonian` when `V(ρ) = U(‖ρ‖)`. -/
theorem oneBodyHamiltonian_central_eq_centralForceHamiltonian
    (μ : ℝ) (U : ℝ → ℝ) (ρ P : EuclideanSpace ℝ ι) :
    oneBodyHamiltonian μ (fun q ↦ U ‖q‖) ρ P = TauCeti.centralForceHamiltonian μ U (ρ, P) := by
  rw [oneBodyHamiltonian_def, TauCeti.centralForceHamiltonian_apply]

/-- Bridge to `TauCeti.effectivePotential` for a central potential `V(ρ) = U(‖ρ‖)` away from `0`. -/
theorem oneBodyHamiltonian_central_eq_effectivePotential
    (μ : ℝ) (U : ℝ → ℝ) {ρ : EuclideanSpace ℝ ι} (hρ : ρ ≠ 0) (P : EuclideanSpace ℝ ι) :
    oneBodyHamiltonian μ (fun q ↦ U ‖q‖) ρ P =
      (TauCeti.radialMomentum (ρ, P)) ^ 2 / (2 * μ) +
        TauCeti.effectivePotential μ √(grandAngularSq ρ P) U ‖ρ‖ := by
  rw [oneBodyHamiltonian_central_eq_centralForceHamiltonian,
    TauCeti.centralForceHamiltonian_eq_radialMomentum_sq_div_add_effectivePotential
      (ℓ := √(grandAngularSq ρ P)) (x := (ρ, P)) hρ
      (by rw [Real.sq_sqrt (grandAngularSq_nonneg ρ P), grandAngularSq_eq_norm_sq_sub_inner_sq])]

/-- Hyperspherical radial-centrifugal decomposition of the one-body Hamiltonian along
`ρ(s) = r(s) • u(s)` with `‖u(s)‖ = 1` near `t` and momentum `P(t) = μ • ρ'(t)`:
`H = (1 / 2) μ (r'(t))² + Λ² / (2 μ r(t)²) + V(ρ(t))`. -/
theorem oneBodyHamiltonian_eq_radial_add_grandAngularSq
    (μ : ℝ) (V : EuclideanSpace ℝ ι → ℝ) {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hu : DifferentiableAt ℝ u t)
    (hnorm : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1) :
    oneBodyHamiltonian μ V (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) =
      (1 / 2 : ℝ) * μ * (deriv r t) ^ 2 +
        grandAngularSq (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) /
          (2 * μ * (r t) ^ 2) +
        V (r t • u t) := by
  rw [oneBodyHamiltonian_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_deriv_radial_smul_sq hr hu hnorm.self_of_nhds
      (inner_deriv_eq_zero_of_norm_eq_one hu hnorm),
    grandAngularSq_radial_smul μ hr hu hnorm]
  field_simp

/-- Bridge between `oneBodyHamiltonian_eq_radial_add_grandAngularSq` and
`TauCeti.effectivePotential` along a hyperspherical curve with `0 ≤ r t`. -/
theorem oneBodyHamiltonian_eq_radial_add_effectivePotential
    (μ : ℝ) (U : ℝ → ℝ) {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr_nonneg : 0 ≤ r t) (hr : DifferentiableAt ℝ r t) (hu : DifferentiableAt ℝ u t)
    (hnorm : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1) :
    oneBodyHamiltonian μ (fun q ↦ U ‖q‖) (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) =
      (1 / 2 : ℝ) * μ * (deriv r t) ^ 2 +
        TauCeti.effectivePotential μ
          √(grandAngularSq (r t • u t) (μ • deriv (fun s ↦ r s • u s) t)) U (r t) := by
  rw [oneBodyHamiltonian_eq_radial_add_grandAngularSq μ (fun q ↦ U ‖q‖) hr hu hnorm,
    TauCeti.effectivePotential_apply, Real.sq_sqrt (grandAngularSq_nonneg _ _),
    norm_smul, hnorm.self_of_nhds, Real.norm_of_nonneg hr_nonneg, mul_one, add_assoc]

/-- Centrifugal barrier close-approach avoidance: if `0 < μ`, `grandAngularSq ρ P ≠ 0`, and
`oneBodyHamiltonian μ V ρ P - V ρ ≤ M₀`, then `0 < M₀` and
`grandAngularSq ρ P / (2 * μ * M₀) ≤ ‖ρ‖²`. -/
theorem centrifugal_barrier_pos_and_le_norm_sq
    {μ M₀ : ℝ} {V : EuclideanSpace ℝ ι → ℝ} {ρ P : EuclideanSpace ℝ ι}
    (hμ : 0 < μ) (hΛ : grandAngularSq ρ P ≠ 0) (hE : oneBodyHamiltonian μ V ρ P - V ρ ≤ M₀) :
    0 < M₀ ∧ grandAngularSq ρ P / (2 * μ * M₀) ≤ ‖ρ‖ ^ 2 := by
  have hΛ_pos : 0 < grandAngularSq ρ P := lt_of_le_of_ne (grandAngularSq_nonneg ρ P) hΛ.symm
  have hρ_sq_pos : 0 < ‖ρ‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hΛ (by simp [h0]))
  have hkin : ‖P‖ ^ 2 ≤ 2 * μ * M₀ := by
    rw [oneBodyHamiltonian_def, add_sub_cancel_right, div_le_iff₀ (by positivity)] at hE; linarith
  have hΛ_le : grandAngularSq ρ P ≤ ‖ρ‖ ^ 2 * ‖P‖ ^ 2 := by
    rw [grandAngularSq_eq_norm_sq_sub_inner_sq]; linarith [sq_nonneg ⟪ρ, P⟫_ℝ]
  have hprod : grandAngularSq ρ P ≤ ‖ρ‖ ^ 2 * (2 * μ * M₀) :=
    hΛ_le.trans (mul_le_mul_of_nonneg_left hkin hρ_sq_pos.le)
  have hM₀ : 0 < M₀ := by
    by_contra! hM₀_le
    have hnonpos : ‖ρ‖ ^ 2 * (2 * μ * M₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hρ_sq_pos.le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hM₀_le)
    linarith
  exact ⟨hM₀, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Sharpness characterization: at `K = oneBodyHamiltonian μ V ρ P - V ρ`, equality
`grandAngularSq ρ P / (2 * μ * K) = ‖ρ‖²` holds if and only if `⟪ρ, P⟫ = 0`. -/
theorem centrifugal_barrier_eq_norm_sq_iff
    {μ : ℝ} (hμ : 0 < μ) (V : EuclideanSpace ℝ ι → ℝ) {ρ P : EuclideanSpace ℝ ι}
    (hΛ : grandAngularSq ρ P ≠ 0) :
    grandAngularSq ρ P / (2 * μ * (oneBodyHamiltonian μ V ρ P - V ρ)) = ‖ρ‖ ^ 2 ↔
      ⟪ρ, P⟫_ℝ = 0 := by
  have hP_sq : ‖P‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h0 ↦ hΛ (by simp [h0]))
  have h2μ : 2 * μ ≠ 0 := by positivity
  rw [oneBodyHamiltonian_def, add_sub_cancel_right, mul_div_cancel₀ _ h2μ,
    grandAngularSq_eq_norm_sq_sub_inner_sq, div_eq_iff hP_sq]
  exact ⟨fun h ↦ sq_eq_zero_iff.mp (by linarith), fun h ↦ by rw [h]; ring⟩

end CentrifugalBarrier

/-! ### 5. Impact Parameter Hyperplane Projection and Initial Grand Angular Momentum -/

section ImpactParameter

variable {ι : Type*} [Fintype ι]

/-- Vector impact parameter `b`, defined as the orthogonal projection of initial position `ρ₀`
onto the hyperplane `(ℝ ∙ P₀)ᗮ` perpendicular to initial momentum `P₀`. -/
noncomputable def impactParameterVec (ρ₀ P₀ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Submodule.starProjection (ℝ ∙ P₀)ᗮ ρ₀

theorem impactParameterVec_def (ρ₀ P₀ : EuclideanSpace ℝ ι) :
    impactParameterVec ρ₀ P₀ = Submodule.starProjection (ℝ ∙ P₀)ᗮ ρ₀ := rfl

/-- Explicit vector formula `b = ρ₀ - (⟪ρ₀, P₀⟫ / ‖P₀‖²) • P₀`, valid unconditionally for all
`ρ₀, P₀ : EuclideanSpace ℝ ι` (including `P₀ = 0`). -/
theorem impactParameterVec_eq_sub (ρ₀ P₀ : EuclideanSpace ℝ ι) :
    impactParameterVec ρ₀ P₀ = ρ₀ - (⟪ρ₀, P₀⟫_ℝ / ‖P₀‖ ^ 2) • P₀ := by
  simp [impactParameterVec_def, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, real_inner_comm]

/-- The impact parameter vector lies in the orthogonal hyperplane `(ℝ ∙ P₀)ᗮ`. -/
theorem impactParameterVec_mem_orthogonal (ρ₀ P₀ : EuclideanSpace ℝ ι) :
    impactParameterVec ρ₀ P₀ ∈ (ℝ ∙ P₀)ᗮ :=
  Submodule.starProjection_apply_mem (ℝ ∙ P₀)ᗮ ρ₀

@[simp, grind =] theorem inner_impactParameterVec_right (ρ₀ P₀ : EuclideanSpace ℝ ι) :
    ⟪impactParameterVec ρ₀ P₀, P₀⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp (impactParameterVec_mem_orthogonal ρ₀ P₀)

@[simp, grind =] theorem inner_impactParameterVec_left (ρ₀ P₀ : EuclideanSpace ℝ ι) :
    ⟪P₀, impactParameterVec ρ₀ P₀⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_impactParameterVec_right]

@[simp, grind =] theorem impactParameterVec_self (P₀ : EuclideanSpace ℝ ι) :
    impactParameterVec P₀ P₀ = 0 := by
  rw [impactParameterVec_def, Submodule.starProjection_orthogonalComplement_singleton_eq_zero]

@[simp, grind =] theorem impactParameterVec_zero_right (ρ₀ : EuclideanSpace ℝ ι) :
    impactParameterVec ρ₀ 0 = ρ₀ := by simp [impactParameterVec_eq_sub]

/-- For nonzero `P₀ : EuclideanSpace ℝ ι`, `(ℝ ∙ P₀)ᗮ` has dimension `Fintype.card ι - 1`. -/
theorem finrank_orthogonal_span_momentum {P₀ : EuclideanSpace ℝ ι} (hP₀ : P₀ ≠ 0) :
    Module.finrank ℝ (ℝ ∙ P₀)ᗮ = Fintype.card ι - 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ P₀)
  rw [finrank_span_singleton hP₀, finrank_euclideanSpace] at hsum; omega

/-- In `(3 N - 3)`-dimensional mass-weighted Jacobi space (`2 ≤ N`), `(ℝ ∙ P₀)ᗮ` has dimension
`3 N - 4`. -/
theorem finrank_orthogonal_span_momentum_jacobi {N : ℕ} (hN : 2 ≤ N)
    {P₀ : EuclideanSpace ℝ (Fin (3 * N - 3))} (hP₀ : P₀ ≠ 0) :
    Module.finrank ℝ (ℝ ∙ P₀)ᗮ = 3 * N - 4 := by
  rw [finrank_orthogonal_span_momentum hP₀, Fintype.card_fin]; omega

/-- Replacing `ρ₀` by `impactParameterVec ρ₀ P₀` preserves `grandAngularTensor`. -/
@[simp, grind =] theorem grandAngularTensor_impactParameterVec (ρ₀ P₀ : EuclideanSpace ℝ ι) :
    grandAngularTensor (impactParameterVec ρ₀ P₀) P₀ = grandAngularTensor ρ₀ P₀ := by
  rw [impactParameterVec_eq_sub, sub_eq_add_neg, ← neg_smul, grandAngularTensor_add_smul_left]

/-- Replacing `ρ₀` by `impactParameterVec ρ₀ P₀` preserves `grandAngularSq`. -/
@[simp, grind =] theorem grandAngularSq_impactParameterVec (ρ₀ P₀ : EuclideanSpace ℝ ι) :
    grandAngularSq (impactParameterVec ρ₀ P₀) P₀ = grandAngularSq ρ₀ P₀ := by
  rw [grandAngularSq_def, grandAngularSq_def]; simp only [grandAngularTensor_impactParameterVec]

/-- Initial grand angular momentum identity `Λ₀² = ‖b‖² ‖P₀‖²`. -/
theorem grandAngularSq_eq_impactParameter_norm_sq_mul (ρ₀ P₀ : EuclideanSpace ℝ ι) :
    grandAngularSq ρ₀ P₀ = ‖impactParameterVec ρ₀ P₀‖ ^ 2 * ‖P₀‖ ^ 2 := by
  rw [← grandAngularSq_impactParameterVec, grandAngularSq_eq_norm_sq_sub_inner_sq,
    inner_impactParameterVec_right]; ring

/-- General-potential initial grand angular momentum formula `Λ₀² = 2 μ (E - V(ρ₀)) ‖b‖²`. -/
theorem grandAngularSq_eq_two_mul_kinetic_mul_impactParameter_sq
    {μ : ℝ} (hμ : μ ≠ 0) (V : EuclideanSpace ℝ ι → ℝ) (ρ₀ P₀ : EuclideanSpace ℝ ι) :
    grandAngularSq ρ₀ P₀ =
      2 * μ * (oneBodyHamiltonian μ V ρ₀ P₀ - V ρ₀) * ‖impactParameterVec ρ₀ P₀‖ ^ 2 := by
  rw [grandAngularSq_eq_impactParameter_norm_sq_mul, oneBodyHamiltonian_def, add_sub_cancel_right]
  field_simp

/-- Asymptotic free incoming scattering formula: when `μ ≠ 0` and `V(ρ₀) = 0`,
`Λ₀² = 2 μ E ‖b‖²` for `E = oneBodyHamiltonian μ V ρ₀ P₀`. -/
theorem grandAngularSq_eq_two_mul_energy_mul_impactParameter_sq
    {μ : ℝ} {V : EuclideanSpace ℝ ι → ℝ} {ρ₀ : EuclideanSpace ℝ ι}
    (hμ : μ ≠ 0) (hV : V ρ₀ = 0) (P₀ : EuclideanSpace ℝ ι) :
    grandAngularSq ρ₀ P₀ =
      2 * μ * oneBodyHamiltonian μ V ρ₀ P₀ * ‖impactParameterVec ρ₀ P₀‖ ^ 2 := by
  rw [grandAngularSq_eq_two_mul_kinetic_mul_impactParameter_sq hμ V ρ₀ P₀, hV, sub_zero]

end ImpactParameter

/-! ### 6. Central-Force Conservation Laws and 6D Scattering Benchmark -/

section CentralForceConservation

section TensorConservation

variable {ι : Type*} [Finite ι]

/-- Along any differentiable trajectory at `t` with `deriv ρ t = μ⁻¹ • P t` and central force
`deriv P t = c • ρ t`, every component `grandAngularTensor (ρ s) (P s) i j` has derivative `0`. -/
theorem hasDerivAt_grandAngularTensor_apply_eq_zero
    {ρ P : ℝ → EuclideanSpace ℝ ι} {μ c t : ℝ}
    (hρ_diff : DifferentiableAt ℝ ρ t) (hP_diff : DifferentiableAt ℝ P t)
    (hρ : deriv ρ t = μ⁻¹ • P t) (hP : deriv P t = c • ρ t) (i j : ι) :
    HasDerivAt (fun s ↦ grandAngularTensor (ρ s) (P s) i j) 0 t := by
  have := Fintype.ofFinite ι
  have hρ_at := (hρ ▸ hρ_diff.hasDerivAt).hasDerivWithinAt (s := Set.univ)
  have hP_at := (hP ▸ hP_diff.hasDerivAt).hasDerivWithinAt (s := Set.univ)
  have hρi := hasDerivWithinAt_univ.mp
    ((hasFDerivWithinAt_euclidean.mp hρ_at.hasFDerivWithinAt i).hasDerivWithinAt)
  have hρj := hasDerivWithinAt_univ.mp
    ((hasFDerivWithinAt_euclidean.mp hρ_at.hasFDerivWithinAt j).hasDerivWithinAt)
  have hPi := hasDerivWithinAt_univ.mp
    ((hasFDerivWithinAt_euclidean.mp hP_at.hasFDerivWithinAt i).hasDerivWithinAt)
  have hPj := hasDerivWithinAt_univ.mp
    ((hasFDerivWithinAt_euclidean.mp hP_at.hasFDerivWithinAt j).hasDerivWithinAt)
  exact ((hρi.mul hPj).sub (hρj.mul hPi)).congr_deriv (by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      map_smul, PiLp.proj_apply, smul_eq_mul]
    ring)

/-- Pointwise `deriv` form of central-force conservation of `grandAngularTensor (ρ s) (P s) i j`. -/
theorem deriv_grandAngularTensor_apply_eq_zero
    {ρ P : ℝ → EuclideanSpace ℝ ι} {μ c t : ℝ}
    (hρ_diff : DifferentiableAt ℝ ρ t) (hP_diff : DifferentiableAt ℝ P t)
    (hρ : deriv ρ t = μ⁻¹ • P t) (hP : deriv P t = c • ρ t) (i j : ι) :
    deriv (fun s ↦ grandAngularTensor (ρ s) (P s) i j) t = 0 :=
  (hasDerivAt_grandAngularTensor_apply_eq_zero hρ_diff hP_diff hρ hP i j).deriv

/-- Constancy of `grandAngularTensor` along a differentiable central-force trajectory on any
convex set `I ⊆ ℝ`. -/
theorem grandAngularTensor_eq_of_deriv_centralForce
    {ρ P : ℝ → EuclideanSpace ℝ ι} {μ : ℝ} {c : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hρ_diff : ∀ s ∈ I, DifferentiableAt ℝ ρ s) (hP_diff : ∀ s ∈ I, DifferentiableAt ℝ P s)
    (hρ : ∀ s ∈ I, deriv ρ s = μ⁻¹ • P s) (hP : ∀ s ∈ I, deriv P s = c s • ρ s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    grandAngularTensor (ρ t) (P t) = grandAngularTensor (ρ t₀) (P t₀) := by
  ext i j
  have hbound := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ grandAngularTensor (ρ s) (P s) i j) (f' := fun _ ↦ (0 : ℝ)) (C := 0)
    (fun s hs ↦ (hasDerivAt_grandAngularTensor_apply_eq_zero
      (hρ_diff s hs) (hP_diff s hs) (hρ s hs) (hP s hs) i j).hasDerivWithinAt)
    (fun _ _ ↦ by simp) ht₀ ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbound))

end TensorConservation

section MagnitudeConservation

variable {ι : Type*} [Fintype ι]

/-- Within-set time derivative of `Λ²(t)` vanishes along any central-force trajectory
`ρ' = a • P`, `P' = c • ρ`. -/
theorem hasDerivWithinAt_grandAngularSq_eq_zero
    {ρ P : ℝ → EuclideanSpace ℝ ι} {a c : ℝ} {I : Set ℝ} {t : ℝ}
    (hρ : HasDerivWithinAt ρ (a • P t) I t) (hP : HasDerivWithinAt P (c • ρ t) I t) :
    HasDerivWithinAt (fun s ↦ grandAngularSq (ρ s) (P s)) 0 I t := by
  have hcomb : HasDerivWithinAt
      (fun s ↦ ‖ρ s‖ ^ 2 * ‖P s‖ ^ 2 - ⟪ρ s, P s⟫_ℝ ^ 2)
      (2 * ⟪ρ t, a • P t⟫_ℝ * ‖P t‖ ^ 2 + ‖ρ t‖ ^ 2 * (2 * ⟪P t, c • ρ t⟫_ℝ) -
        ↑(2 : ℕ) * ⟪ρ t, P t⟫_ℝ ^ (2 - 1) * (⟪ρ t, c • ρ t⟫_ℝ + ⟪a • P t, P t⟫_ℝ)) I t :=
    (hρ.norm_sq.mul hP.norm_sq).sub ((hρ.inner ℝ hP).pow 2)
  refine (hcomb.congr
    (fun s _ ↦ grandAngularSq_eq_norm_sq_sub_inner_sq (ρ s) (P s))
    (grandAngularSq_eq_norm_sq_sub_inner_sq (ρ t) (P t))).congr_deriv ?_
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (P t) (ρ t), Nat.cast_ofNat]; ring

/-- Pointwise `deriv` form of central-force conservation of `grandAngularSq (ρ s) (P s)`. -/
theorem deriv_grandAngularSq_eq_zero
    {ρ P : ℝ → EuclideanSpace ℝ ι} {μ c t : ℝ}
    (hρ_diff : DifferentiableAt ℝ ρ t) (hP_diff : DifferentiableAt ℝ P t)
    (hρ : deriv ρ t = μ⁻¹ • P t) (hP : deriv P t = c • ρ t) :
    deriv (fun s ↦ grandAngularSq (ρ s) (P s)) t = 0 := by
  have hρ_w := (hρ ▸ hρ_diff.hasDerivAt).hasDerivWithinAt (s := Set.univ)
  have hP_w := (hP ▸ hP_diff.hasDerivAt).hasDerivWithinAt (s := Set.univ)
  exact (hasDerivWithinAt_univ.mp (hasDerivWithinAt_grandAngularSq_eq_zero hρ_w hP_w)).deriv

/-- Joint constancy of `grandAngularTensor` and `grandAngularSq` along any central-force trajectory
on a convex set `I ⊆ ℝ` (`HasDerivWithinAt` form). -/
theorem grandAngularTensor_and_sq_eq_of_centralForce
    {ρ P : ℝ → EuclideanSpace ℝ ι} {μ : ℝ} {c : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hρ : ∀ s ∈ I, HasDerivWithinAt ρ (μ⁻¹ • P s) I s)
    (hP : ∀ s ∈ I, HasDerivWithinAt P (c s • ρ s) I s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    grandAngularTensor (ρ t) (P t) = grandAngularTensor (ρ t₀) (P t₀) ∧
      grandAngularSq (ρ t) (P t) = grandAngularSq (ρ t₀) (P t₀) := by
  have htensor : grandAngularTensor (ρ t) (P t) = grandAngularTensor (ρ t₀) (P t₀) := by
    ext i j
    have hderiv : ∀ s ∈ I,
        HasDerivWithinAt (fun u ↦ grandAngularTensor (ρ u) (P u) i j) 0 I s := fun s hs ↦ by
      have hρi := (hasFDerivWithinAt_euclidean.mp (hρ s hs).hasFDerivWithinAt i).hasDerivWithinAt
      have hρj := (hasFDerivWithinAt_euclidean.mp (hρ s hs).hasFDerivWithinAt j).hasDerivWithinAt
      have hPi := (hasFDerivWithinAt_euclidean.mp (hP s hs).hasFDerivWithinAt i).hasDerivWithinAt
      have hPj := (hasFDerivWithinAt_euclidean.mp (hP s hs).hasFDerivWithinAt j).hasDerivWithinAt
      exact ((hρi.mul hPj).sub (hρj.mul hPi)).congr_deriv (by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          one_smul, map_smul, PiLp.proj_apply, smul_eq_mul]
        ring)
    have hbound := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ grandAngularTensor (ρ s) (P s) i j) (f' := fun _ ↦ (0 : ℝ)) (C := 0)
      hderiv (fun _ _ ↦ by simp) ht₀ ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbound))
  exact ⟨htensor, by rw [grandAngularSq_def, grandAngularSq_def, htensor]⟩

/-- Constancy of `grandAngularSq` along a central-force trajectory on any convex set `I ⊆ ℝ`
(`HasDerivWithinAt` form). -/
theorem grandAngularSq_eq_of_centralForce
    {ρ P : ℝ → EuclideanSpace ℝ ι} {μ : ℝ} {c : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hρ : ∀ s ∈ I, HasDerivWithinAt ρ (μ⁻¹ • P s) I s)
    (hP : ∀ s ∈ I, HasDerivWithinAt P (c s • ρ s) I s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    grandAngularSq (ρ t) (P t) = grandAngularSq (ρ t₀) (P t₀) :=
  (grandAngularTensor_and_sq_eq_of_centralForce hI hρ hP ht₀ ht).2

/-- Central-potential scattering conservation law: along any trajectory on a convex set `I`
governed by `ρ' = μ⁻¹ P` and `P' = -(U'(‖ρ‖) / ‖ρ‖) ρ` (`μ ≠ 0`) with asymptotically free initial
state `U(‖ρ(t₀)‖) = 0`, `Λ²(ρ(t), P(t)) = 2 μ E ‖b₀‖²` holds at every `t ∈ I`. -/
theorem grandAngularSq_eq_two_mul_energy_mul_impactParameter_sq_of_centralPotential
    {ρ P : ℝ → EuclideanSpace ℝ ι} {μ : ℝ} {U : ℝ → ℝ} {I : Set ℝ} {t₀ t : ℝ}
    (hμ : μ ≠ 0) (hI : Convex ℝ I)
    (hρ : ∀ s ∈ I, HasDerivWithinAt ρ (μ⁻¹ • P s) I s)
    (hP : ∀ s ∈ I, HasDerivWithinAt P (-(deriv U ‖ρ s‖ / ‖ρ s‖) • ρ s) I s)
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hU₀ : U ‖ρ t₀‖ = 0) :
    grandAngularSq (ρ t) (P t) =
      2 * μ * oneBodyHamiltonian μ (fun q ↦ U ‖q‖) (ρ t₀) (P t₀) *
        ‖impactParameterVec (ρ t₀) (P t₀)‖ ^ 2 := by
  rw [grandAngularSq_eq_of_centralForce hI hρ hP ht₀ ht,
    grandAngularSq_eq_two_mul_energy_mul_impactParameter_sq (V := fun q ↦ U ‖q‖) hμ hU₀]

/-- Concrete intended-domain non-vacuity and sharpness witness in `EuclideanSpace ℝ (Fin 6)`
(`N = 3` Jacobi space): a free scattering trajectory with orthogonal impact parameter and momentum
inhabits the central-force hypotheses, has hyperplane dimension `5`, conserves `Λ² > 0`, and
attains equality `Λ² / (2 μ E) = ‖ρ(0)‖²` at `t = 0`. -/
theorem exists_sixDim_scattering_benchmark :
    ∃ (ρ P : ℝ → EuclideanSpace ℝ (Fin 6)),
      (∀ t : ℝ, HasDerivAt ρ ((1 : ℝ)⁻¹ • P t) t ∧ HasDerivAt P ((0 : ℝ) • ρ t) t) ∧
      Module.finrank ℝ (ℝ ∙ P 0)ᗮ = 5 ∧
      0 < grandAngularSq (ρ 0) (P 0) ∧
      (∀ t : ℝ,
        grandAngularSq (ρ 0) (P 0) /
          (2 * (1 : ℝ) * oneBodyHamiltonian (1 : ℝ) (fun _ ↦ (0 : ℝ)) (ρ t) (P t)) ≤
            ‖ρ t‖ ^ 2) ∧
      grandAngularSq (ρ 0) (P 0) /
        (2 * (1 : ℝ) * oneBodyHamiltonian (1 : ℝ) (fun _ ↦ (0 : ℝ)) (ρ 0) (P 0)) =
          ‖ρ 0‖ ^ 2 := by
  let b₀ : EuclideanSpace ℝ (Fin 6) := EuclideanSpace.single 0 1
  let p₀ : EuclideanSpace ℝ (Fin 6) := EuclideanSpace.single 1 1
  refine ⟨fun t ↦ b₀ + t • p₀, fun _ ↦ p₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨by simpa [one_smul] using ((hasDerivAt_id t).smul_const p₀).const_add b₀,
      by simpa using hasDerivAt_const t p₀⟩
  · have hp₀ : p₀ ≠ 0 := fun h ↦ by
      have h1 : p₀ 1 = 0 := by simp [h]
      simp [p₀] at h1
    simpa using finrank_orthogonal_span_momentum_jacobi (N := 3) (by decide) hp₀
  · have hΛ : grandAngularSq (b₀ + (0 : ℝ) • p₀) p₀ = 1 := by
      rw [zero_smul, add_zero, grandAngularSq_eq_norm_sq_sub_inner_sq]
      simp [b₀, p₀, EuclideanSpace.inner_single_right]
    linarith
  · intro t
    have hcons : grandAngularSq (b₀ + t • p₀) p₀ = grandAngularSq (b₀ + (0 : ℝ) • p₀) p₀ := by simp
    have hΛ_ne : grandAngularSq (b₀ + t • p₀) p₀ ≠ 0 := by
      rw [grandAngularSq_add_smul_left, grandAngularSq_eq_norm_sq_sub_inner_sq]
      simp [b₀, p₀, EuclideanSpace.inner_single_right]
    have hbound := (centrifugal_barrier_pos_and_le_norm_sq (μ := 1) (V := fun _ ↦ (0 : ℝ))
      one_pos hΛ_ne (le_refl _)).2
    simpa [hcons] using hbound
  · have hΛ_ne : grandAngularSq (b₀ + (0 : ℝ) • p₀) p₀ ≠ 0 := by
      rw [zero_smul, add_zero, grandAngularSq_eq_norm_sq_sub_inner_sq]
      simp [b₀, p₀, EuclideanSpace.inner_single_right]
    have hturn := (centrifugal_barrier_eq_norm_sq_iff (μ := 1) one_pos (fun _ ↦ (0 : ℝ)) hΛ_ne).mpr
    simpa using hturn (by simp [b₀, p₀, EuclideanSpace.inner_single_right])

end MagnitudeConservation

end CentralForceConservation

end Papers.arxiv_2405_05233
