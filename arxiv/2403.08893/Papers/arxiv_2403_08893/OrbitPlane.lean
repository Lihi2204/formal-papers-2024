module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michela Mancini, John A. Christian,
   "Solving the Gibbs Problem with Algebraic Projective Geometry", arXiv:2403.08893,
   https://arxiv.org/abs/2403.08893. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Classical Gibbs Vectors and Orbit-Plane Frame

Formalization of the classical vector Gibbs solution (Introduction) and the intermediate
orbit-plane frame construction (Subsection "Finding the Orbit Plane") of Mancini and Christian,
*Solving the Gibbs Problem with Algebraic Projective Geometry* (`arXiv:2403.08893`).

## Main declarations

* **Euclidean cross product and scalar triple product on `EuclideanSpace ℝ (Fin 3)`**:
  `cross3`, `tripleProduct3`, coordinate and `WithLp` API (`ofLp_cross3`, `cross3_toLp`,
  `cross3_apply_zero`, `cross3_apply_one`, `cross3_apply_two`), bilinearity, antisymmetry,
  orthogonality, BAC-CAB identities (`cross3_cross3_right`, `cross3_cross3_left`), Lagrange
  identity (`inner_cross3_cross3`, `norm_cross3_sq`), determinant and cyclic triple-product
  identities (`tripleProduct3_eq_det`, `tripleProduct3_cyclic`), and linear-independence bridge
  (`cross3_ne_zero_iff_linearIndependent`).
* **Classical Gibbs vectors, perifocal frame, orbital elements, and velocities**:
  `gibbsN`, `gibbsD`, `gibbsS`, `gibbsWhat`, `gibbsQhat`, `gibbsPhat`, `gibbsSemiLatusRectum`,
  `gibbsEccentricity`, `gibbsSemiMajorAxis`, `gibbsVelocity`, `gibbsVelocityPrinted`,
  orthogonality `inner_gibbsS_gibbsN_eq_zero`, right-handed perifocal orthonormality
  `gibbsPerifocal_orthonormal`, angular-momentum conservation `cross3_r_gibbsVelocity`, and
  counterexample `exists_cross3_gibbsVelocityPrinted_ne` for the printed velocity formula.
* **Orbit-plane frame, attitude transformation, and planar homogeneous coordinates**:
  `orbitNormal`, `orbitFrameE2`, `orbitFrameE1`, unit-norm and orthogonality properties
  (`norm_orbitNormal`, `inner_orbitNormal_left`, `inner_orbitNormal_right`,
  `inner_orbitNormal_third`, `mulVec_orbitNormal_eq_zero`, `cross3_proportional_of_coplanar`,
  `norm_cross3_orbitNormal_left`, `orbitFrame_orthonormal`), special-orthogonal attitude
  matrices `attitudeMatrixItoN` and `attitudeMatrixNtoI`, 2D orbit-plane coordinates
  `orbitPlaneCoords` (`attitudeMatrixNtoI_mulVec_of_inner_eq_zero`,
  `attitudeMatrixItoN_mulVec_plane`, `norm_sq_orbitPlaneCoords`, `orbitPlaneCoords_r1`), and
  homogeneous projection `projBlockMatrix_mulVec_eq_affineToProj`.

## Source correspondence

From `main.tex`:
* Section "Introduction": classical Gibbs vectors $\mathbf{N}, \mathbf{D}, \mathbf{S}$,
  perifocal frame $(\hat{\mathbf{p}}, \hat{\mathbf{q}}, \hat{\mathbf{w}})$, orbital elements
  $p, e, a$, and orbital velocities $\mathbf{v}_i$.
* Subsection "Finding the Orbit Plane": orbit normal $\mathbf{w}$, intermediate frame axes
  $(\mathbf{e}_1, \mathbf{e}_2, \mathbf{w})$, attitude matrices $\mathbf{T}^I_N$ and
  $(\mathbf{T}^I_N)^{-1}$, planar coordinates $(x_i, y_i)$, and projective lift to
  $\mathbb{P}^2$.

## Formalization Notes

In the classical Gibbs velocity formula in the Introduction of `arXiv:2403.08893`, the cross
product term is printed as $\mathbf{N} \times \mathbf{r}_i$ (`gibbsVelocityPrinted`) rather than
$\mathbf{D} \times \mathbf{r}_i$ (`gibbsVelocity`). For non-circular coplanar configurations
where $\mathbf{N} \neq \mathbf{D}$, the printed formula fails angular-momentum conservation
$\mathbf{r}_i \times \mathbf{v}_i = \sqrt{\mu p}\,\hat{\mathbf{w}}$
(`exists_cross3_gibbsVelocityPrinted_ne`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2403_08893

/-! ### 1. Euclidean Cross Product and Scalar Triple Product -/

section CrossProduct3

/-- Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

/-- Scalar triple product $\langle u, v \times w \rangle$ on `EuclideanSpace ℝ (Fin 3)`. -/
def tripleProduct3 (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪u, cross3 v w⟫_ℝ

/-- Definitional unfolding of `cross3`. -/
theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := rfl

/-- Definitional unfolding of `tripleProduct3`. -/
theorem tripleProduct3_def (u v w : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct3 u v w = ⟪u, cross3 v w⟫_ℝ := rfl

/-- Underlying `Fin 3 → ℝ` vector of `cross3 u v`. -/
@[simp, grind =]
theorem ofLp_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (cross3 u v) = WithLp.ofLp u ⨯₃ WithLp.ofLp v := rfl

/-- Cross product applied to `WithLp.toLp 2` vectors. -/
@[simp, grind =]
theorem cross3_toLp (u v : Fin 3 → ℝ) :
    cross3 (WithLp.toLp 2 u) (WithLp.toLp 2 v) = WithLp.toLp 2 (u ⨯₃ v) := rfl

/-- Zeroth coordinate of `cross3 u v`. -/
@[simp, grind =]
theorem cross3_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

/-- First coordinate of `cross3 u v`. -/
@[simp, grind =]
theorem cross3_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

/-- Second coordinate of `cross3 u v`. -/
@[simp, grind =]
theorem cross3_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private lemma inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Antisymmetry of the Euclidean cross product: `-cross3 u v = cross3 v u`. -/
theorem cross3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    -cross3 u v = cross3 v u := by
  rw [WithLp.ext_iff]
  exact cross_anticomm (WithLp.ofLp u) (WithLp.ofLp v)

/-- Self cross product vanishes: `cross3 u u = 0`. -/
@[simp]
theorem cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  rw [WithLp.ext_iff]
  exact cross_self (WithLp.ofLp u)

/-- Cross product with `0` on the left vanishes. -/
@[simp]
theorem cross3_zero_left (v : EuclideanSpace ℝ (Fin 3)) : cross3 0 v = 0 := by
  rw [WithLp.ext_iff]
  exact LinearMap.map_zero₂ crossProduct (WithLp.ofLp v)

/-- Cross product with `0` on the right vanishes. -/
@[simp]
theorem cross3_zero_right (u : EuclideanSpace ℝ (Fin 3)) : cross3 u 0 = 0 := by
  rw [WithLp.ext_iff]
  exact map_zero (crossProduct (WithLp.ofLp u))

/-- Left additivity of `cross3`. -/
theorem cross3_add_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u + v) w = cross3 u w + cross3 v w := by
  rw [WithLp.ext_iff]
  exact LinearMap.map_add₂ crossProduct (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)

/-- Right additivity of `cross3`. -/
theorem cross3_add_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v + w) = cross3 u v + cross3 u w := by
  rw [WithLp.ext_iff]
  exact map_add (crossProduct (WithLp.ofLp u)) (WithLp.ofLp v) (WithLp.ofLp w)

/-- Left subtraction distributivity of `cross3`. -/
theorem cross3_sub_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u - v) w = cross3 u w - cross3 v w := by
  rw [WithLp.ext_iff]
  exact LinearMap.map_sub₂ crossProduct (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)

/-- Right subtraction distributivity of `cross3`. -/
theorem cross3_sub_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v - w) = cross3 u v - cross3 u w := by
  rw [WithLp.ext_iff]
  exact map_sub (crossProduct (WithLp.ofLp u)) (WithLp.ofLp v) (WithLp.ofLp w)

/-- Left scalar homogeneity of `cross3`. -/
theorem cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by
  rw [WithLp.ext_iff]
  exact LinearMap.map_smul₂ crossProduct c (WithLp.ofLp u) (WithLp.ofLp v)

/-- Right scalar homogeneity of `cross3`. -/
theorem cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by
  rw [WithLp.ext_iff]
  exact map_smul (crossProduct (WithLp.ofLp u)) c (WithLp.ofLp v)

/-- A vector is orthogonal to its cross product on the right: `⟪u, cross3 u v⟫_ℝ = 0`. -/
@[simp]
theorem inner_self_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 u v⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct, ofLp_cross3, dot_self_cross]

/-- A vector is orthogonal to its cross product on the left: `⟪v, cross3 u v⟫_ℝ = 0`. -/
@[simp]
theorem inner_cross3_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, cross3 u v⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct, ofLp_cross3, dot_cross_self]

/-- Cross product is orthogonal to its first argument: `⟪cross3 u v, u⟫_ℝ = 0`. -/
@[simp]
theorem inner_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_cross3]

/-- Cross product is orthogonal to its second argument: `⟪cross3 u v, v⟫_ℝ = 0`. -/
@[simp]
theorem inner_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cross3_self]

/-- Right-associated BAC-CAB vector triple product identity:
`u × (v × w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem cross3_cross3_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  rw [WithLp.ext_iff]
  simpa [inner_eq_dotProduct, dotProduct_comm] using
    cross_cross_eq_smul_sub_smul' (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)

/-- Left-associated BAC-CAB vector triple product identity:
`(u × v) × w = ⟪u, w⟫ • v - ⟪v, w⟫ • u`. -/
theorem cross3_cross3_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (cross3 u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  rw [WithLp.ext_iff]
  simpa [inner_eq_dotProduct] using
    cross_cross_eq_smul_sub_smul (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)

/-- Scalar quadruple product (Binet--Cauchy / Lagrange) identity for `cross3`. -/
theorem inner_cross3_cross3 (u v w x : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, cross3 w x⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, x⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, w⟫_ℝ := by
  simp only [inner_eq_dotProduct, ofLp_cross3]
  exact cross_dot_cross (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w) (WithLp.ofLp x)

/-- Squared norm of a cross product: `‖u × v‖² = ‖u‖² ‖v‖² - ⟪u, v⟫²`. -/
theorem norm_cross3_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cross3_cross3, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v u]
  ring

/-- Scalar triple product equals the determinant of the matrix with those vectors as rows. -/
theorem tripleProduct3_eq_det (u v w : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct3 u v w = Matrix.det ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp w] := by
  rw [tripleProduct3_def, inner_eq_dotProduct, ofLp_cross3, triple_product_eq_det]

/-- Cyclic invariance of the scalar triple product. -/
theorem tripleProduct3_cyclic (u v w : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct3 u v w = tripleProduct3 v w u := by
  simp only [tripleProduct3_def, inner_eq_dotProduct, ofLp_cross3]
  exact triple_product_permutation (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)

/-- Two vectors in `EuclideanSpace ℝ (Fin 3)` have nonzero cross product iff they are linearly
independent over `ℝ`. -/
theorem cross3_ne_zero_iff_linearIndependent (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  have hne : cross3 u v ≠ 0 ↔ WithLp.ofLp u ⨯₃ WithLp.ofLp v ≠ 0 := by
    rw [cross3_def, ← WithLp.toLp_zero (p := 2) (V := Fin 3 → ℝ)]
    exact (WithLp.toLp_injective 2).ne_iff
  have hcomp : ![WithLp.ofLp u, WithLp.ofLp v] =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) ∘ ![u, v] := by
    ext i j
    fin_cases i <;> rfl
  rw [hne, crossProduct_ne_zero_iff_linearIndependent, hcomp]
  exact LinearMap.linearIndependent_iff
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)

end CrossProduct3

/-! ### 2. Classical Gibbs Method (Vector Solution, Perifocal Frame, and Velocities) -/

section ClassicalGibbs

/-- Gibbs normal-direction vector
$\mathbf{N} = \|\mathbf{r}_1\| (\mathbf{r}_2 \times \mathbf{r}_3) +
\|\mathbf{r}_2\| (\mathbf{r}_3 \times \mathbf{r}_1) +
\|\mathbf{r}_3\| (\mathbf{r}_1 \times \mathbf{r}_2)$. -/
def gibbsN (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖r₁‖ • cross3 r₂ r₃ + ‖r₂‖ • cross3 r₃ r₁ + ‖r₃‖ • cross3 r₁ r₂

/-- Gibbs area-sum vector
$\mathbf{D} = \mathbf{r}_1 \times \mathbf{r}_2 + \mathbf{r}_2 \times \mathbf{r}_3 +
\mathbf{r}_3 \times \mathbf{r}_1$. -/
def gibbsD (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cross3 r₁ r₂ + cross3 r₂ r₃ + cross3 r₃ r₁

/-- Gibbs eccentricity-direction vector
$\mathbf{S} = (\|\mathbf{r}_2\| - \|\mathbf{r}_3\|)\mathbf{r}_1 +
(\|\mathbf{r}_3\| - \|\mathbf{r}_1\|)\mathbf{r}_2 +
(\|\mathbf{r}_1\| - \|\mathbf{r}_2\|)\mathbf{r}_3$. -/
def gibbsS (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖r₂‖ - ‖r₃‖) • r₁ + (‖r₃‖ - ‖r₁‖) • r₂ + (‖r₁‖ - ‖r₂‖) • r₃

/-- Perifocal orbit-normal unit vector $\hat{\mathbf{w}} = \mathbf{N} / \|\mathbf{N}\|$. -/
def gibbsWhat (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖gibbsN r₁ r₂ r₃‖⁻¹ • gibbsN r₁ r₂ r₃

/-- Perifocal quadrature unit vector $\hat{\mathbf{q}} = \mathbf{S} / \|\mathbf{S}\|$. -/
def gibbsQhat (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖gibbsS r₁ r₂ r₃‖⁻¹ • gibbsS r₁ r₂ r₃

/-- Perifocal periapsis unit vector
$\hat{\mathbf{p}} = (\mathbf{S} \times \mathbf{N}) / (\|\mathbf{S}\| \|\mathbf{N}\|)$. -/
def gibbsPhat (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖gibbsS r₁ r₂ r₃‖ * ‖gibbsN r₁ r₂ r₃‖)⁻¹ • cross3 (gibbsS r₁ r₂ r₃) (gibbsN r₁ r₂ r₃)

/-- Semi-latus rectum $p = \|\mathbf{N}\| / \|\mathbf{D}\|$ from the classical Gibbs vectors. -/
def gibbsSemiLatusRectum (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖gibbsN r₁ r₂ r₃‖ / ‖gibbsD r₁ r₂ r₃‖

/-- Eccentricity $e = \|\mathbf{S}\| / \|\mathbf{D}\|$ from the classical Gibbs vectors. -/
def gibbsEccentricity (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖gibbsS r₁ r₂ r₃‖ / ‖gibbsD r₁ r₂ r₃‖

/-- Semi-major axis
$a = (\|\mathbf{N}\| \|\mathbf{D}\|) / (\|\mathbf{D}\|^2 - \|\mathbf{S}\|^2)$
from the classical Gibbs vectors. -/
def gibbsSemiMajorAxis (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (‖gibbsN r₁ r₂ r₃‖ * ‖gibbsD r₁ r₂ r₃‖) / (‖gibbsD r₁ r₂ r₃‖ ^ 2 - ‖gibbsS r₁ r₂ r₃‖ ^ 2)

/-- Classical Gibbs orbital velocity vector at position `r` with gravitational parameter `μ`:
$\mathbf{v} = \sqrt{\frac{\mu}{\|\mathbf{N}\|\|\mathbf{D}\|}}
\left(\frac{\mathbf{D} \times \mathbf{r}}{\|\mathbf{r}\|} + \mathbf{S}\right)$. -/
def gibbsVelocity (μ : ℝ) (r₁ r₂ r₃ r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Real.sqrt (μ / (‖gibbsN r₁ r₂ r₃‖ * ‖gibbsD r₁ r₂ r₃‖)) •
    (‖r‖⁻¹ • cross3 (gibbsD r₁ r₂ r₃) r + gibbsS r₁ r₂ r₃)

/-- Printed Gibbs orbital velocity formula from the Introduction of `arXiv:2403.08893`,
which writes $\mathbf{N} \times \mathbf{r}$ in place of $\mathbf{D} \times \mathbf{r}$. -/
def gibbsVelocityPrinted (μ : ℝ) (r₁ r₂ r₃ r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.sqrt (μ / (‖gibbsN r₁ r₂ r₃‖ * ‖gibbsD r₁ r₂ r₃‖)) •
    (‖r‖⁻¹ • cross3 (gibbsN r₁ r₂ r₃) r + gibbsS r₁ r₂ r₃)

/-- Definitional unfolding of `gibbsN`. -/
theorem gibbsN_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    gibbsN r₁ r₂ r₃ = ‖r₁‖ • cross3 r₂ r₃ + ‖r₂‖ • cross3 r₃ r₁ + ‖r₃‖ • cross3 r₁ r₂ := rfl

/-- Definitional unfolding of `gibbsD`. -/
theorem gibbsD_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    gibbsD r₁ r₂ r₃ = cross3 r₁ r₂ + cross3 r₂ r₃ + cross3 r₃ r₁ := rfl

/-- Definitional unfolding of `gibbsS`. -/
theorem gibbsS_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    gibbsS r₁ r₂ r₃ = (‖r₂‖ - ‖r₃‖) • r₁ + (‖r₃‖ - ‖r₁‖) • r₂ + (‖r₁‖ - ‖r₂‖) • r₃ := rfl

/-- Definitional unfolding of `gibbsWhat`. -/
theorem gibbsWhat_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    gibbsWhat r₁ r₂ r₃ = ‖gibbsN r₁ r₂ r₃‖⁻¹ • gibbsN r₁ r₂ r₃ := rfl

/-- Definitional unfolding of `gibbsQhat`. -/
theorem gibbsQhat_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    gibbsQhat r₁ r₂ r₃ = ‖gibbsS r₁ r₂ r₃‖⁻¹ • gibbsS r₁ r₂ r₃ := rfl

/-- Definitional unfolding of `gibbsPhat`. -/
theorem gibbsPhat_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    gibbsPhat r₁ r₂ r₃ =
      (‖gibbsS r₁ r₂ r₃‖ * ‖gibbsN r₁ r₂ r₃‖)⁻¹ • cross3 (gibbsS r₁ r₂ r₃) (gibbsN r₁ r₂ r₃) :=
  rfl

/-- Definitional unfolding of `gibbsSemiLatusRectum`. -/
theorem gibbsSemiLatusRectum_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    gibbsSemiLatusRectum r₁ r₂ r₃ = ‖gibbsN r₁ r₂ r₃‖ / ‖gibbsD r₁ r₂ r₃‖ := rfl

/-- Definitional unfolding of `gibbsEccentricity`. -/
theorem gibbsEccentricity_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    gibbsEccentricity r₁ r₂ r₃ = ‖gibbsS r₁ r₂ r₃‖ / ‖gibbsD r₁ r₂ r₃‖ := rfl

/-- Definitional unfolding of `gibbsSemiMajorAxis`. -/
theorem gibbsSemiMajorAxis_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    gibbsSemiMajorAxis r₁ r₂ r₃ =
      (‖gibbsN r₁ r₂ r₃‖ * ‖gibbsD r₁ r₂ r₃‖) / (‖gibbsD r₁ r₂ r₃‖ ^ 2 - ‖gibbsS r₁ r₂ r₃‖ ^ 2) :=
  rfl

/-- Definitional unfolding of `gibbsVelocity`. -/
theorem gibbsVelocity_def (μ : ℝ) (r₁ r₂ r₃ r : EuclideanSpace ℝ (Fin 3)) :
    gibbsVelocity μ r₁ r₂ r₃ r =
      Real.sqrt (μ / (‖gibbsN r₁ r₂ r₃‖ * ‖gibbsD r₁ r₂ r₃‖)) •
        (‖r‖⁻¹ • cross3 (gibbsD r₁ r₂ r₃) r + gibbsS r₁ r₂ r₃) := rfl

/-- Definitional unfolding of `gibbsVelocityPrinted`. -/
theorem gibbsVelocityPrinted_def (μ : ℝ) (r₁ r₂ r₃ r : EuclideanSpace ℝ (Fin 3)) :
    gibbsVelocityPrinted μ r₁ r₂ r₃ r =
      Real.sqrt (μ / (‖gibbsN r₁ r₂ r₃‖ * ‖gibbsD r₁ r₂ r₃‖)) •
        (‖r‖⁻¹ • cross3 (gibbsN r₁ r₂ r₃) r + gibbsS r₁ r₂ r₃) := rfl

/-- Relation $a = p / (1 - e^2)$ between `gibbsSemiMajorAxis`, `gibbsSemiLatusRectum`, and
`gibbsEccentricity` when `gibbsD r₁ r₂ r₃ ≠ 0`. -/
theorem gibbsSemiMajorAxis_eq_semiLatusRectum_div {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hD : gibbsD r₁ r₂ r₃ ≠ 0) :
    gibbsSemiMajorAxis r₁ r₂ r₃ =
      gibbsSemiLatusRectum r₁ r₂ r₃ / (1 - gibbsEccentricity r₁ r₂ r₃ ^ 2) := by
  have hd : ‖gibbsD r₁ r₂ r₃‖ ≠ 0 := norm_ne_zero_iff.mpr hD
  rw [gibbsSemiMajorAxis_def, gibbsSemiLatusRectum_def, gibbsEccentricity_def]
  field_simp

private lemma inner_left_gibbsN {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) :
    ⟪r₁, gibbsN r₁ r₂ r₃⟫_ℝ = 0 := by
  rw [gibbsN_def, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, ← tripleProduct3_def, h, inner_cross3_self, inner_self_cross3]
  ring

private lemma inner_mid_gibbsN {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) :
    ⟪r₂, gibbsN r₁ r₂ r₃⟫_ℝ = 0 := by
  have h2 : tripleProduct3 r₂ r₃ r₁ = 0 := by rw [← tripleProduct3_cyclic, h]
  rw [gibbsN_def, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_self_cross3, inner_cross3_self]
  change ‖r₁‖ * 0 + ‖r₂‖ * tripleProduct3 r₂ r₃ r₁ + ‖r₃‖ * 0 = 0
  rw [h2]
  ring

private lemma inner_right_gibbsN {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) :
    ⟪r₃, gibbsN r₁ r₂ r₃⟫_ℝ = 0 := by
  have h3 : tripleProduct3 r₃ r₁ r₂ = 0 := by rw [tripleProduct3_cyclic, h]
  rw [gibbsN_def, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_cross3_self, inner_self_cross3]
  change ‖r₁‖ * 0 + ‖r₂‖ * 0 + ‖r₃‖ * tripleProduct3 r₃ r₁ r₂ = 0
  rw [h3]
  ring

/-- For coplanar position vectors, `gibbsS` is orthogonal to `gibbsN`. -/
theorem inner_gibbsS_gibbsN_eq_zero {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) :
    ⟪gibbsS r₁ r₂ r₃, gibbsN r₁ r₂ r₃⟫_ℝ = 0 := by
  rw [gibbsS_def, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    inner_smul_left, conj_trivial, conj_trivial, conj_trivial, inner_left_gibbsN h,
    inner_mid_gibbsN h, inner_right_gibbsN h]
  ring

/-- For coplanar position vectors with nonzero `gibbsN` and `gibbsS`,
`(gibbsPhat, gibbsQhat, gibbsWhat)` forms a right-handed orthonormal basis. -/
theorem gibbsPerifocal_orthonormal {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0)
    (hN : gibbsN r₁ r₂ r₃ ≠ 0) (hS : gibbsS r₁ r₂ r₃ ≠ 0) :
    ‖gibbsPhat r₁ r₂ r₃‖ = 1 ∧ ‖gibbsQhat r₁ r₂ r₃‖ = 1 ∧ ‖gibbsWhat r₁ r₂ r₃‖ = 1 ∧
      ⟪gibbsPhat r₁ r₂ r₃, gibbsQhat r₁ r₂ r₃⟫_ℝ = 0 ∧
      ⟪gibbsQhat r₁ r₂ r₃, gibbsWhat r₁ r₂ r₃⟫_ℝ = 0 ∧
      ⟪gibbsPhat r₁ r₂ r₃, gibbsWhat r₁ r₂ r₃⟫_ℝ = 0 ∧
      cross3 (gibbsPhat r₁ r₂ r₃) (gibbsQhat r₁ r₂ r₃) = gibbsWhat r₁ r₂ r₃ := by
  let N := gibbsN r₁ r₂ r₃
  let S := gibbsS r₁ r₂ r₃
  have hn : ‖N‖ ≠ 0 := norm_ne_zero_iff.mpr hN
  have hs : ‖S‖ ≠ 0 := norm_ne_zero_iff.mpr hS
  have hSN : ⟪S, N⟫_ℝ = 0 := inner_gibbsS_gibbsN_eq_zero h
  have hnormSN : ‖cross3 S N‖ = ‖S‖ * ‖N‖ := by
    refine sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp ?_
    rw [norm_cross3_sq, hSN]
    ring
  have hp : ‖gibbsPhat r₁ r₂ r₃‖ = 1 := by
    rw [gibbsPhat_def, norm_smul, Real.norm_of_nonneg (by positivity), hnormSN,
      inv_mul_cancel₀ (mul_ne_zero hs hn)]
  have hq : ‖gibbsQhat r₁ r₂ r₃‖ = 1 := by
    rw [gibbsQhat_def, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hs]
  have hw : ‖gibbsWhat r₁ r₂ r₃‖ = 1 := by
    rw [gibbsWhat_def, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  have hpq : ⟪gibbsPhat r₁ r₂ r₃, gibbsQhat r₁ r₂ r₃⟫_ℝ = 0 := by
    rw [gibbsPhat_def, gibbsQhat_def, inner_smul_left, inner_smul_right, inner_cross3_left,
      mul_zero, mul_zero]
  have hqw : ⟪gibbsQhat r₁ r₂ r₃, gibbsWhat r₁ r₂ r₃⟫_ℝ = 0 := by
    rw [gibbsQhat_def, gibbsWhat_def, inner_smul_left, inner_smul_right, conj_trivial, hSN,
      mul_zero, mul_zero]
  have hpw : ⟪gibbsPhat r₁ r₂ r₃, gibbsWhat r₁ r₂ r₃⟫_ℝ = 0 := by
    rw [gibbsPhat_def, gibbsWhat_def, inner_smul_left, inner_smul_right, inner_cross3_right,
      mul_zero, mul_zero]
  refine ⟨hp, hq, hw, hpq, hqw, hpw, ?_⟩
  have hNS : ⟪gibbsN r₁ r₂ r₃, gibbsS r₁ r₂ r₃⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hSN
  rw [gibbsPhat_def, gibbsQhat_def, gibbsWhat_def, cross3_smul_left, cross3_smul_right,
    cross3_cross3_left, real_inner_self_eq_norm_sq, hNS, zero_smul, sub_zero,
    smul_smul, smul_smul]
  congr 1
  dsimp only [N, S] at hs hn ⊢
  field_simp

/-- Cross-product identity `r₁ × S = N - ‖r₁‖ • D`. -/
theorem cross3_left_gibbsS (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    cross3 r₁ (gibbsS r₁ r₂ r₃) = gibbsN r₁ r₂ r₃ - ‖r₁‖ • gibbsD r₁ r₂ r₃ := by
  rw [gibbsS_def, gibbsN_def, gibbsD_def, cross3_add_right, cross3_add_right,
    cross3_smul_right, cross3_smul_right, cross3_smul_right, cross3_self,
    ← cross3_anticomm r₃ r₁]
  module

/-- Cross-product identity `r₂ × S = N - ‖r₂‖ • D`. -/
theorem cross3_mid_gibbsS (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    cross3 r₂ (gibbsS r₁ r₂ r₃) = gibbsN r₁ r₂ r₃ - ‖r₂‖ • gibbsD r₁ r₂ r₃ := by
  rw [gibbsS_def, gibbsN_def, gibbsD_def, cross3_add_right, cross3_add_right,
    cross3_smul_right, cross3_smul_right, cross3_smul_right, cross3_self,
    ← cross3_anticomm r₁ r₂]
  module

/-- Cross-product identity `r₃ × S = N - ‖r₃‖ • D`. -/
theorem cross3_right_gibbsS (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    cross3 r₃ (gibbsS r₁ r₂ r₃) = gibbsN r₁ r₂ r₃ - ‖r₃‖ • gibbsD r₁ r₂ r₃ := by
  rw [gibbsS_def, gibbsN_def, gibbsD_def, cross3_add_right, cross3_add_right,
    cross3_smul_right, cross3_smul_right, cross3_smul_right, cross3_self,
    ← cross3_anticomm r₂ r₃]
  module

private lemma inner_left_gibbsD {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) :
    ⟪r₁, gibbsD r₁ r₂ r₃⟫_ℝ = 0 := by
  rw [gibbsD_def, inner_add_right, inner_add_right, inner_self_cross3, ← tripleProduct3_def, h,
    inner_cross3_self, zero_add, add_zero]

private lemma inner_mid_gibbsD {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) :
    ⟪r₂, gibbsD r₁ r₂ r₃⟫_ℝ = 0 := by
  have h2 : tripleProduct3 r₂ r₃ r₁ = 0 := by rw [← tripleProduct3_cyclic, h]
  rw [gibbsD_def, inner_add_right, inner_add_right, inner_cross3_self, inner_self_cross3,
    ← tripleProduct3_def, h2, zero_add, zero_add]

private lemma inner_right_gibbsD {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) :
    ⟪r₃, gibbsD r₁ r₂ r₃⟫_ℝ = 0 := by
  have h3 : tripleProduct3 r₃ r₁ r₂ = 0 := by rw [tripleProduct3_cyclic, h]
  rw [gibbsD_def, inner_add_right, inner_add_right, ← tripleProduct3_def, h3, inner_cross3_self,
    inner_self_cross3, add_zero, add_zero]

private lemma cross3_self_gibbsVelocity (μ : ℝ) {r₁ r₂ r₃ r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ≠ 0) (hrD : ⟪r, gibbsD r₁ r₂ r₃⟫_ℝ = 0)
    (hrS : cross3 r (gibbsS r₁ r₂ r₃) = gibbsN r₁ r₂ r₃ - ‖r‖ • gibbsD r₁ r₂ r₃) :
    cross3 r (gibbsVelocity μ r₁ r₂ r₃ r) =
      Real.sqrt (μ * gibbsSemiLatusRectum r₁ r₂ r₃) • gibbsWhat r₁ r₂ r₃ := by
  let N := gibbsN r₁ r₂ r₃
  let D := gibbsD r₁ r₂ r₃
  have hnr : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hmul : ‖r‖⁻¹ * ‖r‖ ^ 2 = ‖r‖ := by field_simp
  have hcross : cross3 r (‖r‖⁻¹ • cross3 D r + gibbsS r₁ r₂ r₃) = N := by
    rw [cross3_add_right, cross3_smul_right, cross3_cross3_right, real_inner_self_eq_norm_sq, hrD,
      zero_smul, sub_zero, smul_smul, hmul, hrS, add_sub_cancel]
  rw [gibbsVelocity_def, cross3_smul_right, hcross, gibbsSemiLatusRectum_def, gibbsWhat_def]
  by_cases hN : N = 0
  · dsimp only [N] at hN
    simp [hN]
  by_cases hD : D = 0
  · dsimp only [D] at hD
    simp [hD]
  have hn : ‖N‖ ≠ 0 := norm_ne_zero_iff.mpr hN
  have hd : ‖D‖ ≠ 0 := norm_ne_zero_iff.mpr hD
  rw [smul_smul]
  congr 1
  have hinv : ‖N‖⁻¹ = Real.sqrt ((‖N‖⁻¹) ^ 2) := (Real.sqrt_sq (by positivity)).symm
  rw [hinv, ← Real.sqrt_mul' (μ * (‖N‖ / ‖D‖)) (by positivity)]
  congr 1
  dsimp only [N, D] at hn hd ⊢
  field_simp

/-- Angular momentum conservation
$\mathbf{r}_1 \times \mathbf{v}_1 = \sqrt{\mu p}\,\hat{\mathbf{w}}$
for the first position vector. -/
theorem cross3_r1_gibbsVelocity (μ : ℝ) {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) (hr₁ : r₁ ≠ 0) :
    cross3 r₁ (gibbsVelocity μ r₁ r₂ r₃ r₁) =
      Real.sqrt (μ * gibbsSemiLatusRectum r₁ r₂ r₃) • gibbsWhat r₁ r₂ r₃ :=
  cross3_self_gibbsVelocity μ hr₁ (inner_left_gibbsD h) (cross3_left_gibbsS r₁ r₂ r₃)

/-- Angular momentum conservation
$\mathbf{r}_2 \times \mathbf{v}_2 = \sqrt{\mu p}\,\hat{\mathbf{w}}$
for the second position vector. -/
theorem cross3_r2_gibbsVelocity (μ : ℝ) {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) (hr₂ : r₂ ≠ 0) :
    cross3 r₂ (gibbsVelocity μ r₁ r₂ r₃ r₂) =
      Real.sqrt (μ * gibbsSemiLatusRectum r₁ r₂ r₃) • gibbsWhat r₁ r₂ r₃ :=
  cross3_self_gibbsVelocity μ hr₂ (inner_mid_gibbsD h) (cross3_mid_gibbsS r₁ r₂ r₃)

/-- Angular momentum conservation
$\mathbf{r}_3 \times \mathbf{v}_3 = \sqrt{\mu p}\,\hat{\mathbf{w}}$
for the third position vector. -/
theorem cross3_r3_gibbsVelocity (μ : ℝ) {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) (hr₃ : r₃ ≠ 0) :
    cross3 r₃ (gibbsVelocity μ r₁ r₂ r₃ r₃) =
      Real.sqrt (μ * gibbsSemiLatusRectum r₁ r₂ r₃) • gibbsWhat r₁ r₂ r₃ :=
  cross3_self_gibbsVelocity μ hr₃ (inner_right_gibbsD h) (cross3_right_gibbsS r₁ r₂ r₃)

/-- For coplanar nonzero position vectors $\mathbf{r}_1, \mathbf{r}_2, \mathbf{r}_3$, the
classical Gibbs velocities satisfy
$\mathbf{r}_i \times \mathbf{v}_i = \sqrt{\mu p}\,\hat{\mathbf{w}}$ for $i = 1, 2, 3$. -/
theorem cross3_r_gibbsVelocity (μ : ℝ) {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₃ : r₃ ≠ 0) :
    cross3 r₁ (gibbsVelocity μ r₁ r₂ r₃ r₁) =
        Real.sqrt (μ * gibbsSemiLatusRectum r₁ r₂ r₃) • gibbsWhat r₁ r₂ r₃ ∧
      cross3 r₂ (gibbsVelocity μ r₁ r₂ r₃ r₂) =
        Real.sqrt (μ * gibbsSemiLatusRectum r₁ r₂ r₃) • gibbsWhat r₁ r₂ r₃ ∧
      cross3 r₃ (gibbsVelocity μ r₁ r₂ r₃ r₃) =
        Real.sqrt (μ * gibbsSemiLatusRectum r₁ r₂ r₃) • gibbsWhat r₁ r₂ r₃ :=
  ⟨cross3_r1_gibbsVelocity μ h hr₁, cross3_r2_gibbsVelocity μ h hr₂,
    cross3_r3_gibbsVelocity μ h hr₃⟩

/-- Counterexample showing that the printed velocity formula `gibbsVelocityPrinted` in
`arXiv:2403.08893` (which uses `gibbsN × rᵢ` instead of `gibbsD × rᵢ`) fails
`r₁ × v₁ = √(μ p) • ŵ` on genuine non-circular coplanar elliptic-orbit points. -/
theorem exists_cross3_gibbsVelocityPrinted_ne :
    ∃ (μ : ℝ) (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)),
      0 < μ ∧ tripleProduct3 r₁ r₂ r₃ = 0 ∧
      r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₃ ≠ 0 ∧
      gibbsN r₁ r₂ r₃ ≠ 0 ∧ gibbsD r₁ r₂ r₃ ≠ 0 ∧ gibbsS r₁ r₂ r₃ ≠ 0 ∧
      cross3 r₁ (gibbsVelocityPrinted μ r₁ r₂ r₃ r₁) ≠
        Real.sqrt (μ * gibbsSemiLatusRectum r₁ r₂ r₃) • gibbsWhat r₁ r₂ r₃ := by
  refine ⟨1, !₂[1, 0, 0], !₂[0, 1, 0], !₂[-2, 0, 0], zero_lt_one, ?_⟩
  have hn1 : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hn2 : ‖(!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hn3 : ‖(!₂[-2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hc12 : cross3 !₂[1, 0, 0] !₂[0, 1, 0] = !₂[0, 0, 1] := by
    ext i; fin_cases i <;> simp [cross_apply]
  have hc23 : cross3 !₂[0, 1, 0] !₂[-2, 0, 0] = !₂[0, 0, 2] := by
    ext i; fin_cases i <;> simp [cross_apply]
  have hc31 : cross3 !₂[-2, 0, 0] !₂[1, 0, 0] = 0 := by
    ext i; fin_cases i <;> simp [cross_apply]
  have hcN1 : cross3 !₂[0, 0, 4] !₂[1, 0, 0] = !₂[0, 4, 0] := by
    ext i; fin_cases i <;> simp [cross_apply]
  have hN_eq : gibbsN !₂[1, 0, 0] !₂[0, 1, 0] !₂[-2, 0, 0] = !₂[0, 0, 4] := by
    rw [gibbsN_def, hn1, hn2, hn3, hc12, hc23, hc31]
    ext i
    fin_cases i <;> simp
    norm_num
  have hD_eq : gibbsD !₂[1, 0, 0] !₂[0, 1, 0] !₂[-2, 0, 0] = !₂[0, 0, 3] := by
    rw [gibbsD_def, hc12, hc23, hc31]
    ext i
    fin_cases i <;> simp
    norm_num
  have hS_eq : gibbsS !₂[1, 0, 0] !₂[0, 1, 0] !₂[-2, 0, 0] = !₂[-1, 1, 0] := by
    rw [gibbsS_def, hn1, hn2, hn3]
    ext i
    fin_cases i <;> simp <;> norm_num
  have hnN : ‖gibbsN !₂[1, 0, 0] !₂[0, 1, 0] !₂[-2, 0, 0]‖ = 4 := by
    rw [hN_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hnD : ‖gibbsD !₂[1, 0, 0] !₂[0, 1, 0] !₂[-2, 0, 0]‖ = 3 := by
    rw [hD_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tripleProduct3_def, hc23, inner_eq_dotProduct]
  · intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0; simp at this
  · intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0; simp at this
  · intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0; simp at this
  · rw [hN_eq]; intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0; simp at this
  · rw [hD_eq]; intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0; simp at this
  · rw [hS_eq]; intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0; simp at this
  · intro heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    rw [gibbsVelocityPrinted_def, gibbsSemiLatusRectum_def, gibbsWhat_def, hn1, hnN, hnD,
      hN_eq, hS_eq, hcN1] at h2
    simp only [inv_one, one_smul, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
      cross3_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h2
    norm_num at h2
    have hsq := congrArg (· ^ 2) h2
    rw [mul_pow, inv_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

end ClassicalGibbs

/-! ### 3. Orbit-Plane Frame, Attitude Transformation, and Projective Coordinates -/

section OrbitPlaneFrame

/-- Unit normal vector to the orbit plane spanned by `r₁` and `r₂`:
$\mathbf{w} = (\mathbf{r}_1 \times \mathbf{r}_2) / \|\mathbf{r}_1 \times \mathbf{r}_2\|$. -/
def orbitNormal (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖cross3 r₁ r₂‖⁻¹ • cross3 r₁ r₂

/-- Second basis vector in the orbit plane:
$\mathbf{e}_2 = (\mathbf{w} \times \mathbf{r}_1) / \|\mathbf{w} \times \mathbf{r}_1\|$. -/
def orbitFrameE2 (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖cross3 (orbitNormal r₁ r₂) r₁‖⁻¹ • cross3 (orbitNormal r₁ r₂) r₁

/-- First basis vector in the orbit plane completing the right-handed frame:
$\mathbf{e}_1 = \mathbf{e}_2 \times \mathbf{w}$. -/
def orbitFrameE1 (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cross3 (orbitFrameE2 r₁ r₂) (orbitNormal r₁ r₂)

/-- Definitional unfolding of `orbitNormal`. -/
theorem orbitNormal_def (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    orbitNormal r₁ r₂ = ‖cross3 r₁ r₂‖⁻¹ • cross3 r₁ r₂ := rfl

/-- Definitional unfolding of `orbitFrameE2`. -/
theorem orbitFrameE2_def (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    orbitFrameE2 r₁ r₂ = ‖cross3 (orbitNormal r₁ r₂) r₁‖⁻¹ • cross3 (orbitNormal r₁ r₂) r₁ := rfl

/-- Definitional unfolding of `orbitFrameE1`. -/
theorem orbitFrameE1_def (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    orbitFrameE1 r₁ r₂ = cross3 (orbitFrameE2 r₁ r₂) (orbitNormal r₁ r₂) := rfl

/-- If `cross3 r₁ r₂ ≠ 0`, then `r₁ ≠ 0`. -/
theorem left_ne_zero_of_cross3_ne_zero {r₁ r₂ : EuclideanSpace ℝ (Fin 3)}
    (h : cross3 r₁ r₂ ≠ 0) : r₁ ≠ 0 := by
  rintro rfl
  exact h (cross3_zero_left r₂)

/-- If `cross3 r₁ r₂ ≠ 0`, then `r₂ ≠ 0`. -/
theorem right_ne_zero_of_cross3_ne_zero {r₁ r₂ : EuclideanSpace ℝ (Fin 3)}
    (h : cross3 r₁ r₂ ≠ 0) : r₂ ≠ 0 := by
  rintro rfl
  exact h (cross3_zero_right r₁)

/-- When `cross3 r₁ r₂ ≠ 0`, `orbitNormal r₁ r₂` is a unit vector: `‖orbitNormal r₁ r₂‖ = 1`. -/
theorem norm_orbitNormal {r₁ r₂ : EuclideanSpace ℝ (Fin 3)} (h : cross3 r₁ r₂ ≠ 0) :
    ‖orbitNormal r₁ r₂‖ = 1 := by
  have hn : ‖cross3 r₁ r₂‖ ≠ 0 := norm_ne_zero_iff.mpr h
  rw [orbitNormal_def, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]

/-- `orbitNormal r₁ r₂` is orthogonal to `r₁`. -/
theorem inner_orbitNormal_left (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    ⟪orbitNormal r₁ r₂, r₁⟫_ℝ = 0 := by
  rw [orbitNormal_def, inner_smul_left, inner_cross3_left, mul_zero]

/-- `orbitNormal r₁ r₂` is orthogonal to `r₂`. -/
theorem inner_orbitNormal_right (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    ⟪orbitNormal r₁ r₂, r₂⟫_ℝ = 0 := by
  rw [orbitNormal_def, inner_smul_left, inner_cross3_right, mul_zero]

/-- When `r₁, r₂, r₃` are coplanar (`tripleProduct3 r₁ r₂ r₃ = 0`), `orbitNormal r₁ r₂` is
orthogonal to `r₃`. -/
theorem inner_orbitNormal_third {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) :
    ⟪orbitNormal r₁ r₂, r₃⟫_ℝ = 0 := by
  have h3 : ⟪cross3 r₁ r₂, r₃⟫_ℝ = 0 := by
    rw [real_inner_comm, ← tripleProduct3_def, tripleProduct3_cyclic, h]
  rw [orbitNormal_def, inner_smul_left, conj_trivial, h3, mul_zero]

/-- Null-space matrix characterization: for coplanar `r₁, r₂, r₃`, `orbitNormal r₁ r₂` lies in
the right null space of the matrix with rows `r₁`, `r₂`, `r₃`. -/
theorem mulVec_orbitNormal_eq_zero {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct3 r₁ r₂ r₃ = 0) :
    (Matrix.of ![WithLp.ofLp r₁, WithLp.ofLp r₂, WithLp.ofLp r₃]).mulVec
        (WithLp.ofLp (orbitNormal r₁ r₂)) = 0 := by
  ext i
  simp only [Matrix.mulVec, Matrix.of_apply, Pi.zero_apply]
  fin_cases i
  · simpa [← inner_eq_dotProduct, real_inner_comm] using inner_orbitNormal_left r₁ r₂
  · simpa [← inner_eq_dotProduct, real_inner_comm] using inner_orbitNormal_right r₁ r₂
  · simpa [← inner_eq_dotProduct, real_inner_comm] using inner_orbitNormal_third h

/-- For coplanar `r₁, r₂, r₃` with `cross3 r₁ r₂ ≠ 0`, both `cross3 r₂ r₃` and `cross3 r₃ r₁` are
scalar multiples of `orbitNormal r₁ r₂`. -/
theorem cross3_proportional_of_coplanar {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h12 : cross3 r₁ r₂ ≠ 0) (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) :
    (∃ c₂ : ℝ, cross3 r₂ r₃ = c₂ • orbitNormal r₁ r₂) ∧
      (∃ c₃ : ℝ, cross3 r₃ r₁ = c₃ • orbitNormal r₁ r₂) := by
  let w := orbitNormal r₁ r₂
  have hw1 : ‖w‖ = 1 := norm_orbitNormal h12
  have h12_3 : ⟪cross3 r₁ r₂, r₃⟫_ℝ = 0 := by
    rw [real_inner_comm, ← tripleProduct3_def, tripleProduct3_cyclic, hcoplanar]
  have hw23 : cross3 w (cross3 r₂ r₃) = 0 := by
    dsimp only [w]
    rw [orbitNormal_def, cross3_smul_left, cross3_cross3_right, h12_3, inner_cross3_right]
    simp
  have hw31 : cross3 w (cross3 r₃ r₁) = 0 := by
    dsimp only [w]
    rw [orbitNormal_def, cross3_smul_left, cross3_cross3_right, inner_cross3_left, h12_3]
    simp
  refine ⟨⟨⟪w, cross3 r₂ r₃⟫_ℝ, ?_⟩, ⟨⟪w, cross3 r₃ r₁⟫_ℝ, ?_⟩⟩
  · have hbac := cross3_cross3_right w w (cross3 r₂ r₃)
    rw [hw23, cross3_zero_right, real_inner_self_eq_norm_sq, hw1, one_pow, one_smul] at hbac
    exact (sub_eq_zero.mp hbac.symm).symm
  · have hbac := cross3_cross3_right w w (cross3 r₃ r₁)
    rw [hw31, cross3_zero_right, real_inner_self_eq_norm_sq, hw1, one_pow, one_smul] at hbac
    exact (sub_eq_zero.mp hbac.symm).symm

/-- When `cross3 r₁ r₂ ≠ 0`, `‖cross3 (orbitNormal r₁ r₂) r₁‖ = ‖r₁‖`. -/
theorem norm_cross3_orbitNormal_left {r₁ r₂ : EuclideanSpace ℝ (Fin 3)}
    (h : cross3 r₁ r₂ ≠ 0) :
    ‖cross3 (orbitNormal r₁ r₂) r₁‖ = ‖r₁‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [norm_cross3_sq, norm_orbitNormal h, inner_orbitNormal_left]
  ring

/-- When `cross3 r₁ r₂ ≠ 0`, `‖cross3 (orbitNormal r₁ r₂) r₁‖ ≠ 0`. -/
theorem norm_cross3_orbitNormal_left_ne_zero {r₁ r₂ : EuclideanSpace ℝ (Fin 3)}
    (h : cross3 r₁ r₂ ≠ 0) :
    ‖cross3 (orbitNormal r₁ r₂) r₁‖ ≠ 0 := by
  rw [norm_cross3_orbitNormal_left h]
  exact norm_ne_zero_iff.mpr (left_ne_zero_of_cross3_ne_zero h)

/-- When `cross3 r₁ r₂ ≠ 0`, `(orbitFrameE1 r₁ r₂, orbitFrameE2 r₁ r₂, orbitNormal r₁ r₂)` is a
right-handed orthonormal basis of `EuclideanSpace ℝ (Fin 3)`. -/
theorem orbitFrame_orthonormal {r₁ r₂ : EuclideanSpace ℝ (Fin 3)} (h : cross3 r₁ r₂ ≠ 0) :
    ‖orbitFrameE1 r₁ r₂‖ = 1 ∧ ‖orbitFrameE2 r₁ r₂‖ = 1 ∧
      ⟪orbitFrameE1 r₁ r₂, orbitFrameE2 r₁ r₂⟫_ℝ = 0 ∧
      ⟪orbitFrameE1 r₁ r₂, orbitNormal r₁ r₂⟫_ℝ = 0 ∧
      ⟪orbitFrameE2 r₁ r₂, orbitNormal r₁ r₂⟫_ℝ = 0 ∧
      cross3 (orbitFrameE1 r₁ r₂) (orbitFrameE2 r₁ r₂) = orbitNormal r₁ r₂ := by
  let w := orbitNormal r₁ r₂
  let e₂ := orbitFrameE2 r₁ r₂
  let e₁ := orbitFrameE1 r₁ r₂
  have hw : ‖w‖ = 1 := norm_orbitNormal h
  have hnc : ‖cross3 w r₁‖ ≠ 0 := norm_cross3_orbitNormal_left_ne_zero h
  have he2 : ‖e₂‖ = 1 := by
    dsimp only [e₂, w]
    rw [orbitFrameE2_def, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hnc]
  have he2w : ⟪e₂, w⟫_ℝ = 0 := by
    dsimp only [e₂, w]
    rw [orbitFrameE2_def, inner_smul_left, inner_cross3_left, mul_zero]
  have hcross := TauCeti.cross_orthonormal he2 hw he2w
  have he1_eq : WithLp.toLp 2 (WithLp.ofLp e₂ ⨯₃ WithLp.ofLp w) = e₁ := rfl
  rw [he1_eq] at hcross
  refine ⟨hcross.1, he2, ?_, ?_, he2w, ?_⟩
  · rw [real_inner_comm, hcross.2.1]
  · rw [real_inner_comm, hcross.2.2.1]
  · have hwe2 : ⟪orbitNormal r₁ r₂, orbitFrameE2 r₁ r₂⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact he2w
    rw [orbitFrameE1_def, cross3_cross3_left, real_inner_self_eq_norm_sq, he2, one_pow, one_smul,
      hwe2, zero_smul, sub_zero]

/-- Special-orthogonal attitude matrix transforming coordinates from the intermediate orbit-plane
frame $N = (\mathbf{e}_1, \mathbf{e}_2, \mathbf{w})$ to the inertial frame $I$. -/
def attitudeMatrixItoN (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) (h : cross3 r₁ r₂ ≠ 0) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
    (WithLp.ofLp (orbitFrameE1 r₁ r₂)) (WithLp.ofLp (orbitFrameE2 r₁ r₂)), by
    obtain ⟨he1, he2, he12, _⟩ := orbitFrame_orthonormal h
    rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← inner_eq_dotProduct, real_inner_self_eq_norm_sq, he1, one_pow]
    · rw [← inner_eq_dotProduct, real_inner_self_eq_norm_sq, he2, one_pow]
    · rw [← inner_eq_dotProduct, he12]⟩

/-- Special-orthogonal attitude matrix transforming coordinates from the inertial frame $I$ to the
intermediate orbit-plane frame $N = (\mathbf{e}_1, \mathbf{e}_2, \mathbf{w})$. -/
def attitudeMatrixNtoI (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) (h : cross3 r₁ r₂ ≠ 0) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (attitudeMatrixItoN r₁ r₂ h)⁻¹

/-- Underlying $3 \times 3$ matrix of `attitudeMatrixItoN`. -/
theorem coe_attitudeMatrixItoN (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) (h : cross3 r₁ r₂ ≠ 0) :
    (attitudeMatrixItoN r₁ r₂ h : Matrix (Fin 3) (Fin 3) ℝ) =
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
        (WithLp.ofLp (orbitFrameE1 r₁ r₂)) (WithLp.ofLp (orbitFrameE2 r₁ r₂)) :=
  rfl

/-- Underlying $3 \times 3$ matrix of `attitudeMatrixNtoI` has rows
`orbitFrameE1`, `orbitFrameE2`, `orbitNormal`. -/
theorem coe_attitudeMatrixNtoI (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) (h : cross3 r₁ r₂ ≠ 0) :
    (attitudeMatrixNtoI r₁ r₂ h : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![WithLp.ofLp (orbitFrameE1 r₁ r₂), WithLp.ofLp (orbitFrameE2 r₁ r₂),
        WithLp.ofLp (orbitNormal r₁ r₂)] := by
  have hw := (orbitFrame_orthonormal h).2.2.2.2.2
  ext i j
  change (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
    (WithLp.ofLp (orbitFrameE1 r₁ r₂)) (WithLp.ofLp (orbitFrameE2 r₁ r₂))) j i =
    ![WithLp.ofLp (orbitFrameE1 r₁ r₂), WithLp.ofLp (orbitFrameE2 r₁ r₂),
      WithLp.ofLp (orbitNormal r₁ r₂)] i j
  rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply, ← ofLp_cross3, hw]

/-- Two-dimensional in-plane coordinates `(⟪e₁, r⟫, ⟪e₂, r⟫)` of `r` in the orbit-plane
frame `(orbitFrameE1 r₁ r₂, orbitFrameE2 r₁ r₂)`. -/
def orbitPlaneCoords (r₁ r₂ r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[⟪orbitFrameE1 r₁ r₂, r⟫_ℝ, ⟪orbitFrameE2 r₁ r₂, r⟫_ℝ]

/-- Definitional unfolding of `orbitPlaneCoords`. -/
theorem orbitPlaneCoords_def (r₁ r₂ r : EuclideanSpace ℝ (Fin 3)) :
    orbitPlaneCoords r₁ r₂ r = !₂[⟪orbitFrameE1 r₁ r₂, r⟫_ℝ, ⟪orbitFrameE2 r₁ r₂, r⟫_ℝ] := rfl

/-- Zeroth coordinate of `orbitPlaneCoords r₁ r₂ r`. -/
@[simp, grind =]
theorem orbitPlaneCoords_apply_zero (r₁ r₂ r : EuclideanSpace ℝ (Fin 3)) :
    orbitPlaneCoords r₁ r₂ r 0 = ⟪orbitFrameE1 r₁ r₂, r⟫_ℝ := rfl

/-- First coordinate of `orbitPlaneCoords r₁ r₂ r`. -/
@[simp, grind =]
theorem orbitPlaneCoords_apply_one (r₁ r₂ r : EuclideanSpace ℝ (Fin 3)) :
    orbitPlaneCoords r₁ r₂ r 1 = ⟪orbitFrameE2 r₁ r₂, r⟫_ℝ := rfl

/-- Rotating an orbit-plane vector `r` (`⟪orbitNormal r₁ r₂, r⟫ = 0`) into the intermediate frame
$N$ yields `![x, y, 0]` where `(x, y) = orbitPlaneCoords r₁ r₂ r`. -/
theorem attitudeMatrixNtoI_mulVec_of_inner_eq_zero
    {r₁ r₂ r : EuclideanSpace ℝ (Fin 3)} (h : cross3 r₁ r₂ ≠ 0)
    (hr : ⟪orbitNormal r₁ r₂, r⟫_ℝ = 0) :
    (attitudeMatrixNtoI r₁ r₂ h).1.mulVec (WithLp.ofLp r) =
      ![orbitPlaneCoords r₁ r₂ r 0, orbitPlaneCoords r₁ r₂ r 1, 0] := by
  rw [coe_attitudeMatrixNtoI]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, ← inner_eq_dotProduct]
  · simp [Matrix.mulVec, ← inner_eq_dotProduct]
  · simp [Matrix.mulVec, ← inner_eq_dotProduct, hr]

/-- Transforming an in-plane vector `![x, y, 0]` from frame $N$ to frame $I$ produces
`x • orbitFrameE1 r₁ r₂ + y • orbitFrameE2 r₁ r₂`. -/
theorem attitudeMatrixItoN_mulVec_plane
    {r₁ r₂ : EuclideanSpace ℝ (Fin 3)} (h : cross3 r₁ r₂ ≠ 0) (x y : ℝ) :
    (attitudeMatrixItoN r₁ r₂ h).1.mulVec ![x, y, 0] =
      WithLp.ofLp (x • orbitFrameE1 r₁ r₂ + y • orbitFrameE2 r₁ r₂) := by
  ext i
  fin_cases i <;>
    simp [coe_attitudeMatrixItoN, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply] <;>
    ring

/-- Euclidean norm preservation in the orbit plane: when `⟪orbitNormal r₁ r₂, r⟫ = 0`,
`x² + y² = ‖r‖²`. -/
theorem norm_sq_orbitPlaneCoords {r₁ r₂ r : EuclideanSpace ℝ (Fin 3)}
    (h : cross3 r₁ r₂ ≠ 0) (hr : ⟪orbitNormal r₁ r₂, r⟫_ℝ = 0) :
    (orbitPlaneCoords r₁ r₂ r 0) ^ 2 + (orbitPlaneCoords r₁ r₂ r 1) ^ 2 = ‖r‖ ^ 2 := by
  have horth : (attitudeMatrixNtoI r₁ r₂ h).1ᵀ * (attitudeMatrixNtoI r₁ r₂ h).1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mp (attitudeMatrixNtoI r₁ r₂ h).2.1
  have hdot : (attitudeMatrixNtoI r₁ r₂ h).1.mulVec (WithLp.ofLp r) ⬝ᵥ
      (attitudeMatrixNtoI r₁ r₂ h).1.mulVec (WithLp.ofLp r) = ‖r‖ ^ 2 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, horth,
      Matrix.one_mulVec, ← inner_eq_dotProduct, real_inner_self_eq_norm_sq]
  rw [attitudeMatrixNtoI_mulVec_of_inner_eq_zero h hr] at hdot
  simpa [dotProduct, Fin.sum_univ_three, sq] using hdot

/-- The first position vector `r₁` aligns with the first orbit-plane axis `orbitFrameE1`, having
planar coordinates `(‖r₁‖, 0)`. -/
theorem orbitPlaneCoords_r1 {r₁ r₂ : EuclideanSpace ℝ (Fin 3)} (h : cross3 r₁ r₂ ≠ 0) :
    orbitPlaneCoords r₁ r₂ r₁ 0 = ‖r₁‖ ∧ orbitPlaneCoords r₁ r₂ r₁ 1 = 0 := by
  have hr1 : r₁ ≠ 0 := left_ne_zero_of_cross3_ne_zero h
  have hw1 : ‖orbitNormal r₁ r₂‖ = 1 := norm_orbitNormal h
  have hn : ‖cross3 (orbitNormal r₁ r₂) r₁‖ = ‖r₁‖ := norm_cross3_orbitNormal_left h
  have h1w : ⟪r₁, orbitNormal r₁ r₂⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_orbitNormal_left r₁ r₂
  have he1 : orbitFrameE1 r₁ r₂ = ‖r₁‖⁻¹ • r₁ := by
    rw [orbitFrameE1_def, orbitFrameE2_def, cross3_smul_left, cross3_cross3_left,
      real_inner_self_eq_norm_sq, hw1, one_pow, one_smul, h1w, zero_smul, sub_zero, hn]
  refine ⟨?_, ?_⟩
  · simp only [orbitPlaneCoords_apply_zero, he1, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
    have hnr1 : ‖r₁‖ ≠ 0 := norm_ne_zero_iff.mpr hr1
    field_simp
  · simp only [orbitPlaneCoords_apply_one, orbitFrameE2_def, inner_smul_left, conj_trivial,
      inner_cross3_right, mul_zero]

/-- Block projection from augmented orbit-plane coordinates `![x, y, 0, 1]` to homogeneous
projective coordinates `EuclideanGeometry.affineToProj !₂[x, y]`. -/
theorem projBlockMatrix_mulVec_eq_affineToProj (x y : ℝ) :
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]] *ᵥ ![x, y, 0, 1] =
      EuclideanGeometry.affineToProj !₂[x, y] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Full projection of an inertial orbit-plane position vector `r` into homogeneous projective
plane coordinates `EuclideanGeometry.affineToProj (orbitPlaneCoords r₁ r₂ r)`. -/
theorem projBlockMatrix_mulVec_attitudeMatrixNtoI {r₁ r₂ r : EuclideanSpace ℝ (Fin 3)}
    (h : cross3 r₁ r₂ ≠ 0) (hr : ⟪orbitNormal r₁ r₂, r⟫_ℝ = 0) :
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]] *ᵥ
        Fin.snoc ((attitudeMatrixNtoI r₁ r₂ h).1 *ᵥ WithLp.ofLp r) 1 =
      EuclideanGeometry.affineToProj (orbitPlaneCoords r₁ r₂ r) := by
  rw [attitudeMatrixNtoI_mulVec_of_inner_eq_zero h hr]
  have hsnoc : Fin.snoc ![orbitPlaneCoords r₁ r₂ r 0, orbitPlaneCoords r₁ r₂ r 1, (0 : ℝ)] 1 =
      ![orbitPlaneCoords r₁ r₂ r 0, orbitPlaneCoords r₁ r₂ r 1, 0, 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hsnoc]
  exact projBlockMatrix_mulVec_eq_affineToProj
    (orbitPlaneCoords r₁ r₂ r 0) (orbitPlaneCoords r₁ r₂ r 1)

end OrbitPlaneFrame

end Papers.arxiv_2403_08893
