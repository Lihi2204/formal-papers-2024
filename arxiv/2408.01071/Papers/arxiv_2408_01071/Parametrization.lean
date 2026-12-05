module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dina Kamber Hamzić, László Németh, Zenan Å
   abanac, "Generalisation of an IMO Geometry Problem", arXiv:2408.01071,
   https://arxiv.org/abs/2408.01071, DOI: https://doi.org/10.1017/mag.2025.10076. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.SecondInter
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tangent-Half-Angle Parametrization and Collinearity Determinants

Analytic coordinate setup for the generalised 1995 IMO geometry configuration in Section 2 of
Dina Kamber Hamzić, László Németh, and Zenan Šabanac, *Generalisation of an IMO Geometry Problem*
(*Math. Gaz.* **109** (2025), 273–280; `arXiv:2408.01071`):

* **Symmetric circle frame**: circles `leftCircle a r₁` centered at `(-a, 0)` with diameter
  endpoints `ptA a r₁ = (-a - r₁, 0)` and `ptC a r₁ = (-a + r₁, 0)`, and `rightCircle a r₂`
  centered at `(a, 0)` with diameter endpoints `ptB a r₂ = (a - r₂, 0)` and
  `ptD a r₂ = (a + r₂, 0)`.
* **Ordering classification on the center line**: exact equivalence between strict horizontal
  orderings `A < B < C < D` (intersecting circles: `|r₁ - r₂| < 2a < r₁ + r₂`) and
  `A < C < B < D` (disjoint circles: `0 < r₁, r₂` and `r₁ + r₂ < 2a`).
* **Tangent-half-angle parametrization and `Sphere.secondInter` bridge**: `paramCircleLeft` and
  `paramCircleRight`, circle membership, symmetry substitutions, and exact agreement with
  `EuclideanGeometry.Sphere.secondInter` along rays `CP` and `BP`.
* **Planar $3 \times 3$ determinant calculus**: `collinearMatrix`, equivalence with
  affine span membership and collinearity, exact determinant factorizations (`\eqref{eq_u1}`),
  tangent-half parameters `tangentHalfU` (`\eqref{eq_u2}`), `tangentHalfV`, and closed-form target
  coordinates `targetX` (`\eqref{eq4}`) and `targetY` (`\eqref{eq5}`).

## Main declarations

* `Imo1995Generalisation.leftCircle`, `Imo1995Generalisation.rightCircle`,
  `Imo1995Generalisation.ptA`, `Imo1995Generalisation.ptB`,
  `Imo1995Generalisation.ptC`, `Imo1995Generalisation.ptD`.
* `Imo1995Generalisation.paramCircleLeft`, `Imo1995Generalisation.paramCircleRight`,
  `Imo1995Generalisation.tangentHalfU`, `Imo1995Generalisation.tangentHalfV`,
  `Imo1995Generalisation.secondInter_ptC_eq_paramCircleLeft`,
  `Imo1995Generalisation.secondInter_ptB_eq_paramCircleRight`.
* `Imo1995Generalisation.collinearMatrix`,
  `Imo1995Generalisation.mem_affineSpan_pair_iff_det_collinearMatrix_eq_zero`,
  `Imo1995Generalisation.det_collinearMatrix_ptC_paramCircleLeft`.
* `Imo1995Generalisation.targetX`, `Imo1995Generalisation.targetY`,
  `Imo1995Generalisation.targetX_eq_self_iff`.

## Source correspondence

* `IMO_geometry_problem_generalization.tex` (Section 2):
  - Circle equations and endpoints $A, B, C, D$: `leftCircle`, `rightCircle`, `ptA`, `ptB`,
    `ptC`, `ptD`.
  - Tangent-half-angle parametrization of $M(u)$ and $N(v)$: `paramCircleLeft`, `paramCircleRight`,
    `paramCircleLeft_mem_leftCircle`, `paramCircleRight_mem_rightCircle`.
  - Determinant `\label{det1}` and `\eqref{eq_u1}`–`\eqref{eq_u2}`: `collinearMatrix`,
    `det_collinearMatrix_ptC_paramCircleLeft`, `tangentHalfU`, `tangentHalfV`.
  - Equations `\eqref{eq1}`–`\eqref{eq5}`: `targetX`, `targetY`, `targetX_targetY_eq1`,
    `targetX_targetY_eq2`, `targetX_targetY_eq3`, `det_collinearMatrix_ptA_target`,
    `det_collinearMatrix_ptD_target`.

## Formalization Notes

None.
-/

public section

open scoped Affine Real RealInnerProductSpace

namespace Imo1995Generalisation

open EuclideanGeometry

/-! ### Section 1: Symmetric Circle Frame and Diameter Endpoints -/

/-- Circle `k₁` centered at `(-a, 0)` with radius `r₁` in `ℝ²`. -/
noncomputable def leftCircle (a r₁ : ℝ) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨WithLp.toLp 2 ![-a, 0], r₁⟩

/-- Circle `k₂` centered at `(a, 0)` with radius `r₂` in `ℝ²`. -/
noncomputable def rightCircle (a r₂ : ℝ) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨WithLp.toLp 2 ![a, 0], r₂⟩

/-- Outer diameter endpoint `A = (-a - r₁, 0)` of `leftCircle a r₁`. -/
noncomputable def ptA (a r₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-a - r₁, 0]

/-- Inner diameter endpoint `C = (-a + r₁, 0)` of `leftCircle a r₁`. -/
noncomputable def ptC (a r₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-a + r₁, 0]

/-- Inner diameter endpoint `B = (a - r₂, 0)` of `rightCircle a r₂`. -/
noncomputable def ptB (a r₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a - r₂, 0]

/-- Outer diameter endpoint `D = (a + r₂, 0)` of `rightCircle a r₂`. -/
noncomputable def ptD (a r₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a + r₂, 0]

/-- Definitional formula for `leftCircle`. -/
theorem leftCircle_def (a r₁ : ℝ) : leftCircle a r₁ = ⟨WithLp.toLp 2 ![-a, 0], r₁⟩ := by rfl

/-- Definitional formula for `rightCircle`. -/
theorem rightCircle_def (a r₂ : ℝ) : rightCircle a r₂ = ⟨WithLp.toLp 2 ![a, 0], r₂⟩ := by rfl

/-- Definitional formula for `ptA`. -/
theorem ptA_def (a r₁ : ℝ) : ptA a r₁ = WithLp.toLp 2 ![-a - r₁, 0] := by rfl

/-- Definitional formula for `ptC`. -/
theorem ptC_def (a r₁ : ℝ) : ptC a r₁ = WithLp.toLp 2 ![-a + r₁, 0] := by rfl

/-- Definitional formula for `ptB`. -/
theorem ptB_def (a r₂ : ℝ) : ptB a r₂ = WithLp.toLp 2 ![a - r₂, 0] := by rfl

/-- Definitional formula for `ptD`. -/
theorem ptD_def (a r₂ : ℝ) : ptD a r₂ = WithLp.toLp 2 ![a + r₂, 0] := by rfl

@[simp]
theorem leftCircle_center (a r₁ : ℝ) : (leftCircle a r₁).center = WithLp.toLp 2 ![-a, 0] := by rfl

@[simp]
theorem leftCircle_radius (a r₁ : ℝ) : (leftCircle a r₁).radius = r₁ := by rfl

@[simp]
theorem rightCircle_center (a r₂ : ℝ) : (rightCircle a r₂).center = WithLp.toLp 2 ![a, 0] := by rfl

@[simp]
theorem rightCircle_radius (a r₂ : ℝ) : (rightCircle a r₂).radius = r₂ := by rfl

private theorem dist_sq_toLp_fin2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁]) (WithLp.toLp 2 ![x₂, y₂]) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- `ptA a r₁` lies on `leftCircle a r₁` whenever `0 ≤ r₁`. -/
theorem ptA_mem_leftCircle {a r₁ : ℝ} (hr₁ : 0 ≤ r₁) : ptA a r₁ ∈ leftCircle a r₁ := by
  rw [mem_sphere, leftCircle_radius, ← sq_eq_sq₀ dist_nonneg hr₁, ptA_def, leftCircle_center,
    dist_sq_toLp_fin2]
  ring

/-- `ptC a r₁` lies on `leftCircle a r₁` whenever `0 ≤ r₁`. -/
theorem ptC_mem_leftCircle {a r₁ : ℝ} (hr₁ : 0 ≤ r₁) : ptC a r₁ ∈ leftCircle a r₁ := by
  rw [mem_sphere, leftCircle_radius, ← sq_eq_sq₀ dist_nonneg hr₁, ptC_def, leftCircle_center,
    dist_sq_toLp_fin2]
  ring

/-- `ptB a r₂` lies on `rightCircle a r₂` whenever `0 ≤ r₂`. -/
theorem ptB_mem_rightCircle {a r₂ : ℝ} (hr₂ : 0 ≤ r₂) : ptB a r₂ ∈ rightCircle a r₂ := by
  rw [mem_sphere, rightCircle_radius, ← sq_eq_sq₀ dist_nonneg hr₂, ptB_def, rightCircle_center,
    dist_sq_toLp_fin2]
  ring

/-- `ptD a r₂` lies on `rightCircle a r₂` whenever `0 ≤ r₂`. -/
theorem ptD_mem_rightCircle {a r₂ : ℝ} (hr₂ : 0 ≤ r₂) : ptD a r₂ ∈ rightCircle a r₂ := by
  rw [mem_sphere, rightCircle_radius, ← sq_eq_sq₀ dist_nonneg hr₂, ptD_def, rightCircle_center,
    dist_sq_toLp_fin2]
  ring

/-- `[ptA a r₁, ptC a r₁]` is a diameter of `leftCircle a r₁` for `0 ≤ r₁`. -/
theorem isDiameter_leftCircle_ptA_ptC {a r₁ : ℝ} (hr₁ : 0 ≤ r₁) :
    (leftCircle a r₁).IsDiameter (ptA a r₁) (ptC a r₁) := by
  refine ⟨ptA_mem_leftCircle hr₁, PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
  · simp [ptA_def, ptC_def, midpoint_eq_smul_add, invOf_eq_inv]
    ring
  · simp [ptA_def, ptC_def, midpoint_eq_smul_add, invOf_eq_inv]

/-- `[ptB a r₂, ptD a r₂]` is a diameter of `rightCircle a r₂` for `0 ≤ r₂`. -/
theorem isDiameter_rightCircle_ptB_ptD {a r₂ : ℝ} (hr₂ : 0 ≤ r₂) :
    (rightCircle a r₂).IsDiameter (ptB a r₂) (ptD a r₂) := by
  refine ⟨ptB_mem_rightCircle hr₂, PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
  · simp [ptB_def, ptD_def, midpoint_eq_smul_add, invOf_eq_inv]
    ring
  · simp [ptB_def, ptD_def, midpoint_eq_smul_add, invOf_eq_inv]

/-- Characterization of the strict ordering `A < B < C < D` on the horizontal line of centers in
terms of the radii `r₁, r₂` and half-distance `a`. -/
theorem order_ABCD_iff {a r₁ r₂ : ℝ} :
    (-a - r₁ < a - r₂ ∧ a - r₂ < -a + r₁ ∧ -a + r₁ < a + r₂) ↔
      |r₁ - r₂| < 2 * a ∧ 2 * a < r₁ + r₂ := by
  rw [abs_lt]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨hlo, hhi⟩, hsum⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Characterization of the strict ordering `A < C < B < D` on the horizontal line of centers in
terms of positive radii `r₁, r₂` and `r₁ + r₂ < 2a`. -/
theorem order_ACBD_iff {a r₁ r₂ : ℝ} :
    (-a - r₁ < -a + r₁ ∧ -a + r₁ < a - r₂ ∧ a - r₂ < a + r₂) ↔
      0 < r₁ ∧ 0 < r₂ ∧ r₁ + r₂ < 2 * a := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hr₁, hr₂, hsum⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Section 2: Tangent-Half-Angle Parametrization and `Sphere.secondInter` -/

/-- Tangent-half-angle parametrization of `leftCircle a r₁` anchored at `ptC a r₁` (`u = 0`). -/
noncomputable def paramCircleLeft (a r₁ u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r₁ * (1 - u ^ 2) / (1 + u ^ 2) - a, 2 * r₁ * u / (1 + u ^ 2)]

/-- Tangent-half-angle parametrization of `rightCircle a r₂` anchored at `ptD a r₂` (`v = 0`). -/
noncomputable def paramCircleRight (a r₂ v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r₂ * (1 - v ^ 2) / (1 + v ^ 2) + a, 2 * r₂ * v / (1 + v ^ 2)]

/-- Definitional formula for `paramCircleLeft`. -/
theorem paramCircleLeft_def (a r₁ u : ℝ) :
    paramCircleLeft a r₁ u =
      WithLp.toLp 2 ![r₁ * (1 - u ^ 2) / (1 + u ^ 2) - a, 2 * r₁ * u / (1 + u ^ 2)] := by rfl

/-- Definitional formula for `paramCircleRight`. -/
theorem paramCircleRight_def (a r₂ v : ℝ) :
    paramCircleRight a r₂ v =
      WithLp.toLp 2 ![r₂ * (1 - v ^ 2) / (1 + v ^ 2) + a, 2 * r₂ * v / (1 + v ^ 2)] := by rfl

@[simp]
theorem paramCircleLeft_zero (a r₁ : ℝ) : paramCircleLeft a r₁ 0 = ptC a r₁ := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [paramCircleLeft_def, ptC_def]
    ring
  · simp [paramCircleLeft_def, ptC_def]

@[simp]
theorem paramCircleRight_zero (a r₂ : ℝ) : paramCircleRight a r₂ 0 = ptD a r₂ := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [paramCircleRight_def, ptD_def]
    ring
  · simp [paramCircleRight_def, ptD_def]

/-- Every point `paramCircleLeft a r₁ u` lies on `leftCircle a r₁` for `0 ≤ r₁`. -/
theorem paramCircleLeft_mem_leftCircle {a r₁ : ℝ} (hr₁ : 0 ≤ r₁) (u : ℝ) :
    paramCircleLeft a r₁ u ∈ leftCircle a r₁ := by
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  rw [mem_sphere, leftCircle_radius, ← sq_eq_sq₀ dist_nonneg hr₁, paramCircleLeft_def,
    leftCircle_center, dist_sq_toLp_fin2]
  field_simp [hden]
  ring

/-- Every point `paramCircleRight a r₂ v` lies on `rightCircle a r₂` for `0 ≤ r₂`. -/
theorem paramCircleRight_mem_rightCircle {a r₂ : ℝ} (hr₂ : 0 ≤ r₂) (v : ℝ) :
    paramCircleRight a r₂ v ∈ rightCircle a r₂ := by
  have hden : 1 + v ^ 2 ≠ 0 := by positivity
  rw [mem_sphere, rightCircle_radius, ← sq_eq_sq₀ dist_nonneg hr₂, paramCircleRight_def,
    rightCircle_center, dist_sq_toLp_fin2]
  field_simp [hden]
  ring

/-- Symmetry substitution `r₁ ↦ -r₁, u ↦ -u⁻¹` leaves `paramCircleLeft` invariant for `u ≠ 0`. -/
theorem paramCircleLeft_neg_radius_neg_inv (a r₁ : ℝ) {u : ℝ} (hu : u ≠ 0) :
    paramCircleLeft a (-r₁) (-u⁻¹) = paramCircleLeft a r₁ u := by
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [paramCircleLeft_def, PiLp.toLp_apply, Matrix.cons_val_zero]
    congr 1
    rw [div_eq_div_iff (by positivity) hden]
    field_simp [hu]
    ring
  · simp only [paramCircleLeft_def, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_eq_div_iff (by positivity) hden]
    field_simp [hu]
    ring

/-- Center-reflection substitution `a ↦ -a` identifies `paramCircleLeft` with
`paramCircleRight`. -/
theorem paramCircleLeft_neg_center (a r₂ v : ℝ) :
    paramCircleLeft (-a) r₂ v = paramCircleRight a r₂ v := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [paramCircleLeft_def, paramCircleRight_def, sub_eq_add_neg, add_comm]
  · simp [paramCircleLeft_def, paramCircleRight_def]

/-- Full inversion/reflection substitution `a ↦ -a, r₁ ↦ -r₂, u ↦ -v⁻¹` carries
`paramCircleLeft` to `paramCircleRight` for `v ≠ 0`. -/
theorem paramCircleLeft_neg_center_neg_radius_neg_inv (a r₂ : ℝ) {v : ℝ} (hv : v ≠ 0) :
    paramCircleLeft (-a) (-r₂) (-v⁻¹) = paramCircleRight a r₂ v := by
  rw [paramCircleLeft_neg_radius_neg_inv _ _ hv, paramCircleLeft_neg_center]

/-- Tangent-half parameter `u = (r₁ - a - p) / q` for the second intersection of `CP` with
`k₁`. -/
noncomputable def tangentHalfU (p q a r₁ : ℝ) : ℝ := (r₁ - a - p) / q

/-- Tangent-half parameter `v = q / (r₂ - a + p)` for the second intersection of `BP` with
`k₂`. -/
noncomputable def tangentHalfV (p q a r₂ : ℝ) : ℝ := q / (r₂ - a + p)

/-- Definitional formula for `tangentHalfU`. -/
theorem tangentHalfU_def (p q a r₁ : ℝ) : tangentHalfU p q a r₁ = (r₁ - a - p) / q := by rfl

/-- Definitional formula for `tangentHalfV`. -/
theorem tangentHalfV_def (p q a r₂ : ℝ) : tangentHalfV p q a r₂ = q / (r₂ - a + p) := by rfl

/-- Exact agreement between `Sphere.secondInter` from `ptC` toward `P = (p, q)` and the
tangent-half parametrization `paramCircleLeft a r₁ (tangentHalfU p q a r₁)` for all `q ≠ 0`. -/
theorem secondInter_ptC_eq_paramCircleLeft (a r₁ p : ℝ) {q : ℝ} (hq : q ≠ 0) :
    (leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁) =
      paramCircleLeft a r₁ (tangentHalfU p q a r₁) := by
  have hinn :
      ⟪WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁, ptC a r₁ -ᵥ (leftCircle a r₁).center⟫ =
        (p + a - r₁) * r₁ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [ptC_def, leftCircle_center]
    ring
  have hvv :
      ⟪WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁, WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁⟫ =
        (p + a - r₁) ^ 2 + q ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [ptC_def]
    ring
  have hvv_ne : (p + a - r₁) ^ 2 + q ^ 2 ≠ 0 := by positivity
  have hden_u : 1 + ((r₁ - a - p) / q) ^ 2 ≠ 0 := by positivity
  rw [Sphere.secondInter, hinn, hvv]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [ptC_def, paramCircleLeft_def, tangentHalfU_def]
    field_simp [hq, hvv_ne, hden_u]
    ring
  · simp [ptC_def, paramCircleLeft_def, tangentHalfU_def]
    field_simp [hq, hvv_ne, hden_u]
    ring

/-- Exact agreement between `Sphere.secondInter` from `ptB` toward `P = (p, q)` and the
tangent-half-angle parametrization `paramCircleRight a r₂ (tangentHalfV p q a r₂)` whenever
`p ≠ a - r₂`. -/
theorem secondInter_ptB_eq_paramCircleRight (a r₂ q : ℝ) {p : ℝ} (hp : r₂ - a + p ≠ 0) :
    (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂) =
      paramCircleRight a r₂ (tangentHalfV p q a r₂) := by
  have hinn :
      ⟪WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂, ptB a r₂ -ᵥ (rightCircle a r₂).center⟫ =
        -(r₂ - a + p) * r₂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [ptB_def, rightCircle_center]
    ring
  have hvv :
      ⟪WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂, WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂⟫ =
        (r₂ - a + p) ^ 2 + q ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [ptB_def]
    ring
  have hvv_ne : (r₂ - a + p) ^ 2 + q ^ 2 ≠ 0 := by positivity
  have hden_v : 1 + (q / (r₂ - a + p)) ^ 2 ≠ 0 := by positivity
  rw [Sphere.secondInter, hinn, hvv]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [ptB_def, paramCircleRight_def, tangentHalfV_def]
    field_simp [hp, hvv_ne, hden_v]
    ring
  · simp [ptB_def, paramCircleRight_def, tangentHalfV_def]
    field_simp [hp, hvv_ne, hden_v]
    ring

/-- When `p = a - r₂` (`B ∈ p`), the vertical line through `B` is tangent to `rightCircle a r₂`, so
the second intersection returns `ptB a r₂` itself. -/
theorem secondInter_ptB_at_ptB (a r₂ q : ℝ) :
    (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![a - r₂, q] -ᵥ ptB a r₂) =
      ptB a r₂ := by
  rw [Sphere.secondInter_eq_self_iff, EuclideanSpace.inner_eq_star_dotProduct]
  simp [ptB_def, rightCircle_center, dotProduct, Fin.sum_univ_two]

/-! ### Section 3: Planar Collinearity Determinant and Rational Locus Equations -/

/-- The `3 × 3` affine collinearity determinant matrix with rows `(x 0, x 1, 1)`, `(y 0, y 1, 1)`,
and `(z 0, z 1, 1)`. -/
noncomputable def collinearMatrix (x y z : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![ ![x 0, x 1, 1], ![y 0, y 1, 1], ![z 0, z 1, 1] ]

/-- Definitional formula for `collinearMatrix`. -/
theorem collinearMatrix_def (x y z : EuclideanSpace ℝ (Fin 2)) :
    collinearMatrix x y z = Matrix.of ![ ![x 0, x 1, 1], ![y 0, y 1, 1], ![z 0, z 1, 1] ] := by
  rfl

/-- Closed-form alternating expansion of `(collinearMatrix x y z).det`. -/
theorem det_collinearMatrix (x y z : EuclideanSpace ℝ (Fin 2)) :
    (collinearMatrix x y z).det =
      (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) := by
  rw [collinearMatrix_def, Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

/-- A point `p` lies on the affine line spanned by distinct planar points `x ≠ y` if and only if
the `3 × 3` determinant `(collinearMatrix p x y).det` vanishes. -/
theorem mem_affineSpan_pair_iff_det_collinearMatrix_eq_zero {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ line[ℝ, x, y] ↔ (collinearMatrix p x y).det = 0 := by
  rw [det_collinearMatrix]
  constructor
  · intro hp
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
    rcases hp with ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hdet
    have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
      by_contra hcon
      push Not at hcon
      exact hxy (PiLp.ext (Fin.forall_fin_two.mpr hcon))
    rcases hne with h0 | h1
    · let t : ℝ := (p 0 - x 0) / (y 0 - x 0)
      have hy0 : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr h0.symm
      have hp_eq : p = AffineMap.lineMap x y t := by
        refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t]
          field_simp [hy0]
          ring
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t]
          field_simp [hy0]
          linarith
      rw [hp_eq]
      exact AffineMap.lineMap_mem_affineSpan_pair t x y
    · let t : ℝ := (p 1 - x 1) / (y 1 - x 1)
      have hy1 : y 1 - x 1 ≠ 0 := sub_ne_zero.mpr h1.symm
      have hp_eq : p = AffineMap.lineMap x y t := by
        refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t]
          field_simp [hy1]
          linarith
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            t]
          field_simp [hy1]
          ring
      rw [hp_eq]
      exact AffineMap.lineMap_mem_affineSpan_pair t x y

/-- Exact factorization of the collinearity determinant for `(p, q)`, `ptC a r₁`, and
`paramCircleLeft a r₁ u`. -/
theorem det_collinearMatrix_ptC_paramCircleLeft (p q a r₁ u : ℝ) :
    (collinearMatrix (WithLp.toLp 2 ![p, q]) (ptC a r₁) (paramCircleLeft a r₁ u)).det =
      (2 * r₁ * u / (1 + u ^ 2)) * (-u * q - p - a + r₁) := by
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  rw [det_collinearMatrix]
  simp only [ptC_def, paramCircleLeft_def, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hden]
  ring

/-- Exact determinant factorization for `P', A, M(u)`. -/
theorem det_collinearMatrix_ptA_paramCircleLeft (p' q' a r₁ u : ℝ) :
    (collinearMatrix (WithLp.toLp 2 ![p', q']) (ptA a r₁) (paramCircleLeft a r₁ u)).det =
      (2 * r₁ / (1 + u ^ 2)) * (q' - u * p' - u * a - u * r₁) := by
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  rw [det_collinearMatrix]
  simp only [ptA_def, paramCircleLeft_def, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hden]
  ring

/-- Exact determinant factorization for `P, B, N(v)`. -/
theorem det_collinearMatrix_ptB_paramCircleRight (p q a r₂ v : ℝ) :
    (collinearMatrix (WithLp.toLp 2 ![p, q]) (ptB a r₂) (paramCircleRight a r₂ v)).det =
      (2 * r₂ / (1 + v ^ 2)) * (q - v * (r₂ - a + p)) := by
  have hden : 1 + v ^ 2 ≠ 0 := by positivity
  rw [det_collinearMatrix]
  simp only [ptB_def, paramCircleRight_def, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hden]
  ring

/-- Exact determinant factorization for `P', D, N(v)`. -/
theorem det_collinearMatrix_ptD_paramCircleRight (p' q' a r₂ v : ℝ) :
    (collinearMatrix (WithLp.toLp 2 ![p', q']) (ptD a r₂) (paramCircleRight a r₂ v)).det =
      (2 * r₂ * v / (1 + v ^ 2)) * (-v * q' - p' + a + r₂) := by
  have hden : 1 + v ^ 2 ≠ 0 := by positivity
  rw [det_collinearMatrix]
  simp only [ptD_def, paramCircleRight_def, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hden]
  ring

/-- Closed-form locus abscissa `p'`, independent of the vertical coordinate `q`. -/
noncomputable def targetX (p a r₁ r₂ : ℝ) : ℝ :=
  (r₂ ^ 2 - r₁ ^ 2 + p * (r₁ + r₂ + 2 * a)) / (r₁ + r₂ - 2 * a)

/-- Closed-form intersection ordinate `q'`. -/
noncomputable def targetY (p q a r₁ r₂ : ℝ) : ℝ :=
  (r₁ + r₂ + 2 * a) * (a - r₁ + p) * (a - r₂ - p) / (q * (r₁ + r₂ - 2 * a))

/-- Definitional formula for `targetX`. -/
theorem targetX_def (p a r₁ r₂ : ℝ) :
    targetX p a r₁ r₂ = (r₂ ^ 2 - r₁ ^ 2 + p * (r₁ + r₂ + 2 * a)) / (r₁ + r₂ - 2 * a) := by rfl

/-- Definitional formula for `targetY`. -/
theorem targetY_def (p q a r₁ r₂ : ℝ) :
    targetY p q a r₁ r₂ =
      (r₁ + r₂ + 2 * a) * (a - r₁ + p) * (a - r₂ - p) / (q * (r₁ + r₂ - 2 * a)) := by rfl

/-- Specialization of `targetX` when the vertical line passes through `B = (a - r₂, 0)`. -/
theorem targetX_ptB_eq (a r₁ r₂ : ℝ) (h : r₁ + r₂ - 2 * a ≠ 0) :
    targetX (a - r₂) a r₁ r₂ = -a - r₁ := by
  rw [targetX_def, div_eq_iff h]
  ring

/-- Specialization of `targetX` when the vertical line passes through `C = (-a + r₁, 0)`. -/
theorem targetX_ptC_eq (a r₁ r₂ : ℝ) (h : r₁ + r₂ - 2 * a ≠ 0) :
    targetX (r₁ - a) a r₁ r₂ = a + r₂ := by
  rw [targetX_def, div_eq_iff h]
  ring

/-- Specialization of `targetY` when the vertical line passes through `B = (a - r₂, 0)`. -/
@[simp]
theorem targetY_ptB_eq (q a r₁ r₂ : ℝ) : targetY (a - r₂) q a r₁ r₂ = 0 := by
  rw [targetY_def]
  have hz : a - r₂ - (a - r₂) = 0 := by ring
  rw [hz, mul_zero, zero_div]

/-- Specialization of `targetY` when the vertical line passes through `C = (-a + r₁, 0)`. -/
@[simp]
theorem targetY_ptC_eq (q a r₁ r₂ : ℝ) : targetY (r₁ - a) q a r₁ r₂ = 0 := by
  rw [targetY_def]
  have hz : a - r₁ + (r₁ - a) = 0 := by ring
  rw [hz, mul_zero, zero_mul, zero_div]

/-- Fixed-line characterization: `p' = p` if and only if `p = (r₁² - r₂²) / (4a)`. -/
theorem targetX_eq_self_iff {p a r₁ r₂ : ℝ} (ha : a ≠ 0) (hd : r₁ + r₂ - 2 * a ≠ 0) :
    targetX p a r₁ r₂ = p ↔ p = (r₁ ^ 2 - r₂ ^ 2) / (4 * a) := by
  rw [targetX_def, div_eq_iff hd]
  constructor
  · intro h
    have h4 : 4 * a * p = r₁ ^ 2 - r₂ ^ 2 := by linarith
    field_simp [ha]
    linarith
  · intro hp
    have h4 : 4 * a * p = r₁ ^ 2 - r₂ ^ 2 := by
      rw [hp]
      field_simp [ha]
    linarith

/-- Cross-multiplied collinearity relation on the left circle linking `(p, q)` and
`(targetX, targetY)`. -/
theorem targetX_targetY_eq1 {p q a r₁ r₂ : ℝ} (hq : q ≠ 0) (hd : r₁ + r₂ - 2 * a ≠ 0) :
    (r₁ - a - p) * (r₁ + a + targetX p a r₁ r₂) = q * targetY p q a r₁ r₂ := by
  apply mul_right_cancel₀ hd
  calc
    (r₁ - a - p) * (r₁ + a + targetX p a r₁ r₂) * (r₁ + r₂ - 2 * a)
      = (r₁ - a - p) * ((r₁ + a) * (r₁ + r₂ - 2 * a) +
          targetX p a r₁ r₂ * (r₁ + r₂ - 2 * a)) := by ring
    _ = (r₁ + r₂ + 2 * a) * (a - r₁ + p) * (a - r₂ - p) := by
          rw [targetX_def, div_mul_cancel₀ _ hd]
          ring
    _ = q * targetY p q a r₁ r₂ * (r₁ + r₂ - 2 * a) := by
          rw [targetY_def]
          calc
            (r₁ + r₂ + 2 * a) * (a - r₁ + p) * (a - r₂ - p)
              = (q * (r₁ + r₂ - 2 * a)) *
                  ((r₁ + r₂ + 2 * a) * (a - r₁ + p) * (a - r₂ - p) /
                    (q * (r₁ + r₂ - 2 * a))) := (mul_div_cancel₀ _ (mul_ne_zero hq hd)).symm
            _ = _ := by ring

/-- Cross-multiplied collinearity relation on the right circle linking `(p, q)` and
`(targetX, targetY)`. -/
theorem targetX_targetY_eq2 {p q a r₁ r₂ : ℝ} (hq : q ≠ 0) (hd : r₁ + r₂ - 2 * a ≠ 0) :
    q * targetY p q a r₁ r₂ = (r₂ - a + p) * (r₂ + a - targetX p a r₁ r₂) := by
  apply mul_right_cancel₀ hd
  calc
    q * targetY p q a r₁ r₂ * (r₁ + r₂ - 2 * a)
      = (q * (r₁ + r₂ - 2 * a)) * targetY p q a r₁ r₂ := by ring
    _ = (r₁ + r₂ + 2 * a) * (a - r₁ + p) * (a - r₂ - p) := by
          rw [targetY_def, mul_div_cancel₀ _ (mul_ne_zero hq hd)]
    _ = (r₂ - a + p) * ((r₂ + a) * (r₁ + r₂ - 2 * a) -
          targetX p a r₁ r₂ * (r₁ + r₂ - 2 * a)) := by
          rw [targetX_def, div_mul_cancel₀ _ hd]
          ring
    _ = _ := by ring

/-- Cross-multiplied abscissa identity satisfied by `targetX`. -/
theorem targetX_targetY_eq3 {p a r₁ r₂ : ℝ} (hd : r₁ + r₂ - 2 * a ≠ 0) :
    (r₁ - a - p) * (r₁ + a + targetX p a r₁ r₂) =
      (r₂ - a + p) * (r₂ + a - targetX p a r₁ r₂) := by
  apply mul_right_cancel₀ hd
  calc
    (r₁ - a - p) * (r₁ + a + targetX p a r₁ r₂) * (r₁ + r₂ - 2 * a)
      = (r₁ - a - p) * ((r₁ + a) * (r₁ + r₂ - 2 * a) +
          targetX p a r₁ r₂ * (r₁ + r₂ - 2 * a)) := by ring
    _ = (r₂ - a + p) * ((r₂ + a) * (r₁ + r₂ - 2 * a) -
          targetX p a r₁ r₂ * (r₁ + r₂ - 2 * a)) := by
          rw [targetX_def, div_mul_cancel₀ _ hd]
          ring
    _ = _ := by ring

/-- Collinearity determinant vanishing for `(targetX, targetY)`, `ptA`, and `M(tangentHalfU)`. -/
theorem det_collinearMatrix_ptA_target {p q a r₁ r₂ : ℝ} (hq : q ≠ 0)
    (hd : r₁ + r₂ - 2 * a ≠ 0) :
    (collinearMatrix (WithLp.toLp 2 ![targetX p a r₁ r₂, targetY p q a r₁ r₂]) (ptA a r₁)
      (paramCircleLeft a r₁ (tangentHalfU p q a r₁))).det = 0 := by
  rw [det_collinearMatrix_ptA_paramCircleLeft, tangentHalfU_def]
  have h1 := targetX_targetY_eq1 (p := p) (q := q) (a := a) (r₁ := r₁) (r₂ := r₂) hq hd
  have hlin :
      targetY p q a r₁ r₂ - ((r₁ - a - p) / q) * targetX p a r₁ r₂ -
        ((r₁ - a - p) / q) * a - ((r₁ - a - p) / q) * r₁ = 0 := by
    field_simp [hq]
    linarith
  rw [hlin, mul_zero]

/-- Collinearity determinant vanishing for `(targetX, targetY)`, `ptD`, and `N(tangentHalfV)`
when `r₂ - a + p ≠ 0`. -/
theorem det_collinearMatrix_ptD_target {p q a r₁ r₂ : ℝ} (hq : q ≠ 0)
    (hd : r₁ + r₂ - 2 * a ≠ 0) (hpB : r₂ - a + p ≠ 0) :
    (collinearMatrix (WithLp.toLp 2 ![targetX p a r₁ r₂, targetY p q a r₁ r₂]) (ptD a r₂)
      (paramCircleRight a r₂ (tangentHalfV p q a r₂))).det = 0 := by
  rw [det_collinearMatrix_ptD_paramCircleRight, tangentHalfV_def]
  have h2 := targetX_targetY_eq2 (p := p) (q := q) (a := a) (r₁ := r₁) (r₂ := r₂) hq hd
  have hlin :
      -(q / (r₂ - a + p)) * targetY p q a r₁ r₂ - targetX p a r₁ r₂ + a + r₂ = 0 := by
    field_simp [hpB]
    linarith
  rw [hlin, mul_zero]

end Imo1995Generalisation
