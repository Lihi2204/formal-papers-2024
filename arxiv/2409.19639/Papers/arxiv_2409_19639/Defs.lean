module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SurfaceEmbedding.PlanarTriangulationDual
public import PaperLib.Geometry.Euclidean.SphericalFanHolonomy
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import TauCeti.Geometry.Polygon.Simple

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Immersions, Embeddings, and Livine–Bonzom Ising Weights

This module formalizes the geometric definitions and foundational structural properties of
three-dimensional triangulated graph immersions, embeddings, and Livine–Bonzom dual Ising weights
for `arXiv:2409.19639` (*Zeros of Planar Ising Models via Flat SU(2) Connections* by Marcin Lis)
under standard Lean axioms:

1. **Open triangles, planes, acute triangles, and circumcenters**: `openTriangle3D`,
   `IsAcuteTriangle3D`, `circumcenter3D`, and triangulation corner/face helpers `triVert`,
   `oppositeVertex`, `faceTriangle`, and `facePlane`.
2. **Oriented immersions and basis-orientation equivalence**: `IsOrientedImmersion`, cyclic
   invariance of face normals and boundary determinants, and
   `isOrientedImmersion_iff_basis_orientation` proving equivalence with the two-bullet
   adjacent-basis orientation rule plus clockwise convention.
3. **Non-folding immersions and open-triangle-disjoint embeddings**: `IsNonFoldingImmersion`,
   `IsOpenTriangleDisjointEmbedding`, and `IsOpenTriangleDisjointEmbedding.isNonFoldingImmersion`.
4. **Reversed vertex-link spherical fans and hemisphere-link embeddings**: `vertexLinkRevDart`,
   `vertexFan`, exact face-normal and dihedral-angle alignment with `EuclideanGeometry.fanNormal`
   and `EuclideanGeometry.fanDihedral`, and `IsHemisphereLinkEmbedding`.
5. **Dihedral angles, opposite face angles, Livine–Bonzom weights, and framed immersions**:
   `dualDartAxisVec`, `dihedralAngle`, `oppositeFaceAngle`, `livineBonzomDartWeight`,
   `livineBonzomWeight`, coplanar positivity, and `IsFramedImmersion`.

## Source correspondence

* `3d.tex`, lines 127–177: triangulations, oriented immersions,
  open face triangles, acute circumcenters, open-triangle-disjoint embeddings, dihedral and
  opposite face angles, and Livine–Bonzom weights.
* `3d.tex`, lines 515–517: framed immersions.
-/

public section

universe u w

namespace Papers.arxiv_2409_19639

open Matrix Real SimpleGraph

/-! ### 1. Open 3D triangles, planes, acute triangles, and circumcenters -/

/-- The open filled triangle in `ℝ³` with vertices `p₁, p₂, p₃`, consisting of strict convex
combinations `a₁ • p₁ + a₂ • p₂ + a₃ • p₃` with `a₁, a₂, a₃ > 0` and `a₁ + a₂ + a₃ = 1`. -/
def openTriangle3D (p₁ p₂ p₃ : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {q | ∃ a₁ a₂ a₃ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ a₁ + a₂ + a₃ = 1 ∧
    q = a₁ • p₁ + a₂ • p₂ + a₃ • p₃}

theorem openTriangle3D_def (p₁ p₂ p₃ : Fin 3 → ℝ) :
    openTriangle3D p₁ p₂ p₃ = {q | ∃ a₁ a₂ a₃ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
      a₁ + a₂ + a₃ = 1 ∧ q = a₁ • p₁ + a₂ • p₂ + a₃ • p₃} := by rfl

@[simp, grind =]
theorem mem_openTriangle3D_iff {p₁ p₂ p₃ q : Fin 3 → ℝ} :
    q ∈ openTriangle3D p₁ p₂ p₃ ↔ ∃ a₁ a₂ a₃ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
      a₁ + a₂ + a₃ = 1 ∧ q = a₁ • p₁ + a₂ • p₂ + a₃ • p₃ := by rfl

/-- `openTriangle3D` is invariant under arbitrary permutations of its three vertices. -/
theorem openTriangle3D_perm (σ : Equiv.Perm (Fin 3)) (p : Fin 3 → Fin 3 → ℝ) :
    openTriangle3D (p (σ 0)) (p (σ 1)) (p (σ 2)) = openTriangle3D (p 0) (p 1) (p 2) := by
  have haux : ∀ (τ : Equiv.Perm (Fin 3)) (g : Fin 3 → Fin 3 → ℝ),
      openTriangle3D (g (τ 0)) (g (τ 1)) (g (τ 2)) ⊆ openTriangle3D (g 0) (g 1) (g 2) := by
    rintro τ g q ⟨a₀, a₁, a₂, h0, h1, h2, hsum, rfl⟩
    let a : Fin 3 → ℝ := ![a₀, a₁, a₂]
    have ha : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> assumption
    refine ⟨a (τ.symm 0), a (τ.symm 1), a (τ.symm 2), ha _, ha _, ha _, ?_, ?_⟩
    · have hs : ∑ i : Fin 3, a (τ.symm i) = ∑ i : Fin 3, a i := Equiv.sum_comp τ.symm a
      simp only [Fin.sum_univ_three] at hs; have : a 0 + a 1 + a 2 = a₀ + a₁ + a₂ := rfl; linarith
    · have hv : ∑ i : Fin 3, a i • g (τ i) = ∑ j : Fin 3, a (τ.symm j) • g j :=
        (Finset.sum_congr rfl fun i _ ↦ by simp).trans
          (Equiv.sum_comp τ fun j ↦ a (τ.symm j) • g j)
      simpa [Fin.sum_univ_three, a, add_assoc] using hv
  exact Set.Subset.antisymm (haux σ p) (by simpa using haux σ.symm (fun i ↦ p (σ i)))

theorem openTriangle3D_comm₁₂ (p₁ p₂ p₃ : Fin 3 → ℝ) :
    openTriangle3D p₂ p₁ p₃ = openTriangle3D p₁ p₂ p₃ := by
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  simpa [h2] using openTriangle3D_perm (Equiv.swap (0 : Fin 3) 1) ![p₁, p₂, p₃]

theorem openTriangle3D_comm₂₃ (p₁ p₂ p₃ : Fin 3 → ℝ) :
    openTriangle3D p₁ p₃ p₂ = openTriangle3D p₁ p₂ p₃ := by
  have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  simpa [h0] using openTriangle3D_perm (Equiv.swap (1 : Fin 3) 2) ![p₁, p₂, p₃]

theorem openTriangle3D_rotate (p₁ p₂ p₃ : Fin 3 → ℝ) :
    openTriangle3D p₂ p₃ p₁ = openTriangle3D p₁ p₂ p₃ := by
  simpa [finRotate_apply] using openTriangle3D_perm (finRotate 3) ![p₁, p₂, p₃]

/-- The centroid `(1 / 3) • p₁ + (1 / 3) • p₂ + (1 / 3) • p₃` lies in `openTriangle3D p₁ p₂ p₃`. -/
theorem centroid_mem_openTriangle3D (p₁ p₂ p₃ : Fin 3 → ℝ) :
    (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂ + (1 / 3 : ℝ) • p₃ ∈ openTriangle3D p₁ p₂ p₃ :=
  mem_openTriangle3D_iff.mpr
    ⟨1 / 3, 1 / 3, 1 / 3, by positivity, by positivity, by positivity, by norm_num, rfl⟩

theorem openTriangle3D_nonempty (p₁ p₂ p₃ : Fin 3 → ℝ) : (openTriangle3D p₁ p₂ p₃).Nonempty :=
  ⟨_, centroid_mem_openTriangle3D p₁ p₂ p₃⟩

/-- Every point of `openTriangle3D p₁ p₂ p₃` lies in `affineSpan ℝ {p₁, p₂, p₃}`. -/
theorem openTriangle3D_subset_affineSpan (p₁ p₂ p₃ : Fin 3 → ℝ) :
    openTriangle3D p₁ p₂ p₃ ⊆
      (affineSpan ℝ ({p₁, p₂, p₃} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
  rintro q ⟨a₁, a₂, a₃, -, -, -, hsum, rfl⟩
  have h1 : p₁ ∈ affineSpan ℝ ({p₁, p₂, p₃} : Set (Fin 3 → ℝ)) := subset_affineSpan ℝ _ (by simp)
  have h21 := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h1 (p₁ := p₂)
  have h31 := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h1 (p₁ := p₃)
  have hmem := AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.add_mem _ (Submodule.smul_mem _ a₂ h21) (Submodule.smul_mem _ a₃ h31)) h1
  have ha₁ : a₁ = 1 - a₂ - a₃ := by linarith
  have heq : (a₂ • (p₂ -ᵥ p₁) + a₃ • (p₃ -ᵥ p₁)) +ᵥ p₁ = a₁ • p₁ + a₂ • p₂ + a₃ • p₃ := by
    ext i; simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, ha₁]; ring
  exact heq ▸ hmem

/-- Three points `p₁, p₂, p₃ ∈ ℝ³` form an *acute triangle* if the interior dot products at all
three vertices are strictly positive. -/
def IsAcuteTriangle3D (p₁ p₂ p₃ : Fin 3 → ℝ) : Prop :=
  0 < (p₂ - p₁) ⬝ᵥ (p₃ - p₁) ∧ 0 < (p₃ - p₂) ⬝ᵥ (p₁ - p₂) ∧ 0 < (p₁ - p₃) ⬝ᵥ (p₂ - p₃)

theorem isAcuteTriangle3D_def (p₁ p₂ p₃ : Fin 3 → ℝ) :
    IsAcuteTriangle3D p₁ p₂ p₃ = (0 < (p₂ - p₁) ⬝ᵥ (p₃ - p₁) ∧
      0 < (p₃ - p₂) ⬝ᵥ (p₁ - p₂) ∧ 0 < (p₁ - p₃) ⬝ᵥ (p₂ - p₃)) := by rfl

@[simp, grind =]
theorem isAcuteTriangle3D_iff {p₁ p₂ p₃ : Fin 3 → ℝ} :
    IsAcuteTriangle3D p₁ p₂ p₃ ↔ 0 < (p₂ - p₁) ⬝ᵥ (p₃ - p₁) ∧
      0 < (p₃ - p₂) ⬝ᵥ (p₁ - p₂) ∧ 0 < (p₁ - p₃) ⬝ᵥ (p₂ - p₃) := by rfl

theorem isAcuteTriangle3D_rotate (p₁ p₂ p₃ : Fin 3 → ℝ) :
    IsAcuteTriangle3D p₂ p₃ p₁ ↔ IsAcuteTriangle3D p₁ p₂ p₃ := by
  simp only [isAcuteTriangle3D_iff]; tauto

/-- Barycentric formula for the circumcenter of a 3D triangle `(p₁, p₂, p₃)` in `ℝ³`. -/
noncomputable def circumcenter3D (p₁ p₂ p₃ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s₁ := ((p₂ - p₃) ⬝ᵥ (p₂ - p₃)) * ((p₂ - p₁) ⬝ᵥ (p₃ - p₁))
  let s₂ := ((p₃ - p₁) ⬝ᵥ (p₃ - p₁)) * ((p₃ - p₂) ⬝ᵥ (p₁ - p₂))
  let s₃ := ((p₁ - p₂) ⬝ᵥ (p₁ - p₂)) * ((p₁ - p₃) ⬝ᵥ (p₂ - p₃))
  let S := s₁ + s₂ + s₃
  (s₁ / S) • p₁ + (s₂ / S) • p₂ + (s₃ / S) • p₃

theorem circumcenter3D_def (p₁ p₂ p₃ : Fin 3 → ℝ) :
    circumcenter3D p₁ p₂ p₃ =
      let s₁ := ((p₂ - p₃) ⬝ᵥ (p₂ - p₃)) * ((p₂ - p₁) ⬝ᵥ (p₃ - p₁))
      let s₂ := ((p₃ - p₁) ⬝ᵥ (p₃ - p₁)) * ((p₃ - p₂) ⬝ᵥ (p₁ - p₂))
      let s₃ := ((p₁ - p₂) ⬝ᵥ (p₁ - p₂)) * ((p₁ - p₃) ⬝ᵥ (p₂ - p₃))
      let S := s₁ + s₂ + s₃
      (s₁ / S) • p₁ + (s₂ / S) • p₂ + (s₃ / S) • p₃ := by rfl

private theorem dot_self_pos_of_ne_zero {w : Fin 3 → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  have hnn : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  refine lt_of_le_of_ne hnn fun h ↦ hw ?_
  have hs : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using h.symm
  ext i; fin_cases i <;> [change w 0 = 0; change w 1 = 0; change w 2 = 0] <;>
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

private theorem circumcenter3D_denom_eq (p₁ p₂ p₃ : Fin 3 → ℝ) :
    ((p₂ - p₃) ⬝ᵥ (p₂ - p₃)) * ((p₂ - p₁) ⬝ᵥ (p₃ - p₁)) +
      ((p₃ - p₁) ⬝ᵥ (p₃ - p₁)) * ((p₃ - p₂) ⬝ᵥ (p₁ - p₂)) +
      ((p₁ - p₂) ⬝ᵥ (p₁ - p₂)) * ((p₁ - p₃) ⬝ᵥ (p₂ - p₃)) =
      2 * (((p₂ - p₁) ⨯₃ (p₃ - p₁)) ⬝ᵥ ((p₂ - p₁) ⨯₃ (p₃ - p₁))) := by
  rw [cross_dot_cross]; simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring

/-- For an acute non-collinear triangle `(p₁, p₂, p₃)`, `circumcenter3D p₁ p₂ p₃` lies strictly
inside `openTriangle3D p₁ p₂ p₃`. -/
theorem circumcenter3D_mem_openTriangle3D {p₁ p₂ p₃ : Fin 3 → ℝ}
    (hnc : (p₂ - p₁) ⨯₃ (p₃ - p₁) ≠ 0) (hacute : IsAcuteTriangle3D p₁ p₂ p₃) :
    circumcenter3D p₁ p₂ p₃ ∈ openTriangle3D p₁ p₂ p₃ := by
  obtain ⟨hd₁, hd₂, hd₃⟩ := isAcuteTriangle3D_iff.mp hacute
  have h23 : p₂ - p₃ ≠ 0 := fun h ↦ hnc (by rw [sub_eq_zero.mp h, cross_self])
  have h31 : p₃ - p₁ ≠ 0 := fun h ↦ hnc (by rw [h, map_zero])
  have h12 : p₁ - p₂ ≠ 0 := fun h ↦
    hnc (by rw [← cross_anticomm, sub_eq_zero.mp h, sub_self, map_zero, neg_zero])
  have hs₁ := mul_pos (dot_self_pos_of_ne_zero h23) hd₁
  have hs₂ := mul_pos (dot_self_pos_of_ne_zero h31) hd₂
  have hs₃ := mul_pos (dot_self_pos_of_ne_zero h12) hd₃
  set S := ((p₂ - p₃) ⬝ᵥ (p₂ - p₃)) * ((p₂ - p₁) ⬝ᵥ (p₃ - p₁)) +
    ((p₃ - p₁) ⬝ᵥ (p₃ - p₁)) * ((p₃ - p₂) ⬝ᵥ (p₁ - p₂)) +
    ((p₁ - p₂) ⬝ᵥ (p₁ - p₂)) * ((p₁ - p₃) ⬝ᵥ (p₂ - p₃))
  have hS : 0 < S := by linarith
  exact mem_openTriangle3D_iff.mpr ⟨_, _, _, div_pos hs₁ hS, div_pos hs₂ hS, div_pos hs₃ hS,
    by rw [← add_div, ← add_div, div_self hS.ne'], by rw [circumcenter3D_def]⟩

/-- For any non-collinear triple `(p₁, p₂, p₃)`, `circumcenter3D p₁ p₂ p₃` lies in
`affineSpan ℝ {p₁, p₂, p₃}` and is equidistant in Euclidean squared norm from `p₁`, `p₂`, `p₃`. -/
theorem circumcenter3D_equidistant_and_mem_affineSpan {p₁ p₂ p₃ : Fin 3 → ℝ}
    (hnc : (p₂ - p₁) ⨯₃ (p₃ - p₁) ≠ 0) :
    let c := circumcenter3D p₁ p₂ p₃
    c ∈ affineSpan ℝ ({p₁, p₂, p₃} : Set (Fin 3 → ℝ)) ∧
      (c - p₁) ⬝ᵥ (c - p₁) = (c - p₂) ⬝ᵥ (c - p₂) ∧
      (c - p₁) ⬝ᵥ (c - p₁) = (c - p₃) ⬝ᵥ (c - p₃) := by
  intro c
  set s₁ := ((p₂ - p₃) ⬝ᵥ (p₂ - p₃)) * ((p₂ - p₁) ⬝ᵥ (p₃ - p₁))
  set s₂ := ((p₃ - p₁) ⬝ᵥ (p₃ - p₁)) * ((p₃ - p₂) ⬝ᵥ (p₁ - p₂))
  set s₃ := ((p₁ - p₂) ⬝ᵥ (p₁ - p₂)) * ((p₁ - p₃) ⬝ᵥ (p₂ - p₃))
  set S := s₁ + s₂ + s₃
  have hS_ne : S ≠ 0 := (by
    rw [show S = _ from circumcenter3D_denom_eq p₁ p₂ p₃]
    exact mul_pos two_pos (dot_self_pos_of_ne_zero hnc) : 0 < S).ne'
  have hsum : s₁ / S + s₂ / S + s₃ / S = 1 := by rw [← add_div, ← add_div, div_self hS_ne]
  have hc_sub : c - p₁ = (s₂ / S) • (p₂ - p₁) + (s₃ / S) • (p₃ - p₁) := by
    have ha₁ : s₁ / S = 1 - s₂ / S - s₃ / S := by linarith
    ext i; simp only [c, circumcenter3D_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    change (s₁ / S) * p₁ i + (s₂ / S) * p₂ i + (s₃ / S) * p₃ i - p₁ i =
      (s₂ / S) * (p₂ i - p₁ i) + (s₃ / S) * (p₃ i - p₁ i); rw [ha₁]; ring
  have hsq_eq : ∀ u w : Fin 3 → ℝ, 2 * (u ⬝ᵥ w) = w ⬝ᵥ w → u ⬝ᵥ u = (u - w) ⬝ᵥ (u - w) :=
    fun u w h2 ↦ by
      have : (u - w) ⬝ᵥ (u - w) = u ⬝ᵥ u - 2 * (u ⬝ᵥ w) + w ⬝ᵥ w := by
        simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring
      linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : p₁ ∈ affineSpan ℝ ({p₁, p₂, p₃} : Set (Fin 3 → ℝ)) := subset_affineSpan ℝ _ (by simp)
    have h21 := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h1 (p₁ := p₂)
    have h31 := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h1 (p₁ := p₃)
    have hmem := AffineSubspace.vadd_mem_of_mem_direction (Submodule.add_mem _
      (Submodule.smul_mem _ (s₂ / S) h21) (Submodule.smul_mem _ (s₃ / S) h31)) h1
    exact (by ext i; have hi := congrFun hc_sub i
              simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith :
      ((s₂ / S) • (p₂ -ᵥ p₁) + (s₃ / S) • (p₃ -ᵥ p₁)) +ᵥ p₁ = c) ▸ hmem
  · set A := p₂ - p₁; set B := p₃ - p₁
    have h2A : 2 * ((c - p₁) ⬝ᵥ A) = A ⬝ᵥ A := by
      rw [hc_sub, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have hId : S * (A ⬝ᵥ A) = 2 * (s₂ * (A ⬝ᵥ A) + s₃ * (B ⬝ᵥ A)) := by
        simp only [S, s₁, s₂, s₃, A, B, dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring
      field_simp [hS_ne]; exact hId.symm
    exact (congrArg (fun z ↦ z ⬝ᵥ z) (by ext i; simp [A] : c - p₂ = (c - p₁) - A)).symm ▸
      hsq_eq (c - p₁) A h2A
  · set A := p₂ - p₁; set B := p₃ - p₁
    have h2B : 2 * ((c - p₁) ⬝ᵥ B) = B ⬝ᵥ B := by
      rw [hc_sub, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have hId : S * (B ⬝ᵥ B) = 2 * (s₂ * (A ⬝ᵥ B) + s₃ * (B ⬝ᵥ B)) := by
        simp only [S, s₁, s₂, s₃, A, B, dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring
      field_simp [hS_ne]; exact hId.symm
    exact (congrArg (fun z ↦ z ⬝ᵥ z) (by ext i; simp [B] : c - p₃ = (c - p₁) - B)).symm ▸
      hsq_eq (c - p₁) B h2B

section TriangulationHelpers

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- The `i`-th boundary vertex (`i : Fin 3`) of a triangular face `u : Φ.Face`. -/
def triVert (htri : Φ.IsTriangulation) (u : Φ.Face) (i : Fin 3) : V :=
  Φ.faceVertex u (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm i)

theorem triVert_def (htri : Φ.IsTriangulation) (u : Φ.Face) (i : Fin 3) :
    triVert Φ htri u i =
      Φ.faceVertex u (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm i) := by rfl

theorem side_cast_fst (htri : Φ.IsTriangulation) (u : Φ.Face) (i : Fin 3) :
    (Φ.side u (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm i)).fst =
      triVert Φ htri u i := by rw [triVert_def, Φ.faceVertex_def]

theorem side_cast_snd (htri : Φ.IsTriangulation) (u : Φ.Face) (i : Fin 3) :
    (Φ.side u (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm i)).snd =
      triVert Φ htri u (finRotate 3 i) := by
  rw [Φ.tgt_side, triVert_def, Φ.faceVertex_def]
  have haux : ∀ (m : ℕ) (hm : m = 3) (k : Fin 3),
      finRotate m (Fin.cast hm.symm k) = Fin.cast hm.symm (finRotate 3 k) := by
    rintro _ rfl k; fin_cases k <;> decide
  rw [haux _ ((Φ.isTriangulation_iff.mp htri).2 u) i]

theorem triVert_injective (htri : Φ.IsTriangulation) (u : Φ.Face) :
    Function.Injective (triVert Φ htri u) := fun _ _ h ↦
  (Fin.cast_injective _) (((Φ.isStrong_iff.mp (Φ.isTriangulation_iff.mp htri).1) u).2 h)

theorem faceVertices_eq_triVert_set (htri : Φ.IsTriangulation) (u : Φ.Face) :
    Φ.faceVertices u = {triVert Φ htri u 0, triVert Φ htri u 1, triVert Φ htri u 2} := by
  have hs3 : Φ.sides u = 3 := (Φ.isTriangulation_iff.mp htri).2 u
  ext v; rw [Φ.mem_faceVertices_iff]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨j, rfl⟩
    rw [show j = Fin.cast hs3.symm (Fin.cast hs3 j) from Fin.ext rfl, ← triVert_def Φ htri]
    generalize Fin.cast hs3 j = i; fin_cases i <;> simp
  · rcases h with rfl | rfl | rfl <;> exact ⟨_, by rw [triVert_def]⟩

/-- The third vertex of the triangular face `Φ.faceOfDart ho d` opposite the boundary dart `d`. -/
noncomputable def oppositeVertex (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (d : G.Dart) : V :=
  triVert Φ htri (Φ.faceOfDart ho d) (finRotate 3 (finRotate 3
    (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 (Φ.faceOfDart ho d)) (Φ.cornerOfDart ho d).2)))

theorem oppositeVertex_def (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (d : G.Dart) :
    oppositeVertex Φ htri ho d = triVert Φ htri (Φ.faceOfDart ho d) (finRotate 3 (finRotate 3
      (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 (Φ.faceOfDart ho d))
        (Φ.cornerOfDart ho d).2))) := by rfl

/-- Expresses `(d.fst, d.snd, oppositeVertex Φ htri ho d)` as the cyclic `triVert` triple of
`Φ.faceOfDart ho d` starting at the corner index of `d`. -/
theorem dart_vertices_eq_triVert (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (d : G.Dart) :
    let i : Fin 3 :=
      Fin.cast ((Φ.isTriangulation_iff.mp htri).2 (Φ.faceOfDart ho d)) (Φ.cornerOfDart ho d).2
    d.fst = triVert Φ htri (Φ.faceOfDart ho d) i ∧
      d.snd = triVert Φ htri (Φ.faceOfDart ho d) (finRotate 3 i) ∧
      oppositeVertex Φ htri ho d =
        triVert Φ htri (Φ.faceOfDart ho d) (finRotate 3 (finRotate 3 i)) := by
  intro i
  have hside := Φ.side_cornerOfDart ho d
  have hcast : (Φ.cornerOfDart ho d).2 =
      Fin.cast ((Φ.isTriangulation_iff.mp htri).2 (Φ.faceOfDart ho d)).symm i := Fin.ext rfl
  exact ⟨by rw [← side_cast_fst Φ htri (Φ.faceOfDart ho d) i, ← hcast, hside],
    by rw [← side_cast_snd Φ htri (Φ.faceOfDart ho d) i, ← hcast, hside],
    by rw [oppositeVertex_def]⟩

@[simp, grind =]
theorem oppositeVertex_side_cast (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (u : Φ.Face) (i : Fin 3) :
    oppositeVertex Φ htri ho (Φ.side u (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm i)) =
      triVert Φ htri u (finRotate 3 (finRotate 3 i)) := by
  set j := Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm i
  rw [oppositeVertex_def, triVert_def, triVert_def]
  have haux : ∀ (c : Φ.toSurfaceModel.Corner), c = ⟨u, j⟩ →
      Φ.faceVertex c.1 (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 c.1).symm
        (finRotate 3 (finRotate 3 (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 c.1) c.2)))) =
      Φ.faceVertex u (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm
        (finRotate 3 (finRotate 3 i))) := by
    rintro _ rfl; exact congrArg (Φ.faceVertex u) (Fin.ext (by simp [j]))
  exact haux (Φ.cornerOfDart ho (Φ.side u j)) (Φ.cornerOfDart_side ho u j)

theorem oppositeVertex_ne_fst (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (d : G.Dart) : oppositeVertex Φ htri ho d ≠ d.fst := by
  obtain ⟨h1, -, h3⟩ := dart_vertices_eq_triVert Φ htri ho d
  rw [h1, h3]; intro heq; have hinj := triVert_injective Φ htri (Φ.faceOfDart ho d) heq
  generalize Fin.cast ((Φ.isTriangulation_iff.mp htri).2 (Φ.faceOfDart ho d))
    (Φ.cornerOfDart ho d).2 = i at hinj
  fin_cases i <;> revert hinj <;> decide

theorem oppositeVertex_ne_snd (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (d : G.Dart) : oppositeVertex Φ htri ho d ≠ d.snd := by
  obtain ⟨-, h2, h3⟩ := dart_vertices_eq_triVert Φ htri ho d
  rw [h2, h3]; intro heq; have hinj := triVert_injective Φ htri (Φ.faceOfDart ho d) heq
  generalize Fin.cast ((Φ.isTriangulation_iff.mp htri).2 (Φ.faceOfDart ho d))
    (Φ.cornerOfDart ho d).2 = i at hinj
  fin_cases i <;> revert hinj <;> decide

/-- The open filled 3D triangle `T^x_u` associated to a triangular face `u : Φ.Face`. -/
def faceTriangle (htri : Φ.IsTriangulation) (x : V → Fin 3 → ℝ) (u : Φ.Face) : Set (Fin 3 → ℝ) :=
  openTriangle3D (x (triVert Φ htri u 0)) (x (triVert Φ htri u 1)) (x (triVert Φ htri u 2))

theorem faceTriangle_def (htri : Φ.IsTriangulation) (x : V → Fin 3 → ℝ) (u : Φ.Face) :
    faceTriangle Φ htri x u = openTriangle3D (x (triVert Φ htri u 0)) (x (triVert Φ htri u 1))
      (x (triVert Φ htri u 2)) := by rfl

@[simp, grind =]
theorem mem_faceTriangle_iff {htri : Φ.IsTriangulation} {x : V → Fin 3 → ℝ} {u : Φ.Face}
    {q : Fin 3 → ℝ} :
    q ∈ faceTriangle Φ htri x u ↔ q ∈ openTriangle3D (x (triVert Φ htri u 0))
      (x (triVert Φ htri u 1)) (x (triVert Φ htri u 2)) := by rfl

theorem faceTriangle_faceOfDart (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (x : V → Fin 3 → ℝ) (d : G.Dart) :
    faceTriangle Φ htri x (Φ.faceOfDart ho d) =
      openTriangle3D (x d.fst) (x d.snd) (x (oppositeVertex Φ htri ho d)) := by
  obtain ⟨h1, h2, h3⟩ := dart_vertices_eq_triVert Φ htri ho d
  rw [h1, h2, h3, faceTriangle_def]
  generalize Fin.cast ((Φ.isTriangulation_iff.mp htri).2 (Φ.faceOfDart ho d))
    (Φ.cornerOfDart ho d).2 = i
  fin_cases i
  · rfl
  · exact (openTriangle3D_rotate _ _ _).symm
  · exact ((openTriangle3D_rotate _ _ _).trans (openTriangle3D_rotate _ _ _)).symm

/-- The affine span `p_u` of the three embedded corner vertices of a triangular face `u`. -/
def facePlane (htri : Φ.IsTriangulation) (x : V → Fin 3 → ℝ) (u : Φ.Face) :
    AffineSubspace ℝ (Fin 3 → ℝ) :=
  affineSpan ℝ {x (triVert Φ htri u 0), x (triVert Φ htri u 1), x (triVert Φ htri u 2)}

theorem facePlane_def (htri : Φ.IsTriangulation) (x : V → Fin 3 → ℝ) (u : Φ.Face) :
    facePlane Φ htri x u =
      affineSpan ℝ {x (triVert Φ htri u 0), x (triVert Φ htri u 1), x (triVert Φ htri u 2)} := by
  rfl

theorem faceTriangle_subset_facePlane (htri : Φ.IsTriangulation) (x : V → Fin 3 → ℝ)
    (u : Φ.Face) :
    faceTriangle Φ htri x u ⊆ (facePlane Φ htri x u : Set (Fin 3 → ℝ)) := by
  rw [faceTriangle_def, facePlane_def]; exact openTriangle3D_subset_affineSpan _ _ _

theorem facePlane_faceOfDart (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (x : V → Fin 3 → ℝ) (d : G.Dart) :
    facePlane Φ htri x (Φ.faceOfDart ho d) =
      affineSpan ℝ {x d.fst, x d.snd, x (oppositeVertex Φ htri ho d)} := by
  obtain ⟨h1, h2, h3⟩ := dart_vertices_eq_triVert Φ htri ho d
  rw [h1, h2, h3, facePlane_def]; congr 1
  have hrot : ∀ a b c : Fin 3 → ℝ, ({a, b, c} : Set _) = {b, c, a} := fun a b c ↦ by
    ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  generalize Fin.cast ((Φ.isTriangulation_iff.mp htri).2 (Φ.faceOfDart ho d))
    (Φ.cornerOfDart ho d).2 = i
  fin_cases i <;> [rfl; exact hrot _ _ _; exact (hrot _ _ _).trans (hrot _ _ _)]

end TriangulationHelpers

/-! ### 2. Oriented immersions and equivalence with basis-orientation rule -/

private theorem sub_cross_sub_rotate (p₀ p₁ p₂ : Fin 3 → ℝ) :
    (p₀ - p₁) ⨯₃ (p₂ - p₁) = (p₂ - p₀) ⨯₃ (p₁ - p₀) := by
  rw [cross_apply, cross_apply]; ext i; fin_cases i <;> simp <;> ring

private theorem sub_cross_sub_rotate_fwd (p₀ p₁ p₂ : Fin 3 → ℝ) :
    (p₂ - p₁) ⨯₃ (p₀ - p₁) = (p₁ - p₀) ⨯₃ (p₂ - p₀) := by
  rw [cross_apply, cross_apply]; ext i; fin_cases i <;> simp <;> ring

private theorem unitVecCrossNorm_rotate (p₀ p₁ p₂ : Fin 3 → ℝ) :
    EuclideanGeometry.unitVecCrossNorm (p₂ - p₁) (p₀ - p₁) =
      EuclideanGeometry.unitVecCrossNorm (p₁ - p₀) (p₂ - p₀) := by
  rw [EuclideanGeometry.unitVecCrossNorm_def, EuclideanGeometry.unitVecCrossNorm_def,
    sub_cross_sub_rotate]

private theorem det_of_eq_triple_product (u v w : Fin 3 → ℝ) :
    (Matrix.of ![u, v, w]).det = u ⬝ᵥ (v ⨯₃ w) :=
  (triple_product_eq_det u v w).symm

private theorem det_sub_rotate (p₀ p₁ p₂ w : Fin 3 → ℝ) :
    (Matrix.of ![p₂ - p₁, p₀ - p₁, w]).det = (Matrix.of ![p₁ - p₀, p₂ - p₀, w]).det := by
  rw [det_of_eq_triple_product, det_of_eq_triple_product,
    triple_product_permutation, triple_product_permutation,
    triple_product_permutation (p₁ - p₀), triple_product_permutation (p₂ - p₀),
    sub_cross_sub_rotate_fwd]

private theorem det_unitVecCrossNorm_eq_neg {u v : Fin 3 → ℝ} :
    (Matrix.of ![u, v, EuclideanGeometry.unitVecCrossNorm u v]).det =
      -√((v ⨯₃ u) ⬝ᵥ (v ⨯₃ u)) := by
  rw [det_of_eq_triple_product, triple_product_permutation, triple_product_permutation,
    EuclideanGeometry.unitVecCrossNorm_def, smul_dotProduct, ← cross_anticomm v u,
    dotProduct_neg, smul_eq_mul]
  by_cases h0 : (v ⨯₃ u) ⬝ᵥ (v ⨯₃ u) = 0
  · simp [h0]
  · have hnn : 0 ≤ (v ⨯₃ u) ⬝ᵥ (v ⨯₃ u) := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg ((v ⨯₃ u) 0), sq_nonneg ((v ⨯₃ u) 1), sq_nonneg ((v ⨯₃ u) 2)]
    have hpos : 0 < (v ⨯₃ u) ⬝ᵥ (v ⨯₃ u) := lt_of_le_of_ne hnn (Ne.symm h0)
    have hs : √((v ⨯₃ u) ⬝ᵥ (v ⨯₃ u)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    calc (√((v ⨯₃ u) ⬝ᵥ (v ⨯₃ u)))⁻¹ * -((v ⨯₃ u) ⬝ᵥ (v ⨯₃ u))
        = -((√((v ⨯₃ u) ⬝ᵥ (v ⨯₃ u)))⁻¹ * (√((v ⨯₃ u) ⬝ᵥ (v ⨯₃ u)) *
            √((v ⨯₃ u) ⬝ᵥ (v ⨯₃ u)))) := by rw [Real.mul_self_sqrt hpos.le]; ring
      _ = -√((v ⨯₃ u) ⬝ᵥ (v ⨯₃ u)) := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private theorem det_unitVecCrossNorm_neg {u v : Fin 3 → ℝ} (hnc : u ⨯₃ v ≠ 0) :
    (Matrix.of ![u, v, EuclideanGeometry.unitVecCrossNorm u v]).det < 0 := by
  rw [det_unitVecCrossNorm_eq_neg, Left.neg_neg_iff]
  exact Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero fun h ↦
    hnc (by rw [← cross_anticomm, h, neg_zero]))

private theorem unit_normal_eq_or_neg_unitVecCrossNorm {u v w : Fin 3 → ℝ}
    (hnc : u ⨯₃ v ≠ 0) (hw : w ⬝ᵥ w = 1) (huw : u ⬝ᵥ w = 0) (hvw : v ⬝ᵥ w = 0) :
    w = EuclideanGeometry.unitVecCrossNorm u v ∨
      w = -EuclideanGeometry.unitVecCrossNorm u v := by
  set n₀ := EuclideanGeometry.unitVecCrossNorm u v
  have hn₀ : n₀ ⬝ᵥ n₀ = 1 := EuclideanGeometry.dot_self_unitVecCrossNorm hnc
  have hun₀ : u ⬝ᵥ n₀ = 0 := EuclideanGeometry.dot_left_unitVecCrossNorm u v
  have hvn₀ : v ⬝ᵥ n₀ = 0 := EuclideanGeometry.dot_right_unitVecCrossNorm u v
  set c := w ⬝ᵥ n₀
  have hdiff : w - c • n₀ = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (det_unitVecCrossNorm_neg hnc).ne ?_
    ext i; fin_cases i
    · change u ⬝ᵥ (w - c • n₀) = 0; rw [dotProduct_sub, dotProduct_smul, huw, hun₀]; simp
    · change v ⬝ᵥ (w - c • n₀) = 0; rw [dotProduct_sub, dotProduct_smul, hvw, hvn₀]; simp
    · change n₀ ⬝ᵥ (w - c • n₀) = 0
      rw [dotProduct_sub, dotProduct_smul, dotProduct_comm n₀ w, hn₀, smul_eq_mul, mul_one,
        sub_self]
  have hw_eq : w = c • n₀ := sub_eq_zero.mp hdiff
  have hc2 : c ^ 2 = 1 := by
    have hdot := hw
    rw [hw_eq, smul_dotProduct, dotProduct_smul, hn₀, smul_eq_mul, smul_eq_mul] at hdot; nlinarith
  rcases sq_eq_one_iff.mp hc2 with hc | hc <;>
    [exact .inl (by rw [hw_eq, hc, one_smul]); exact .inr (by rw [hw_eq, hc, neg_one_smul])]

private theorem ne_neg_self_of_dot_self_eq_one {w : Fin 3 → ℝ} (hw : w ⬝ᵥ w = 1) : w ≠ -w :=
  fun hneg ↦ by
    have hdot : w ⬝ᵥ w = -(w ⬝ᵥ w) :=
      (by nth_rw 1 [hneg] : w ⬝ᵥ w = (-w) ⬝ᵥ w).trans (neg_dotProduct w w)
    linarith

section OrientedImmersion

variable {V : Type u} {G : SimpleGraph V}

/-- An *oriented immersion* `(x, n)` of a consistently oriented triangulated surface embedding `Φ`
maps vertices `x : V → ℝ³` and faces `n : Φ.Face → ℝ³` so that every triangular face is
non-collinear and `n (Φ.faceOfDart ho d)` is its clockwise unit normal
`unitVecCrossNorm (x d.snd - x d.fst) (x (oppositeVertex Φ htri ho d) - x d.fst)` when viewing the
oriented boundary against `n`. -/
def IsOrientedImmersion (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) : Prop :=
  ∀ d : G.Dart,
    (x d.snd - x d.fst) ⨯₃ (x (oppositeVertex Φ htri ho d) - x d.fst) ≠ 0 ∧
      n (Φ.faceOfDart ho d) = EuclideanGeometry.unitVecCrossNorm
        (x d.snd - x d.fst) (x (oppositeVertex Φ htri ho d) - x d.fst)

theorem isOrientedImmersion_def (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) :
    IsOrientedImmersion Φ htri ho x n =
      (∀ d : G.Dart,
        (x d.snd - x d.fst) ⨯₃ (x (oppositeVertex Φ htri ho d) - x d.fst) ≠ 0 ∧
          n (Φ.faceOfDart ho d) = EuclideanGeometry.unitVecCrossNorm
            (x d.snd - x d.fst) (x (oppositeVertex Φ htri ho d) - x d.fst)) := by rfl

theorem isOrientedImmersion_iff_dart {Φ : G.SurfaceEmbedding.{u, w}} {htri : Φ.IsTriangulation}
    {ho : Φ.IsConsistentOrientation} {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} :
    IsOrientedImmersion Φ htri ho x n ↔
      ∀ d : G.Dart,
        (x d.snd - x d.fst) ⨯₃ (x (oppositeVertex Φ htri ho d) - x d.fst) ≠ 0 ∧
          n (Φ.faceOfDart ho d) = EuclideanGeometry.unitVecCrossNorm
            (x d.snd - x d.fst) (x (oppositeVertex Φ htri ho d) - x d.fst) := by rfl

@[simp, grind =]
theorem isOrientedImmersion_iff {Φ : G.SurfaceEmbedding.{u, w}} {htri : Φ.IsTriangulation}
    {ho : Φ.IsConsistentOrientation} {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} :
    IsOrientedImmersion Φ htri ho x n ↔
      ∀ u : Φ.Face,
        (x (triVert Φ htri u 1) - x (triVert Φ htri u 0)) ⨯₃
            (x (triVert Φ htri u 2) - x (triVert Φ htri u 0)) ≠ 0 ∧
          n u = EuclideanGeometry.unitVecCrossNorm
            (x (triVert Φ htri u 1) - x (triVert Φ htri u 0))
            (x (triVert Φ htri u 2) - x (triVert Φ htri u 0)) := by
  rw [isOrientedImmersion_iff_dart]
  refine ⟨fun hd u ↦ ?_, fun hu d ↦ ?_⟩
  · set j := Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm 0
    have h0 := hd (Φ.side u j)
    rwa [Φ.faceOfDart_side ho u j, side_cast_fst Φ htri u 0, side_cast_snd Φ htri u 0,
      oppositeVertex_side_cast Φ htri ho u 0] at h0
  · obtain ⟨h1, h2, h3⟩ := dart_vertices_eq_triVert Φ htri ho d
    obtain ⟨hnc, hn⟩ := hu (Φ.faceOfDart ho d)
    rw [h1, h2, h3]
    generalize Fin.cast ((Φ.isTriangulation_iff.mp htri).2 (Φ.faceOfDart ho d))
      (Φ.cornerOfDart ho d).2 = i
    fin_cases i
    · exact ⟨hnc, hn⟩
    · exact ⟨by change (x (triVert Φ htri _ 2) - x (triVert Φ htri _ 1)) ⨯₃
          (x (triVert Φ htri _ 0) - x (triVert Φ htri _ 1)) ≠ 0
                rwa [sub_cross_sub_rotate_fwd],
        hn.trans (unitVecCrossNorm_rotate _ _ _).symm⟩
    · exact ⟨by change (x (triVert Φ htri _ 0) - x (triVert Φ htri _ 2)) ⨯₃
          (x (triVert Φ htri _ 1) - x (triVert Φ htri _ 2)) ≠ 0
                rwa [sub_cross_sub_rotate_fwd, sub_cross_sub_rotate_fwd],
        hn.trans ((unitVecCrossNorm_rotate _ _ _).trans (unitVecCrossNorm_rotate _ _ _)).symm⟩

namespace IsOrientedImmersion

variable {Φ : G.SurfaceEmbedding.{u, w}} {htri : Φ.IsTriangulation}
  {ho : Φ.IsConsistentOrientation} {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}

/-- Cyclic shift invariance of the non-collinearity condition on `triVert Φ htri u`. -/
theorem cross_triVert_ne_zero (h : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) (i : Fin 3) :
    (x (triVert Φ htri u (finRotate 3 i)) - x (triVert Φ htri u i)) ⨯₃
      (x (triVert Φ htri u (finRotate 3 (finRotate 3 i))) - x (triVert Φ htri u i)) ≠ 0 := by
  have h0 := (isOrientedImmersion_iff_dart.mp h
    (Φ.side u (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm i))).1
  rwa [side_cast_fst Φ htri u i, side_cast_snd Φ htri u i,
    oppositeVertex_side_cast Φ htri ho u i] at h0

/-- Cyclic shift invariance of the clockwise face normal formula on `triVert Φ htri u`. -/
theorem normal_eq_triVert (h : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) (i : Fin 3) :
    n u = EuclideanGeometry.unitVecCrossNorm
      (x (triVert Φ htri u (finRotate 3 i)) - x (triVert Φ htri u i))
      (x (triVert Φ htri u (finRotate 3 (finRotate 3 i))) - x (triVert Φ htri u i)) := by
  have h0 := (isOrientedImmersion_iff_dart.mp h
    (Φ.side u (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm i))).2
  rwa [Φ.faceOfDart_side ho u _, side_cast_fst Φ htri u i, side_cast_snd Φ htri u i,
    oppositeVertex_side_cast Φ htri ho u i] at h0

/-- For every primal dart `d`, the triangle `(x d.fst, x d.snd, x (oppositeVertex Φ htri ho d))`
is non-collinear. -/
theorem cross_dart_ne_zero (h : IsOrientedImmersion Φ htri ho x n) (d : G.Dart) :
    (x d.snd - x d.fst) ⨯₃ (x (oppositeVertex Φ htri ho d) - x d.fst) ≠ 0 :=
  (isOrientedImmersion_iff_dart.mp h d).1

/-- Under an oriented immersion, adjacent vertices of `G` have distinct images in `ℝ³`. -/
theorem dart_fst_ne_snd (h : IsOrientedImmersion Φ htri ho x n) (d : G.Dart) :
    x d.fst ≠ x d.snd :=
  fun heq ↦ h.cross_dart_ne_zero d (by rw [← cross_anticomm, heq, sub_self, map_zero, neg_zero])

/-- For every primal dart `d`, `n (Φ.faceOfDart ho d)` equals the clockwise unit cross normal of
`(x d.snd - x d.fst)` and `(x (oppositeVertex Φ htri ho d) - x d.fst)`. -/
theorem normal_faceOfDart (h : IsOrientedImmersion Φ htri ho x n) (d : G.Dart) :
    n (Φ.faceOfDart ho d) = EuclideanGeometry.unitVecCrossNorm
      (x d.snd - x d.fst) (x (oppositeVertex Φ htri ho d) - x d.fst) :=
  (isOrientedImmersion_iff_dart.mp h d).2

theorem dot_self_normal (h : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    n u ⬝ᵥ n u = 1 := by
  obtain ⟨hnc, hn⟩ := isOrientedImmersion_iff.mp h u
  rw [hn]; exact EuclideanGeometry.dot_self_unitVecCrossNorm hnc

theorem sub_triVert_dot_normal (h : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face)
    (i j : Fin 3) :
    (x (triVert Φ htri u i) - x (triVert Φ htri u j)) ⬝ᵥ n u = 0 := by
  have h10 : (x (triVert Φ htri u 1) - x (triVert Φ htri u 0)) ⬝ᵥ n u = 0 := by
    rw [(isOrientedImmersion_iff.mp h u).2]; exact EuclideanGeometry.dot_left_unitVecCrossNorm _ _
  have h20 : (x (triVert Φ htri u 2) - x (triVert Φ htri u 0)) ⬝ᵥ n u = 0 := by
    rw [(isOrientedImmersion_iff.mp h u).2]; exact EuclideanGeometry.dot_right_unitVecCrossNorm _ _
  have hi : (x (triVert Φ htri u i) - x (triVert Φ htri u 0)) ⬝ᵥ n u = 0 := by
    fin_cases i <;> [simp; exact h10; exact h20]
  have hj : (x (triVert Φ htri u j) - x (triVert Φ htri u 0)) ⬝ᵥ n u = 0 := by
    fin_cases j <;> [simp; exact h10; exact h20]
  rw [show x (triVert Φ htri u i) - x (triVert Φ htri u j) =
    (x (triVert Φ htri u i) - x (triVert Φ htri u 0)) -
      (x (triVert Φ htri u j) - x (triVert Φ htri u 0)) by abel, sub_dotProduct, hi, hj, sub_self]

theorem dart_sub_dot_normal_faceOfDart (h : IsOrientedImmersion Φ htri ho x n) (d : G.Dart) :
    (x d.fst - x d.snd) ⬝ᵥ n (Φ.faceOfDart ho d) = 0 := by
  obtain ⟨h1, h2, -⟩ := dart_vertices_eq_triVert Φ htri ho d
  rw [h1, h2]; exact h.sub_triVert_dot_normal _ _ _

theorem dart_sub_dot_normal_faceOfDart_symm (h : IsOrientedImmersion Φ htri ho x n) (d : G.Dart) :
    (x d.fst - x d.snd) ⬝ᵥ n (Φ.faceOfDart ho d.symm) = 0 := by
  rw [show x d.fst - x d.snd = -(x d.symm.fst - x d.symm.snd) from
    by change x d.fst - x d.snd = -(x d.snd - x d.fst); abel,
    neg_dotProduct, h.dart_sub_dot_normal_faceOfDart d.symm, neg_zero]

/-- Under an oriented immersion, a vector `w ∈ ℝ³` is parallel to `facePlane Φ htri x u`
(`w ∈ (facePlane Φ htri x u).direction`) if and only if `n u ⬝ᵥ w = 0`. -/
theorem mem_direction_facePlane_iff (h : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face)
    (w : Fin 3 → ℝ) :
    w ∈ (facePlane Φ htri x u).direction ↔ n u ⬝ᵥ w = 0 := by
  let p₀ := x (triVert Φ htri u 0); let p₁ := x (triVert Φ htri u 1)
  let p₂ := x (triVert Φ htri u 2); let S : Set (Fin 3 → ℝ) := {p₀, p₁, p₂}
  refine ⟨fun hw ↦ ?_, fun hnw ↦ ?_⟩
  · rw [facePlane_def, direction_affineSpan, vectorSpan_def] at hw
    let P_ker : Submodule ℝ (Fin 3 → ℝ) :=
      { carrier := {z | n u ⬝ᵥ z = 0}
        add_mem' := fun {y z} hy hz ↦ by
          change n u ⬝ᵥ (y + z) = 0; rw [dotProduct_add, hy, hz]; simp
        zero_mem' := by change n u ⬝ᵥ 0 = 0; simp
        smul_mem' := fun r {y} hy ↦ by
          change n u ⬝ᵥ (r • y) = 0; rw [dotProduct_smul, hy, smul_zero] }
    refine (Submodule.span_le (p := P_ker)).mpr ?_ hw
    rintro z ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    change n u ⬝ᵥ (a - b) = 0; rw [dotProduct_comm]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      exact h.sub_triVert_dot_normal u _ _
  · obtain ⟨hnc, hn⟩ := isOrientedImmersion_iff.mp h u
    let A := p₁ - p₀; let B := p₂ - p₀; let C := B ⨯₃ A
    have hC_pos : 0 < C ⬝ᵥ C := dot_self_pos_of_ne_zero fun h0 ↦
      hnc (by rw [← cross_anticomm, show B ⨯₃ A = 0 from h0, neg_zero])
    have hCw : C ⬝ᵥ w = 0 := by
      rw [hn, EuclideanGeometry.unitVecCrossNorm_def, smul_dotProduct, smul_eq_mul] at hnw
      exact (mul_eq_zero.mp hnw).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hC_pos).ne')
    have hId : (C ⬝ᵥ C) • w = ((B ⨯₃ w) ⬝ᵥ C) • A + ((w ⨯₃ A) ⬝ᵥ C) • B + (C ⬝ᵥ w) • C := by
      ext i; simp only [C, cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]; fin_cases i <;> simp <;> ring
    rw [hCw, zero_smul, add_zero] at hId
    have hw_eq : w = (((B ⨯₃ w) ⬝ᵥ C) / (C ⬝ᵥ C)) • A + (((w ⨯₃ A) ⬝ᵥ C) / (C ⬝ᵥ C)) • B := by
      have h1 := congrArg ((C ⬝ᵥ C)⁻¹ • ·) hId
      rw [smul_smul, inv_mul_cancel₀ hC_pos.ne', one_smul, smul_add, smul_smul, smul_smul] at h1
      simpa [div_eq_inv_mul, mul_comm] using h1
    rw [hw_eq, facePlane_def]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ S (by simp [S])) (subset_affineSpan ℝ S (by simp [S]))))
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ S (by simp [S])) (subset_affineSpan ℝ S (by simp [S]))))

/-- Under `IsOrientedImmersion`, for every primal dart `d`, the basis
`![x d.snd - x d.fst, x (oppositeVertex Φ htri ho d) - x d.fst, n (Φ.faceOfDart ho d)]` has
strictly negative determinant. -/
theorem det_dart_neg (h : IsOrientedImmersion Φ htri ho x n) (d : G.Dart) :
    (Matrix.of ![x d.snd - x d.fst, x (oppositeVertex Φ htri ho d) - x d.fst,
      n (Φ.faceOfDart ho d)]).det < 0 := by
  rw [h.normal_faceOfDart d]; exact det_unitVecCrossNorm_neg (h.cross_dart_ne_zero d)

/-- Across every boundary dart `d` separating `u = Φ.faceOfDart ho d` and
`u' = Φ.faceOfDart ho d.symm`, both adjacent bases have strictly negative determinant. -/
theorem det_dart_and_symm_neg (h : IsOrientedImmersion Φ htri ho x n) (d : G.Dart) :
    (Matrix.of ![x d.snd - x d.fst, x (oppositeVertex Φ htri ho d) - x d.fst,
        n (Φ.faceOfDart ho d)]).det < 0 ∧
      (Matrix.of ![x d.fst - x d.snd, x (oppositeVertex Φ htri ho d.symm) - x d.snd,
        n (Φ.faceOfDart ho d.symm)]).det < 0 :=
  ⟨h.det_dart_neg d, h.det_dart_neg d.symm⟩

theorem det_triVert_neg (h : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    (Matrix.of ![x (triVert Φ htri u 1) - x (triVert Φ htri u 0),
      x (triVert Φ htri u 2) - x (triVert Φ htri u 0), n u]).det < 0 := by
  obtain ⟨hnc, hn⟩ := isOrientedImmersion_iff.mp h u
  rw [hn]; exact det_unitVecCrossNorm_neg hnc

end IsOrientedImmersion

private theorem det_dart_eq_det_triVert {Φ : G.SurfaceEmbedding.{u, w}} (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (x : V → Fin 3 → ℝ) (w : Fin 3 → ℝ) (d : G.Dart) :
    (Matrix.of ![x d.snd - x d.fst, x (oppositeVertex Φ htri ho d) - x d.fst, w]).det =
      (Matrix.of ![x (triVert Φ htri (Φ.faceOfDart ho d) 1) -
          x (triVert Φ htri (Φ.faceOfDart ho d) 0),
        x (triVert Φ htri (Φ.faceOfDart ho d) 2) -
          x (triVert Φ htri (Φ.faceOfDart ho d) 0), w]).det := by
  obtain ⟨h1, h2, h3⟩ := dart_vertices_eq_triVert Φ htri ho d; rw [h1, h2, h3]
  generalize Fin.cast ((Φ.isTriangulation_iff.mp htri).2 (Φ.faceOfDart ho d))
    (Φ.cornerOfDart ho d).2 = i
  fin_cases i <;> [rfl; exact det_sub_rotate _ _ _ w;
    exact (det_sub_rotate _ _ _ w).trans (det_sub_rotate _ _ _ w)]

/-- **Global Orientation Dichotomy**: if `(x, n)` satisfies non-collinearity, unit face-plane
normality, and same-orientation across every primal edge, then on the connected dual graph
`Φ.dualGraph`, either `(x, n)` or `(x, -n)` is an `IsOrientedImmersion`. -/
theorem basis_orientation_dichotomy {Φ : G.SurfaceEmbedding.{u, w}} (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (hnc : ∀ u : Φ.Face,
      (x (triVert Φ htri u 1) - x (triVert Φ htri u 0)) ⨯₃
        (x (triVert Φ htri u 2) - x (triVert Φ htri u 0)) ≠ 0)
    (hunit : ∀ u : Φ.Face, n u ⬝ᵥ n u = 1 ∧
      (x (triVert Φ htri u 1) - x (triVert Φ htri u 0)) ⬝ᵥ n u = 0 ∧
      (x (triVert Φ htri u 2) - x (triVert Φ htri u 0)) ⬝ᵥ n u = 0)
    (hsame : ∀ d : G.Dart,
      0 < (Matrix.of ![x d.snd - x d.fst, x (oppositeVertex Φ htri ho d) - x d.fst,
            n (Φ.faceOfDart ho d)]).det *
          (Matrix.of ![x d.fst - x d.snd, x (oppositeVertex Φ htri ho d.symm) - x d.snd,
            n (Φ.faceOfDart ho d.symm)]).det) :
    IsOrientedImmersion Φ htri ho x n ∨ IsOrientedImmersion Φ htri ho x (-n) := by
  let n₀ : Φ.Face → Fin 3 → ℝ := fun u ↦ EuclideanGeometry.unitVecCrossNorm
    (x (triVert Φ htri u 1) - x (triVert Φ htri u 0))
    (x (triVert Φ htri u 2) - x (triVert Φ htri u 0))
  have hpm : ∀ u : Φ.Face, n u = n₀ u ∨ n u = -n₀ u := fun u ↦
    unit_normal_eq_or_neg_unitVecCrossNorm (hnc u) (hunit u).1 (hunit u).2.1 (hunit u).2.2
  have hdet_n₀ : ∀ u : Φ.Face,
      (Matrix.of ![x (triVert Φ htri u 1) - x (triVert Φ htri u 0),
        x (triVert Φ htri u 2) - x (triVert Φ htri u 0), n₀ u]).det < 0 :=
    fun u ↦ det_unitVecCrossNorm_neg (hnc u)
  have hdet_neg : ∀ (a b w : Fin 3 → ℝ),
      (Matrix.of ![a, b, -w]).det = -(Matrix.of ![a, b, w]).det := fun a b w ↦ by
    rw [det_of_eq_triple_product, det_of_eq_triple_product, LinearMap.map_neg, dotProduct_neg]
  have hn₀_ne_neg : ∀ u : Φ.Face, n₀ u ≠ -n₀ u := fun u ↦
    ne_neg_self_of_dot_self_eq_one (EuclideanGeometry.dot_self_unitVecCrossNorm (hnc u))
  have hadj_iff : ∀ {u u' : Φ.Face}, Φ.dualGraph.Adj u u' → (n u = n₀ u ↔ n u' = n₀ u') := by
    intro u u' hadj
    obtain ⟨-, d, rfl, rfl⟩ := (Φ.dualGraph_adj_iff_exists_dart ho).mp hadj
    have hprod := hsame d
    have hd1 := det_dart_eq_det_triVert htri ho x (n (Φ.faceOfDart ho d)) d
    have hd2 := det_dart_eq_det_triVert htri ho x (n (Φ.faceOfDart ho d.symm)) d.symm
    change (Matrix.of ![x d.fst - x d.snd, x (oppositeVertex Φ htri ho d.symm) - x d.snd,
      n (Φ.faceOfDart ho d.symm)]).det = _ at hd2
    rw [hd1, hd2] at hprod
    set u₁ := Φ.faceOfDart ho d; set u₂ := Φ.faceOfDart ho d.symm
    have h1_neg := hdet_n₀ u₁; have h2_neg := hdet_n₀ u₂
    rcases hpm u₁ with he1 | he1 <;> rcases hpm u₂ with he2 | he2
    · exact iff_of_true he1 he2
    · rw [he1, he2, hdet_neg] at hprod; exfalso; nlinarith
    · rw [he1, he2, hdet_neg] at hprod; exfalso; nlinarith
    · exact iff_of_false (fun h ↦ hn₀_ne_neg u₁ (h.symm.trans he1))
        (fun h ↦ hn₀_ne_neg u₂ (h.symm.trans he2))
  have hreach_iff :
      ∀ {u u' : Φ.Face}, Φ.dualGraph.Reachable u u' → (n u = n₀ u ↔ n u' = n₀ u') := by
    intro u u' ⟨p⟩; induction p with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (hadj_iff hadj).trans ih
  have hconn := Φ.dualGraph_connected
  obtain ⟨u₀⟩ := hconn.nonempty
  rcases hpm u₀ with hu₀ | hu₀
  · exact .inl (isOrientedImmersion_iff.mpr fun u ↦ ⟨hnc u, (hreach_iff (hconn u₀ u)).mp hu₀⟩)
  · refine .inr (isOrientedImmersion_iff.mpr fun u ↦ ⟨hnc u, ?_⟩)
    change -n u = n₀ u
    rcases hpm u with hu | hu
    · exact (hn₀_ne_neg u₀ (((hreach_iff (hconn u u₀)).mp hu).symm.trans hu₀)).elim
    · rw [hu, neg_neg]

/-- **Equivalence with the Two-Bullet Basis-Orientation Definition**: `(x, n)` is an
`IsOrientedImmersion` if and only if every face is non-collinear, `n u` is a unit normal to
`facePlane Φ htri x u`, adjacent faces share the same basis orientation across every primal edge,
and the clockwise determinant convention holds on some (equivalently every) face. -/
theorem isOrientedImmersion_iff_basis_orientation {Φ : G.SurfaceEmbedding.{u, w}}
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} :
    IsOrientedImmersion Φ htri ho x n ↔
      (∀ u : Φ.Face,
        (x (triVert Φ htri u 1) - x (triVert Φ htri u 0)) ⨯₃
          (x (triVert Φ htri u 2) - x (triVert Φ htri u 0)) ≠ 0) ∧
      (∀ u : Φ.Face, n u ⬝ᵥ n u = 1 ∧
        (x (triVert Φ htri u 1) - x (triVert Φ htri u 0)) ⬝ᵥ n u = 0 ∧
        (x (triVert Φ htri u 2) - x (triVert Φ htri u 0)) ⬝ᵥ n u = 0) ∧
      (∀ d : G.Dart,
        0 < (Matrix.of ![x d.snd - x d.fst, x (oppositeVertex Φ htri ho d) - x d.fst,
              n (Φ.faceOfDart ho d)]).det *
            (Matrix.of ![x d.fst - x d.snd, x (oppositeVertex Φ htri ho d.symm) - x d.snd,
              n (Φ.faceOfDart ho d.symm)]).det) ∧
      (∃ u₀ : Φ.Face,
        (Matrix.of ![x (triVert Φ htri u₀ 1) - x (triVert Φ htri u₀ 0),
          x (triVert Φ htri u₀ 2) - x (triVert Φ htri u₀ 0), n u₀]).det < 0) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨u₀⟩ := Φ.dualGraph_connected.nonempty
    exact ⟨fun u ↦ (isOrientedImmersion_iff.mp h u).1,
      fun u ↦ ⟨h.dot_self_normal u, h.sub_triVert_dot_normal u 1 0,
        h.sub_triVert_dot_normal u 2 0⟩,
      fun d ↦ mul_pos_of_neg_of_neg (h.det_dart_neg d) (h.det_dart_neg d.symm),
      ⟨u₀, h.det_triVert_neg u₀⟩⟩
  · rintro ⟨hnc, hunit, hsame, ⟨u₀, hdet₀⟩⟩
    refine (basis_orientation_dichotomy htri ho hnc hunit hsame).resolve_right fun hneg ↦ ?_
    have hneg₀ := hneg.det_triVert_neg u₀
    change (Matrix.of ![x (triVert Φ htri u₀ 1) - x (triVert Φ htri u₀ 0),
      x (triVert Φ htri u₀ 2) - x (triVert Φ htri u₀ 0), -n u₀]).det < 0 at hneg₀
    rw [det_of_eq_triple_product, LinearMap.map_neg, dotProduct_neg,
      ← det_of_eq_triple_product] at hneg₀
    linarith

end OrientedImmersion

/-! ### 3. Non-folding immersions and open-triangle-disjoint embeddings -/

section Embeddings

variable {V : Type u} {G : SimpleGraph V}

/-- An oriented immersion is *non-folding* if no two faces sharing a primal edge have opposite
normals (`n (faceOfDart d) ≠ -n (faceOfDart d.symm)`), i.e. no dihedral angle equals `π`. -/
def IsNonFoldingImmersion (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) : Prop :=
  IsOrientedImmersion Φ htri ho x n ∧
    ∀ d : G.Dart, n (Φ.faceOfDart ho d) ≠ -n (Φ.faceOfDart ho d.symm)

theorem isNonFoldingImmersion_def (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) :
    IsNonFoldingImmersion Φ htri ho x n = (IsOrientedImmersion Φ htri ho x n ∧
      ∀ d : G.Dart, n (Φ.faceOfDart ho d) ≠ -n (Φ.faceOfDart ho d.symm)) := by rfl

@[simp, grind =]
theorem isNonFoldingImmersion_iff {Φ : G.SurfaceEmbedding.{u, w}} {htri : Φ.IsTriangulation}
    {ho : Φ.IsConsistentOrientation} {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} :
    IsNonFoldingImmersion Φ htri ho x n ↔ IsOrientedImmersion Φ htri ho x n ∧
      ∀ d : G.Dart, n (Φ.faceOfDart ho d) ≠ -n (Φ.faceOfDart ho d.symm) := by rfl

theorem IsNonFoldingImmersion.isOrientedImmersion {Φ : G.SurfaceEmbedding.{u, w}}
    {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation}
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (h : IsNonFoldingImmersion Φ htri ho x n) : IsOrientedImmersion Φ htri ho x n :=
  (isNonFoldingImmersion_iff.mp h).1

/-- An *open-triangle-disjoint embedding* of `Φ` in `ℝ³` is an oriented immersion whose open face
triangles `faceTriangle Φ htri x u` are pairwise disjoint for distinct faces `u ≠ u'`. -/
def IsOpenTriangleDisjointEmbedding (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) : Prop :=
  IsOrientedImmersion Φ htri ho x n ∧
    ∀ u u' : Φ.Face, u ≠ u' → Disjoint (faceTriangle Φ htri x u) (faceTriangle Φ htri x u')

theorem isOpenTriangleDisjointEmbedding_def (Φ : G.SurfaceEmbedding.{u, w})
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) :
    IsOpenTriangleDisjointEmbedding Φ htri ho x n = (IsOrientedImmersion Φ htri ho x n ∧
      ∀ u u' : Φ.Face, u ≠ u' →
        Disjoint (faceTriangle Φ htri x u) (faceTriangle Φ htri x u')) := by rfl

@[simp, grind =]
theorem isOpenTriangleDisjointEmbedding_iff {Φ : G.SurfaceEmbedding.{u, w}}
    {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation}
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} :
    IsOpenTriangleDisjointEmbedding Φ htri ho x n ↔ IsOrientedImmersion Φ htri ho x n ∧
      ∀ u u' : Φ.Face, u ≠ u' →
        Disjoint (faceTriangle Φ htri x u) (faceTriangle Φ htri x u') := by rfl

theorem IsOpenTriangleDisjointEmbedding.isOrientedImmersion {Φ : G.SurfaceEmbedding.{u, w}}
    {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation}
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (h : IsOpenTriangleDisjointEmbedding Φ htri ho x n) : IsOrientedImmersion Φ htri ho x n :=
  (isOpenTriangleDisjointEmbedding_iff.mp h).1

/-- Every open-triangle-disjoint embedding is automatically a non-folding immersion: if two
adjacent faces had opposite normals across a shared edge, their open triangles would lie in the
same half-plane on the same side of that edge and therefore overlap. -/
theorem IsOpenTriangleDisjointEmbedding.isNonFoldingImmersion {Φ : G.SurfaceEmbedding.{u, w}}
    {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation}
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (h : IsOpenTriangleDisjointEmbedding Φ htri ho x n) :
    IsNonFoldingImmersion Φ htri ho x n := by
  obtain ⟨hori, hdisj⟩ := isOpenTriangleDisjointEmbedding_iff.mp h
  refine isNonFoldingImmersion_iff.mpr ⟨hori, fun d hfold ↦ ?_⟩
  have hne_face := Φ.faceOfDart_ne_faceOfDart_symm (Φ.isTriangulation_iff.mp htri).1 ho d
  let p₁ := x d.fst; let p₂ := x d.snd
  let p₃ := x (oppositeVertex Φ htri ho d); let p'₃ := x (oppositeVertex Φ htri ho d.symm)
  let A := p₂ - p₁; let B := p₃ - p₁; let B' := p'₃ - p₁
  have hnc₁ : A ⨯₃ B ≠ 0 := hori.cross_dart_ne_zero d
  have heq1 : x d.symm.snd - x d.symm.fst = -A := by change p₁ - p₂ = -(p₂ - p₁); abel
  have heq2 : x (oppositeVertex Φ htri ho d.symm) - x d.symm.fst = B' - A := by
    change p'₃ - p₂ = (p'₃ - p₁) - (p₂ - p₁); abel
  have hnc₂ : (-A) ⨯₃ (B' - A) ≠ 0 := heq1 ▸ heq2 ▸ hori.cross_dart_ne_zero d.symm
  have hBA_pos : 0 < (B ⨯₃ A) ⬝ᵥ (B ⨯₃ A) :=
    dot_self_pos_of_ne_zero fun h0 ↦ hnc₁ (by rw [← cross_anticomm, h0, neg_zero])
  have hcross' : (B' - A) ⨯₃ (-A) = -(B' ⨯₃ A) := by
    rw [cross_apply, cross_apply]; ext i; fin_cases i <;> simp <;> ring
  have hB'A_pos : 0 < (B' ⨯₃ A) ⬝ᵥ (B' ⨯₃ A) := dot_self_pos_of_ne_zero fun h0 ↦
    hnc₂ (by rw [← cross_anticomm, hcross', h0, neg_zero, neg_zero])
  let c := (√((B ⨯₃ A) ⬝ᵥ (B ⨯₃ A)))⁻¹; let c' := (√((B' ⨯₃ A) ⬝ᵥ (B' ⨯₃ A)))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hBA_pos)
  have hc'_pos : 0 < c' := inv_pos.mpr (Real.sqrt_pos.mpr hB'A_pos)
  have hn_eq1 : n (Φ.faceOfDart ho d) = c • (B ⨯₃ A) := by
    rw [hori.normal_faceOfDart d, EuclideanGeometry.unitVecCrossNorm_def]
  have hn_eq2 : n (Φ.faceOfDart ho d) = c' • (B' ⨯₃ A) := by
    have hn' := hori.normal_faceOfDart d.symm
    rw [heq1, heq2, EuclideanGeometry.unitVecCrossNorm_def, hcross', neg_dotProduct,
      dotProduct_neg, neg_neg, smul_neg] at hn'
    rw [hfold, hn', neg_neg]
  have hcross_eq : (c • (B ⨯₃ A)) ⨯₃ A = (c' • (B' ⨯₃ A)) ⨯₃ A :=
    congrArg (· ⨯₃ A) (hn_eq1.symm.trans hn_eq2)
  rw [LinearMap.map_smul₂, LinearMap.map_smul₂, cross_cross_eq_smul_sub_smul,
    cross_cross_eq_smul_sub_smul] at hcross_eq
  have ha_pos : 0 < A ⬝ᵥ A := dot_self_pos_of_ne_zero fun h0 ↦
    hnc₁ (by rw [← cross_anticomm, show A = 0 from h0, map_zero, neg_zero])
  let β := c / c'; let α := (c' * (B' ⬝ᵥ A) - c * (B ⬝ᵥ A)) / (c' * (A ⬝ᵥ A))
  have hβ_pos : 0 < β := div_pos hc_pos hc'_pos
  have hB'_eq : B' = α • A + β • B := by
    ext i; have hi := congrFun hcross_eq i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, β]
    field_simp [hc'_pos.ne', ha_pos.ne']; nlinarith
  let D := 4 * (1 + |α| + β); let t₃ := 1 / D
  have hD_pos : 4 < D := by dsimp only [D]; have := abs_nonneg α; linarith
  have ht₃_pos : 0 < t₃ := div_pos one_pos (by linarith)
  have ht₃_lt : t₃ < 1 / 4 := by
    dsimp only [t₃]; rw [div_lt_div_iff₀ (by linarith) (by positivity)]; linarith
  have habs_t₃ : |α| * t₃ < 1 / 4 := by
    dsimp only [t₃]; rw [show |α| * (1 / D) = |α| / D by ring,
      div_lt_div_iff₀ (by linarith) (by positivity)]; dsimp only [D]; linarith
  have hab_t₃ : (|α| + β) * t₃ < 1 / 4 := by
    dsimp only [t₃]; rw [show (|α| + β) * (1 / D) = (|α| + β) / D by ring,
      div_lt_div_iff₀ (by linarith) (by positivity)]; dsimp only [D]; linarith
  let s₂ := (1 / 2 : ℝ) + α * t₃; let s₃ := β * t₃
  have hs₂_pos : 0 < s₂ := by
    dsimp only [s₂]; have h1 := neg_abs_le (α * t₃)
    rw [abs_mul, abs_of_pos ht₃_pos] at h1; linarith
  have hs₃_pos : 0 < s₃ := mul_pos hβ_pos ht₃_pos
  have hs₁_pos : 0 < 1 - s₂ - s₃ := by
    dsimp only [s₂, s₃]; have h1 := le_abs_self (α * t₃)
    rw [abs_mul, abs_of_pos ht₃_pos] at h1; linarith
  let q := (1 - s₂ - s₃) • p₁ + s₂ • p₂ + s₃ • p₃
  have hq_u : q ∈ faceTriangle Φ htri x (Φ.faceOfDart ho d) := by
    rw [faceTriangle_faceOfDart Φ htri ho x d, mem_openTriangle3D_iff]
    exact ⟨1 - s₂ - s₃, s₂, s₃, hs₁_pos, hs₂_pos, hs₃_pos, by ring, rfl⟩
  have hq_u' : q ∈ faceTriangle Φ htri x (Φ.faceOfDart ho d.symm) := by
    rw [faceTriangle_faceOfDart Φ htri ho x d.symm]
    change q ∈ openTriangle3D p₂ p₁ p'₃; rw [openTriangle3D_comm₁₂, mem_openTriangle3D_iff]
    refine ⟨(1 / 2 : ℝ) - t₃, 1 / 2, t₃, by linarith, by positivity, ht₃_pos, by ring, ?_⟩
    ext i; have hb'i := congrFun hB'_eq i
    simp only [B', A, B, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb'i
    have hp'₃_eq : p'₃ i = p₁ i + α * (p₂ i - p₁ i) + β * (p₃ i - p₁ i) := by linarith
    simp only [q, s₂, s₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp'₃_eq]; ring
  exact Set.disjoint_left.mp (hdisj _ _ hne_face) hq_u hq_u'

end Embeddings

/-! ### 4. Reversed vertex-link spherical fan and hemisphere-link embeddings -/

section VertexFan

variable {V : Type u} {G : SimpleGraph V}

/-- Reversed vertex-link dart sequence `m ↦ Φ.vertexLinkDart ho v (-m)` around primal vertex `v`,
stepping clockwise around the outward link rays so face normals match `fanNormal` with sign `+1`. -/
noncomputable def vertexLinkRevDart (Φ : G.SurfaceEmbedding.{u, w})
    (ho : Φ.IsConsistentOrientation) (v : V) (m : Fin (Φ.linkLen v)) : G.Dart :=
  Φ.vertexLinkDart ho v (-m)

theorem vertexLinkRevDart_def (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsConsistentOrientation)
    (v : V) (m : Fin (Φ.linkLen v)) :
    vertexLinkRevDart Φ ho v m = Φ.vertexLinkDart ho v (-m) := by rfl

@[simp, grind =]
theorem vertexLinkRevDart_zero (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsConsistentOrientation)
    (v : V) : vertexLinkRevDart Φ ho v 0 = Φ.vertexLinkDart ho v 0 := by
  rw [vertexLinkRevDart_def, neg_zero]

@[simp, grind =]
theorem vertexLinkRevDart_fst (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsConsistentOrientation)
    (v : V) (m : Fin (Φ.linkLen v)) : (vertexLinkRevDart Φ ho v m).fst = v := by
  rw [vertexLinkRevDart_def, Φ.vertexLinkDart_fst]

private theorem finRotate_neg_finRotate {k : ℕ} [NeZero k] (m : Fin k) :
    finRotate k (-finRotate k m) = -m := by rw [finRotate_apply, finRotate_apply]; abel

/-- Advancing one step in `vertexLinkRevDart` applies `(Φ.vertexRotPerm ho).symm`. -/
theorem vertexLinkRevDart_finRotate (Φ : G.SurfaceEmbedding.{u, w})
    (ho : Φ.IsConsistentOrientation) (v : V) (m : Fin (Φ.linkLen v)) :
    vertexLinkRevDart Φ ho v (finRotate (Φ.linkLen v) m) =
      (Φ.vertexRotPerm ho).symm (vertexLinkRevDart Φ ho v m) := by
  rw [vertexLinkRevDart_def, vertexLinkRevDart_def]; apply (Φ.vertexRotPerm ho).injective
  rw [Equiv.apply_symm_apply, ← Φ.vertexLinkDart_finRotate, finRotate_neg_finRotate]

/-- For any primal dart `d`, `((Φ.vertexRotPerm ho).symm d).snd` is the third vertex
`oppositeVertex Φ htri ho d` of `Φ.faceOfDart ho d`. -/
theorem vertexRotPerm_symm_snd (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (d : G.Dart) :
    ((Φ.vertexRotPerm ho).symm d).snd = oppositeVertex Φ htri ho d := by
  rw [Φ.vertexRotPerm_symm_apply, TauCeti.PolygonalComplex.incoming_def]
  change (Φ.side (Φ.faceOfDart ho d)
    ((finRotate (Φ.sides (Φ.faceOfDart ho d))).symm (Φ.cornerOfDart ho d).2)).fst =
    oppositeVertex Φ htri ho d
  rw [← Φ.faceVertex_def, oppositeVertex_def, triVert_def]
  have haux : ∀ (m : ℕ) (hm : m = 3) (j : Fin m),
      (finRotate m).symm j = Fin.cast hm.symm (finRotate 3 (finRotate 3 (Fin.cast hm j))) := by
    rintro _ rfl j; fin_cases j <;> decide
  exact congrArg (Φ.faceVertex (Φ.faceOfDart ho d))
    (haux _ ((Φ.isTriangulation_iff.mp htri).2 (Φ.faceOfDart ho d)) (Φ.cornerOfDart ho d).2)

theorem snd_vertexLinkRevDart_finRotate (Φ : G.SurfaceEmbedding.{u, w})
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation) (v : V)
    (m : Fin (Φ.linkLen v)) :
    (vertexLinkRevDart Φ ho v (finRotate (Φ.linkLen v) m)).snd =
      oppositeVertex Φ htri ho (vertexLinkRevDart Φ ho v m) := by
  rw [vertexLinkRevDart_finRotate, vertexRotPerm_symm_snd]

theorem faceOfDart_vertexLinkRevDart_symm (Φ : G.SurfaceEmbedding.{u, w})
    (ho : Φ.IsConsistentOrientation) (v : V) (m : Fin (Φ.linkLen v)) :
    Φ.faceOfDart ho (vertexLinkRevDart Φ ho v m).symm =
      Φ.faceOfDart ho (vertexLinkRevDart Φ ho v ((finRotate (Φ.linkLen v)).symm m)) := by
  have h := vertexLinkRevDart_finRotate Φ ho v ((finRotate (Φ.linkLen v)).symm m)
  rw [Equiv.apply_symm_apply] at h
  rw [← (Φ.vertexRotPerm ho).eq_symm_apply.mp h, Φ.faceOfDart_vertexRotPerm]

/-- Normalized outward spherical fan of rays `(x d.snd - x v) / ‖x d.snd - x v‖₂` around vertex
`v` indexed in reversed vertex-link order `m : Fin (Φ.linkLen v)`. -/
noncomputable def vertexFan (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsConsistentOrientation)
    (x : V → Fin 3 → ℝ) (v : V) (m : Fin (Φ.linkLen v)) : Fin 3 → ℝ :=
  let w := x (vertexLinkRevDart Φ ho v m).snd - x v; (√(w ⬝ᵥ w))⁻¹ • w

theorem vertexFan_def (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsConsistentOrientation)
    (x : V → Fin 3 → ℝ) (v : V) (m : Fin (Φ.linkLen v)) :
    vertexFan Φ ho x v m =
      let w := x (vertexLinkRevDart Φ ho v m).snd - x v; (√(w ⬝ᵥ w))⁻¹ • w := by rfl

private theorem unitVecCrossNorm_pos_smul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u v : Fin 3 → ℝ) :
    EuclideanGeometry.unitVecCrossNorm (a • u) (b • v) =
      EuclideanGeometry.unitVecCrossNorm u v := by
  have hcr : (b • v) ⨯₃ (a • u) = (a * b) • (v ⨯₃ u) := by
    rw [LinearMap.map_smul₂, map_smul, smul_smul, mul_comm]
  rw [EuclideanGeometry.unitVecCrossNorm_def, EuclideanGeometry.unitVecCrossNorm_def, hcr,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg (a * b)), Real.sqrt_sq (mul_pos ha hb).le, _root_.mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ (mul_pos ha hb).ne', mul_one]

section VertexFanProps

variable {Φ : G.SurfaceEmbedding.{u, w}} {htri : Φ.IsTriangulation}
  {ho : Φ.IsConsistentOrientation} {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}

/-- Under an oriented immersion, every ray of `vertexFan Φ ho x v` is a unit vector. -/
theorem IsOrientedImmersion.vertexFan_dot_self (h : IsOrientedImmersion Φ htri ho x n)
    (v : V) (m : Fin (Φ.linkLen v)) :
    vertexFan Φ ho x v m ⬝ᵥ vertexFan Φ ho x v m = 1 := by
  rw [vertexFan_def]; set d := vertexLinkRevDart Φ ho v m
  have hw_ne : x d.snd - x v ≠ 0 := by
    rw [← vertexLinkRevDart_fst Φ ho v m]; exact sub_ne_zero.mpr (h.dart_fst_ne_snd d).symm
  have hpos := dot_self_pos_of_ne_zero hw_ne; dsimp only
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Under an oriented immersion, consecutive rays of `vertexFan Φ ho x v` are non-collinear. -/
theorem IsOrientedImmersion.vertexFan_cross_ne_zero (h : IsOrientedImmersion Φ htri ho x n)
    (v : V) (m : Fin (Φ.linkLen v)) :
    vertexFan Φ ho x v m ⨯₃ vertexFan Φ ho x v (finRotate (Φ.linkLen v) m) ≠ 0 := by
  rw [vertexFan_def, vertexFan_def, snd_vertexLinkRevDart_finRotate Φ htri ho v m]
  set d := vertexLinkRevDart Φ ho v m
  dsimp only; rw [← vertexLinkRevDart_fst Φ ho v m]
  have hnc := h.cross_dart_ne_zero d
  have hw₁_pos : 0 < (x d.snd - x d.fst) ⬝ᵥ (x d.snd - x d.fst) :=
    dot_self_pos_of_ne_zero fun h0 ↦ hnc (by rw [← cross_anticomm, h0, map_zero, neg_zero])
  have hw₂_pos : 0 < (x (oppositeVertex Φ htri ho d) - x d.fst) ⬝ᵥ
      (x (oppositeVertex Φ htri ho d) - x d.fst) :=
    dot_self_pos_of_ne_zero fun h0 ↦ hnc (by rw [h0, map_zero])
  rw [LinearMap.map_smul₂, map_smul, smul_smul]
  exact smul_ne_zero (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr hw₁_pos).ne')
    (inv_ne_zero (Real.sqrt_pos.mpr hw₂_pos).ne')) hnc

/-- **Exact Face-Normal Alignment**: the `m`-th spherical fan normal of `vertexFan Φ ho x v`
equals the immersion face normal `n (Φ.faceOfDart ho (vertexLinkRevDart Φ ho v m))` with `+1`. -/
theorem IsOrientedImmersion.fanNormal_vertexFan (h : IsOrientedImmersion Φ htri ho x n)
    (v : V) (m : Fin (Φ.linkLen v)) :
    EuclideanGeometry.fanNormal (vertexFan Φ ho x v) m =
      n (Φ.faceOfDart ho (vertexLinkRevDart Φ ho v m)) := by
  rw [EuclideanGeometry.fanNormal_def, vertexFan_def, vertexFan_def,
    snd_vertexLinkRevDart_finRotate Φ htri ho v m]
  set d := vertexLinkRevDart Φ ho v m
  dsimp only; rw [← vertexLinkRevDart_fst Φ ho v m]
  have hnc := h.cross_dart_ne_zero d
  have hw₁_pos : 0 < (x d.snd - x d.fst) ⬝ᵥ (x d.snd - x d.fst) :=
    dot_self_pos_of_ne_zero fun h0 ↦ hnc (by rw [← cross_anticomm, h0, map_zero, neg_zero])
  have hw₂_pos : 0 < (x (oppositeVertex Φ htri ho d) - x d.fst) ⬝ᵥ
      (x (oppositeVertex Φ htri ho d) - x d.fst) :=
    dot_self_pos_of_ne_zero fun h0 ↦ hnc (by rw [h0, map_zero])
  rw [unitVecCrossNorm_pos_smul (inv_pos.mpr (Real.sqrt_pos.mpr hw₁_pos))
    (inv_pos.mpr (Real.sqrt_pos.mpr hw₂_pos)), h.normal_faceOfDart d]

theorem IsOrientedImmersion.fanNormal_vertexFan_symm (h : IsOrientedImmersion Φ htri ho x n)
    (v : V) (m : Fin (Φ.linkLen v)) :
    EuclideanGeometry.fanNormal (vertexFan Φ ho x v) ((finRotate (Φ.linkLen v)).symm m) =
      n (Φ.faceOfDart ho (vertexLinkRevDart Φ ho v m).symm) := by
  rw [h.fanNormal_vertexFan v ((finRotate (Φ.linkLen v)).symm m),
    faceOfDart_vertexLinkRevDart_symm]

/-- Under a non-folding immersion, `vertexFan Φ ho x v` is non-folding at every link index `m`. -/
theorem IsNonFoldingImmersion.vertexFan_nonfolding (h : IsNonFoldingImmersion Φ htri ho x n)
    (v : V) (m : Fin (Φ.linkLen v)) :
    EuclideanGeometry.fanNormal (vertexFan Φ ho x v) ((finRotate (Φ.linkLen v)).symm m) ≠
      -EuclideanGeometry.fanNormal (vertexFan Φ ho x v) m := by
  obtain ⟨hori, hnf⟩ := isNonFoldingImmersion_iff.mp h
  rw [hori.fanNormal_vertexFan_symm, hori.fanNormal_vertexFan]
  exact fun heq ↦ hnf (vertexLinkRevDart Φ ho v m).symm (by rwa [Dart.symm_symm])

end VertexFanProps

/-- An open-triangle-disjoint embedding is a *hemisphere-link embedding* if around every primal
vertex `v`, the outward spherical fan `vertexFan Φ ho x v` lies in an open hemisphere (in some
`SO(3)` frame `F`) where its gnomonic projection onto `{z = 1}` is a simple planar polygon. -/
def IsHemisphereLinkEmbedding (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) : Prop :=
  IsOpenTriangleDisjointEmbedding Φ htri ho x n ∧
    ∀ v : V, ∃ F : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (∀ m, 0 < (F.1 *ᵥ vertexFan Φ ho x v m) 2) ∧
      (Polygon.mk fun m ↦
        (⟨(F.1 *ᵥ vertexFan Φ ho x v m) 0 / (F.1 *ᵥ vertexFan Φ ho x v m) 2,
          (F.1 *ᵥ vertexFan Φ ho x v m) 1 / (F.1 *ᵥ vertexFan Φ ho x v m) 2⟩ : ℂ)).IsSimple ℝ

theorem isHemisphereLinkEmbedding_def (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) :
    IsHemisphereLinkEmbedding Φ htri ho x n =
      (IsOpenTriangleDisjointEmbedding Φ htri ho x n ∧
        ∀ v : V, ∃ F : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          (∀ m, 0 < (F.1 *ᵥ vertexFan Φ ho x v m) 2) ∧
          (Polygon.mk fun m ↦
            (⟨(F.1 *ᵥ vertexFan Φ ho x v m) 0 / (F.1 *ᵥ vertexFan Φ ho x v m) 2,
              (F.1 *ᵥ vertexFan Φ ho x v m) 1 /
                (F.1 *ᵥ vertexFan Φ ho x v m) 2⟩ : ℂ)).IsSimple ℝ) := by rfl

@[simp, grind =]
theorem isHemisphereLinkEmbedding_iff {Φ : G.SurfaceEmbedding.{u, w}} {htri : Φ.IsTriangulation}
    {ho : Φ.IsConsistentOrientation} {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} :
    IsHemisphereLinkEmbedding Φ htri ho x n ↔
      IsOpenTriangleDisjointEmbedding Φ htri ho x n ∧
        ∀ v : V, ∃ F : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          (∀ m, 0 < (F.1 *ᵥ vertexFan Φ ho x v m) 2) ∧
          (Polygon.mk fun m ↦
            (⟨(F.1 *ᵥ vertexFan Φ ho x v m) 0 / (F.1 *ᵥ vertexFan Φ ho x v m) 2,
              (F.1 *ᵥ vertexFan Φ ho x v m) 1 /
                (F.1 *ᵥ vertexFan Φ ho x v m) 2⟩ : ℂ)).IsSimple ℝ := by rfl

theorem IsHemisphereLinkEmbedding.isOpenTriangleDisjointEmbedding {Φ : G.SurfaceEmbedding.{u, w}}
    {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation}
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (h : IsHemisphereLinkEmbedding Φ htri ho x n) :
    IsOpenTriangleDisjointEmbedding Φ htri ho x n :=
  (isHemisphereLinkEmbedding_iff.mp h).1

theorem IsHemisphereLinkEmbedding.isNonFoldingImmersion {Φ : G.SurfaceEmbedding.{u, w}}
    {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation}
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (h : IsHemisphereLinkEmbedding Φ htri ho x n) :
    IsNonFoldingImmersion Φ htri ho x n :=
  h.isOpenTriangleDisjointEmbedding.isNonFoldingImmersion

end VertexFan

/-! ### 5. Dihedral angles, opposite face angles, Livine–Bonzom weights, and framed immersions -/

section WeightsAndFrames

variable {V : Type u} {G : SimpleGraph V}

section WeightDefs

variable (Φ : G.SurfaceEmbedding.{u, w})

/-- Unit edge-axis vector `(x d.fst - x d.snd) / ‖x d.fst - x d.snd‖₂` along the primal boundary
dart `d = Φ.dualDartEquiv hstr ho hsd e` separating `e.fst` and `e.snd`. -/
noncomputable def dualDartAxisVec (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (e : Φ.dualGraph.Dart) : Fin 3 → ℝ :=
  let d := Φ.dualDartEquiv hstr ho hsd e; let w := x d.fst - x d.snd; (√(w ⬝ᵥ w))⁻¹ • w

theorem dualDartAxisVec_def (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (e : Φ.dualGraph.Dart) :
    dualDartAxisVec Φ hstr ho hsd x e =
      let d := Φ.dualDartEquiv hstr ho hsd e; let w := x d.fst - x d.snd
      (√(w ⬝ᵥ w))⁻¹ • w := by rfl

@[simp, grind =]
theorem dualDartAxisVec_symm (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (e : Φ.dualGraph.Dart) :
    dualDartAxisVec Φ hstr ho hsd x e.symm = -dualDartAxisVec Φ hstr ho hsd x e := by
  rw [dualDartAxisVec_def, dualDartAxisVec_def, Φ.dualDartEquiv_map_symm]
  set d := Φ.dualDartEquiv hstr ho hsd e
  have hneg : x d.symm.fst - x d.symm.snd = -(x d.fst - x d.snd) := by
    change x d.snd - x d.fst = -(x d.fst - x d.snd); abel
  dsimp only; rw [hneg, neg_dotProduct, dotProduct_neg, neg_neg, smul_neg]

/-- Oriented dihedral angle `ϑ_{uu'} ∈ (-π, π]` from `n e.fst` to `n e.snd` around
`dualDartAxisVec Φ hstr ho hsd x e` (clockwise when looking in the direction `x v₁ - x v₂`). -/
noncomputable def dihedralAngle (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ)
    (e : Φ.dualGraph.Dart) : ℝ :=
  EuclideanGeometry.orientedDihedralAngle (dualDartAxisVec Φ hstr ho hsd x e) (n e.fst) (n e.snd)

theorem dihedralAngle_def (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ)
    (e : Φ.dualGraph.Dart) :
    dihedralAngle Φ hstr ho hsd x n e = EuclideanGeometry.orientedDihedralAngle
      (dualDartAxisVec Φ hstr ho hsd x e) (n e.fst) (n e.snd) := by rfl

/-- Symmetry `ϑ_{u'u} = ϑ_{uu'}` holds unconditionally for every dual dart `e`. -/
@[simp, grind =]
theorem dihedralAngle_symm (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ)
    (e : Φ.dualGraph.Dart) :
    dihedralAngle Φ hstr ho hsd x n e.symm = dihedralAngle Φ hstr ho hsd x n e := by
  rw [dihedralAngle_def, dihedralAngle_def, dualDartAxisVec_symm]
  exact EuclideanGeometry.orientedDihedralAngle_neg_axis_swap _ _ _

theorem dihedralAngle_mem_Ioc (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ)
    (e : Φ.dualGraph.Dart) : dihedralAngle Φ hstr ho hsd x n e ∈ Set.Ioc (-π) π := by
  rw [dihedralAngle_def]; exact EuclideanGeometry.orientedDihedralAngle_mem_Ioc _ _ _

/-- Unoriented interior face angle `φ_{uu'} ∈ (0, π)` at the vertex of `e.fst` opposite the
shared primal edge `d = Φ.dualDartEquiv hstr ho hsd e`. -/
noncomputable def oppositeFaceAngle (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (e : Φ.dualGraph.Dart) : ℝ :=
  let d := Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd e
  let v₃ := oppositeVertex Φ htri ho d; let w₁ := x d.fst - x v₃; let w₂ := x d.snd - x v₃
  Real.arccos (((√(w₁ ⬝ᵥ w₁))⁻¹ • w₁) ⬝ᵥ ((√(w₂ ⬝ᵥ w₂))⁻¹ • w₂))

theorem oppositeFaceAngle_def (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (e : Φ.dualGraph.Dart) :
    oppositeFaceAngle Φ htri ho hsd x e =
      let d := Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd e
      let v₃ := oppositeVertex Φ htri ho d; let w₁ := x d.fst - x v₃; let w₂ := x d.snd - x v₃
      Real.arccos (((√(w₁ ⬝ᵥ w₁))⁻¹ • w₁) ⬝ᵥ ((√(w₂ ⬝ᵥ w₂))⁻¹ • w₂)) := by rfl

/-- Complex Livine–Bonzom Ising weight on a dual dart `e : Φ.dualGraph.Dart`:
`exp(i ϑ_{uu'} / 2) * √(tan(φ_{uu'} / 2) * tan(φ_{u'u} / 2))`. -/
noncomputable def livineBonzomDartWeight (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) (e : Φ.dualGraph.Dart) : ℂ :=
  Complex.exp (Complex.I * (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e : ℂ) /
    2) * ((√(Real.tan (oppositeFaceAngle Φ htri ho hsd x e / 2) *
      Real.tan (oppositeFaceAngle Φ htri ho hsd x e.symm / 2)) : ℝ) : ℂ)

theorem livineBonzomDartWeight_def (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ)
    (e : Φ.dualGraph.Dart) :
    livineBonzomDartWeight Φ htri ho hsd x n e =
      Complex.exp
        (Complex.I * (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e : ℂ) / 2) *
        ((√(Real.tan (oppositeFaceAngle Φ htri ho hsd x e / 2) *
          Real.tan (oppositeFaceAngle Φ htri ho hsd x e.symm / 2)) : ℝ) : ℂ) := by rfl

/-- `livineBonzomDartWeight` is symmetric under dual dart reversal `e ↦ e.symm`. -/
@[simp, grind =]
theorem livineBonzomDartWeight_symm (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ)
    (e : Φ.dualGraph.Dart) :
    livineBonzomDartWeight Φ htri ho hsd x n e.symm =
      livineBonzomDartWeight Φ htri ho hsd x n e := by
  rw [livineBonzomDartWeight_def, livineBonzomDartWeight_def, dihedralAngle_symm, Dart.symm_symm,
    mul_comm (Real.tan (oppositeFaceAngle Φ htri ho hsd x e.symm / 2))]

/-- Undirected Livine–Bonzom edge weight `y : Sym2 Φ.Face → ℂ` on `Φ.dualGraph`, equal to
`livineBonzomDartWeight` on edges of `Φ.dualGraph` and `0` outside `Φ.dualGraph.edgeSet`. -/
noncomputable def livineBonzomWeight (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) : Sym2 Φ.Face → ℂ :=
  Sym2.lift ⟨fun u u' ↦ by
    classical
    exact if h : Φ.dualGraph.Adj u u' then
      livineBonzomDartWeight Φ htri ho hsd x n ⟨(u, u'), h⟩ else 0,
    fun u u' ↦ by
      classical
      dsimp only
      by_cases h : Φ.dualGraph.Adj u u'
      · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h.symm)]
        exact (livineBonzomDartWeight_symm Φ htri ho hsd x n ⟨(u, u'), h⟩).symm
      · have h' : ¬ Φ.dualGraph.Adj u' u := fun hu ↦ h hu.symm
        rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]⟩

theorem livineBonzomWeight_def (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) (u u' : Φ.Face) :
    livineBonzomWeight Φ htri ho hsd x n s(u, u') =
      @dite ℂ (Φ.dualGraph.Adj u u') (Classical.propDecidable _)
        (fun h ↦ livineBonzomDartWeight Φ htri ho hsd x n ⟨(u, u'), h⟩) (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem livineBonzomWeight_dart_edge (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ)
    (e : Φ.dualGraph.Dart) :
    livineBonzomWeight Φ htri ho hsd x n e.edge = livineBonzomDartWeight Φ htri ho hsd x n e := by
  classical
  change livineBonzomWeight Φ htri ho hsd x n s(e.fst, e.snd) = _
  rw [livineBonzomWeight_def]; split_ifs with hadj <;> [rfl; exact (hadj e.adj).elim]

@[simp, grind =]
theorem livineBonzomWeight_of_notMem_edgeSet (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) {s : Sym2 Φ.Face} (hs : s ∉ Φ.dualGraph.edgeSet) :
    livineBonzomWeight Φ htri ho hsd x n s = 0 := by
  classical
  induction s using Sym2.ind with | _ u u' =>
    rw [livineBonzomWeight_def]; split_ifs with hadj
    · exact (hs (Φ.dualGraph.mem_edgeSet.mpr hadj)).elim
    · rfl

end WeightDefs

section WeightProps

variable {Φ : G.SurfaceEmbedding.{u, w}} {htri : Φ.IsTriangulation}
  {ho : Φ.IsConsistentOrientation} {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}

theorem IsOrientedImmersion.dualDartAxisVec_dot_self (h : IsOrientedImmersion Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    dualDartAxisVec Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x e ⬝ᵥ
      dualDartAxisVec Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x e = 1 := by
  rw [dualDartAxisVec_def]
  set d := Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd e
  have hpos := dot_self_pos_of_ne_zero (sub_ne_zero.mpr (h.dart_fst_ne_snd d)); dsimp only
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

theorem IsOrientedImmersion.dualDartAxisVec_dot_normal_fst (h : IsOrientedImmersion Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    dualDartAxisVec Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x e ⬝ᵥ n e.fst = 0 := by
  rw [dualDartAxisVec_def]
  set d := Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd e
  have hf := (Φ.faceOfDart_dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd e).symm
  dsimp only; rw [hf, smul_dotProduct, h.dart_sub_dot_normal_faceOfDart d, smul_zero]

theorem IsOrientedImmersion.dualDartAxisVec_dot_normal_snd (h : IsOrientedImmersion Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    dualDartAxisVec Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x e ⬝ᵥ n e.snd = 0 := by
  rw [dualDartAxisVec_def]
  set d := Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd e
  have hf := (Φ.faceOfDart_dualDartEquiv_symm (Φ.isTriangulation_iff.mp htri).1 ho hsd e).symm
  dsimp only; rw [hf, smul_dotProduct, h.dart_sub_dot_normal_faceOfDart_symm d, smul_zero]

/-- Alignment between `fanDihedral (vertexFan Φ ho x v)` and `dihedralAngle`. -/
theorem IsOrientedImmersion.fanDihedral_vertexFan (h : IsOrientedImmersion Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (v : V) (m : Fin (Φ.linkLen v)) :
    EuclideanGeometry.fanDihedral (vertexFan Φ ho x v) m =
      dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n
        ((Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd).symm
          (vertexLinkRevDart Φ ho v m)) := by
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  rw [EuclideanGeometry.fanDihedral_def, h.fanNormal_vertexFan_symm, h.fanNormal_vertexFan,
    dihedralAngle_def]
  set e := (Φ.dualDartEquiv hstr ho hsd).symm (vertexLinkRevDart Φ ho v m)
  have haxis : dualDartAxisVec Φ hstr ho hsd x e = -vertexFan Φ ho x v m := by
    rw [dualDartAxisVec_def, vertexFan_def]
    have hd := (Φ.dualDartEquiv hstr ho hsd).apply_symm_apply (vertexLinkRevDart Φ ho v m)
    dsimp only; rw [hd, vertexLinkRevDart_fst Φ ho v m,
      show x v - x (vertexLinkRevDart Φ ho v m).snd =
        -(x (vertexLinkRevDart Φ ho v m).snd - x v) by abel,
      neg_dotProduct, dotProduct_neg, neg_neg, smul_neg]
  rw [Φ.dualDartEquiv_symm_fst hstr ho hsd, Φ.dualDartEquiv_symm_snd hstr ho hsd, haxis,
    EuclideanGeometry.orientedDihedralAngle_neg_axis_swap]

/-- When adjacent faces have equal normals `n e.fst = n e.snd`, their dihedral angle vanishes. -/
theorem IsOrientedImmersion.dihedralAngle_eq_zero_of_normal_eq
    (h : IsOrientedImmersion Φ htri ho x n) (hsd : Φ.IsSimpleDual) {e : Φ.dualGraph.Dart}
    (heq : n e.fst = n e.snd) :
    dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e = 0 := by
  rw [dihedralAngle_def, ← heq]
  exact EuclideanGeometry.orientedDihedralAngle_self (h.dot_self_normal e.fst)

/-- Under an oriented immersion, every opposite face angle `φ_{uu'}` lies strictly in `(0, π)`. -/
theorem IsOrientedImmersion.oppositeFaceAngle_mem_Ioo (h : IsOrientedImmersion Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    0 < oppositeFaceAngle Φ htri ho hsd x e ∧ oppositeFaceAngle Φ htri ho hsd x e < π := by
  rw [oppositeFaceAngle_def]
  set d := Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd e
  set v₃ := oppositeVertex Φ htri ho d; set w₁ := x d.fst - x v₃; set w₂ := x d.snd - x v₃
  have hcross_eq : w₁ ⨯₃ w₂ = (x d.snd - x d.fst) ⨯₃ (x v₃ - x d.fst) := by
    dsimp only [w₁, w₂]; rw [cross_apply, cross_apply]; ext i; fin_cases i <;> simp <;> ring
  have hw_nc : w₁ ⨯₃ w₂ ≠ 0 := hcross_eq ▸ h.cross_dart_ne_zero d
  have hw₁_pos : 0 < w₁ ⬝ᵥ w₁ := dot_self_pos_of_ne_zero fun h0 ↦
    hw_nc (by rw [← cross_anticomm, show w₁ = 0 from h0, map_zero, neg_zero])
  have hw₂_pos : 0 < w₂ ⬝ᵥ w₂ := dot_self_pos_of_ne_zero fun h0 ↦
    hw_nc (by rw [show w₂ = 0 from h0, map_zero])
  set u₁ := (√(w₁ ⬝ᵥ w₁))⁻¹ • w₁; set u₂ := (√(w₂ ⬝ᵥ w₂))⁻¹ • w₂
  have hu₁ : u₁ ⬝ᵥ u₁ = 1 := by
    dsimp only [u₁]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, Real.sq_sqrt hw₁_pos.le, inv_mul_cancel₀ hw₁_pos.ne']
  have hu₂ : u₂ ⬝ᵥ u₂ = 1 := by
    dsimp only [u₂]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, Real.sq_sqrt hw₂_pos.le, inv_mul_cancel₀ hw₂_pos.ne']
  have hu_nc : u₁ ⨯₃ u₂ ≠ 0 := by
    dsimp only [u₁, u₂]; rw [LinearMap.map_smul₂, map_smul, smul_smul]
    exact smul_ne_zero (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr hw₁_pos).ne')
      (inv_ne_zero (Real.sqrt_pos.mpr hw₂_pos).ne')) hw_nc
  have hsq_lt : (u₁ ⬝ᵥ u₂) ^ 2 < 1 := by
    have hpos := dot_self_pos_of_ne_zero hu_nc
    rw [cross_dot_cross, hu₁, hu₂, dotProduct_comm u₂ u₁] at hpos; nlinarith
  dsimp only
  exact ⟨Real.arccos_pos.mpr (by nlinarith [sq_nonneg (u₁ ⬝ᵥ u₂ - 1)]),
    Real.arccos_lt_pi.mpr (by nlinarith [sq_nonneg (u₁ ⬝ᵥ u₂ + 1)])⟩

theorem IsOrientedImmersion.tan_half_oppositeFaceAngle_pos (h : IsOrientedImmersion Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    0 < Real.tan (oppositeFaceAngle Φ htri ho hsd x e / 2) := by
  obtain ⟨h0, hpi⟩ := h.oppositeFaceAngle_mem_Ioo hsd e
  exact Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)

/-- Coplanar positivity: under a non-folding immersion, if two adjacent faces share the same
plane `facePlane e.fst = facePlane e.snd`, then their normals agree, their dihedral angle is `0`,
and their Livine–Bonzom weight is positive real. -/
theorem IsNonFoldingImmersion.coplanar_dihedralAngle_zero_and_weight_pos
    (h : IsNonFoldingImmersion Φ htri ho x n) (hsd : Φ.IsSimpleDual) {e : Φ.dualGraph.Dart}
    (hplane : facePlane Φ htri x e.fst = facePlane Φ htri x e.snd) :
    n e.fst = n e.snd ∧
      dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e = 0 ∧
      0 < (livineBonzomWeight Φ htri ho hsd x n e.edge).re ∧
      (livineBonzomWeight Φ htri ho hsd x n e.edge).im = 0 := by
  obtain ⟨hori, hnf⟩ := isNonFoldingImmersion_iff.mp h
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  have h10_orth : (x (triVert Φ htri e.fst 1) - x (triVert Φ htri e.fst 0)) ⬝ᵥ n e.snd = 0 := by
    rw [dotProduct_comm, ← hori.mem_direction_facePlane_iff e.snd, ← hplane,
      hori.mem_direction_facePlane_iff e.fst, dotProduct_comm]
    exact hori.sub_triVert_dot_normal e.fst 1 0
  have h20_orth : (x (triVert Φ htri e.fst 2) - x (triVert Φ htri e.fst 0)) ⬝ᵥ n e.snd = 0 := by
    rw [dotProduct_comm, ← hori.mem_direction_facePlane_iff e.snd, ← hplane,
      hori.mem_direction_facePlane_iff e.fst, dotProduct_comm]
    exact hori.sub_triVert_dot_normal e.fst 2 0
  have hpm := unit_normal_eq_or_neg_unitVecCrossNorm (isOrientedImmersion_iff.mp hori e.fst).1
    (hori.dot_self_normal e.snd) h10_orth h20_orth
  rw [← (isOrientedImmersion_iff.mp hori e.fst).2] at hpm
  have hneq_neg : n e.snd ≠ -n e.fst := fun hneg ↦ hnf (Φ.dualDartEquiv hstr ho hsd e)
    (by rw [Φ.faceOfDart_dualDartEquiv, Φ.faceOfDart_dualDartEquiv_symm, hneg, neg_neg])
  have hn_eq : n e.fst = n e.snd := (hpm.resolve_right hneq_neg).symm
  have hθ0 := hori.dihedralAngle_eq_zero_of_normal_eq hsd hn_eq
  refine ⟨hn_eq, hθ0, ?_, ?_⟩
  · rw [livineBonzomWeight_dart_edge, livineBonzomDartWeight_def, hθ0]
    simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, one_mul,
      Complex.ofReal_re]
    exact Real.sqrt_pos.mpr (mul_pos (hori.tan_half_oppositeFaceAngle_pos hsd e)
      (hori.tan_half_oppositeFaceAngle_pos hsd e.symm))
  · rw [livineBonzomWeight_dart_edge, livineBonzomDartWeight_def, hθ0]; simp

end WeightProps

/-- A *framed immersion* `(x, n, r)` is an oriented immersion `(x, n)` together with a unit vector
`r u ∈ ℝ³` parallel to `facePlane Φ htri x u` (`n u ⬝ᵥ r u = 0`) on every face `u : Φ.Face`. -/
def IsFramedImmersion (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (x : V → Fin 3 → ℝ) (n r : Φ.Face → Fin 3 → ℝ) : Prop :=
  IsOrientedImmersion Φ htri ho x n ∧ ∀ u : Φ.Face, r u ⬝ᵥ r u = 1 ∧ n u ⬝ᵥ r u = 0

theorem isFramedImmersion_def (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (x : V → Fin 3 → ℝ) (n r : Φ.Face → Fin 3 → ℝ) :
    IsFramedImmersion Φ htri ho x n r =
      (IsOrientedImmersion Φ htri ho x n ∧ ∀ u : Φ.Face, r u ⬝ᵥ r u = 1 ∧ n u ⬝ᵥ r u = 0) := by
  rfl

@[simp, grind =]
theorem isFramedImmersion_iff {Φ : G.SurfaceEmbedding.{u, w}} {htri : Φ.IsTriangulation}
    {ho : Φ.IsConsistentOrientation} {x : V → Fin 3 → ℝ} {n r : Φ.Face → Fin 3 → ℝ} :
    IsFramedImmersion Φ htri ho x n r ↔
      IsOrientedImmersion Φ htri ho x n ∧ ∀ u : Φ.Face, r u ⬝ᵥ r u = 1 ∧ n u ⬝ᵥ r u = 0 := by rfl

theorem isFramedImmersion_iff_direction_facePlane {Φ : G.SurfaceEmbedding.{u, w}}
    {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation}
    {x : V → Fin 3 → ℝ} {n r : Φ.Face → Fin 3 → ℝ} :
    IsFramedImmersion Φ htri ho x n r ↔
      IsOrientedImmersion Φ htri ho x n ∧
        ∀ u : Φ.Face, r u ⬝ᵥ r u = 1 ∧ r u ∈ (facePlane Φ htri x u).direction := by
  rw [isFramedImmersion_iff]
  exact and_congr_right fun hori ↦ forall_congr' fun u ↦
    and_congr_right fun _ ↦ (hori.mem_direction_facePlane_iff u (r u)).symm

end WeightsAndFrames

end Papers.arxiv_2409_19639
