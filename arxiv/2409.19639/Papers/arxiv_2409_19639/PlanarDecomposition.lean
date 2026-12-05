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

public import PaperLib.Probability.StatisticalMechanics.KacWard.Formula
public import Papers.arxiv_2409_19639.Defs

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kac–Ward Wrappers, Face Centers, and Planar Face Isometries

This module formalizes the Kac–Ward determinant wrapper, canonical face interior centers,
orientation-preserving planar face isometries, and induced framed immersions for `arXiv:2409.19639`
(*Zeros of Planar Ising Models via Flat SU(2) Connections* by Marcin Lis) under standard Lean
axioms:

1. **Kac–Ward determinant and null-eigenvector criterion**: paper-aligned wrappers around
   `SimpleGraph.det_one_sub_kacWardMatrix_eq_sq` and
   `SimpleGraph.evenSubgraphPartition_eq_zero_iff_exists_kacWardMatrix_fixed`.
2. **Canonical face centers and side projections**: `incenter3D`, `triangleCenter3D`, and
   `faceCenter3D` (equal to `circumcenter3D` on acute faces and `incenter3D` otherwise), strict
   membership in `openTriangle3D`, permutation invariance, and strict interior orthogonal
   projections onto triangle sides.
3. **Planar face isometries and framed immersions**: `embedComplexXY`, `planarFaceTriangle`,
   `FaceIsometryData`, clockwise complex corner orientation, interior angle agreement with
   `oppositeFaceAngle`, outward boundary-port spoke direction `-i exp(i β)`, induced framed
   immersion `frameVec`, and the plane-rotation formula for `dualDartAxisVec`.

## Source correspondence

* `3d.tex`, lines 231–273: Kac–Ward matrix, determinant theorem, and null-eigenvector criterion.
* `3d.tex`, lines 154, 298–325, 364–369: canonical face centers
  `faceCenter3D` (acute circumcenters), planar face isometries `FaceIsometryData`, boundary ports
  `zPort`, and edge parameters `ρ_{uu'}, β_{uu'}`.
* `3d.tex`, lines 515–545: framed immersions associated to planar
  decompositions and intrinsic rotation from `r_u` to the primal edge axis.
-/

public section

universe u w

namespace Papers.arxiv_2409_19639

open Matrix Real SimpleGraph

/-! ### 1. Kac–Ward determinant and null-eigenvector criterion -/

section KacWardWrapper

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Kac–Ward Determinant Formula**: for any finite simple graph `H` with a
straight-line planar embedding `z : W → ℂ`, directed weights `xDir : H.Dart → ℂ`, and undirected
weights `xUndir : Sym2 W → ℂ` satisfying `xDir d * xDir d.symm = xUndir d.edge`,
`det(1 - Λ_H(z, xDir)) = Z_H(xUndir)^2`. -/
theorem det_one_sub_kacWardMatrix_eq_evenSubgraphPartition_sq
    (H : SimpleGraph W) [DecidableRel H.Adj] {z : W → ℂ}
    (hz : H.IsStraightLinePlanarEmbedding z) (xDir : H.Dart → ℂ) (xUndir : Sym2 W → ℂ)
    (hx : ∀ d : H.Dart, xDir d * xDir d.symm = xUndir d.edge) :
    (1 - H.kacWardMatrix z xDir).det = (H.evenSubgraphPartition xUndir) ^ 2 :=
  H.det_one_sub_kacWardMatrix_eq_sq hz xDir xUndir hx

/-- **Null-Eigenvector Criterion for Even-Subgraph Zeros**: under a straight-line planar embedding
`z` of `H`, `Z_H(xUndir) = 0` if and only if `H.kacWardMatrix z xDir` admits a nonzero fixed vector
`φ ≠ 0` with `H.kacWardMatrix z xDir *ᵥ φ = φ`. -/
theorem evenSubgraphPartition_eq_zero_iff_exists_kacWardMatrix_fixed
    (H : SimpleGraph W) [DecidableRel H.Adj] {z : W → ℂ}
    (hz : H.IsStraightLinePlanarEmbedding z) (xDir : H.Dart → ℂ) (xUndir : Sym2 W → ℂ)
    (hx : ∀ d : H.Dart, xDir d * xDir d.symm = xUndir d.edge) :
    H.evenSubgraphPartition xUndir = 0 ↔
      ∃ φ : H.Dart → ℂ, φ ≠ 0 ∧ H.kacWardMatrix z xDir *ᵥ φ = φ :=
  SimpleGraph.evenSubgraphPartition_eq_zero_iff_exists_kacWardMatrix_fixed H hz xDir xUndir hx

end KacWardWrapper

/-! ### 2. Canonical face interior center `faceCenter3D` and side projections -/

private theorem dot_self_nonneg (w : Fin 3 → ℝ) : 0 ≤ w ⬝ᵥ w := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

private theorem dot_self_pos_of_ne_zero {w : Fin 3 → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  refine lt_of_le_of_ne (dot_self_nonneg w) fun h ↦ hw ?_
  have hs : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using h.symm
  ext i; fin_cases i <;> [change w 0 = 0; change w 1 = 0; change w 2 = 0] <;>
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

private theorem dot_sub_comm (a b : Fin 3 → ℝ) : (a - b) ⬝ᵥ (a - b) = (b - a) ⬝ᵥ (b - a) := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring

theorem isAcuteTriangle3D_comm₁₂ (p₁ p₂ p₃ : Fin 3 → ℝ) :
    IsAcuteTriangle3D p₂ p₁ p₃ ↔ IsAcuteTriangle3D p₁ p₂ p₃ := by
  rw [isAcuteTriangle3D_iff, isAcuteTriangle3D_iff, dotProduct_comm (p₃ - p₂) (p₁ - p₂),
    dotProduct_comm (p₃ - p₁) (p₂ - p₁), dotProduct_comm (p₂ - p₃) (p₁ - p₃)]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩

theorem circumcenter3D_rotate (p₁ p₂ p₃ : Fin 3 → ℝ) :
    circumcenter3D p₂ p₃ p₁ = circumcenter3D p₁ p₂ p₃ := by
  ext i
  simp only [circumcenter3D_def, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem circumcenter3D_comm₁₂ (p₁ p₂ p₃ : Fin 3 → ℝ) :
    circumcenter3D p₂ p₁ p₃ = circumcenter3D p₁ p₂ p₃ := by
  ext i
  simp only [circumcenter3D_def, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The 3D incenter of a triangle `(p₁, p₂, p₃)` in `ℝ³`, weighted by opposite Euclidean side
lengths `√((p₂ - p₃) ⬝ᵥ (p₂ - p₃))`, `√((p₃ - p₁) ⬝ᵥ (p₃ - p₁))`, `√((p₁ - p₂) ⬝ᵥ (p₁ - p₂))`. -/
noncomputable def incenter3D (p₁ p₂ p₃ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let a₁ := √((p₂ - p₃) ⬝ᵥ (p₂ - p₃))
  let a₂ := √((p₃ - p₁) ⬝ᵥ (p₃ - p₁))
  let a₃ := √((p₁ - p₂) ⬝ᵥ (p₁ - p₂))
  let P := a₁ + a₂ + a₃
  (a₁ / P) • p₁ + (a₂ / P) • p₂ + (a₃ / P) • p₃

theorem incenter3D_def (p₁ p₂ p₃ : Fin 3 → ℝ) :
    incenter3D p₁ p₂ p₃ =
      let a₁ := √((p₂ - p₃) ⬝ᵥ (p₂ - p₃))
      let a₂ := √((p₃ - p₁) ⬝ᵥ (p₃ - p₁))
      let a₃ := √((p₁ - p₂) ⬝ᵥ (p₁ - p₂))
      let P := a₁ + a₂ + a₃
      (a₁ / P) • p₁ + (a₂ / P) • p₂ + (a₃ / P) • p₃ := by rfl

theorem incenter3D_rotate (p₁ p₂ p₃ : Fin 3 → ℝ) :
    incenter3D p₂ p₃ p₁ = incenter3D p₁ p₂ p₃ := by
  ext i; simp only [incenter3D_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem incenter3D_comm₁₂ (p₁ p₂ p₃ : Fin 3 → ℝ) :
    incenter3D p₂ p₁ p₃ = incenter3D p₁ p₂ p₃ := by
  ext i
  simp only [incenter3D_def, dot_sub_comm p₁ p₃, dot_sub_comm p₃ p₂, dot_sub_comm p₂ p₁,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem symm_fin3_of_rotate_comm {α : Type*}
    (f : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → α)
    (hrot : ∀ a b c, f b c a = f a b c) (hcomm : ∀ a b c, f b a c = f a b c)
    (σ : Equiv.Perm (Fin 3)) (p : Fin 3 → Fin 3 → ℝ) :
    f (p (σ 0)) (p (σ 1)) (p (σ 2)) = f (p 0) (p 1) (p 2) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize σ 0 = i₀, σ 1 = i₁, σ 2 = i₂ at h01 h02 h12 ⊢
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | rfl
    | exact hcomm _ _ _
    | exact hrot _ _ _
    | exact (hrot _ _ _).trans (hrot _ _ _)
    | exact (hcomm _ _ _).trans (hrot _ _ _)
    | exact (hcomm _ _ _).trans ((hrot _ _ _).trans (hrot _ _ _))

theorem incenter3D_perm (σ : Equiv.Perm (Fin 3)) (p : Fin 3 → Fin 3 → ℝ) :
    incenter3D (p (σ 0)) (p (σ 1)) (p (σ 2)) = incenter3D (p 0) (p 1) (p 2) :=
  symm_fin3_of_rotate_comm incenter3D incenter3D_rotate incenter3D_comm₁₂ σ p

theorem circumcenter3D_perm (σ : Equiv.Perm (Fin 3)) (p : Fin 3 → Fin 3 → ℝ) :
    circumcenter3D (p (σ 0)) (p (σ 1)) (p (σ 2)) = circumcenter3D (p 0) (p 1) (p 2) :=
  symm_fin3_of_rotate_comm circumcenter3D circumcenter3D_rotate circumcenter3D_comm₁₂ σ p

/-- For any non-collinear triple `(p₁, p₂, p₃)`, `incenter3D p₁ p₂ p₃` lies strictly inside
`openTriangle3D p₁ p₂ p₃`. -/
theorem incenter3D_mem_openTriangle3D {p₁ p₂ p₃ : Fin 3 → ℝ}
    (hnc : (p₂ - p₁) ⨯₃ (p₃ - p₁) ≠ 0) :
    incenter3D p₁ p₂ p₃ ∈ openTriangle3D p₁ p₂ p₃ := by
  have h23 : p₂ - p₃ ≠ 0 := fun h ↦ hnc (by rw [sub_eq_zero.mp h, cross_self])
  have h31 : p₃ - p₁ ≠ 0 := fun h ↦ hnc (by rw [h, map_zero])
  have h12 : p₁ - p₂ ≠ 0 := fun h ↦
    hnc (by rw [← cross_anticomm, sub_eq_zero.mp h, sub_self, map_zero, neg_zero])
  have ha₁ : 0 < √((p₂ - p₃) ⬝ᵥ (p₂ - p₃)) := Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero h23)
  have ha₂ : 0 < √((p₃ - p₁) ⬝ᵥ (p₃ - p₁)) := Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero h31)
  have ha₃ : 0 < √((p₁ - p₂) ⬝ᵥ (p₁ - p₂)) := Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero h12)
  set P := √((p₂ - p₃) ⬝ᵥ (p₂ - p₃)) + √((p₃ - p₁) ⬝ᵥ (p₃ - p₁)) + √((p₁ - p₂) ⬝ᵥ (p₁ - p₂))
  have hP : 0 < P := by linarith
  exact mem_openTriangle3D_iff.mpr ⟨_, _, _, div_pos ha₁ hP, div_pos ha₂ hP, div_pos ha₃ hP,
    by rw [← add_div, ← add_div, div_self hP.ne'], by rw [incenter3D_def]⟩

/-- Canonical interior center of a 3D triangle `(p₁, p₂, p₃)`: equal to `circumcenter3D` when the
triangle is acute, and `incenter3D` otherwise. -/
noncomputable def triangleCenter3D (p₁ p₂ p₃ : Fin 3 → ℝ) : Fin 3 → ℝ := by
  classical
  exact if IsAcuteTriangle3D p₁ p₂ p₃ then circumcenter3D p₁ p₂ p₃ else incenter3D p₁ p₂ p₃

theorem triangleCenter3D_def (p₁ p₂ p₃ : Fin 3 → ℝ) :
    triangleCenter3D p₁ p₂ p₃ =
      @ite _ (IsAcuteTriangle3D p₁ p₂ p₃) (Classical.propDecidable _)
        (circumcenter3D p₁ p₂ p₃) (incenter3D p₁ p₂ p₃) := by rfl

theorem triangleCenter3D_eq_circumcenter3D_of_acute {p₁ p₂ p₃ : Fin 3 → ℝ}
    (hacute : IsAcuteTriangle3D p₁ p₂ p₃) :
    triangleCenter3D p₁ p₂ p₃ = circumcenter3D p₁ p₂ p₃ := by
  classical
  rw [triangleCenter3D_def, ite_eq_left_iff.mpr fun h ↦ (h hacute).elim]

theorem triangleCenter3D_eq_incenter3D_of_not_acute {p₁ p₂ p₃ : Fin 3 → ℝ}
    (hnacute : ¬ IsAcuteTriangle3D p₁ p₂ p₃) :
    triangleCenter3D p₁ p₂ p₃ = incenter3D p₁ p₂ p₃ := by
  classical
  rw [triangleCenter3D_def, ite_eq_right_iff.mpr fun h ↦ (hnacute h).elim]

theorem triangleCenter3D_rotate (p₁ p₂ p₃ : Fin 3 → ℝ) :
    triangleCenter3D p₂ p₃ p₁ = triangleCenter3D p₁ p₂ p₃ := by
  classical
  rw [triangleCenter3D_def, triangleCenter3D_def]
  by_cases h : IsAcuteTriangle3D p₁ p₂ p₃
  · have h' : IsAcuteTriangle3D p₂ p₃ p₁ := (isAcuteTriangle3D_rotate p₁ p₂ p₃).mpr h
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn h').elim, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim,
      circumcenter3D_rotate]
  · have h' : ¬ IsAcuteTriangle3D p₂ p₃ p₁ :=
      fun ha ↦ h ((isAcuteTriangle3D_rotate p₁ p₂ p₃).mp ha)
    rw [ite_eq_right_iff.mpr fun ha ↦ (h' ha).elim, ite_eq_right_iff.mpr fun ha ↦ (h ha).elim,
      incenter3D_rotate]

theorem triangleCenter3D_comm₁₂ (p₁ p₂ p₃ : Fin 3 → ℝ) :
    triangleCenter3D p₂ p₁ p₃ = triangleCenter3D p₁ p₂ p₃ := by
  classical
  rw [triangleCenter3D_def, triangleCenter3D_def]
  by_cases h : IsAcuteTriangle3D p₁ p₂ p₃
  · have h' : IsAcuteTriangle3D p₂ p₁ p₃ := (isAcuteTriangle3D_comm₁₂ p₁ p₂ p₃).mpr h
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn h').elim, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim,
      circumcenter3D_comm₁₂]
  · have h' : ¬ IsAcuteTriangle3D p₂ p₁ p₃ :=
      fun ha ↦ h ((isAcuteTriangle3D_comm₁₂ p₁ p₂ p₃).mp ha)
    rw [ite_eq_right_iff.mpr fun ha ↦ (h' ha).elim, ite_eq_right_iff.mpr fun ha ↦ (h ha).elim,
      incenter3D_comm₁₂]

theorem triangleCenter3D_perm (σ : Equiv.Perm (Fin 3)) (p : Fin 3 → Fin 3 → ℝ) :
    triangleCenter3D (p (σ 0)) (p (σ 1)) (p (σ 2)) = triangleCenter3D (p 0) (p 1) (p 2) :=
  symm_fin3_of_rotate_comm triangleCenter3D triangleCenter3D_rotate triangleCenter3D_comm₁₂ σ p

theorem triangleCenter3D_mem_openTriangle3D {p₁ p₂ p₃ : Fin 3 → ℝ}
    (hnc : (p₂ - p₁) ⨯₃ (p₃ - p₁) ≠ 0) :
    triangleCenter3D p₁ p₂ p₃ ∈ openTriangle3D p₁ p₂ p₃ := by
  by_cases hacute : IsAcuteTriangle3D p₁ p₂ p₃
  · rw [triangleCenter3D_eq_circumcenter3D_of_acute hacute]
    exact circumcenter3D_mem_openTriangle3D hnc hacute
  · rw [triangleCenter3D_eq_incenter3D_of_not_acute hacute]
    exact incenter3D_mem_openTriangle3D hnc

/-- Orthogonal projection parameter `t` of `triangleCenter3D p₁ p₂ p₃` onto the directed line
from `p₁` to `p₂`. -/
noncomputable def triangleCenterProjParam (p₁ p₂ p₃ : Fin 3 → ℝ) : ℝ :=
  ((triangleCenter3D p₁ p₂ p₃ - p₁) ⬝ᵥ (p₂ - p₁)) / ((p₂ - p₁) ⬝ᵥ (p₂ - p₁))

theorem triangleCenterProjParam_def (p₁ p₂ p₃ : Fin 3 → ℝ) :
    triangleCenterProjParam p₁ p₂ p₃ =
      ((triangleCenter3D p₁ p₂ p₃ - p₁) ⬝ᵥ (p₂ - p₁)) / ((p₂ - p₁) ⬝ᵥ (p₂ - p₁)) := by rfl

theorem triangleCenterProjParam_eq_half_of_acute {p₁ p₂ p₃ : Fin 3 → ℝ}
    (hnc : (p₂ - p₁) ⨯₃ (p₃ - p₁) ≠ 0) (hacute : IsAcuteTriangle3D p₁ p₂ p₃) :
    triangleCenterProjParam p₁ p₂ p₃ = 1 / 2 := by
  rw [triangleCenterProjParam_def, triangleCenter3D_eq_circumcenter3D_of_acute hacute]
  set c := circumcenter3D p₁ p₂ p₃
  have heq := (circumcenter3D_equidistant_and_mem_affineSpan hnc).2.1
  have hexp : (c - p₂) ⬝ᵥ (c - p₂) =
      (c - p₁) ⬝ᵥ (c - p₁) - 2 * ((c - p₁) ⬝ᵥ (p₂ - p₁)) + (p₂ - p₁) ⬝ᵥ (p₂ - p₁) := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring
  have h12 : p₂ - p₁ ≠ 0 := fun h ↦
    hnc (by rw [← cross_anticomm, h, map_zero, neg_zero])
  have hpos := dot_self_pos_of_ne_zero h12
  have h2 : 2 * ((c - p₁) ⬝ᵥ (p₂ - p₁)) = (p₂ - p₁) ⬝ᵥ (p₂ - p₁) := by linarith
  rw [div_eq_iff hpos.ne']; linarith

private theorem strict_triangle_ineq_3D {p₁ p₂ p₃ : Fin 3 → ℝ}
    (hnc : (p₂ - p₁) ⨯₃ (p₃ - p₁) ≠ 0) :
    √((p₂ - p₃) ⬝ᵥ (p₂ - p₃)) < √((p₃ - p₁) ⬝ᵥ (p₃ - p₁)) + √((p₁ - p₂) ⬝ᵥ (p₁ - p₂)) := by
  set A := p₂ - p₁; set B := p₃ - p₁
  have hcr_pos := dot_self_pos_of_ne_zero hnc
  rw [cross_dot_cross, dotProduct_comm B A, ← sq] at hcr_pos
  have hA_nn : 0 ≤ A ⬝ᵥ A := dot_self_nonneg A
  have hB_nn : 0 ≤ B ⬝ᵥ B := dot_self_nonneg B
  have hAB_nn : 0 ≤ (p₂ - p₃) ⬝ᵥ (p₂ - p₃) := dot_self_nonneg (p₂ - p₃)
  have hprod_sq : (√(B ⬝ᵥ B) * √(A ⬝ᵥ A)) ^ 2 = (A ⬝ᵥ A) * (B ⬝ᵥ B) := by
    rw [mul_pow, Real.sq_sqrt hB_nn, Real.sq_sqrt hA_nn, mul_comm]
  have hsum_pos : 0 < √(B ⬝ᵥ B) * √(A ⬝ᵥ A) + A ⬝ᵥ B := by
    have hnn : 0 ≤ √(B ⬝ᵥ B) * √(A ⬝ᵥ A) := by positivity
    nlinarith [sq_nonneg (√(B ⬝ᵥ B) * √(A ⬝ᵥ A) - A ⬝ᵥ B)]
  have hcos : (p₂ - p₃) ⬝ᵥ (p₂ - p₃) = A ⬝ᵥ A + B ⬝ᵥ B - 2 * (A ⬝ᵥ B) := by
    simp only [A, B, dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring
  have hsq_lt : (√((p₂ - p₃) ⬝ᵥ (p₂ - p₃))) ^ 2 < (√(B ⬝ᵥ B) + √(A ⬝ᵥ A)) ^ 2 := by
    rw [Real.sq_sqrt hAB_nn, add_sq, Real.sq_sqrt hB_nn, Real.sq_sqrt hA_nn, hcos]
    linarith
  have heq12 : (p₁ - p₂) ⬝ᵥ (p₁ - p₂) = A ⬝ᵥ A := dot_sub_comm p₁ p₂
  rw [heq12]
  nlinarith [Real.sqrt_nonneg ((p₂ - p₃) ⬝ᵥ (p₂ - p₃)), Real.sqrt_nonneg (B ⬝ᵥ B),
    Real.sqrt_nonneg (A ⬝ᵥ A)]

/-- For any non-collinear triangle `(p₁, p₂, p₃)`, the orthogonal projection of
`triangleCenter3D p₁ p₂ p₃` onto the line through `p₁, p₂` lies strictly inside the open segment
`(p₁, p₂)` (`0 < t ∧ t < 1`) and is orthogonal to `p₂ - p₁`. -/
theorem triangleCenterProjParam_mem_Ioo_and_orth {p₁ p₂ p₃ : Fin 3 → ℝ}
    (hnc : (p₂ - p₁) ⨯₃ (p₃ - p₁) ≠ 0) :
    let t := triangleCenterProjParam p₁ p₂ p₃
    (0 < t ∧ t < 1) ∧
      (triangleCenter3D p₁ p₂ p₃ - ((1 - t) • p₁ + t • p₂)) ⬝ᵥ (p₂ - p₁) = 0 := by
  intro t
  have h12 : p₂ - p₁ ≠ 0 := fun h ↦
    hnc (by rw [← cross_anticomm, h, map_zero, neg_zero])
  have hd_pos := dot_self_pos_of_ne_zero h12
  have horth : (triangleCenter3D p₁ p₂ p₃ - ((1 - t) • p₁ + t • p₂)) ⬝ᵥ (p₂ - p₁) = 0 := by
    have hrew : triangleCenter3D p₁ p₂ p₃ - ((1 - t) • p₁ + t • p₂) =
        (triangleCenter3D p₁ p₂ p₃ - p₁) - t • (p₂ - p₁) := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hrew, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      show t = _ from triangleCenterProjParam_def p₁ p₂ p₃, div_mul_cancel₀ _ hd_pos.ne',
      sub_self]
  refine ⟨?_, horth⟩
  by_cases hacute : IsAcuteTriangle3D p₁ p₂ p₃
  · have ht : t = 1 / 2 := triangleCenterProjParam_eq_half_of_acute hnc hacute
    rw [ht]; norm_num
  · have hc_eq : triangleCenter3D p₁ p₂ p₃ = incenter3D p₁ p₂ p₃ :=
      triangleCenter3D_eq_incenter3D_of_not_acute hacute
    set a₁ := √((p₂ - p₃) ⬝ᵥ (p₂ - p₃))
    set a₂ := √((p₃ - p₁) ⬝ᵥ (p₃ - p₁))
    set a₃ := √((p₁ - p₂) ⬝ᵥ (p₁ - p₂))
    set P := a₁ + a₂ + a₃
    have ha₃_sq : a₃ ^ 2 = (p₂ - p₁) ⬝ᵥ (p₂ - p₁) := by
      rw [← dot_sub_comm p₁ p₂]; exact Real.sq_sqrt (dot_self_nonneg _)
    have ha₂_sq : a₂ ^ 2 = (p₃ - p₁) ⬝ᵥ (p₃ - p₁) := Real.sq_sqrt (dot_self_nonneg _)
    have ha₁_sq : a₁ ^ 2 = (p₂ - p₃) ⬝ᵥ (p₂ - p₃) := Real.sq_sqrt (dot_self_nonneg _)
    have ha₃_pos : 0 < a₃ := by
      rw [show a₃ = √((p₂ - p₁) ⬝ᵥ (p₂ - p₁)) by simp only [a₃, dot_sub_comm p₁ p₂]]
      exact Real.sqrt_pos.mpr hd_pos
    have hP_pos : 0 < P := by
      have : 0 ≤ a₁ := Real.sqrt_nonneg _
      have : 0 ≤ a₂ := Real.sqrt_nonneg _
      linarith
    have hsub : incenter3D p₁ p₂ p₃ - p₁ =
        (a₂ / P) • (p₂ - p₁) + (a₃ / P) • (p₃ - p₁) := by
      have ha₁_div : a₁ / P = 1 - a₂ / P - a₃ / P := by
        have : a₁ / P + a₂ / P + a₃ / P = 1 := by rw [← add_div, ← add_div, div_self hP_pos.ne']
        linarith
      ext i; simp only [incenter3D_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change (a₁ / P) * p₁ i + (a₂ / P) * p₂ i + (a₃ / P) * p₃ i - p₁ i =
        (a₂ / P) * (p₂ i - p₁ i) + (a₃ / P) * (p₃ i - p₁ i)
      rw [ha₁_div]; ring
    have hcos : 2 * ((p₃ - p₁) ⬝ᵥ (p₂ - p₁)) = a₃ ^ 2 + a₂ ^ 2 - a₁ ^ 2 := by
      rw [ha₃_sq, ha₂_sq, ha₁_sq]
      simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring
    have ht_eq : t = (a₃ + a₂ - a₁) / (2 * a₃) := by
      change ((triangleCenter3D p₁ p₂ p₃ - p₁) ⬝ᵥ (p₂ - p₁)) / ((p₂ - p₁) ⬝ᵥ (p₂ - p₁)) = _
      rw [hc_eq, hsub, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← ha₃_sq]
      field_simp [hP_pos.ne', ha₃_pos.ne']
      dsimp only [P]; nlinarith
    have htri₁ : a₁ < a₂ + a₃ := strict_triangle_ineq_3D hnc
    have hnc' : (p₁ - p₂) ⨯₃ (p₃ - p₂) ≠ 0 := by
      intro h0
      have hneg : (p₁ - p₂) ⨯₃ (p₃ - p₂) = -((p₂ - p₁) ⨯₃ (p₃ - p₁)) := by
        rw [cross_apply, cross_apply]; ext i; fin_cases i <;> simp <;> ring
      exact hnc (neg_eq_zero.mp (hneg ▸ h0))
    have htri₂ : a₂ < a₁ + a₃ := by
      have h := strict_triangle_ineq_3D hnc'
      simpa only [a₁, a₂, a₃, dot_sub_comm p₁ p₃, dot_sub_comm p₃ p₂, dot_sub_comm p₂ p₁,
        add_comm] using h
    rw [ht_eq]
    exact ⟨div_pos (by linarith) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith)⟩

section FaceCenter

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- Canonical interior point `x_u` of a triangular face `u : Φ.Face`, equal to `circumcenter3D`
when the face triangle is acute and `incenter3D` otherwise. -/
noncomputable def faceCenter3D (htri : Φ.IsTriangulation) (x : V → Fin 3 → ℝ) (u : Φ.Face) :
    Fin 3 → ℝ :=
  triangleCenter3D (x (triVert Φ htri u 0)) (x (triVert Φ htri u 1)) (x (triVert Φ htri u 2))

theorem faceCenter3D_def (htri : Φ.IsTriangulation) (x : V → Fin 3 → ℝ) (u : Φ.Face) :
    faceCenter3D Φ htri x u =
      triangleCenter3D (x (triVert Φ htri u 0)) (x (triVert Φ htri u 1))
        (x (triVert Φ htri u 2)) := by rfl

theorem faceCenter3D_eq_circumcenter3D_of_acute (htri : Φ.IsTriangulation) (x : V → Fin 3 → ℝ)
    (u : Φ.Face)
    (hacute : IsAcuteTriangle3D (x (triVert Φ htri u 0)) (x (triVert Φ htri u 1))
      (x (triVert Φ htri u 2))) :
    faceCenter3D Φ htri x u =
      circumcenter3D (x (triVert Φ htri u 0)) (x (triVert Φ htri u 1))
        (x (triVert Φ htri u 2)) := by
  rw [faceCenter3D_def, triangleCenter3D_eq_circumcenter3D_of_acute hacute]

theorem faceCenter3D_faceOfDart (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (x : V → Fin 3 → ℝ) (d : G.Dart) :
    faceCenter3D Φ htri x (Φ.faceOfDart ho d) =
      triangleCenter3D (x d.fst) (x d.snd) (x (oppositeVertex Φ htri ho d)) := by
  obtain ⟨h1, h2, h3⟩ := dart_vertices_eq_triVert Φ htri ho d
  rw [h1, h2, h3, faceCenter3D_def]
  generalize Fin.cast ((Φ.isTriangulation_iff.mp htri).2 (Φ.faceOfDart ho d))
    (Φ.cornerOfDart ho d).2 = i
  fin_cases i
  · rfl
  · exact (triangleCenter3D_rotate _ _ _).symm
  · exact ((triangleCenter3D_rotate _ _ _).trans (triangleCenter3D_rotate _ _ _)).symm

theorem IsOrientedImmersion.faceCenter3D_mem_faceTriangle {Φ : G.SurfaceEmbedding.{u, w}}
    {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation}
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    faceCenter3D Φ htri x u ∈ faceTriangle Φ htri x u := by
  rw [faceCenter3D_def, faceTriangle_def]
  exact triangleCenter3D_mem_openTriangle3D (isOrientedImmersion_iff.mp hori u).1

end FaceCenter

/-! ### 3. Planar face isometries and framed immersions -/

/-- Standard embedding of `ℂ ≃ ℝ²` into the `xy`-plane `ℝ² ⊂ ℝ³`: `z ↦ ![z.re, z.im, 0]`. -/
def embedComplexXY (z : ℂ) : Fin 3 → ℝ := ![z.re, z.im, 0]

theorem embedComplexXY_def (z : ℂ) : embedComplexXY z = ![z.re, z.im, 0] := by rfl

@[simp, grind =]
theorem embedComplexXY_apply_zero (z : ℂ) : embedComplexXY z 0 = z.re := by
  rw [embedComplexXY_def]; rfl

@[simp, grind =]
theorem embedComplexXY_apply_one (z : ℂ) : embedComplexXY z 1 = z.im := by
  rw [embedComplexXY_def]; rfl

@[simp, grind =]
theorem embedComplexXY_apply_two (z : ℂ) : embedComplexXY z 2 = 0 := by
  rw [embedComplexXY_def]; rfl

@[simp, grind =]
theorem embedComplexXY_add (z w : ℂ) :
    embedComplexXY (z + w) = embedComplexXY z + embedComplexXY w := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem embedComplexXY_sub (z w : ℂ) :
    embedComplexXY (z - w) = embedComplexXY z - embedComplexXY w := by
  ext i; fin_cases i <;> simp

@[grind =]
theorem embedComplexXY_smul (t : ℝ) (z : ℂ) :
    embedComplexXY (t • z) = t • embedComplexXY z := by
  ext i; fin_cases i <;> simp

theorem embedComplexXY_injective : Function.Injective embedComplexXY := by
  intro z w h
  exact Complex.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)

theorem embedComplexXY_dot (z w : ℂ) :
    embedComplexXY z ⬝ᵥ embedComplexXY w = z.re * w.re + z.im * w.im := by
  simp only [dotProduct, Fin.sum_univ_three, embedComplexXY_apply_zero,
    embedComplexXY_apply_one, embedComplexXY_apply_two]; ring

theorem embedComplexXY_cross (z w : ℂ) :
    embedComplexXY z ⨯₃ embedComplexXY w = ![0, 0, z.re * w.im - z.im * w.re] := by
  rw [cross_apply]
  ext i; fin_cases i <;> simp

/-- Open planar triangle `T^F_u ⊂ ℂ` bounded by the three corner positions `zCorner` around
face `u : Φ.Face`. -/
def openTriangle2D (z₁ z₂ z₃ : ℂ) : Set ℂ :=
  {z | ∃ a₁ a₂ a₃ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ a₁ + a₂ + a₃ = 1 ∧
    z = a₁ • z₁ + a₂ • z₂ + a₃ • z₃}

theorem openTriangle2D_def (z₁ z₂ z₃ : ℂ) :
    openTriangle2D z₁ z₂ z₃ = {z | ∃ a₁ a₂ a₃ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
      a₁ + a₂ + a₃ = 1 ∧ z = a₁ • z₁ + a₂ • z₂ + a₃ • z₃} := by rfl

@[simp, grind =]
theorem mem_openTriangle2D_iff {z₁ z₂ z₃ z : ℂ} :
    z ∈ openTriangle2D z₁ z₂ z₃ ↔ ∃ a₁ a₂ a₃ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
      a₁ + a₂ + a₃ = 1 ∧ z = a₁ • z₁ + a₂ • z₂ + a₃ • z₃ := by rfl

/-- Open planar face triangle `T^F_u` assigned to a triangular face `u : Φ.Face` by
`zCorner : Φ.toSurfaceModel.Corner → ℂ`. -/
def planarFaceTriangle {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (htri : Φ.IsTriangulation) (zCorner : Φ.toSurfaceModel.Corner → ℂ) (u : Φ.Face) : Set ℂ :=
  let hs := (Φ.isTriangulation_iff.mp htri).2 u
  openTriangle2D (zCorner ⟨u, Fin.cast hs.symm 0⟩) (zCorner ⟨u, Fin.cast hs.symm 1⟩)
    (zCorner ⟨u, Fin.cast hs.symm 2⟩)

theorem planarFaceTriangle_def {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (htri : Φ.IsTriangulation) (zCorner : Φ.toSurfaceModel.Corner → ℂ) (u : Φ.Face) :
    planarFaceTriangle Φ htri zCorner u =
      openTriangle2D (zCorner ⟨u, Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm 0⟩)
        (zCorner ⟨u, Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm 1⟩)
        (zCorner ⟨u, Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm 2⟩) := by rfl

/-- Orientation-preserving Euclidean plane-to-face isometries `ι_u(p) = (rot u).1 *ᵥ p + trans u`
mapping disjoint planar face triangles `T^F_u ⊂ ℂ` onto the 3D faces of an oriented immersion
`(x, n)` with `(rot u).1 *ᵥ ![0, 0, 1] = n u`. -/
structure FaceIsometryData {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) where
  /-- Special orthogonal linear part of `ι_u : ℝ³ → ℝ³`. -/
  rot : Φ.Face → Matrix.specialOrthogonalGroup (Fin 3) ℝ
  /-- Translation vector of `ι_u : ℝ³ → ℝ³`. -/
  trans : Φ.Face → Fin 3 → ℝ
  /-- Planar corner images `z_{u, v} ∈ ℂ` (`F` on `C` in `3d.tex`). -/
  zCorner : Φ.toSurfaceModel.Corner → ℂ
  /-- Every corner embeds onto its 3D vertex under `ι_u`. -/
  map_corner : ∀ c : Φ.toSurfaceModel.Corner,
    (rot c.1).1 *ᵥ embedComplexXY (zCorner c) + trans c.1 = x (Φ.faceVertex c.1 c.2)
  /-- `ι_u` maps the positive `z`-axis `(0, 0, 1)` linearly to the oriented normal `n u`. -/
  map_e3 : ∀ u : Φ.Face, (rot u).1 *ᵥ ![0, 0, 1] = n u
  /-- Open planar face triangles `T^F_u` are pairwise disjoint for distinct faces `u ≠ u'`. -/
  disjoint_triangles : ∀ u u' : Φ.Face, u ≠ u' →
    Disjoint (planarFaceTriangle Φ htri zCorner u) (planarFaceTriangle Φ htri zCorner u')

section FaceIsometryProps

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}

private theorem so3_transpose_mul_self (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1ᵀ * R.1 = 1 :=
  R.2.1.1

private theorem so3_dot_mulVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    (R.1 *ᵥ a) ⬝ᵥ (R.1 *ᵥ b) = a ⬝ᵥ b := by
  calc (R.1 *ᵥ a) ⬝ᵥ (R.1 *ᵥ b)
      = a ᵥ* R.1ᵀ ⬝ᵥ (R.1 *ᵥ b) := by rw [Matrix.vecMul_transpose]
    _ = a ⬝ᵥ (R.1ᵀ *ᵥ (R.1 *ᵥ b)) := (Matrix.dotProduct_mulVec a R.1ᵀ (R.1 *ᵥ b)).symm
    _ = a ⬝ᵥ ((R.1ᵀ * R.1) *ᵥ b) := by rw [Matrix.mulVec_mulVec]
    _ = a ⬝ᵥ b := by rw [so3_transpose_mul_self R, Matrix.one_mulVec]

private theorem so3_cross_mulVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    (R.1 *ᵥ a) ⨯₃ (R.1 *ᵥ b) = R.1 *ᵥ (a ⨯₃ b) :=
  Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2 a b

/-- The rigid isometry `ι_u(p) = (rot u).1 *ᵥ p + trans u` applied to `p : ℝ³`. -/
def FaceIsometryData.applyIso (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face)
    (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (iso.rot u).1 *ᵥ p + iso.trans u

theorem FaceIsometryData.applyIso_def (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face)
    (p : Fin 3 → ℝ) : iso.applyIso u p = (iso.rot u).1 *ᵥ p + iso.trans u := by rfl

theorem FaceIsometryData.applyIso_sub (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face)
    (p q : Fin 3 → ℝ) : iso.applyIso u p - iso.applyIso u q = (iso.rot u).1 *ᵥ (p - q) := by
  rw [applyIso_def, applyIso_def, Matrix.mulVec_sub]; abel

theorem FaceIsometryData.applyIso_barycentric (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face)
    {a₁ a₂ a₃ : ℝ} (hsum : a₁ + a₂ + a₃ = 1) (p₁ p₂ p₃ : Fin 3 → ℝ) :
    iso.applyIso u (a₁ • p₁ + a₂ • p₂ + a₃ • p₃) =
      a₁ • iso.applyIso u p₁ + a₂ • iso.applyIso u p₂ + a₃ • iso.applyIso u p₃ := by
  rw [applyIso_def, applyIso_def, applyIso_def, applyIso_def]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : a₁ * iso.trans u i + a₂ * iso.trans u i + a₃ * iso.trans u i = iso.trans u i := by
    calc a₁ * iso.trans u i + a₂ * iso.trans u i + a₃ * iso.trans u i
        = (a₁ + a₂ + a₃) * iso.trans u i := by ring
      _ = iso.trans u i := by rw [hsum, one_mul]
  linarith

theorem FaceIsometryData.map_triVert (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face)
    (i : Fin 3) :
    iso.applyIso u (embedComplexXY (iso.zCorner ⟨u,
      Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm i⟩)) = x (triVert Φ htri u i) := by
  rw [applyIso_def, triVert_def]
  exact iso.map_corner ⟨u, Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm i⟩

/-- Corner triple `(z₁, z₂, z₃)` around the face of a dual dart `e`, ordered along the boundary
dart `d = Φ.dualDartEquiv hstr ho hsd e`. -/
noncomputable def FaceIsometryData.cornerZ (iso : FaceIsometryData Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) (k : Fin 3) : ℂ :=
  let c := Φ.cornerOfDart ho (Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd e)
  match k with
  | 0 => iso.zCorner c
  | 1 => iso.zCorner (Φ.toSurfaceModel.nextCorner c)
  | 2 => iso.zCorner (Φ.toSurfaceModel.nextCorner (Φ.toSurfaceModel.nextCorner c))

theorem FaceIsometryData.cornerZ_def (iso : FaceIsometryData Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) (k : Fin 3) :
    iso.cornerZ hsd e k =
      let c := Φ.cornerOfDart ho (Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd e)
      match k with
      | 0 => iso.zCorner c
      | 1 => iso.zCorner (Φ.toSurfaceModel.nextCorner c)
      | 2 => iso.zCorner (Φ.toSurfaceModel.nextCorner (Φ.toSurfaceModel.nextCorner c)) := by rfl

private theorem nextCorner_cornerOfDart_tri (d : G.Dart) (hs3 : Φ.sides (Φ.faceOfDart ho d) = 3) :
    let i := Fin.cast hs3 (Φ.cornerOfDart ho d).2
    (Φ.toSurfaceModel.nextCorner (Φ.cornerOfDart ho d) =
        ⟨Φ.faceOfDart ho d, Fin.cast hs3.symm (finRotate 3 i)⟩) ∧
      (Φ.toSurfaceModel.nextCorner (Φ.toSurfaceModel.nextCorner (Φ.cornerOfDart ho d)) =
        ⟨Φ.faceOfDart ho d, Fin.cast hs3.symm (finRotate 3 (finRotate 3 i))⟩) := by
  intro i
  have h1 : ∀ (c : Φ.toSurfaceModel.Corner) (hc : Φ.sides c.1 = 3),
      Φ.toSurfaceModel.nextCorner c =
        ⟨c.1, Fin.cast hc.symm (finRotate 3 (Fin.cast hc c.2))⟩ := by
    intro c hc
    rw [Φ.toSurfaceModel.nextCorner_def]
    refine Sigma.ext rfl (Fin.heq_ext_iff rfl |>.mpr ?_)
    have hrot : ∀ (m : ℕ) (hm : m = 3) (k : Fin m),
        (finRotate m k : ℕ) = (finRotate 3 (Fin.cast hm k) : ℕ) := by
      rintro _ rfl k; fin_cases k <;> decide
    exact hrot _ hc c.2
  have hnext := h1 (Φ.cornerOfDart ho d) hs3
  have hf : (Φ.cornerOfDart ho d).1 = Φ.faceOfDart ho d := (Φ.faceOfDart_def ho d).symm
  have hcast_eq : ∀ {f₁ f₂ : Φ.Face} (hfeq : f₁ = f₂) (j₁ : Fin (Φ.sides f₁))
      (j₂ : Fin (Φ.sides f₂)), (j₁ : ℕ) = (j₂ : ℕ) →
      (⟨f₁, j₁⟩ : Φ.toSurfaceModel.Corner) = ⟨f₂, j₂⟩ := by
    rintro f₁ _ rfl j₁ j₂ hj; exact congrArg (Sigma.mk f₁) (Fin.ext hj)
  have hnext' : Φ.toSurfaceModel.nextCorner (Φ.cornerOfDart ho d) =
      ⟨Φ.faceOfDart ho d, Fin.cast hs3.symm (finRotate 3 i)⟩ := by
    rw [hnext]; exact hcast_eq hf _ _ rfl
  refine ⟨hnext', ?_⟩
  rw [hnext', h1 ⟨Φ.faceOfDart ho d, Fin.cast hs3.symm (finRotate 3 i)⟩ hs3]
  refine hcast_eq rfl _ _ ?_
  change ((finRotate 3 (finRotate 3 i) : Fin 3) : ℕ) = ((finRotate 3 (finRotate 3 i) : Fin 3) : ℕ)
  rfl

theorem FaceIsometryData.applyIso_cornerZ (iso : FaceIsometryData Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    let d := Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd e
    iso.applyIso e.fst (embedComplexXY (iso.cornerZ hsd e 0)) = x d.fst ∧
      iso.applyIso e.fst (embedComplexXY (iso.cornerZ hsd e 1)) = x d.snd ∧
      iso.applyIso e.fst (embedComplexXY (iso.cornerZ hsd e 2)) =
        x (oppositeVertex Φ htri ho d) := by
  intro d
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  have hfe : Φ.faceOfDart ho d = e.fst := Φ.faceOfDart_dualDartEquiv hstr ho hsd e
  have hs3 : Φ.sides (Φ.faceOfDart ho d) = 3 := (Φ.isTriangulation_iff.mp htri).2 _
  obtain ⟨hn1, hn2⟩ := nextCorner_cornerOfDart_tri (Φ := Φ) (ho := ho) d hs3
  obtain ⟨hv0, hv1, hv2⟩ := dart_vertices_eq_triVert Φ htri ho d
  have hmap : ∀ c : Φ.toSurfaceModel.Corner, c.1 = e.fst →
      iso.applyIso e.fst (embedComplexXY (iso.zCorner c)) = x (Φ.faceVertex c.1 c.2) := by
    intro c hc
    rw [FaceIsometryData.applyIso_def, ← hc]; exact iso.map_corner c
  have hfv_eq : ∀ {f₁ f₂ : Φ.Face} (hf : f₁ = f₂) (j₁ : Fin (Φ.sides f₁))
      (j₂ : Fin (Φ.sides f₂)), (j₁ : ℕ) = (j₂ : ℕ) →
      Φ.faceVertex f₁ j₁ = Φ.faceVertex f₂ j₂ := by
    rintro f₁ _ rfl j₁ j₂ hj; exact congrArg (Φ.faceVertex f₁) (Fin.ext hj)
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hmap (Φ.cornerOfDart ho d) ((Φ.faceOfDart_def ho d).symm.trans hfe)
    have hv : Φ.faceVertex (Φ.cornerOfDart ho d).1 (Φ.cornerOfDart ho d).2 = d.fst := by
      have hside := Φ.side_cornerOfDart ho d
      have h1 := hfv_eq (Φ.faceOfDart_def ho d).symm (Φ.cornerOfDart ho d).2
        (Fin.cast (congrArg Φ.sides (Φ.faceOfDart_def ho d).symm)
          (Φ.cornerOfDart ho d).2) rfl
      rw [h1, Φ.faceVertex_def]
      exact congrArg (fun q : G.Dart ↦ q.fst) ((congrArg (Φ.side (Φ.faceOfDart ho d))
        (Fin.ext rfl)).trans hside)
    exact h0.trans (congrArg x hv)
  · have h1 := hmap (Φ.toSurfaceModel.nextCorner (Φ.cornerOfDart ho d))
      ((congrArg Sigma.fst hn1).trans hfe)
    rw [FaceIsometryData.cornerZ_def]; dsimp only
    rw [h1, hv1, triVert_def]; congr 1
    have hsub1 := congrArg (fun c : Φ.toSurfaceModel.Corner ↦ Φ.faceVertex c.1 c.2) hn1
    dsimp only at hsub1
    exact hsub1.trans (hfv_eq rfl _ _ rfl)
  · have h2 := hmap (Φ.toSurfaceModel.nextCorner
        (Φ.toSurfaceModel.nextCorner (Φ.cornerOfDart ho d)))
      ((congrArg Sigma.fst hn2).trans hfe)
    rw [FaceIsometryData.cornerZ_def]; dsimp only
    rw [h2, hv2, triVert_def]; congr 1
    have hsub2 := congrArg (fun c : Φ.toSurfaceModel.Corner ↦ Φ.faceVertex c.1 c.2) hn2
    dsimp only at hsub2
    exact hsub2.trans (hfv_eq rfl _ _ rfl)

/-- Under an oriented immersion `(x, n)`, `FaceIsometryData` automatically forces clockwise
complex orientation around every triangular face (`((z₃ - z₁)/(z₁ - z₂)).im > 0`, i.e.
`(z₂ - z₁, z₃ - z₁)` has strictly negative 2D determinant), exact side lengths, and exact interior
angle match with `oppositeFaceAngle`. -/
theorem FaceIsometryData.clockwise_and_angles (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (hsd : Φ.IsSimpleDual)
    (e : Φ.dualGraph.Dart) :
    let d := Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd e
    let z₁ := iso.cornerZ hsd e 0
    let z₂ := iso.cornerZ hsd e 1
    let z₃ := iso.cornerZ hsd e 2
    0 < ‖z₁ - z₂‖ ∧
      ‖z₁ - z₂‖ = √((x d.fst - x d.snd) ⬝ᵥ (x d.fst - x d.snd)) ∧
      0 < ((z₃ - z₁) / (z₁ - z₂)).im ∧
      Real.arccos (((z₁.re - z₃.re) * (z₂.re - z₃.re) +
        (z₁.im - z₃.im) * (z₂.im - z₃.im)) / (‖z₁ - z₃‖ * ‖z₂ - z₃‖)) =
        oppositeFaceAngle Φ htri ho hsd x e := by
  intro d z₁ z₂ z₃
  obtain ⟨hm0, hm1, hm2⟩ := iso.applyIso_cornerZ hsd e
  set R := iso.rot e.fst
  have h12_sub : x d.fst - x d.snd = R.1 *ᵥ embedComplexXY (z₁ - z₂) := by
    rw [← hm0, ← hm1, iso.applyIso_sub, embedComplexXY_sub]
  have h21_sub : x d.snd - x d.fst = R.1 *ᵥ embedComplexXY (z₂ - z₁) := by
    rw [← hm1, ← hm0, iso.applyIso_sub, embedComplexXY_sub]
  have h31_sub : x (oppositeVertex Φ htri ho d) - x d.fst =
      R.1 *ᵥ embedComplexXY (z₃ - z₁) := by
    rw [← hm2, ← hm0, iso.applyIso_sub, embedComplexXY_sub]
  have hdot12 : (x d.fst - x d.snd) ⬝ᵥ (x d.fst - x d.snd) =
      (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by
    rw [h12_sub, so3_dot_mulVec, embedComplexXY_dot]; simp; ring
  have hnorm12 : ‖z₁ - z₂‖ = √((x d.fst - x d.snd) ⬝ᵥ (x d.fst - x d.snd)) := by
    rw [hdot12, Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have hne12 : z₁ - z₂ ≠ 0 := fun h ↦ by
    have hsub : x d.fst - x d.snd = 0 := by
      rw [h12_sub, h, show embedComplexXY 0 = 0 by
        ext i; fin_cases i <;> simp, Matrix.mulVec_zero]
    exact hori.dart_fst_ne_snd d (sub_eq_zero.mp hsub)
  have hpos12 : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr hne12
  have hdet : (Matrix.of ![x d.snd - x d.fst, x (oppositeVertex Φ htri ho d) - x d.fst,
      n (Φ.faceOfDart ho d)]).det =
      ((z₂.re - z₁.re) * (z₃.im - z₁.im) - (z₂.im - z₁.im) * (z₃.re - z₁.re)) := by
    have hf : Φ.faceOfDart ho d = e.fst :=
      Φ.faceOfDart_dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd e
    have htp := triple_product_eq_det (R.1 *ᵥ embedComplexXY (z₂ - z₁))
      (R.1 *ᵥ embedComplexXY (z₃ - z₁)) (R.1 *ᵥ ![0, 0, 1])
    rw [hf, ← iso.map_e3 e.fst, h21_sub, h31_sub]
    have hdet' : (Matrix.of ![R.1 *ᵥ embedComplexXY (z₂ - z₁),
        R.1 *ᵥ embedComplexXY (z₃ - z₁), R.1 *ᵥ ![0, 0, 1]]).det =
        (R.1 *ᵥ embedComplexXY (z₂ - z₁)) ⬝ᵥ
          ((R.1 *ᵥ embedComplexXY (z₃ - z₁)) ⨯₃ (R.1 *ᵥ ![0, 0, 1])) := htp.symm
    rw [hdet', triple_product_permutation, triple_product_permutation, so3_cross_mulVec,
      so3_dot_mulVec, embedComplexXY_cross]
    simp only [dotProduct, Fin.sum_univ_three]
    simp
  have hdet_neg := hori.det_dart_neg d
  rw [hdet] at hdet_neg
  have him : 0 < ((z₃ - z₁) / (z₁ - z₂)).im := by
    have hns_pos : 0 < Complex.normSq (z₁ - z₂) := Complex.normSq_pos.mpr hne12
    have hnum : 0 < (z₃.im - z₁.im) * (z₁.re - z₂.re) - (z₃.re - z₁.re) * (z₁.im - z₂.im) := by
      linarith
    rw [Complex.div_im, ← sub_div]
    exact div_pos hnum hns_pos
  refine ⟨hpos12, hnorm12, him, ?_⟩
  rw [oppositeFaceAngle_def]
  have h13_sub : x d.fst - x (oppositeVertex Φ htri ho d) = R.1 *ᵥ embedComplexXY (z₁ - z₃) := by
    rw [← hm0, ← hm2, iso.applyIso_sub, embedComplexXY_sub]
  have h23_sub : x d.snd - x (oppositeVertex Φ htri ho d) = R.1 *ᵥ embedComplexXY (z₂ - z₃) := by
    rw [← hm1, ← hm2, iso.applyIso_sub, embedComplexXY_sub]
  have hn13 : √((x d.fst - x (oppositeVertex Φ htri ho d)) ⬝ᵥ
      (x d.fst - x (oppositeVertex Φ htri ho d))) = ‖z₁ - z₃‖ := by
    rw [h13_sub, so3_dot_mulVec, embedComplexXY_dot, Complex.norm_def, Complex.normSq_apply]
  have hn23 : √((x d.snd - x (oppositeVertex Φ htri ho d)) ⬝ᵥ
      (x d.snd - x (oppositeVertex Φ htri ho d))) = ‖z₂ - z₃‖ := by
    rw [h23_sub, so3_dot_mulVec, embedComplexXY_dot, Complex.norm_def, Complex.normSq_apply]
  have hdot : (x d.fst - x (oppositeVertex Φ htri ho d)) ⬝ᵥ
      (x d.snd - x (oppositeVertex Φ htri ho d)) =
      (z₁.re - z₃.re) * (z₂.re - z₃.re) + (z₁.im - z₃.im) * (z₂.im - z₃.im) := by
    rw [h13_sub, h23_sub, so3_dot_mulVec, embedComplexXY_dot]; simp
  dsimp only
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hn13, hn23, hdot]
  congr 1; ring

/-- The unique planar center `zFace u : ℂ` inside `openTriangle2D` whose image under `ι_u` is
`faceCenter3D Φ htri x u`. -/
noncomputable def FaceIsometryData.zFace (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face) : ℂ :=
  let hs := (Φ.isTriangulation_iff.mp htri).2 u
  let z₀ := iso.zCorner ⟨u, Fin.cast hs.symm 0⟩
  let z₁ := iso.zCorner ⟨u, Fin.cast hs.symm 1⟩
  let z₂ := iso.zCorner ⟨u, Fin.cast hs.symm 2⟩
  let p := triangleCenter3D (embedComplexXY z₀) (embedComplexXY z₁) (embedComplexXY z₂)
  ⟨p 0, p 1⟩

theorem FaceIsometryData.zFace_def (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face) :
    iso.zFace u =
      let hs := (Φ.isTriangulation_iff.mp htri).2 u
      let z₀ := iso.zCorner ⟨u, Fin.cast hs.symm 0⟩
      let z₁ := iso.zCorner ⟨u, Fin.cast hs.symm 1⟩
      let z₂ := iso.zCorner ⟨u, Fin.cast hs.symm 2⟩
      let p := triangleCenter3D (embedComplexXY z₀) (embedComplexXY z₁) (embedComplexXY z₂)
      ⟨p 0, p 1⟩ := by rfl

private theorem embedComplexXY_triangleCenter3D (z₀ z₁ z₂ : ℂ) :
    let p := triangleCenter3D (embedComplexXY z₀) (embedComplexXY z₁) (embedComplexXY z₂)
    embedComplexXY ⟨p 0, p 1⟩ = p := by
  intro p
  have hp2 : p 2 = 0 := by
    classical
    dsimp only [p]
    rw [triangleCenter3D_def]
    split_ifs
    · simp only [circumcenter3D_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        embedComplexXY_apply_two]; ring
    · simp only [incenter3D_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        embedComplexXY_apply_two]; ring
  ext i; fin_cases i
  · exact embedComplexXY_apply_zero _
  · exact embedComplexXY_apply_one _
  · exact (embedComplexXY_apply_two _).trans hp2.symm

private theorem triangleCenter3D_applyIso (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face)
    (p₀ p₁ p₂ : Fin 3 → ℝ) (hnc : (p₁ - p₀) ⨯₃ (p₂ - p₀) ≠ 0) :
    triangleCenter3D (iso.applyIso u p₀) (iso.applyIso u p₁) (iso.applyIso u p₂) =
      iso.applyIso u (triangleCenter3D p₀ p₁ p₂) := by
  have hiso_dot : ∀ a b c d : Fin 3 → ℝ,
      (iso.applyIso u a - iso.applyIso u b) ⬝ᵥ (iso.applyIso u c - iso.applyIso u d) =
        (a - b) ⬝ᵥ (c - d) := fun a b c d ↦ by
    rw [iso.applyIso_sub, iso.applyIso_sub, so3_dot_mulVec]
  have hac_iff : IsAcuteTriangle3D (iso.applyIso u p₀) (iso.applyIso u p₁) (iso.applyIso u p₂) ↔
      IsAcuteTriangle3D p₀ p₁ p₂ := by
    simp only [isAcuteTriangle3D_iff, hiso_dot]
  by_cases hac : IsAcuteTriangle3D p₀ p₁ p₂
  · rw [triangleCenter3D_eq_circumcenter3D_of_acute (hac_iff.mpr hac),
      triangleCenter3D_eq_circumcenter3D_of_acute hac]
    simp only [circumcenter3D_def, hiso_dot]
    set s₁ := ((p₁ - p₂) ⬝ᵥ (p₁ - p₂)) * ((p₁ - p₀) ⬝ᵥ (p₂ - p₀))
    set s₂ := ((p₂ - p₀) ⬝ᵥ (p₂ - p₀)) * ((p₂ - p₁) ⬝ᵥ (p₀ - p₁))
    set s₃ := ((p₀ - p₁) ⬝ᵥ (p₀ - p₁)) * ((p₀ - p₂) ⬝ᵥ (p₁ - p₂))
    set S := s₁ + s₂ + s₃
    have hS_ne : S ≠ 0 := by
      have hid : S = 2 * (((p₁ - p₀) ⨯₃ (p₂ - p₀)) ⬝ᵥ ((p₁ - p₀) ⨯₃ (p₂ - p₀))) := by
        rw [cross_dot_cross]
        simp only [S, s₁, s₂, s₃, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
        ring
      rw [hid]; exact (mul_pos two_pos (dot_self_pos_of_ne_zero hnc)).ne'
    exact (iso.applyIso_barycentric u
      (by rw [← add_div, ← add_div, div_self hS_ne]) p₀ p₁ p₂).symm
  · rw [triangleCenter3D_eq_incenter3D_of_not_acute (fun h ↦ hac (hac_iff.mp h)),
      triangleCenter3D_eq_incenter3D_of_not_acute hac]
    simp only [incenter3D_def, hiso_dot]
    set a₁ := √((p₁ - p₂) ⬝ᵥ (p₁ - p₂))
    set a₂ := √((p₂ - p₀) ⬝ᵥ (p₂ - p₀))
    set a₃ := √((p₀ - p₁) ⬝ᵥ (p₀ - p₁))
    set P := a₁ + a₂ + a₃
    have h30 : p₀ - p₁ ≠ 0 := fun h ↦
      hnc (by rw [← cross_anticomm, sub_eq_zero.mp h, sub_self, map_zero, neg_zero])
    have ha₃_pos : 0 < a₃ := Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero h30)
    have hP_pos : 0 < P := by
      have : 0 ≤ a₁ := Real.sqrt_nonneg _
      have : 0 ≤ a₂ := Real.sqrt_nonneg _
      linarith
    exact (iso.applyIso_barycentric u
      (by rw [← add_div, ← add_div, div_self hP_pos.ne']) p₀ p₁ p₂).symm

theorem FaceIsometryData.applyIso_zFace (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    iso.applyIso u (embedComplexXY (iso.zFace u)) = faceCenter3D Φ htri x u := by
  set hs := (Φ.isTriangulation_iff.mp htri).2 u
  set w₀ := embedComplexXY (iso.zCorner ⟨u, Fin.cast hs.symm 0⟩)
  set w₁ := embedComplexXY (iso.zCorner ⟨u, Fin.cast hs.symm 1⟩)
  set w₂ := embedComplexXY (iso.zCorner ⟨u, Fin.cast hs.symm 2⟩)
  have hnc3 : (x (triVert Φ htri u 1) - x (triVert Φ htri u 0)) ⨯₃
      (x (triVert Φ htri u 2) - x (triVert Φ htri u 0)) ≠ 0 :=
    (isOrientedImmersion_iff.mp hori u).1
  have hnc2 : (w₁ - w₀) ⨯₃ (w₂ - w₀) ≠ 0 := fun h0 ↦ hnc3 <| by
    rw [← iso.map_triVert u 0, ← iso.map_triVert u 1, ← iso.map_triVert u 2,
      iso.applyIso_sub, iso.applyIso_sub, so3_cross_mulVec, h0, Matrix.mulVec_zero]
  rw [zFace_def, embedComplexXY_triangleCenter3D, ← triangleCenter3D_applyIso iso u _ _ _ hnc2,
    iso.map_triVert u 0, iso.map_triVert u 1, iso.map_triVert u 2, faceCenter3D_def]

theorem FaceIsometryData.zFace_mem_planarFaceTriangle (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    iso.zFace u ∈ planarFaceTriangle Φ htri iso.zCorner u := by
  set hs := (Φ.isTriangulation_iff.mp htri).2 u
  set w₀ := embedComplexXY (iso.zCorner ⟨u, Fin.cast hs.symm 0⟩)
  set w₁ := embedComplexXY (iso.zCorner ⟨u, Fin.cast hs.symm 1⟩)
  set w₂ := embedComplexXY (iso.zCorner ⟨u, Fin.cast hs.symm 2⟩)
  have hnc3 : (x (triVert Φ htri u 1) - x (triVert Φ htri u 0)) ⨯₃
      (x (triVert Φ htri u 2) - x (triVert Φ htri u 0)) ≠ 0 :=
    (isOrientedImmersion_iff.mp hori u).1
  have hnc2 : (w₁ - w₀) ⨯₃ (w₂ - w₀) ≠ 0 := fun h0 ↦ hnc3 <| by
    rw [← iso.map_triVert u 0, ← iso.map_triVert u 1, ← iso.map_triVert u 2,
      iso.applyIso_sub, iso.applyIso_sub, so3_cross_mulVec, h0, Matrix.mulVec_zero]
  obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, hp⟩ :=
    (mem_openTriangle3D_iff.mp (triangleCenter3D_mem_openTriangle3D hnc2))
  rw [planarFaceTriangle_def, mem_openTriangle2D_iff]
  refine ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, ?_⟩
  apply embedComplexXY_injective
  rw [embedComplexXY_add, embedComplexXY_add, embedComplexXY_smul, embedComplexXY_smul,
    embedComplexXY_smul, FaceIsometryData.zFace_def, embedComplexXY_triangleCenter3D]
  exact hp

/-- Orthogonal projection `zPort e ∈ ℂ` of `zFace e.fst` onto the straight boundary side
`[cornerZ hsd e 0, cornerZ hsd e 1]`. -/
noncomputable def FaceIsometryData.zPort (iso : FaceIsometryData Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) : ℂ :=
  let z₁ := iso.cornerZ hsd e 0
  let z₂ := iso.cornerZ hsd e 1
  let z₃ := iso.cornerZ hsd e 2
  let t := triangleCenterProjParam (embedComplexXY z₁) (embedComplexXY z₂) (embedComplexXY z₃)
  (1 - t) • z₁ + t • z₂

theorem FaceIsometryData.zPort_def (iso : FaceIsometryData Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    iso.zPort hsd e =
      let z₁ := iso.cornerZ hsd e 0
      let z₂ := iso.cornerZ hsd e 1
      let z₃ := iso.cornerZ hsd e 2
      let t := triangleCenterProjParam (embedComplexXY z₁) (embedComplexXY z₂) (embedComplexXY z₃)
      (1 - t) • z₁ + t • z₂ := by rfl

/-- Squared side-length parameter `ρ_{uu'}^2 = ‖z₁ - z₂‖` (so `ρ_{uu'} = √‖z₁ - z₂‖`). -/
noncomputable def FaceIsometryData.edgeRhoSq (iso : FaceIsometryData Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) : ℝ :=
  ‖iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1‖

theorem FaceIsometryData.edgeRhoSq_def (iso : FaceIsometryData Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    iso.edgeRhoSq hsd e = ‖iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1‖ := by rfl

/-- Edge-length parameter `ρ_{uu'} = √‖z₁ - z₂‖` appearing in the spectral vectors `φ^{u, ±}`. -/
noncomputable def FaceIsometryData.edgeRho (iso : FaceIsometryData Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) : ℝ :=
  √(iso.edgeRhoSq hsd e)

theorem FaceIsometryData.edgeRho_def (iso : FaceIsometryData Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    iso.edgeRho hsd e = √(iso.edgeRhoSq hsd e) := by rfl

/-- Orientation angle `β_{uu'} = arg(z_{uv₁} - z_{uv₂})` of the shared primal edge in face `u`. -/
noncomputable def FaceIsometryData.betaAngle (iso : FaceIsometryData Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) : ℝ :=
  Complex.arg (iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1)

theorem FaceIsometryData.betaAngle_def (iso : FaceIsometryData Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    iso.betaAngle hsd e = Complex.arg (iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1) := by rfl

theorem FaceIsometryData.edgeRho_pos (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (hsd : Φ.IsSimpleDual)
    (e : Φ.dualGraph.Dart) : 0 < iso.edgeRho hsd e :=
  Real.sqrt_pos.mpr (iso.clockwise_and_angles hori hsd e).1

theorem FaceIsometryData.edgeRhoSq_symm (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (hsd : Φ.IsSimpleDual)
    (e : Φ.dualGraph.Dart) : iso.edgeRhoSq hsd e.symm = iso.edgeRhoSq hsd e := by
  have h1 := (iso.clockwise_and_angles hori hsd e).2.1
  have h2 := (iso.clockwise_and_angles hori hsd e.symm).2.1
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  have hd : Φ.dualDartEquiv hstr ho hsd e.symm = (Φ.dualDartEquiv hstr ho hsd e).symm :=
    Φ.dualDartEquiv_map_symm hstr ho hsd e
  rw [FaceIsometryData.edgeRhoSq_def, FaceIsometryData.edgeRhoSq_def, h1, h2, hd]
  change √((x (Φ.dualDartEquiv hstr ho hsd e).snd -
      x (Φ.dualDartEquiv hstr ho hsd e).fst) ⬝ᵥ
    (x (Φ.dualDartEquiv hstr ho hsd e).snd -
      x (Φ.dualDartEquiv hstr ho hsd e).fst)) =
    √((x (Φ.dualDartEquiv hstr ho hsd e).fst -
      x (Φ.dualDartEquiv hstr ho hsd e).snd) ⬝ᵥ
    (x (Φ.dualDartEquiv hstr ho hsd e).fst -
      x (Φ.dualDartEquiv hstr ho hsd e).snd))
  rw [dot_sub_comm]

theorem FaceIsometryData.edgeRho_symm (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (hsd : Φ.IsSimpleDual)
    (e : Φ.dualGraph.Dart) : iso.edgeRho hsd e.symm = iso.edgeRho hsd e := by
  rw [edgeRho_def, edgeRho_def, iso.edgeRhoSq_symm hori hsd e]

theorem FaceIsometryData.exp_I_mul_betaAngle (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (hsd : Φ.IsSimpleDual)
    (e : Φ.dualGraph.Dart) :
    Complex.exp (Complex.I * (iso.betaAngle hsd e : ℂ)) =
      (iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1) / (iso.edgeRhoSq hsd e : ℂ) := by
  have hpos := (iso.clockwise_and_angles hori hsd e).1
  rw [betaAngle_def, edgeRhoSq_def]
  set w := iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1
  have hmul : (‖w‖ : ℂ) * Complex.exp (Complex.I * (w.arg : ℂ)) = w := by
    rw [mul_comm Complex.I _]; exact Complex.norm_mul_exp_arg_mul_I w
  have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hmul)

private theorem zFace_eq_triangleCenter3D_cornerZ (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    embedComplexXY (iso.zFace e.fst) =
      triangleCenter3D (embedComplexXY (iso.cornerZ hsd e 0))
        (embedComplexXY (iso.cornerZ hsd e 1)) (embedComplexXY (iso.cornerZ hsd e 2)) := by
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  set d := Φ.dualDartEquiv hstr ho hsd e
  have hfe : Φ.faceOfDart ho d = e.fst := Φ.faceOfDart_dualDartEquiv hstr ho hsd e
  obtain ⟨hm0, hm1, hm2⟩ := iso.applyIso_cornerZ hsd e
  have hnc2 : (embedComplexXY (iso.cornerZ hsd e 1) - embedComplexXY (iso.cornerZ hsd e 0)) ⨯₃
      (embedComplexXY (iso.cornerZ hsd e 2) - embedComplexXY (iso.cornerZ hsd e 0)) ≠ 0 := by
    intro h0
    have hcr : (x d.snd - x d.fst) ⨯₃ (x (oppositeVertex Φ htri ho d) - x d.fst) = 0 := by
      rw [← hm0, ← hm1, ← hm2, iso.applyIso_sub, iso.applyIso_sub, so3_cross_mulVec, h0,
        Matrix.mulVec_zero]
    exact hori.cross_dart_ne_zero d hcr
  have hf_eq : faceCenter3D Φ htri x e.fst =
      iso.applyIso e.fst (triangleCenter3D (embedComplexXY (iso.cornerZ hsd e 0))
        (embedComplexXY (iso.cornerZ hsd e 1)) (embedComplexXY (iso.cornerZ hsd e 2))) := by
    rw [← hfe, faceCenter3D_faceOfDart Φ htri ho x d, ← hm0, ← hm1, ← hm2, hfe,
      triangleCenter3D_applyIso iso e.fst _ _ _ hnc2]
  rw [← iso.applyIso_zFace hori e.fst, FaceIsometryData.applyIso_def,
    FaceIsometryData.applyIso_def, add_left_inj] at hf_eq
  have hmul := congrArg ((iso.rot e.fst).1ᵀ *ᵥ ·) hf_eq
  simpa only [Matrix.mulVec_mulVec, so3_transpose_mul_self (iso.rot e.fst),
    Matrix.one_mulVec] using hmul

/-- Under an oriented immersion, `zPort hsd e` lies strictly in the open segment between
`cornerZ hsd e 0` and `cornerZ hsd e 1`, `zPort hsd e ≠ zFace e.fst`, and the outward spoke
`zPort hsd e - zFace e.fst` is a strictly positive real multiple of
`-i * exp(i * betaAngle hsd e)`. -/
theorem FaceIsometryData.zPort_mem_openSegment_and_spoke (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (hsd : Φ.IsSimpleDual)
    (e : Φ.dualGraph.Dart) :
    iso.zPort hsd e ∈ openSegment ℝ (iso.cornerZ hsd e 0) (iso.cornerZ hsd e 1) ∧
      iso.zPort hsd e ≠ iso.zFace e.fst ∧
      ∃ h_e : ℝ, 0 < h_e ∧
        iso.zPort hsd e - iso.zFace e.fst =
          (h_e : ℂ) * (-Complex.I * Complex.exp (Complex.I * (iso.betaAngle hsd e : ℂ))) ∧
        Complex.exp (Complex.I * (Complex.arg (iso.zPort hsd e - iso.zFace e.fst) : ℂ)) =
          -Complex.I * Complex.exp (Complex.I * (iso.betaAngle hsd e : ℂ)) := by
  set z₁ := iso.cornerZ hsd e 0
  set z₂ := iso.cornerZ hsd e 1
  set z₃ := iso.cornerZ hsd e 2
  set p₁ := embedComplexXY z₁; set p₂ := embedComplexXY z₂; set p₃ := embedComplexXY z₃
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  set d := Φ.dualDartEquiv hstr ho hsd e
  have hnc : (p₂ - p₁) ⨯₃ (p₃ - p₁) ≠ 0 := by
    intro h0
    obtain ⟨hm0, hm1, hm2⟩ := iso.applyIso_cornerZ hsd e
    have hcr : (x d.snd - x d.fst) ⨯₃ (x (oppositeVertex Φ htri ho d) - x d.fst) = 0 := by
      rw [← hm0, ← hm1, ← hm2, iso.applyIso_sub, iso.applyIso_sub, so3_cross_mulVec, h0,
        Matrix.mulVec_zero]
    exact hori.cross_dart_ne_zero d hcr
  obtain ⟨⟨ht0, ht1⟩, horth⟩ := triangleCenterProjParam_mem_Ioo_and_orth hnc
  set t := triangleCenterProjParam p₁ p₂ p₃
  have hzport_seg : iso.zPort hsd e ∈ openSegment ℝ z₁ z₂ :=
    ⟨1 - t, t, sub_pos.mpr ht1, ht0, sub_add_cancel 1 t, by rw [FaceIsometryData.zPort_def]⟩
  have hcw := iso.clockwise_and_angles hori hsd e
  have hpos12 : 0 < ‖z₁ - z₂‖ := hcw.1
  have him_pos : 0 < ((z₃ - z₁) / (z₁ - z₂)).im := hcw.2.2.1
  have hzface_eq' : embedComplexXY (iso.zFace e.fst) = triangleCenter3D p₁ p₂ p₃ :=
    zFace_eq_triangleCenter3D_cornerZ iso hori hsd e
  have hperp_re : (iso.zPort hsd e - iso.zFace e.fst).re * (z₁.re - z₂.re) +
      (iso.zPort hsd e - iso.zFace e.fst).im * (z₁.im - z₂.im) = 0 := by
    have hproj : embedComplexXY (iso.zPort hsd e) = (1 - t) • p₁ + t • p₂ := by
      rw [FaceIsometryData.zPort_def, embedComplexXY_add, embedComplexXY_smul, embedComplexXY_smul]
    have hdot0 : (embedComplexXY (iso.zPort hsd e) - embedComplexXY (iso.zFace e.fst)) ⬝ᵥ
        (p₂ - p₁) = 0 := by
      rw [hproj, hzface_eq', dotProduct_comm]
      have hneg : (p₂ - p₁) ⬝ᵥ ((1 - t) • p₁ + t • p₂ - triangleCenter3D p₁ p₂ p₃) =
          -((triangleCenter3D p₁ p₂ p₃ - ((1 - t) • p₁ + t • p₂)) ⬝ᵥ (p₂ - p₁)) := by
        rw [dotProduct_comm, ← neg_dotProduct]; congr 1; abel
      rw [hneg, horth, neg_zero]
    rw [← embedComplexXY_sub, show p₂ - p₁ = -embedComplexXY (z₁ - z₂) by
      rw [embedComplexXY_sub]; abel, dotProduct_neg, neg_eq_zero, embedComplexXY_dot] at hdot0
    exact hdot0
  have hcw_det : 0 < (z₁.re - z₂.re) * (z₃.im - z₁.im) -
      (z₁.im - z₂.im) * (z₃.re - z₁.re) := by
    have hne12 : z₁ - z₂ ≠ 0 := by
      intro heq; rw [heq, norm_zero] at hpos12; exact lt_irrefl 0 hpos12
    have hns := Complex.normSq_pos.mpr hne12
    rw [Complex.div_im, ← sub_div] at him_pos
    have hnum := (div_pos_iff_of_pos_right hns).mp him_pos
    simp only [Complex.sub_re, Complex.sub_im] at hnum; linarith
  have hcross_sign :
      0 < (iso.zPort hsd e - iso.zFace e.fst).re * (z₁.im - z₂.im) -
        (iso.zPort hsd e - iso.zFace e.fst).im * (z₁.re - z₂.re) := by
    have hz3_mem : ∃ b₁ b₂ b₃ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ b₁ + b₂ + b₃ = 1 ∧
        iso.zFace e.fst = b₁ • z₁ + b₂ • z₂ + b₃ • z₃ := by
      obtain ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hsb, hp⟩ :=
        mem_openTriangle3D_iff.mp (triangleCenter3D_mem_openTriangle3D hnc)
      refine ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hsb, embedComplexXY_injective ?_⟩
      rw [embedComplexXY_add, embedComplexXY_add, embedComplexXY_smul, embedComplexXY_smul,
        embedComplexXY_smul, hzface_eq', hp]
    rcases hz3_mem with ⟨b₁, b₂, b₃, -, -, hb₃, hsb, hzf⟩
    have hzf_sub : iso.zFace e.fst = z₁ + b₂ • (z₂ - z₁) + b₃ • (z₃ - z₁) := by
      rw [hzf, show b₁ = 1 - b₂ - b₃ by linarith]
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hzp_sub : iso.zPort hsd e = z₁ + t • (z₂ - z₁) := by
      rw [FaceIsometryData.zPort_def]
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hdiff : iso.zPort hsd e - iso.zFace e.fst = (t - b₂) • (z₂ - z₁) - b₃ • (z₃ - z₁) := by
      rw [hzp_sub, hzf_sub]
      simp only [Complex.real_smul, Complex.ofReal_sub]; ring
    have hre : (iso.zPort hsd e - iso.zFace e.fst).re =
        (t - b₂) * (z₂.re - z₁.re) - b₃ * (z₃.re - z₁.re) := by
      rw [hdiff]; simp [Complex.real_smul]
    have him : (iso.zPort hsd e - iso.zFace e.fst).im =
        (t - b₂) * (z₂.im - z₁.im) - b₃ * (z₃.im - z₁.im) := by
      rw [hdiff]; simp [Complex.real_smul]
    rw [hre, him]
    have hid : ((t - b₂) * (z₂.re - z₁.re) - b₃ * (z₃.re - z₁.re)) * (z₁.im - z₂.im) -
        ((t - b₂) * (z₂.im - z₁.im) - b₃ * (z₃.im - z₁.im)) * (z₁.re - z₂.re) =
        b₃ * ((z₁.re - z₂.re) * (z₃.im - z₁.im) - (z₁.im - z₂.im) * (z₃.re - z₁.re)) := by
      ring
    rw [hid]; exact mul_pos hb₃ hcw_det
  set v := iso.zPort hsd e - iso.zFace e.fst
  set u := -Complex.I * Complex.exp (Complex.I * (iso.betaAngle hsd e : ℂ))
  have hu_eq : u = (-Complex.I * (z₁ - z₂)) / (iso.edgeRhoSq hsd e : ℂ) := by
    rw [show u = -Complex.I * Complex.exp (Complex.I * (iso.betaAngle hsd e : ℂ)) from rfl,
      iso.exp_I_mul_betaAngle hori hsd e]
    ring
  have hrho_pos : 0 < iso.edgeRhoSq hsd e := by rw [FaceIsometryData.edgeRhoSq_def]; exact hpos12
  have hu_re : u.re = (z₁.im - z₂.im) / iso.edgeRhoSq hsd e := by
    rw [hu_eq, Complex.div_ofReal_re]; simp
  have hu_im : u.im = -(z₁.re - z₂.re) / iso.edgeRhoSq hsd e := by
    rw [hu_eq, Complex.div_ofReal_im]; simp
  have h_cross_uv : v.re * u.im - v.im * u.re =
      -((v.re * (z₁.re - z₂.re) + v.im * (z₁.im - z₂.im)) / iso.edgeRhoSq hsd e) := by
    rw [hu_re, hu_im]; ring
  have h_im_div : (v / u).im = 0 := by
    have hu_norm : Complex.normSq u = 1 := by
      rw [Complex.normSq_eq_norm_sq, show ‖u‖ = 1 by
        simp only [u, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_exp_I_mul_ofReal]]
      norm_num
    rw [Complex.div_im, hu_norm, div_one, div_one]
    have h0 : v.im * u.re - v.re * u.im = -(v.re * u.im - v.im * u.re) := by ring
    rw [h0, h_cross_uv, neg_neg, hperp_re, zero_div]
  have h_re_div : 0 < (v / u).re := by
    have hu_norm : Complex.normSq u = 1 := by
      rw [Complex.normSq_eq_norm_sq, show ‖u‖ = 1 by
        simp only [u, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_exp_I_mul_ofReal]]
      norm_num
    rw [Complex.div_re, hu_norm, div_one, div_one, hu_re, hu_im]
    have hid : v.re * ((z₁.im - z₂.im) / iso.edgeRhoSq hsd e) +
        v.im * (-(z₁.re - z₂.re) / iso.edgeRhoSq hsd e) =
        (v.re * (z₁.im - z₂.im) - v.im * (z₁.re - z₂.re)) / iso.edgeRhoSq hsd e := by
      ring
    rw [hid]
    exact div_pos (by linarith) hrho_pos
  set h_e := (v / u).re
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm : ‖u‖ = 1 := by
      simp only [u, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_exp_I_mul_ofReal]
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hv_eq : v = (h_e : ℂ) * u := by
    have hvu : v / u = (h_e : ℂ) := Complex.ext rfl h_im_div
    rw [← hvu, div_mul_cancel₀ _ hu_ne]
  have hv_ne : v ≠ 0 := by
    rw [hv_eq]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h_re_div.ne') hu_ne
  have hexp_eq : Complex.exp (Complex.I * (Complex.arg v : ℂ)) = u := by
    have hnorm_v : ‖v‖ = h_e := by
      rw [hv_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h_re_div.le,
        show ‖u‖ = 1 by
          simp only [u, norm_mul, norm_neg, Complex.norm_I, one_mul,
            Complex.norm_exp_I_mul_ofReal], mul_one]
    have hmul := Complex.norm_mul_exp_arg_mul_I v
    rw [hnorm_v, mul_comm (Complex.arg v : ℂ) Complex.I] at hmul
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h_re_div.ne') (hmul.trans hv_eq)
  exact ⟨hzport_seg, sub_ne_zero.mp hv_ne, h_e, h_re_div, hv_eq, hexp_eq⟩

/-- Unit frame vector `r_u = (rot u).1 *ᵥ ![0, 1, 0]` (`ι_u(i) - ι_u(0)` in `3d.tex:523`)
associated to a planar decomposition `FaceIsometryData`. -/
def FaceIsometryData.frameVec (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face) :
    Fin 3 → ℝ :=
  (iso.rot u).1 *ᵥ ![0, 1, 0]

theorem FaceIsometryData.frameVec_def (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face) :
    iso.frameVec u = (iso.rot u).1 *ᵥ ![0, 1, 0] := by rfl

/-- Any `FaceIsometryData` on an oriented immersion induces a framed immersion `(x, n, r_u)`. -/
theorem FaceIsometryData.isFramedImmersion (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) :
    IsFramedImmersion Φ htri ho x n iso.frameVec := by
  refine isFramedImmersion_iff.mpr ⟨hori, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [frameVec_def, so3_dot_mulVec]; simp [dotProduct, Fin.sum_univ_three]
  · rw [← iso.map_e3 u, frameVec_def, so3_dot_mulVec]; simp [dotProduct, Fin.sum_univ_three]

/-- **Plane-Rotation Relation (`3d.tex:535–543`)**: in the face frame `(r_u, n_u × r_u)` of
`e.fst`, the unit primal edge vector `dualDartAxisVec` equals the rotation of `r_u` around `n_u`
by `ψ_{uu'} = β_{uu'} - π / 2`. -/
theorem FaceIsometryData.dualDartAxisVec_eq_rotate_frameVec
    (iso : FaceIsometryData Φ htri ho x n) (hori : IsOrientedImmersion Φ htri ho x n)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    dualDartAxisVec Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x e =
      Real.cos (iso.betaAngle hsd e - π / 2) • iso.frameVec e.fst +
        Real.sin (iso.betaAngle hsd e - π / 2) • (n e.fst ⨯₃ iso.frameVec e.fst) := by
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  set d := Φ.dualDartEquiv hstr ho hsd e
  set z₁ := iso.cornerZ hsd e 0; set z₂ := iso.cornerZ hsd e 1
  set β := iso.betaAngle hsd e
  have hexp := iso.exp_I_mul_betaAngle hori hsd e
  have hre : Real.cos β = (z₁.re - z₂.re) / iso.edgeRhoSq hsd e := by
    have h0 := congrArg Complex.re hexp
    rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re, Complex.div_ofReal_re] at h0
    simpa only [Complex.sub_re] using h0
  have him : Real.sin β = (z₁.im - z₂.im) / iso.edgeRhoSq hsd e := by
    have h0 := congrArg Complex.im hexp
    rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_im, Complex.div_ofReal_im] at h0
    simpa only [Complex.sub_im] using h0
  have hcos_sub : Real.cos (β - π / 2) = Real.sin β := Real.cos_sub_pi_div_two β
  have hsin_sub : Real.sin (β - π / 2) = -Real.cos β := Real.sin_sub_pi_div_two β
  obtain ⟨hm0, hm1, -⟩ := iso.applyIso_cornerZ hsd e
  have h12_sub : x d.fst - x d.snd = (iso.rot e.fst).1 *ᵥ embedComplexXY (z₁ - z₂) := by
    rw [← hm0, ← hm1, iso.applyIso_sub, embedComplexXY_sub]
  have hlen : √((x d.fst - x d.snd) ⬝ᵥ (x d.fst - x d.snd)) = iso.edgeRhoSq hsd e :=
    (iso.clockwise_and_angles hori hsd e).2.1.symm
  have hcross_unit : n e.fst ⨯₃ iso.frameVec e.fst = (iso.rot e.fst).1 *ᵥ ![-1, 0, 0] := by
    rw [← iso.map_e3 e.fst, FaceIsometryData.frameVec_def, so3_cross_mulVec]
    congr 1; rw [cross_apply]; ext i; fin_cases i <;> simp
  rw [dualDartAxisVec_def]
  dsimp only
  rw [hlen, h12_sub, hcos_sub, hsin_sub, hre, him, hcross_unit, FaceIsometryData.frameVec_def,
    ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
  congr 1
  ext i; fin_cases i <;> simp [embedComplexXY_def] <;> ring

end FaceIsometryProps

end Papers.arxiv_2409_19639

