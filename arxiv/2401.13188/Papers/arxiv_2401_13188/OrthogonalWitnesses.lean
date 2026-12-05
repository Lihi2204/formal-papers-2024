module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Rudenko, "Joseph Wolstenholme and
   the Trigonometry of Tetrahedra", arXiv:2401.13188 (v1), https://arxiv.org/abs/2401.13188v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.Euclidean.TetrahedronTrigonometry.Basic

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal Corner Tetrahedron Witnesses for Wolstenholme Trigonometry

Concrete nondegenerate orthogonal corner tetrahedra in $\mathbb{R}^3$ used as non-vacuity and
refutation witnesses in the formalization of Daniil Rudenko, *Joseph Wolstenholme and the
Trigonometry of Tetrahedra*, `arXiv:2401.13188v1`, under standard Lean axioms:

* **`orthogonal123Tetrahedron`**: the $(1, 2, 3)$ right-corner tetrahedron with vertices
  $(0,0,0), (1,0,0), (0,2,0), (0,0,3)$, edge lengths $1, 2, 3, \sqrt{5}, \sqrt{10}, \sqrt{13}$,
  volume $1$, face areas $7/2, 3, 3/2, 1$, vanishing Wolstenholme shift $u' = 0$, scale
  $u = 28$, nonzero sum/difference cosines $\cos(\alpha_{ij} \pm \alpha_{kl}) \ne 0$, strictly
  ordered vertex edge sums $s_0 < s_1 < s_2 < s_3$, and pairwise distinct opposite dihedral
  angles and opposite edge lengths.
* **`EuclideanGeometry.orthogonalCornerTetrahedron`**: the unit orthogonal corner tetrahedron
  with $u' \ne 0$, nonzero sum/difference cosines, and equal opposite-pair edge sums at
  vertices $1$ and $3$.

## Main declarations

* `Papers.arxiv_2401_13188.orthogonal123TetrahedronVertices`,
  `Papers.arxiv_2401_13188.orthogonal123Tetrahedron`,
  `Papers.arxiv_2401_13188.orthogonal123Tetrahedron_volume`,
  `Papers.arxiv_2401_13188.orthogonal123Tetrahedron_faceVolumes`,
  `Papers.arxiv_2401_13188.orthogonal123Tetrahedron_wolstenholmeShift`,
  `Papers.arxiv_2401_13188.orthogonal123Tetrahedron_wolstenholmeScale`,
  `Papers.arxiv_2401_13188.orthogonal123Tetrahedron_cos_ne_zero`,
  `Papers.arxiv_2401_13188.orthogonal123Tetrahedron_vertexEdgeSum_strictMono`,
  `Papers.arxiv_2401_13188.orthogonal123Tetrahedron_edgeDihedralAngle_ne_opp`,
  `Papers.arxiv_2401_13188.orthogonal123Tetrahedron_dist_ne_opp`
* `Papers.arxiv_2401_13188.orthogonalCornerTetrahedron_wolstenholmeShift_ne_zero`,
  `Papers.arxiv_2401_13188.orthogonalCornerTetrahedron_cos_ne_zero`,
  `Papers.arxiv_2401_13188.orthogonalCornerTetrahedron_edgeSum_eq`
-/

public section

namespace Papers.arxiv_2401_13188

open Affine.Simplex EuclideanGeometry
open scoped RealInnerProductSpace

/-! ### 1. Orthogonal corner tetrahedra and concrete witnesses -/

section OrthogonalWitnesses

private lemma inner_piLp_three (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp
  ring

private lemma sub_piLp_three (x₀ y₀ z₀ x₁ y₁ z₁ : ℝ) :
    (!₂[x₀, y₀, z₀] - !₂[x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3)) =
      !₂[x₀ - x₁, y₀ - y₁, z₀ - z₁] := by
  ext i
  fin_cases i <;> rfl

private lemma inner_toLp_three (x₀ y₀ z₀ x₁ y₁ z₁ : ℝ) :
    ⟪(!₂[x₀, y₀, z₀] : EuclideanSpace ℝ (Fin 3)), !₂[x₁, y₁, z₁]⟫ =
      x₀ * x₁ + y₀ * y₁ + z₀ * z₁ := by
  rw [inner_piLp_three]
  rfl

private lemma dist_sq_piLp_three (x₀ y₀ z₀ x₁ y₁ z₁ : ℝ) :
    dist !₂[x₀, y₀, z₀] !₂[x₁, y₁, z₁] ^ 2 =
      (x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2 + (z₀ - z₁) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

private lemma affineIndependent_orthoVerts {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    AffineIndependent ℝ (![!₂[0, 0, 0], !₂[a, 0, 0], !₂[0, b, 0], !₂[0, 0, c]] :
      Fin 4 → EuclideanSpace ℝ (Fin 3)) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 4 // x ≠ 0}),
    g x • ((![!₂[0, 0, 0], !₂[a, 0, 0], !₂[0, b, 0], !₂[0, 0, c]] :
      Fin 4 → EuclideanSpace ℝ (Fin 3)) x -ᵥ !₂[0, 0, 0]) = 0 at hg
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hg
  have hc0 : g ⟨1, by decide⟩ * a = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have hc1 : g ⟨2, by decide⟩ * b = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  have hc2 : g ⟨3, by decide⟩ * c = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · exact (mul_eq_zero.mp hc0).resolve_right ha
  · exact (mul_eq_zero.mp hc1).resolve_right hb
  · exact (mul_eq_zero.mp hc2).resolve_right hc

private lemma ortho_volume {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h0 : T.points 0 = !₂[0, 0, 0]) (h1 : T.points 1 = !₂[a, 0, 0])
    (h2 : T.points 2 = !₂[0, b, 0]) (h3 : T.points 3 = !₂[0, 0, c]) :
    T.volume = a * b * c / 6 := by
  have hgram := det_gram_eq_factorial_mul_volume_sq T
  norm_num [Nat.factorial] at hgram
  rw [Matrix.det_fin_three] at hgram
  simp only [Matrix.gram_apply] at hgram
  have he1 : T.points (0 : Fin 3).succ - T.points 0 = !₂[a, 0, 0] := by
    change T.points 1 - T.points 0 = _; rw [h1, h0, sub_piLp_three]; simp
  have he2 : T.points (1 : Fin 3).succ - T.points 0 = !₂[0, b, 0] := by
    change T.points 2 - T.points 0 = _; rw [h2, h0, sub_piLp_three]; simp
  have he3 : T.points (2 : Fin 3).succ - T.points 0 = !₂[0, 0, c] := by
    change T.points 3 - T.points 0 = _; rw [h3, h0, sub_piLp_three]; simp
  rw [he1, he2, he3] at hgram
  simp only [inner_toLp_three] at hgram
  have hsq : (6 * T.volume) ^ 2 = (a * b * c) ^ 2 := by rw [← hgram]; ring
  have hpos : 0 < T.volume := T.volume_pos
  have hmul : 6 * T.volume = a * b * c := (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  linarith

private lemma ortho_face_gram_sq {t : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 2}
    {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : t.points 1 -ᵥ t.points 0 = u) (hv : t.points 2 -ᵥ t.points 0 = v) :
    (2 * t.volume) ^ 2 = ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪v, u⟫ := by
  have hg := det_gram_eq_factorial_mul_volume_sq t
  norm_num [Nat.factorial] at hg
  rw [Matrix.det_fin_two] at hg
  rw [vsub_eq_sub] at hu hv
  simp only [Matrix.gram_apply, show (0 : Fin 2).succ = 1 from rfl,
    show (1 : Fin 2).succ = 2 from rfl] at hg
  rw [hu, hv] at hg
  exact hg.symm

private lemma ortho_face_vol_eq {t : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 2}
    (u v : EuclideanSpace ℝ (Fin 3)) {A : ℝ} (hA : 0 ≤ A)
    (hu : t.points 1 -ᵥ t.points 0 = u) (hv : t.points 2 -ᵥ t.points 0 = v)
    (hsq : ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪v, u⟫ = (2 * A) ^ 2) :
    t.volume = A := by
  have hg := ortho_face_gram_sq hu hv
  rw [hsq] at hg
  have hp := t.volume_pos
  have h := (sq_eq_sq₀ (by positivity) (by positivity)).mp hg
  linarith

private lemma ortho_faceOpposite_volumes {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h0 : T.points 0 = !₂[0, 0, 0]) (h1 : T.points 1 = !₂[a, 0, 0])
    (h2 : T.points 2 = !₂[0, b, 0]) (h3 : T.points 3 = !₂[0, 0, c]) :
    (T.faceOpposite 0).volume = Real.sqrt (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + a ^ 2 * c ^ 2) / 2 ∧
      (T.faceOpposite 1).volume = b * c / 2 ∧
      (T.faceOpposite 2).volume = a * c / 2 ∧
      (T.faceOpposite 3).volume = a * b / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ortho_face_vol_eq !₂[-a, b, 0] !₂[-a, 0, c] (by positivity)
      (by rw [faceOpposite_point_eq_point_succAbove, faceOpposite_point_eq_point_succAbove]
          change T.points 2 -ᵥ T.points 1 = _; rw [vsub_eq_sub, h2, h1, sub_piLp_three]; simp)
      (by rw [faceOpposite_point_eq_point_succAbove, faceOpposite_point_eq_point_succAbove]
          change T.points 3 -ᵥ T.points 1 = _; rw [vsub_eq_sub, h3, h1, sub_piLp_three]; simp) ?_
    simp only [inner_toLp_three]
    rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.sq_sqrt (by positivity)]
    ring
  · refine ortho_face_vol_eq !₂[0, b, 0] !₂[0, 0, c] (by positivity)
      (by rw [faceOpposite_point_eq_point_succAbove, faceOpposite_point_eq_point_succAbove]
          change T.points 2 -ᵥ T.points 0 = _; rw [vsub_eq_sub, h2, h0, sub_piLp_three]; simp)
      (by rw [faceOpposite_point_eq_point_succAbove, faceOpposite_point_eq_point_succAbove]
          change T.points 3 -ᵥ T.points 0 = _; rw [vsub_eq_sub, h3, h0, sub_piLp_three]; simp) ?_
    simp only [inner_toLp_three]; ring
  · refine ortho_face_vol_eq !₂[a, 0, 0] !₂[0, 0, c] (by positivity)
      (by rw [faceOpposite_point_eq_point_succAbove, faceOpposite_point_eq_point_succAbove]
          change T.points 1 -ᵥ T.points 0 = _; rw [vsub_eq_sub, h1, h0, sub_piLp_three]; simp)
      (by rw [faceOpposite_point_eq_point_succAbove, faceOpposite_point_eq_point_succAbove]
          change T.points 3 -ᵥ T.points 0 = _; rw [vsub_eq_sub, h3, h0, sub_piLp_three]; simp) ?_
    simp only [inner_toLp_three]; ring
  · refine ortho_face_vol_eq !₂[a, 0, 0] !₂[0, b, 0] (by positivity)
      (by rw [faceOpposite_point_eq_point_succAbove, faceOpposite_point_eq_point_succAbove]
          change T.points 1 -ᵥ T.points 0 = _; rw [vsub_eq_sub, h1, h0, sub_piLp_three]; simp)
      (by rw [faceOpposite_point_eq_point_succAbove, faceOpposite_point_eq_point_succAbove]
          change T.points 2 -ᵥ T.points 0 = _; rw [vsub_eq_sub, h2, h0, sub_piLp_three]; simp) ?_
    simp only [inner_toLp_three]; ring

private lemma ortho_edgeCos_zero {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    {a b c : ℝ} (h0 : T.points 0 = !₂[0, 0, 0]) (h1 : T.points 1 = !₂[a, 0, 0])
    (h2 : T.points 2 = !₂[0, b, 0]) (h3 : T.points 3 = !₂[0, 0, c]) :
    T.edgeCos 0 1 2 = 0 ∧ T.edgeCos 0 1 3 = 0 ∧ T.edgeCos 0 2 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [edgeCos_def, vsub_eq_sub, vsub_eq_sub, h0, h1, h2, sub_piLp_three, sub_piLp_three,
      inner_toLp_three]; simp
  · rw [edgeCos_def, vsub_eq_sub, vsub_eq_sub, h0, h1, h3, sub_piLp_three, sub_piLp_three,
      inner_toLp_three]; simp
  · rw [edgeCos_def, vsub_eq_sub, vsub_eq_sub, h0, h2, h3, sub_piLp_three, sub_piLp_three,
      inner_toLp_three]; simp

private lemma edgeDihedralAngle_eq_pi_div_two_of_cos_eq_zero {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {T : Affine.Simplex ℝ P 3} {i j : Fin 4} (hij : i ≠ j)
    (hcos : Real.cos (T.edgeDihedralAngle i j) = 0) :
    T.edgeDihedralAngle i j = Real.pi / 2 :=
  Real.strictAntiOn_cos.injOn ⟨(T.edgeDihedralAngle_pos hij).le, (T.edgeDihedralAngle_lt_pi i j).le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (hcos.trans Real.cos_pi_div_two.symm)

private lemma ortho_edgeDihedralAngle_zero {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    {a b c : ℝ} (h0 : T.points 0 = !₂[0, 0, 0]) (h1 : T.points 1 = !₂[a, 0, 0])
    (h2 : T.points 2 = !₂[0, b, 0]) (h3 : T.points 3 = !₂[0, 0, c]) :
    T.edgeDihedralAngle 0 1 = Real.pi / 2 ∧
      T.edgeDihedralAngle 0 2 = Real.pi / 2 ∧
      T.edgeDihedralAngle 0 3 = Real.pi / 2 := by
  obtain ⟨hc12, hc13, hc23⟩ := ortho_edgeCos_zero h0 h1 h2 h3
  have ha01 : Real.cos (T.edgeDihedralAngle 0 1) = 0 := by
    rw [T.cos_edgeDihedralAngle_eq_edgeCos (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hc23, hc12, hc13]; simp
  have ha02 : Real.cos (T.edgeDihedralAngle 0 2) = 0 := by
    rw [T.cos_edgeDihedralAngle_eq_edgeCos (i := 0) (j := 2) (k := 1) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      T.edgeCos_comm 0 2 1, hc13, hc12, hc23]; simp
  have ha03 : Real.cos (T.edgeDihedralAngle 0 3) = 0 := by
    rw [T.cos_edgeDihedralAngle_eq_edgeCos (i := 0) (j := 3) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      T.edgeCos_comm 0 3 1, T.edgeCos_comm 0 3 2, hc12, hc13, hc23]; simp
  exact ⟨edgeDihedralAngle_eq_pi_div_two_of_cos_eq_zero (by decide) ha01,
    edgeDihedralAngle_eq_pi_div_two_of_cos_eq_zero (by decide) ha02,
    edgeDihedralAngle_eq_pi_div_two_of_cos_eq_zero (by decide) ha03⟩

private lemma cos_pi_div_two_add (x : ℝ) : Real.cos (Real.pi / 2 + x) = -Real.sin x := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma cos_pi_div_two_sub (x : ℝ) : Real.cos (Real.pi / 2 - x) = Real.sin x := by
  rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma cos_add_sub_ne_zero_of_ortho {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {T : Affine.Simplex ℝ P 3}
    (h01 : T.edgeDihedralAngle 0 1 = Real.pi / 2)
    (h02 : T.edgeDihedralAngle 0 2 = Real.pi / 2)
    (h03 : T.edgeDihedralAngle 0 3 = Real.pi / 2) :
    Real.cos (T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) ≠ 0 ∧
      Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) ≠ 0 ∧
      Real.cos (T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) ≠ 0 ∧
      Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) ≠ 0 ∧
      Real.cos (T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) ≠ 0 ∧
      Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) ≠ 0 := by
  rw [h01, h02, h03]
  simp only [cos_pi_div_two_add, cos_pi_div_two_sub, neg_ne_zero]
  exact ⟨(T.sin_edgeDihedralAngle_pos (by decide)).ne',
    (T.sin_edgeDihedralAngle_pos (by decide)).ne',
    (T.sin_edgeDihedralAngle_pos (by decide)).ne',
    (T.sin_edgeDihedralAngle_pos (by decide)).ne',
    (T.sin_edgeDihedralAngle_pos (by decide)).ne',
    (T.sin_edgeDihedralAngle_pos (by decide)).ne'⟩

/-- Vertices $(0,0,0), (1,0,0), (0,2,0), (0,0,3)$ in $\mathbb{R}^3$ of the orthogonal corner
tetrahedron with balanced face-area sums and vanishing Wolstenholme shift. -/
noncomputable def orthogonal123TetrahedronVertices : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 2, 0], !₂[0, 0, 3]]

/-- Definitional unfolding of `orthogonal123TetrahedronVertices`. -/
theorem orthogonal123TetrahedronVertices_def :
    orthogonal123TetrahedronVertices =
      ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 2, 0], !₂[0, 0, 3]] := by
  rw [orthogonal123TetrahedronVertices]

/-- Evaluation of `orthogonal123TetrahedronVertices` at index `0`. -/
@[simp, grind =]
theorem orthogonal123TetrahedronVertices_zero :
    orthogonal123TetrahedronVertices 0 = !₂[0, 0, 0] := by
  rw [orthogonal123TetrahedronVertices_def]
  rfl

/-- Evaluation of `orthogonal123TetrahedronVertices` at index `1`. -/
@[simp, grind =]
theorem orthogonal123TetrahedronVertices_one :
    orthogonal123TetrahedronVertices 1 = !₂[1, 0, 0] := by
  rw [orthogonal123TetrahedronVertices_def]
  rfl

/-- Evaluation of `orthogonal123TetrahedronVertices` at index `2`. -/
@[simp, grind =]
theorem orthogonal123TetrahedronVertices_two :
    orthogonal123TetrahedronVertices 2 = !₂[0, 2, 0] := by
  rw [orthogonal123TetrahedronVertices_def]
  rfl

/-- Evaluation of `orthogonal123TetrahedronVertices` at index `3`. -/
@[simp, grind =]
theorem orthogonal123TetrahedronVertices_three :
    orthogonal123TetrahedronVertices 3 = !₂[0, 0, 3] := by
  rw [orthogonal123TetrahedronVertices_def]
  rfl

/-- The four vertices $(0,0,0), (1,0,0), (0,2,0), (0,0,3)$ in $\mathbb{R}^3$ are affinely
independent. -/
theorem affineIndependent_orthogonal123TetrahedronVertices :
    AffineIndependent ℝ orthogonal123TetrahedronVertices := by
  rw [orthogonal123TetrahedronVertices_def]
  exact affineIndependent_orthoVerts one_ne_zero (by norm_num) (by norm_num)

/-- The orthogonal corner tetrahedron in $\mathbb{R}^3$ with edge lengths $1, 2, 3$ at the
origin. -/
noncomputable def orthogonal123Tetrahedron :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨orthogonal123TetrahedronVertices, affineIndependent_orthogonal123TetrahedronVertices⟩

/-- Definitional unfolding of `orthogonal123Tetrahedron`. -/
theorem orthogonal123Tetrahedron_def :
    orthogonal123Tetrahedron =
      ⟨orthogonal123TetrahedronVertices, affineIndependent_orthogonal123TetrahedronVertices⟩ := by
  rw [orthogonal123Tetrahedron]

/-- The vertex family of `orthogonal123Tetrahedron` is `orthogonal123TetrahedronVertices`. -/
@[simp, grind =]
theorem orthogonal123Tetrahedron_points :
    orthogonal123Tetrahedron.points = orthogonal123TetrahedronVertices := by
  rw [orthogonal123Tetrahedron_def]

private lemma dist_orthogonal123_eq {i j : Fin 4} {d : ℝ} (hd0 : 0 ≤ d)
    (hsq : dist (orthogonal123Tetrahedron.points i) (orthogonal123Tetrahedron.points j) ^ 2 =
      d ^ 2) :
    dist (orthogonal123Tetrahedron.points i) (orthogonal123Tetrahedron.points j) = d :=
  (sq_eq_sq₀ dist_nonneg hd0).mp hsq

/-- Edge length between vertices `0` and `1` of `orthogonal123Tetrahedron` equals `1`. -/
theorem orthogonal123Tetrahedron_dist_zero_one :
    dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 1) = 1 :=
  dist_orthogonal123_eq zero_le_one (by simp [dist_sq_piLp_three])

/-- Edge length between vertices `0` and `2` of `orthogonal123Tetrahedron` equals `2`. -/
theorem orthogonal123Tetrahedron_dist_zero_two :
    dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 2) = 2 :=
  dist_orthogonal123_eq (by norm_num) (by simp [dist_sq_piLp_three])

/-- Edge length between vertices `0` and `3` of `orthogonal123Tetrahedron` equals `3`. -/
theorem orthogonal123Tetrahedron_dist_zero_three :
    dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 3) = 3 :=
  dist_orthogonal123_eq (by norm_num) (by simp [dist_sq_piLp_three])

/-- Edge length between vertices `1` and `2` of `orthogonal123Tetrahedron` equals $\sqrt{5}$. -/
theorem orthogonal123Tetrahedron_dist_one_two :
    dist (orthogonal123Tetrahedron.points 1) (orthogonal123Tetrahedron.points 2) =
      Real.sqrt 5 :=
  dist_orthogonal123_eq (Real.sqrt_nonneg 5) (by
    simp [dist_sq_piLp_three, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5)]; norm_num)

/-- Edge length between vertices `1` and `3` of `orthogonal123Tetrahedron` equals $\sqrt{10}$. -/
theorem orthogonal123Tetrahedron_dist_one_three :
    dist (orthogonal123Tetrahedron.points 1) (orthogonal123Tetrahedron.points 3) =
      Real.sqrt 10 :=
  dist_orthogonal123_eq (Real.sqrt_nonneg 10) (by
    simp [dist_sq_piLp_three, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 10)]; norm_num)

/-- Edge length between vertices `2` and `3` of `orthogonal123Tetrahedron` equals $\sqrt{13}$. -/
theorem orthogonal123Tetrahedron_dist_two_three :
    dist (orthogonal123Tetrahedron.points 2) (orthogonal123Tetrahedron.points 3) =
      Real.sqrt 13 :=
  dist_orthogonal123_eq (Real.sqrt_nonneg 13) (by
    simp [dist_sq_piLp_three, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 13)]; norm_num)

/-- The volume of `orthogonal123Tetrahedron` equals `1`. -/
theorem orthogonal123Tetrahedron_volume : orthogonal123Tetrahedron.volume = 1 := by
  have hv := ortho_volume (T := orthogonal123Tetrahedron) (a := 1) (b := 2) (c := 3)
    one_pos (by norm_num) (by norm_num) (by simp) (by simp) (by simp) (by simp)
  linarith

/-- The four face areas of `orthogonal123Tetrahedron` are $7/2, 3, 3/2, 1$. -/
theorem orthogonal123Tetrahedron_faceVolumes :
    (orthogonal123Tetrahedron.faceOpposite 0).volume = 7 / 2 ∧
      (orthogonal123Tetrahedron.faceOpposite 1).volume = 3 ∧
      (orthogonal123Tetrahedron.faceOpposite 2).volume = 3 / 2 ∧
      (orthogonal123Tetrahedron.faceOpposite 3).volume = 1 := by
  obtain ⟨hf0, hf1, hf2, hf3⟩ := ortho_faceOpposite_volumes (T := orthogonal123Tetrahedron)
    (a := 1) (b := 2) (c := 3) one_pos (by norm_num) (by norm_num)
    (by simp) (by simp) (by simp) (by simp)
  have h49 : Real.sqrt (1 ^ 2 * 2 ^ 2 + 2 ^ 2 * 3 ^ 2 + 1 ^ 2 * 3 ^ 2) = 7 := by
    rw [show (1 : ℝ) ^ 2 * 2 ^ 2 + 2 ^ 2 * 3 ^ 2 + 1 ^ 2 * 3 ^ 2 = 7 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h49] at hf0
  refine ⟨hf0, by linarith, by linarith, by linarith⟩

/-- The Wolstenholme shift of `orthogonal123Tetrahedron` vanishes because $7/2 + 1 = 3 + 3/2$. -/
theorem orthogonal123Tetrahedron_wolstenholmeShift :
    orthogonal123Tetrahedron.wolstenholmeShift = 0 := by
  obtain ⟨hf0, hf1, hf2, hf3⟩ := orthogonal123Tetrahedron_faceVolumes
  rw [orthogonal123Tetrahedron.wolstenholmeShift_eq_zero_iff]
  right; right
  linarith

/-- The Wolstenholme scale factor of `orthogonal123Tetrahedron` equals `28`. -/
theorem orthogonal123Tetrahedron_wolstenholmeScale :
    orthogonal123Tetrahedron.wolstenholmeScale = 28 := by
  obtain ⟨hf0, hf1, hf2, hf3⟩ := orthogonal123Tetrahedron_faceVolumes
  rw [wolstenholmeScale_def, Fin.prod_univ_four, hf0, hf1, hf2, hf3,
    orthogonal123Tetrahedron_volume]
  norm_num

/-- The planar face cosines at vertex `0` of `orthogonal123Tetrahedron` all vanish. -/
theorem orthogonal123Tetrahedron_edgeCos_zero :
    orthogonal123Tetrahedron.edgeCos 0 1 2 = 0 ∧
      orthogonal123Tetrahedron.edgeCos 0 1 3 = 0 ∧
      orthogonal123Tetrahedron.edgeCos 0 2 3 = 0 :=
  ortho_edgeCos_zero (T := orthogonal123Tetrahedron) (a := 1) (b := 2) (c := 3)
    (by simp) (by simp) (by simp) (by simp)

/-- The three dihedral angles at vertex `0` of `orthogonal123Tetrahedron` equal $\pi / 2$. -/
theorem orthogonal123Tetrahedron_edgeDihedralAngle_zero :
    orthogonal123Tetrahedron.edgeDihedralAngle 0 1 = Real.pi / 2 ∧
      orthogonal123Tetrahedron.edgeDihedralAngle 0 2 = Real.pi / 2 ∧
      orthogonal123Tetrahedron.edgeDihedralAngle 0 3 = Real.pi / 2 :=
  ortho_edgeDihedralAngle_zero (T := orthogonal123Tetrahedron) (a := 1) (b := 2) (c := 3)
    (by simp) (by simp) (by simp) (by simp)

/-- All six cosines $\cos(\alpha_{ij} \pm \alpha_{kl})$ of opposite-edge dihedral sums and
differences are nonzero on `orthogonal123Tetrahedron`. -/
theorem orthogonal123Tetrahedron_cos_ne_zero :
    Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 1 +
        orthogonal123Tetrahedron.edgeDihedralAngle 2 3) ≠ 0 ∧
      Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 1 -
        orthogonal123Tetrahedron.edgeDihedralAngle 2 3) ≠ 0 ∧
      Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 2 +
        orthogonal123Tetrahedron.edgeDihedralAngle 1 3) ≠ 0 ∧
      Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 2 -
        orthogonal123Tetrahedron.edgeDihedralAngle 1 3) ≠ 0 ∧
      Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 3 +
        orthogonal123Tetrahedron.edgeDihedralAngle 1 2) ≠ 0 ∧
      Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 0 3 -
        orthogonal123Tetrahedron.edgeDihedralAngle 1 2) ≠ 0 := by
  obtain ⟨h01, h02, h03⟩ := orthogonal123Tetrahedron_edgeDihedralAngle_zero
  exact cos_add_sub_ne_zero_of_ortho h01 h02 h03

/-- The unit orthogonal corner tetrahedron `EuclideanGeometry.orthogonalCornerTetrahedron` has
nonzero Wolstenholme shift ($\Delta_0 = \sqrt{3}/2$, $\Delta_1 = \Delta_2 = \Delta_3 = 1/2$). -/
theorem orthogonalCornerTetrahedron_wolstenholmeShift_ne_zero :
    orthogonalCornerTetrahedron.wolstenholmeShift ≠ 0 := by
  obtain ⟨hf0, hf1, hf2, hf3⟩ := ortho_faceOpposite_volumes (T := orthogonalCornerTetrahedron)
    (a := 1) (b := 1) (c := 1) one_pos one_pos one_pos
    (by simp) (by simp) (by simp) (by simp)
  norm_num at hf0 hf1 hf2 hf3
  have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt (1 ^ 2) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [Ne, orthogonalCornerTetrahedron.wolstenholmeShift_eq_zero_iff]
  rintro (h | h | h) <;> linarith

/-- All six cosines $\cos(\alpha_{ij} \pm \alpha_{kl})$ of opposite-edge dihedral sums and
differences are nonzero on `EuclideanGeometry.orthogonalCornerTetrahedron`. -/
theorem orthogonalCornerTetrahedron_cos_ne_zero :
    Real.cos (orthogonalCornerTetrahedron.edgeDihedralAngle 0 1 +
        orthogonalCornerTetrahedron.edgeDihedralAngle 2 3) ≠ 0 ∧
      Real.cos (orthogonalCornerTetrahedron.edgeDihedralAngle 0 1 -
        orthogonalCornerTetrahedron.edgeDihedralAngle 2 3) ≠ 0 ∧
      Real.cos (orthogonalCornerTetrahedron.edgeDihedralAngle 0 2 +
        orthogonalCornerTetrahedron.edgeDihedralAngle 1 3) ≠ 0 ∧
      Real.cos (orthogonalCornerTetrahedron.edgeDihedralAngle 0 2 -
        orthogonalCornerTetrahedron.edgeDihedralAngle 1 3) ≠ 0 ∧
      Real.cos (orthogonalCornerTetrahedron.edgeDihedralAngle 0 3 +
        orthogonalCornerTetrahedron.edgeDihedralAngle 1 2) ≠ 0 ∧
      Real.cos (orthogonalCornerTetrahedron.edgeDihedralAngle 0 3 -
        orthogonalCornerTetrahedron.edgeDihedralAngle 1 2) ≠ 0 := by
  obtain ⟨h01, h02, h03⟩ := ortho_edgeDihedralAngle_zero (T := orthogonalCornerTetrahedron)
    (a := 1) (b := 1) (c := 1) (by simp) (by simp) (by simp) (by simp)
  exact cos_add_sub_ne_zero_of_ortho h01 h02 h03

private lemma dist_orthogonalCorner_eq {i j : Fin 4} {d : ℝ} (hd0 : 0 ≤ d)
    (hsq : dist (orthogonalCornerTetrahedron.points i) (orthogonalCornerTetrahedron.points j) ^ 2 =
      d ^ 2) :
    dist (orthogonalCornerTetrahedron.points i) (orthogonalCornerTetrahedron.points j) = d :=
  (sq_eq_sq₀ dist_nonneg hd0).mp hsq

/-- Equal opposite-pair edge sums at vertices `1` and `3` of
`EuclideanGeometry.orthogonalCornerTetrahedron`:
$l_{10} + l_{12} = 1 + \sqrt{2} = l_{30} + l_{32}$. -/
theorem orthogonalCornerTetrahedron_edgeSum_eq :
    dist (orthogonalCornerTetrahedron.points 1) (orthogonalCornerTetrahedron.points 0) +
        dist (orthogonalCornerTetrahedron.points 1) (orthogonalCornerTetrahedron.points 2) =
      dist (orthogonalCornerTetrahedron.points 3) (orthogonalCornerTetrahedron.points 0) +
        dist (orthogonalCornerTetrahedron.points 3) (orthogonalCornerTetrahedron.points 2) := by
  have h10 := dist_orthogonalCorner_eq zero_le_one (i := 1) (j := 0) (by simp [dist_sq_piLp_three])
  have h30 := dist_orthogonalCorner_eq zero_le_one (i := 3) (j := 0) (by simp [dist_sq_piLp_three])
  have h12 := dist_orthogonalCorner_eq (Real.sqrt_nonneg 2) (i := 1) (j := 2) (by
    simp [dist_sq_piLp_three, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]; norm_num)
  have h32 := dist_orthogonalCorner_eq (Real.sqrt_nonneg 2) (i := 3) (j := 2) (by
    simp [dist_sq_piLp_three, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]; norm_num)
  rw [h10, h12, h30, h32]

/-- Strict vertex-edge-sum ordering $s_0 < s_1 < s_2 < s_3$ on `orthogonal123Tetrahedron`,
since $s_0 = 6$, $s_1 = 1 + \sqrt{5} + \sqrt{10}$, $s_2 = 2 + \sqrt{5} + \sqrt{13}$, and
$s_3 = 3 + \sqrt{10} + \sqrt{13}$. -/
theorem orthogonal123Tetrahedron_vertexEdgeSum_strictMono :
    orthogonal123Tetrahedron.vertexEdgeSum 0 < orthogonal123Tetrahedron.vertexEdgeSum 1 ∧
      orthogonal123Tetrahedron.vertexEdgeSum 1 < orthogonal123Tetrahedron.vertexEdgeSum 2 ∧
      orthogonal123Tetrahedron.vertexEdgeSum 2 < orthogonal123Tetrahedron.vertexEdgeSum 3 := by
  have hs0 : orthogonal123Tetrahedron.vertexEdgeSum 0 = 6 := by
    rw [orthogonal123Tetrahedron.vertexEdgeSum_eq_add (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      orthogonal123Tetrahedron_dist_zero_one, orthogonal123Tetrahedron_dist_zero_two,
      orthogonal123Tetrahedron_dist_zero_three]
    norm_num
  have hs1 : orthogonal123Tetrahedron.vertexEdgeSum 1 = 1 + Real.sqrt 5 + Real.sqrt 10 := by
    rw [orthogonal123Tetrahedron.vertexEdgeSum_eq_add (j := 0) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      dist_comm (orthogonal123Tetrahedron.points 1), orthogonal123Tetrahedron_dist_zero_one,
      orthogonal123Tetrahedron_dist_one_two, orthogonal123Tetrahedron_dist_one_three]
  have hs2 : orthogonal123Tetrahedron.vertexEdgeSum 2 = 2 + Real.sqrt 5 + Real.sqrt 13 := by
    rw [orthogonal123Tetrahedron.vertexEdgeSum_eq_add (j := 0) (k := 1) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      dist_comm (orthogonal123Tetrahedron.points 2) (orthogonal123Tetrahedron.points 0),
      dist_comm (orthogonal123Tetrahedron.points 2) (orthogonal123Tetrahedron.points 1),
      orthogonal123Tetrahedron_dist_zero_two, orthogonal123Tetrahedron_dist_one_two,
      orthogonal123Tetrahedron_dist_two_three]
  have hs3 : orthogonal123Tetrahedron.vertexEdgeSum 3 = 3 + Real.sqrt 10 + Real.sqrt 13 := by
    rw [orthogonal123Tetrahedron.vertexEdgeSum_eq_add (j := 0) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      dist_comm (orthogonal123Tetrahedron.points 3) (orthogonal123Tetrahedron.points 0),
      dist_comm (orthogonal123Tetrahedron.points 3) (orthogonal123Tetrahedron.points 1),
      dist_comm (orthogonal123Tetrahedron.points 3) (orthogonal123Tetrahedron.points 2),
      orthogonal123Tetrahedron_dist_zero_three, orthogonal123Tetrahedron_dist_one_three,
      orthogonal123Tetrahedron_dist_two_three]
  have h2_lt_s5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3_lt_s10 : (3 : ℝ) < Real.sqrt 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_lt_s10 : Real.sqrt 5 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs10_lt_s13 : Real.sqrt 10 < Real.sqrt 13 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [hs0, hs1, hs2, hs3]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma edgeCos_orthogonal123 (i j k : Fin 4) (num : ℝ) {d₁ d₂ : ℝ}
    (hd1 : dist (orthogonal123Tetrahedron.points i) (orthogonal123Tetrahedron.points j) = d₁)
    (hd2 : dist (orthogonal123Tetrahedron.points i) (orthogonal123Tetrahedron.points k) = d₂)
    (hin : ⟪orthogonal123Tetrahedron.points j -ᵥ orthogonal123Tetrahedron.points i,
      orthogonal123Tetrahedron.points k -ᵥ orthogonal123Tetrahedron.points i⟫ = num) :
    orthogonal123Tetrahedron.edgeCos i j k = num / (d₁ * d₂) := by
  rw [edgeCos_def, hd1, hd2, hin]

private lemma cos_edgeDihedralAngle_pos_of_edgeCos_gt
    {i j : Fin 4} (k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hnum : 0 < orthogonal123Tetrahedron.edgeCos i k l -
      orthogonal123Tetrahedron.edgeCos i j k * orthogonal123Tetrahedron.edgeCos i j l) :
    0 < Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle i j) := by
  rw [orthogonal123Tetrahedron.cos_edgeDihedralAngle_eq_edgeCos hij hik hil hjk hjl hkl]
  exact div_pos hnum (Real.sqrt_pos.mpr (mul_pos
    (orthogonal123Tetrahedron.one_sub_edgeCos_sq_pos hij hik hjk)
    (orthogonal123Tetrahedron.one_sub_edgeCos_sq_pos hij hil hjl)))

private lemma ne_of_cos_eq_zero_of_cos_pos {α β : ℝ}
    (ha : Real.cos α = 0) (hb : 0 < Real.cos β) : α ≠ β := by
  intro h; rw [h] at ha; linarith

/-- The three pairs of opposite dihedral angles of `orthogonal123Tetrahedron` are pairwise
distinct ($\alpha_{01} \ne \alpha_{23}$, $\alpha_{02} \ne \alpha_{13}$,
$\alpha_{03} \ne \alpha_{12}$). -/
theorem orthogonal123Tetrahedron_edgeDihedralAngle_ne_opp :
    orthogonal123Tetrahedron.edgeDihedralAngle 0 1 ≠
        orthogonal123Tetrahedron.edgeDihedralAngle 2 3 ∧
      orthogonal123Tetrahedron.edgeDihedralAngle 0 2 ≠
        orthogonal123Tetrahedron.edgeDihedralAngle 1 3 ∧
      orthogonal123Tetrahedron.edgeDihedralAngle 0 3 ≠
        orthogonal123Tetrahedron.edgeDihedralAngle 1 2 := by
  obtain ⟨h01, h02, h03⟩ := orthogonal123Tetrahedron_edgeDihedralAngle_zero
  have hd20 : dist (orthogonal123Tetrahedron.points 2) (orthogonal123Tetrahedron.points 0) = 2 :=
    (dist_comm _ _).trans orthogonal123Tetrahedron_dist_zero_two
  have hd21 :
      dist (orthogonal123Tetrahedron.points 2) (orthogonal123Tetrahedron.points 1) = Real.sqrt 5 :=
    (dist_comm _ _).trans orthogonal123Tetrahedron_dist_one_two
  have hd10 : dist (orthogonal123Tetrahedron.points 1) (orthogonal123Tetrahedron.points 0) = 1 :=
    (dist_comm _ _).trans orthogonal123Tetrahedron_dist_zero_one
  have hc201 := edgeCos_orthogonal123 2 0 1 4 hd20 hd21
    (by simp [vsub_eq_sub, sub_piLp_three, inner_toLp_three]; norm_num)
  have hc230 := edgeCos_orthogonal123 2 3 0 4 orthogonal123Tetrahedron_dist_two_three hd20
    (by simp [vsub_eq_sub, sub_piLp_three, inner_toLp_three]; norm_num)
  have hc231 := edgeCos_orthogonal123 2 3 1 4 orthogonal123Tetrahedron_dist_two_three hd21
    (by simp [vsub_eq_sub, sub_piLp_three, inner_toLp_three]; norm_num)
  have hc102 := edgeCos_orthogonal123 1 0 2 1 hd10 orthogonal123Tetrahedron_dist_one_two
    (by simp [vsub_eq_sub, sub_piLp_three, inner_toLp_three])
  have hc130 := edgeCos_orthogonal123 1 3 0 1 orthogonal123Tetrahedron_dist_one_three hd10
    (by simp [vsub_eq_sub, sub_piLp_three, inner_toLp_three])
  have hc132 := edgeCos_orthogonal123 1 3 2 1 orthogonal123Tetrahedron_dist_one_three
    orthogonal123Tetrahedron_dist_one_two (by simp [vsub_eq_sub, sub_piLp_three, inner_toLp_three])
  have hc103 := edgeCos_orthogonal123 1 0 3 1 hd10 orthogonal123Tetrahedron_dist_one_three
    (by simp [vsub_eq_sub, sub_piLp_three, inner_toLp_three])
  have hcos23 : 0 < Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 2 3) := by
    refine cos_edgeDihedralAngle_pos_of_edgeCos_gt 0 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [hc201, hc230, hc231, show (4 / (Real.sqrt 13 * 2)) * (4 / (Real.sqrt 13 * Real.sqrt 5)) =
      (4 / (2 * Real.sqrt 5)) * (4 / Real.sqrt 13 ^ 2) by ring, Real.sq_sqrt (by positivity)]
    have hpos : 0 < 4 / (2 * Real.sqrt 5) := by positivity
    nlinarith
  have hcos13 : 0 < Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 1 3) := by
    refine cos_edgeDihedralAngle_pos_of_edgeCos_gt 0 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [hc102, hc130, hc132, show (1 / (Real.sqrt 10 * 1)) * (1 / (Real.sqrt 10 * Real.sqrt 5)) =
      (1 / (1 * Real.sqrt 5)) * (1 / Real.sqrt 10 ^ 2) by ring, Real.sq_sqrt (by positivity)]
    have hpos : 0 < 1 / (1 * Real.sqrt 5) := by positivity
    nlinarith
  have hcos12 : 0 < Real.cos (orthogonal123Tetrahedron.edgeDihedralAngle 1 2) := by
    refine cos_edgeDihedralAngle_pos_of_edgeCos_gt 0 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [orthogonal123Tetrahedron.edgeCos_comm 1 2 0, orthogonal123Tetrahedron.edgeCos_comm 1 2 3,
      hc103, hc102, hc132, show (1 / (1 * Real.sqrt 5)) * (1 / (Real.sqrt 10 * Real.sqrt 5)) =
      (1 / (1 * Real.sqrt 10)) * (1 / Real.sqrt 5 ^ 2) by ring, Real.sq_sqrt (by positivity)]
    have hpos : 0 < 1 / (1 * Real.sqrt 10) := by positivity
    nlinarith
  exact ⟨ne_of_cos_eq_zero_of_cos_pos (by rw [h01, Real.cos_pi_div_two]) hcos23,
    ne_of_cos_eq_zero_of_cos_pos (by rw [h02, Real.cos_pi_div_two]) hcos13,
    ne_of_cos_eq_zero_of_cos_pos (by rw [h03, Real.cos_pi_div_two]) hcos12⟩

private lemma ne_sqrt_of_sq_ne {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≠ b) : a ≠ Real.sqrt b := by
  intro heq; apply h; rw [heq, Real.sq_sqrt hb]

/-- The three pairs of opposite edge lengths of `orthogonal123Tetrahedron` are pairwise
distinct ($l_{01} \ne l_{23}$, $l_{02} \ne l_{13}$, $l_{03} \ne l_{12}$). -/
theorem orthogonal123Tetrahedron_dist_ne_opp :
    dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 1) ≠
        dist (orthogonal123Tetrahedron.points 2) (orthogonal123Tetrahedron.points 3) ∧
      dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 2) ≠
        dist (orthogonal123Tetrahedron.points 1) (orthogonal123Tetrahedron.points 3) ∧
      dist (orthogonal123Tetrahedron.points 0) (orthogonal123Tetrahedron.points 3) ≠
        dist (orthogonal123Tetrahedron.points 1) (orthogonal123Tetrahedron.points 2) := by
  rw [orthogonal123Tetrahedron_dist_zero_one, orthogonal123Tetrahedron_dist_two_three,
    orthogonal123Tetrahedron_dist_zero_two, orthogonal123Tetrahedron_dist_one_three,
    orthogonal123Tetrahedron_dist_zero_three, orthogonal123Tetrahedron_dist_one_two]
  exact ⟨ne_sqrt_of_sq_ne (by positivity) (by norm_num),
    ne_sqrt_of_sq_ne (by positivity) (by norm_num),
    ne_sqrt_of_sq_ne (by positivity) (by norm_num)⟩

end OrthogonalWitnesses

end Papers.arxiv_2401_13188
