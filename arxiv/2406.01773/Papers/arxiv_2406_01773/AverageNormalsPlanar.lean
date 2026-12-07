module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773, https://arxiv.org/abs/2406.01773. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Papers.arxiv_2406_01773.AverageNormalsGeneral
public import Papers.arxiv_2406_01773.PlanarPolygons

import Mathlib.Analysis.Convex.Measure
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Average Number of Concurrent Normals for Planar Triangles

Formalization of the planar-triangle results of Section 6 (`\label{SecAverage}`, lines 912–920)
of Nasonov–Panina–Siersma, *Concurrent normals problem for convex polytopes and Euclidean distance
degree* (`arXiv:2406.01773v2`), under standard Lean axioms:

- **Planar triangles (lines 912–920) and line-916 erratum counterexamples**:
  `averageNormalCount_triangle_eq_six_iff`, `averageNormalCount_obtuseTriangle_eq`,
  `averageNormalCount_obtuseTriangle_mem_Ioo`, `tendsto_averageNormalCount_obtuseTriangle_pi`,
  `tendsto_averageNormalCount_obtuseTriangle_pi_div_two_of_bdd`,
  `obtuseTriangle_same_angle_different_average`, `obtuseTriangle_tendsto_five_at_right_angle`.

## Formalization Notes

- **Line 916**: `ConcNormals.tex` claims $\mathcal{EN}(T)$ for an obtuse triangle depends only on
  the obtuse angle $\alpha$ and tends to $6$ as $\alpha \to (\pi/2)^+$. In fact
  $\mathcal{EN}(T) = 4 + 2 \tan \beta \tan \gamma$: $\mathrm{conv}\{(0,0),(1,0),(-1,1)\}$ and
  $\mathrm{conv}\{(0,0),(10,0),(-1,1)\}$ both have $\alpha = 3\pi/4$ yet $\mathcal{EN} = 13/3$ vs.
  $137/33$ (`obtuseTriangle_same_angle_different_average`), and
  $T_k = \mathrm{conv}\{(0,0),(k^2,0),(-1,k)\}$ satisfies $\alpha_k \to (\pi/2)^+$ with
  $\mathcal{EN}(T_k) \to 5 \ne 6$ (`obtuseTriangle_tendsto_five_at_right_angle`).
-/

public section

open Set Filter Topology Real InnerProductGeometry MeasureTheory PaperLib
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2406_01773

section PlanarTriangles

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma inner2 (a b : E2) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; ring

private lemma norm_sq2 (a : E2) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner2]; ring

private lemma inner_sub_det_eq (u v : E2) :
    ⟪u, u⟫ * ⟪v - u, v - u⟫ - ⟪u, v - u⟫ * ⟪u, v - u⟫ = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v u,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring

private def stdTri2 : Set E2 := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}
private def intStdTri2 : Set E2 := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}

private lemma convex_stdTri2 : Convex ℝ stdTri2 := fun a ha b hb s t _ _ _ ↦ by
  simp only [stdTri2, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma interior_stdTri2_eq : interior stdTri2 = intStdTri2 := by
  have hc0 : Continuous fun z : E2 ↦ z 0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous fun z : E2 ↦ z 1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal
    (fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩) ((isOpen_lt continuous_const hc0).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt (hc0.add hc1) continuous_const))))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have step (dx dy : ℝ) (hd : dx ^ 2 + dy ^ 2 < r ^ 2) : x + !₂[dx, dy] ∈ stdTri2 :=
    interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← Real.sqrt_sq (norm_nonneg _),
        norm_sq2, Real.sqrt_lt' hr]; simpa using hd
  have h0 := step (-r / 2) 0 (by nlinarith); have h1 := step 0 (-r / 2) (by nlinarith)
  have h2 := step (r / 4) (r / 4) (by nlinarith)
  simp only [stdTri2, mem_ofPred_eq, PiLp.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma isCompact_stdTri2 : IsCompact stdTri2 := by
  have hc0 : Continuous fun z : E2 ↦ z 0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous fun z : E2 ↦ z 1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hcl : IsClosed stdTri2 := (isClosed_le continuous_const hc0).inter
    ((isClosed_le continuous_const hc1).inter (isClosed_le (hc0.add hc1) continuous_const))
  refine (isCompact_closedBall (0 : E2) 2).of_isClosed_subset hcl fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), norm_sq2,
    Real.sqrt_le_iff]
  have hx0 := hx.1; have hx1 := hx.2.1; have hx2 := hx.2.2; exact ⟨by positivity, by nlinarith⟩

private lemma volume_intStdTri2_pos :
    0 < (volume intStdTri2).toReal ∧ volume intStdTri2 = volume stdTri2 := by
  have hpos : 0 < volume intStdTri2 := (interior_stdTri2_eq ▸ isOpen_interior).measure_pos volume
    ⟨!₂[1 / 4, 1 / 4], by simp [intStdTri2]; norm_num⟩
  have hvol_eq : volume intStdTri2 = volume stdTri2 :=
    interior_stdTri2_eq ▸ volume_interior_eq_of_isCompact_convex isCompact_stdTri2 convex_stdTri2
  exact ⟨ENNReal.toReal_pos hpos.ne' (hvol_eq ▸ isCompact_stdTri2.measure_lt_top).ne, hvol_eq⟩

private noncomputable def triLin (u v : E2) : E2 →ₗ[ℝ] E2 where
  toFun x := x 0 • u + x 1 • v
  map_add' x y := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c x := by
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]

private lemma triLin_apply (u v x : E2) : triLin u v x = x 0 • u + x 1 • v := rfl

private lemma triLin_comp (L : E2 →ₗ[ℝ] E2) (p q : E2) :
    L.comp (triLin p q) = triLin (L p) (L q) := by ext x; simp [triLin_apply, map_add, map_smul]

private lemma det_triLin_coords (p q : E2) :
    LinearMap.det (triLin p q) = p 0 * q 1 - q 0 * p 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hentry (i j : Fin 2) :
      (LinearMap.toMatrix b b (triLin p q)) i j = (triLin p q (b j)) i := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
  have hb0 : b 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = EuclideanSpace.single 1 (1 : ℝ) := by
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  simp only [hentry, hb0, hb1, triLin_apply, EuclideanSpace.single, PiLp.single_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; simp

private lemma triLin_inj {u v : E2} (hli : LinearIndependent ℝ ![u, v]) :
    Function.Injective (triLin u v) := fun x y heq ↦ by
  have hsub : (x 0 - y 0) • u + (x 1 - y 1) • v = 0 := by
    have := sub_eq_zero.mpr heq; rw [triLin_apply, triLin_apply] at this
    convert this using 1; module
  have hz := Fintype.linearIndependent_iff.mp hli ![x 0 - y 0, x 1 - y 1]
    (by rw [Fin.sum_univ_two]; simpa using hsub)
  ext i; fin_cases i <;> [exact sub_eq_zero.mp (hz 0); exact sub_eq_zero.mp (hz 1)]

private noncomputable def triLinEquiv {u v : E2} (hli : LinearIndependent ℝ ![u, v]) :
    E2 ≃L[ℝ] E2 :=
  (LinearEquiv.ofBijective (triLin u v) ⟨triLin_inj hli,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp (triLin_inj hli)⟩
    ).toContinuousLinearEquiv

private lemma det_triLin_ne_zero {u v : E2} (hli : LinearIndependent ℝ ![u, v]) :
    LinearMap.det (triLin u v) ≠ 0 := by
  let e := (triLinEquiv hli).toLinearEquiv
  have hcomp : e.symm.toLinearMap.comp (triLin u v) = LinearMap.id := by ext1 x; exact e.left_inv x
  exact right_ne_zero_of_mul_eq_one (by rw [← LinearMap.det_comp, hcomp, LinearMap.det_id])

private lemma det_sq_pos {u v : E2} (hli : LinearIndependent ℝ ![u, v]) :
    0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  have hdet := det_triLin_ne_zero hli; rw [det_triLin_coords] at hdet
  rw [show ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = (u 0 * v 1 - v 0 * u 1) ^ 2 by
    rw [norm_sq2, norm_sq2, inner2]; ring]
  exact sq_pos_of_ne_zero hdet

private lemma volume_affine_image_triLin {A u v : E2} (hli : LinearIndependent ℝ ![u, v])
    {S : Set E2} (hS : IsOpen S) :
    volume ((fun x ↦ A + triLin u v x) '' S) =
      ENNReal.ofReal |LinearMap.det (triLin u v)| * volume S := by
  have himg : (fun x ↦ A + triLin u v x) '' S = (fun x ↦ (-A) + x) ⁻¹' (triLin u v '' S) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by abel⟩,
      fun ⟨z, hz, hzeq⟩ ↦ ⟨z, hz, by rw [hzeq]; abel⟩⟩
  have hopen : IsOpen (triLin u v '' S) := (triLinEquiv hli).toHomeomorph.isOpenMap S hS
  rw [himg, (measurePreserving_add_left volume (-A)).measure_preimage
    hopen.measurableSet.nullMeasurableSet, Measure.addHaar_image_linearMap]

private lemma simplex_linearIndependent (s : Affine.Simplex ℝ E2 2) :
    LinearIndependent ℝ ![s.points 1 - s.points 0, s.points 2 - s.points 0] := by
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ s.points 0).mp s.independent
  let e : Fin 2 → {i : Fin 3 // i ≠ 0} := ![⟨1, by decide⟩, ⟨2, by decide⟩]
  have he : Function.Injective e := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [e]
  convert h.comp e he using 1; ext i; fin_cases i <;> rfl

private lemma simplex_not_collinear (s : Affine.Simplex ℝ E2 2) :
    ¬ Collinear ℝ ({s.points 0, s.points 1, s.points 2} : Set E2) := by
  rw [← affineIndependent_iff_not_collinear_set]
  have hpts : (![s.points 0, s.points 1, s.points 2] : Fin 3 → E2) = s.points := by
    ext i; fin_cases i <;> rfl
  simpa [hpts] using s.independent

private lemma simplex_ne_verts (s : Affine.Simplex ℝ E2 2) :
    s.points 1 - s.points 0 ≠ 0 ∧ s.points 2 - s.points 0 ≠ 0 ∧ s.points 2 - s.points 1 ≠ 0 :=
  ⟨sub_ne_zero.mpr fun h ↦ by have := s.independent.injective h; contradiction,
   sub_ne_zero.mpr fun h ↦ by have := s.independent.injective h; contradiction,
   sub_ne_zero.mpr fun h ↦ by have := s.independent.injective h; contradiction⟩

private lemma simplex_isSimplex (s : Affine.Simplex ℝ E2 2) : Convex.IsSimplex s.closedSimplex := by
  have hdim : 2 + 1 = Module.finrank ℝ E2 + 1 :=
    congrArg (· + 1) (@finrank_euclideanSpace_fin ℝ _ 2).symm
  refine ⟨inferInstance, s.reindex (finCongr hdim), ?_⟩
  rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def]; congr 1; ext x
  simp only [Set.mem_range, Affine.Simplex.reindex, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hdim i, by simpa using hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨Fin.cast hdim.symm i, hi⟩⟩

private lemma closedSimplex_reindex (s : Affine.Simplex ℝ E2 2) (e : Fin 3 ≃ Fin 3) :
    (s.reindex e).closedSimplex = s.closedSimplex := by
  simp only [Affine.Simplex.closedSimplex_def]; congr 1; ext z; simp [Affine.Simplex.reindex]

private lemma closedSimplex_eq_image (s : Affine.Simplex ℝ E2 2) : s.closedSimplex =
    (fun x ↦ s.points 0 + triLin (s.points 1 - s.points 0) (s.points 2 - s.points 0) x) ''
      stdTri2 := by
  let A := s.points 0; let B := s.points 1; let C := s.points 2
  have hrange : Set.range s.points = {A, B, C} := by
    ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [A, B, C],
      fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  rw [Affine.Simplex.closedSimplex_def, hrange]; refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro z (rfl | rfl | rfl)
    · exact ⟨!₂[0, 0], by simp [stdTri2], by dsimp only [A]; simp [triLin_apply]⟩
    · exact ⟨!₂[1, 0], by simp [stdTri2], by dsimp only [A, B]; simp [triLin_apply]⟩
    · exact ⟨!₂[0, 1], by simp [stdTri2], by dsimp only [A, C]; simp [triLin_apply]⟩
  · have haff : (fun x ↦ s.points 0 + triLin (s.points 1 - s.points 0)
        (s.points 2 - s.points 0) x) '' stdTri2 = A +ᵥ ⇑(triLin (B - A) (C - A)) '' stdTri2 := by
      ext y; simp [Set.mem_vadd_set, vadd_eq_add, A, B, C]
    rw [haff]; exact (convex_stdTri2.linear_image (triLin (B - A) (C - A))).vadd A
  · rintro _ ⟨x, hx, rfl⟩
    let w : Fin 3 → ℝ := ![1 - x 0 - x 1, x 0, x 1]
    have hws : ∑ i : Fin 3, w i = 1 := by rw [Fin.sum_univ_three]; simp [w]; ring
    have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
      fin_cases i <;> simp [w] <;> linarith [hx.1, hx.2.1, hx.2.2]
    have hpt_eq : ∑ i : Fin 3, w i • (![A, B, C] : Fin 3 → E2) i =
        s.points 0 + triLin (s.points 1 - s.points 0) (s.points 2 - s.points 0) x := by
      rw [Fin.sum_univ_three]
      ext i; fin_cases i <;>
        simp [w, A, B, C, triLin_apply] <;> ring
    dsimp only
    rw [← hpt_eq]; exact (convex_convexHull ℝ {A, B, C}).sum_mem (fun i _ ↦ hw_nn i) hws
      fun i _ ↦ subset_convexHull ℝ _ (by fin_cases i <;> simp)

private lemma interior_closedSimplex_eq_image (s : Affine.Simplex ℝ E2 2) :
    interior s.closedSimplex =
      (fun x ↦ s.points 0 + triLin (s.points 1 - s.points 0) (s.points 2 - s.points 0) x) ''
        intStdTri2 := by
  let φ : E2 ≃ₜ E2 := (triLinEquiv (simplex_linearIndependent s)).toHomeomorph.trans
    (Homeomorph.addLeft (s.points 0))
  have hφ : ⇑φ = fun x ↦ s.points 0 +
      triLin (s.points 1 - s.points 0) (s.points 2 - s.points 0) x := by ext x; rfl
  rw [closedSimplex_eq_image s, ← hφ, ← φ.image_interior, interior_stdTri2_eq]

private lemma volume_closedSimplex_eq (s : Affine.Simplex ℝ E2 2) :
    (volume s.closedSimplex).toReal =
      |LinearMap.det (triLin (s.points 1 - s.points 0) (s.points 2 - s.points 0))| *
        (volume intStdTri2).toReal := by
  have hSimp := simplex_isSimplex s
  rw [← volume_interior_eq_of_isCompact_convex hSimp.isCompact hSimp.convex,
    interior_closedSimplex_eq_image s,
    volume_affine_image_triLin (simplex_linearIndependent s)
      (interior_stdTri2_eq ▸ isOpen_interior),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma projectsTo_segment_iff {P Q : E2} (hPQ : P ≠ Q) (y : E2) :
    projectsTo (convexHull ℝ {P, Q}) y ↔ 0 ≤ ⟪y - P, Q - P⟫ ∧ 0 ≤ ⟪y - Q, P - Q⟫ := by
  let E := convexHull ℝ {P, Q}
  have hnorm : 0 < ‖Q - P‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hPQ.symm))
  let t : ℝ := ⟪y - P, Q - P⟫ / ‖Q - P‖ ^ 2; let p : E2 := (1 - t) • P + t • Q
  have hspan : vectorSpan ℝ E = Submodule.span ℝ {Q - P} := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
      vectorSpan_pair_rev]; rfl
  have hp_mem : p ∈ affineSpan ℝ E := by
    rw [show p = (t • (Q - P)) +ᵥ P by dsimp only [p]; rw [vadd_eq_add]; module]
    refine AffineSubspace.vadd_mem_of_mem_direction ?_
      (subset_affineSpan ℝ E (subset_convexHull ℝ _ (by simp)))
    rw [direction_affineSpan, hspan]; exact Submodule.smul_mem _ t (Submodule.subset_span rfl)
  have horth : y - p ∈ (vectorSpan ℝ E)ᗮ := by
    rw [hspan, Submodule.mem_orthogonal_singleton_iff_inner_left,
      show y - p = (y - P) - t • (Q - P) by dsimp only [p]; module, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm.ne', sub_self]
  rw [projectsTo_def, faceOrthProj_eq_of_mem_affineSpan_of_orthogonal
    ⟨P, subset_convexHull ℝ _ (by simp)⟩ hp_mem horth]
  have hp_conv : p ∈ E ↔ 0 ≤ t ∧ t ≤ 1 := by
    rw [show E = convexHull ℝ {P, Q} from rfl, convexHull_pair]
    refine ⟨?_, fun ⟨ht0, ht1⟩ ↦ ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩⟩
    rintro ⟨a, b, ha, hb, hab, heq⟩
    have hdiff : b • (Q - P) = t • (Q - P) := by
      rw [show b • (Q - P) = a • P + b • Q - P by rw [show a = 1 - b by linarith]; module, heq]
      dsimp only [p]; module
    have hbt : b = t := mul_right_cancel₀ hnorm.ne' <| by
      have hi := congrArg (fun z ↦ ⟪z, Q - P⟫) hdiff
      rwa [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
    rw [← hbt]; exact ⟨hb, by linarith⟩
  have h1mt : 1 - t = ⟪y - Q, P - Q⟫ / ‖Q - P‖ ^ 2 := by
    dsimp only [t]; rw [one_sub_div hnorm.ne', ← real_inner_self_eq_norm_sq,
      show P - Q = -(Q - P) by abel, inner_neg_right, show y - Q = (y - P) - (Q - P) by abel]
    simp only [inner_sub_left]; ring
  rw [hp_conv, ← sub_nonneg (a := 1) (b := t), h1mt,
    le_div_iff₀ hnorm, le_div_iff₀ hnorm, zero_mul]

private lemma finset_fin3_cases' (I : Finset (Fin 3)) (h1 : I.Nonempty) (h2 : I ≠ Finset.univ) :
    I = {0, 1} ∨ I = {0, 2} ∨ I = {1, 2} ∨ I = {0} ∨ I = {1} ∨ I = {2} := by revert I h1 h2; decide

private lemma simplex_isFacet_iff (s : Affine.Simplex ℝ E2 2) {F : Set E2} :
    Convex.IsFacet s.closedSimplex F ↔ F = convexHull ℝ {s.points 0, s.points 1} ∨
      F = convexHull ℝ {s.points 0, s.points 2} ∨ F = convexHull ℝ {s.points 1, s.points 2} := by
  classical
  have hdimT : Module.finrank ℝ (vectorSpan ℝ s.closedSimplex) = 2 := by
    rw [← direction_affineSpan, (simplex_isSimplex s).affineSpan_eq_top,
      AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  have hpair (i j : Fin 3) (hij : i ≠ j) :
      Convex.IsFacet s.closedSimplex (convexHull ℝ {s.points i, s.points j}) := by
    have hFace := (Convex.isFace_closedSimplex_iff s).mpr
      ⟨({i, j} : Set (Fin 3)), by rw [Set.image_pair]⟩
    have hspan : vectorSpan ℝ (convexHull ℝ {s.points i, s.points j}) =
        Submodule.span ℝ {s.points j - s.points i} := by
      rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair_rev]
      rfl
    rw [Convex.isFacet_iff_finrank_vectorSpan, hdimT]
    exact ⟨hFace, ⟨s.points i, subset_convexHull ℝ _ (by simp)⟩, by
      rw [hspan, finrank_span_singleton
        (sub_ne_zero.mpr fun h ↦ hij (s.independent.injective h.symm))]⟩
  refine ⟨fun hFac ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨Iset, rfl⟩ := (Convex.isFace_closedSimplex_iff s).mp hFac.isFace
    let I : Finset (Fin 3) := Finset.univ.filter (· ∈ Iset)
    have himg : s.points '' Iset = s.points '' (I : Set (Fin 3)) := by congr 1; ext k; simp [I]
    rw [himg] at hFac ⊢
    have hIne : I.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have := hFac.nonempty; simp [hemp] at this
    have hIuniv : I ≠ Finset.univ := fun hu ↦ hFac.ne <| by
      rw [hu, Finset.coe_univ, Set.image_univ, Affine.Simplex.closedSimplex_def]
    rcases finset_fin3_cases' I hIne hIuniv with hI | hI | hI | hI | hI | hI
    · left; rw [hI]; simp
    · right; left; rw [hI]; simp
    · right; right; rw [hI]; simp
    all_goals exfalso; have h1 := hFac.finrank_vectorSpan
    all_goals rw [hdimT, hI, Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
      vectorSpan_singleton, finrank_bot] at h1; norm_num at h1
  · rcases h with rfl | rfl | rfl
    · exact hpair 0 1 (by decide)
    · exact hpair 0 2 (by decide)
    · exact hpair 1 2 (by decide)

private lemma simplex_edges_pairwise_ne (s : Affine.Simplex ℝ E2 2) :
    convexHull ℝ {s.points 0, s.points 1} ≠ convexHull ℝ {s.points 0, s.points 2} ∧
    convexHull ℝ {s.points 0, s.points 1} ≠ convexHull ℝ {s.points 1, s.points 2} ∧
    convexHull ℝ {s.points 0, s.points 2} ≠ convexHull ℝ {s.points 1, s.points 2} := by
  have hli := simplex_linearIndependent s
  have hnot02 : s.points 1 ∉ convexHull ℝ {s.points 0, s.points 2} := fun h ↦ by
    rw [convexHull_pair] at h; obtain ⟨a, b, _, _, hab, heq⟩ := h
    have hz := Fintype.linearIndependent_iff.mp hli ![1, -b] <| by
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul]
      rw [show a = 1 - b by linarith] at heq; rw [← heq]; module
    simpa using hz 0
  have hnot12 : s.points 0 ∉ convexHull ℝ {s.points 1, s.points 2} := fun h ↦ by
    rw [convexHull_pair] at h; obtain ⟨a, b, _, _, hab, heq⟩ := h
    have hz := Fintype.linearIndependent_iff.mp hli ![a, b] <| by
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show a • (s.points 1 - s.points 0) + b • (s.points 2 - s.points 0) =
          a • s.points 1 + b • s.points 2 - (a + b) • s.points 0 by module,
        heq, hab, one_smul, sub_self]
    have ha := hz 0; have hb := hz 1; simp at ha hb; linarith
  exact ⟨fun h ↦ hnot02 (h ▸ subset_convexHull ℝ _ (by simp)),
    fun h ↦ hnot12 (h ▸ subset_convexHull ℝ _ (by simp)),
    fun h ↦ hnot12 (h ▸ subset_convexHull ℝ _ (by simp))⟩

private lemma normalCount_triangle_generic (s : Affine.Simplex ℝ E2 2) {y : E2}
    (hy : y ∈ interior s.closedSimplex \ bifurcationSet s.closedSimplex) :
    normalCount s.closedSimplex y = 2 * ({E ∈ ({convexHull ℝ {s.points 0, s.points 1},
      convexHull ℝ {s.points 0, s.points 2}, convexHull ℝ {s.points 1, s.points 2}} :
      Set (Set E2)) | projectsTo E y}.ncard) := by
  have hPoly := Convex.IsSimplex.isPolytope (simplex_isSimplex s)
  rw [planar_normalCount_eq_two_mul hPoly hy, planar_criticalCountOfIndex_zero_eq hPoly hy]
  congr 2; ext F; simp only [mem_ofPred_eq, simplex_isFacet_iff]; tauto

private lemma triangle_edge_inners {A u v x y : E2} (hy : y - A = x 0 • u + x 1 • v) :
    ⟪y - A, u⟫ = x 0 * ‖u‖ ^ 2 + x 1 * ⟪u, v⟫ ∧
    ⟪y - (A + u), -u⟫ = (1 - x 0 - x 1) * ‖u‖ ^ 2 + x 1 * (‖u‖ ^ 2 - ⟪u, v⟫) ∧
    ⟪y - A, v⟫ = x 0 * ⟪u, v⟫ + x 1 * ‖v‖ ^ 2 ∧
    ⟪y - (A + v), -v⟫ = (1 - x 0 - x 1) * ‖v‖ ^ 2 + x 0 * (‖v‖ ^ 2 - ⟪u, v⟫) ∧
    ⟪y - (A + u), v - u⟫ = (1 - x 0 - x 1) * (‖u‖ ^ 2 - ⟪u, v⟫) + x 1 * ‖v - u‖ ^ 2 ∧
    ⟪y - (A + v), u - v⟫ = (1 - x 0 - x 1) * (‖v‖ ^ 2 - ⟪u, v⟫) + x 0 * ‖v - u‖ ^ 2 := by
  have hyu : y - (A + u) = (x 0 - 1) • u + x 1 • v := by
    rw [show y - (A + u) = (y - A) - u by abel, hy]; module
  have hyv : y - (A + v) = x 0 • u + (x 1 - 1) • v := by
    rw [show y - (A + v) = (y - A) - v by abel, hy]; module
  have hvu2 : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪u, v⟫ + ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm v u]
  · rw [hyu, inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm v u]; ring
  · rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  · rw [hyv, inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; ring
  · rw [hyu, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm u v, hvu2]; ring
  · rw [hyv, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm u v, hvu2]; ring

private lemma triangle_interior_projectsTo_edges (s : Affine.Simplex ℝ E2 2)
    {x y : E2} (hx : x ∈ intStdTri2)
    (hxy : s.points 0 + triLin (s.points 1 - s.points 0) (s.points 2 - s.points 0) x = y)
    (hdu : 0 ≤ ‖s.points 1 - s.points 0‖ ^ 2 - ⟪s.points 1 - s.points 0, s.points 2 - s.points 0⟫)
    (hdv : 0 ≤ ‖s.points 2 - s.points 0‖ ^ 2 - ⟪s.points 1 - s.points 0, s.points 2 - s.points 0⟫) :
    projectsTo (convexHull ℝ {s.points 1, s.points 2}) y ∧
      (projectsTo (convexHull ℝ {s.points 0, s.points 1}) y ↔
        0 ≤ ⟪y - s.points 0, s.points 1 - s.points 0⟫) ∧
      (projectsTo (convexHull ℝ {s.points 0, s.points 2}) y ↔
        0 ≤ ⟪y - s.points 0, s.points 2 - s.points 0⟫) := by
  let A := s.points 0; let B := s.points 1; let C := s.points 2; let u := B - A; let v := C - A
  have hne := simplex_ne_verts s
  have hyx : y - A = x 0 • u + x 1 • v := by rw [← hxy, add_sub_cancel_left]; rfl
  obtain ⟨_, hi2, _, hi4, hi5, hi6⟩ := triangle_edge_inners hyx
  have hBA : 0 ≤ ⟪y - B, A - B⟫ := by
    rw [show y - B = y - (A + u) by dsimp only [u]; abel,
      show A - B = -u by dsimp only [u]; abel, hi2]; nlinarith [hx.2.1, hx.2.2, sq_nonneg ‖u‖]
  have hCA : 0 ≤ ⟪y - C, A - C⟫ := by
    rw [show y - C = y - (A + v) by dsimp only [v]; abel,
      show A - C = -v by dsimp only [v]; abel, hi4]; nlinarith [hx.1, hx.2.2, sq_nonneg ‖v‖]
  have hBC1 : 0 ≤ ⟪y - B, C - B⟫ := by
    rw [show y - B = y - (A + u) by dsimp only [u]; abel,
      show C - B = v - u by dsimp only [u, v]; abel, hi5]
    nlinarith [hx.2.1, hx.2.2, sq_nonneg ‖v - u‖]
  have hCB1 : 0 ≤ ⟪y - C, B - C⟫ := by
    rw [show y - C = y - (A + v) by dsimp only [v]; abel,
      show B - C = u - v by dsimp only [u, v]; abel, hi6]
    nlinarith [hx.1, hx.2.2, sq_nonneg ‖v - u‖]
  refine ⟨(projectsTo_segment_iff (sub_ne_zero.mp hne.2.2).symm y).mpr ⟨hBC1, hCB1⟩, ?_, ?_⟩
  · rw [projectsTo_segment_iff (sub_ne_zero.mp hne.1).symm y]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hBA⟩⟩
  · rw [projectsTo_segment_iff (sub_ne_zero.mp hne.2.1).symm y]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hCA⟩⟩

private lemma angle_le_pi_div_two_iff_inner_nonneg {x y : E2} (hx : x ≠ 0) (hy : y ≠ 0) :
    InnerProductGeometry.angle x y ≤ π / 2 ↔ 0 ≤ ⟪x, y⟫ := by
  have hnorm : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  rw [← Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨InnerProductGeometry.angle_nonneg x y, InnerProductGeometry.angle_le_pi x y⟩,
    Real.cos_pi_div_two, InnerProductGeometry.cos_angle, le_div_iff₀ hnorm, zero_mul]

private lemma pi_div_two_lt_angle_iff_inner_neg {x y : E2} (hx : x ≠ 0) (hy : y ≠ 0) :
    π / 2 < InnerProductGeometry.angle x y ↔ ⟪x, y⟫ < 0 := by
  rw [← not_le, angle_le_pi_div_two_iff_inner_nonneg hx hy, not_le]

private lemma tan_mul_tan_of_obtuse (s : Affine.Simplex ℝ E2 2)
    (hobt : π / 2 < ∠ (s.points 1) (s.points 0) (s.points 2)) :
    let u := s.points 1 - s.points 0; let v := s.points 2 - s.points 0
    0 < ‖u‖ ^ 2 - ⟪u, v⟫ ∧ 0 < ‖v‖ ^ 2 - ⟪u, v⟫ ∧
      Real.tan (∠ (s.points 0) (s.points 1) (s.points 2)) *
        Real.tan (∠ (s.points 0) (s.points 2) (s.points 1)) =
        (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) / ((‖u‖ ^ 2 - ⟪u, v⟫) * (‖v‖ ^ 2 - ⟪u, v⟫)) := by
  let A := s.points 0; let B := s.points 1; let C := s.points 2; let u := B - A; let v := C - A
  have hne := simplex_ne_verts s; have hu : u ≠ 0 := hne.1; have hv : v ≠ 0 := hne.2.1
  have hvu : v - u ≠ 0 := by
    dsimp only [u, v, A, B, C]; rw [sub_sub_sub_cancel_right]; exact hne.2.2
  have huv_ne : u - v ≠ 0 := fun h ↦ hvu (by rw [show v - u = -(u - v) by abel, h, neg_zero])
  have huv_neg : ⟪u, v⟫ < 0 := (pi_div_two_lt_angle_iff_inner_neg hu hv).mp hobt
  have hdu : 0 < ‖u‖ ^ 2 - ⟪u, v⟫ := by linarith [sq_pos_of_pos (norm_pos_iff.mpr hu)]
  have hdv : 0 < ‖v‖ ^ 2 - ⟪u, v⟫ := by linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]
  have hβ_eq : ∠ A B C = InnerProductGeometry.angle (-u) (v - u) := by
    simp [EuclideanGeometry.angle, u, v, A, B, C, vsub_eq_sub, neg_sub]
  have hγ_eq : ∠ A C B = InnerProductGeometry.angle (-v) (u - v) := by
    simp [EuclideanGeometry.angle, u, v, A, B, C, vsub_eq_sub, neg_sub]
  have hsin_β : Real.sin (∠ A B C) * (‖-u‖ * ‖v - u‖) = √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
    rw [hβ_eq, InnerProductGeometry.sin_angle_mul_norm_mul_norm]
    simp only [inner_neg_left, inner_neg_right, neg_neg]; rw [neg_mul_neg, inner_sub_det_eq]
  have hsin_γ : Real.sin (∠ A C B) * (‖-v‖ * ‖u - v‖) = √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
    rw [hγ_eq, InnerProductGeometry.sin_angle_mul_norm_mul_norm]
    simp only [inner_neg_left, inner_neg_right, neg_neg]
    rw [neg_mul_neg, inner_sub_det_eq, real_inner_comm v u, mul_comm (‖v‖ ^ 2)]
  have hpu : ‖-u‖ * ‖v - u‖ ≠ 0 :=
    (mul_pos (norm_pos_iff.mpr (neg_ne_zero.mpr hu)) (norm_pos_iff.mpr hvu)).ne'
  have hpv : ‖-v‖ * ‖u - v‖ ≠ 0 :=
    (mul_pos (norm_pos_iff.mpr (neg_ne_zero.mpr hv)) (norm_pos_iff.mpr huv_ne)).ne'
  have hcos_β : Real.cos (∠ A B C) * (‖-u‖ * ‖v - u‖) = ‖u‖ ^ 2 - ⟪u, v⟫ := by
    rw [hβ_eq, InnerProductGeometry.cos_angle, div_mul_cancel₀ _ hpu, inner_neg_left,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm v u]; ring
  have hcos_γ : Real.cos (∠ A C B) * (‖-v‖ * ‖u - v‖) = ‖v‖ ^ 2 - ⟪u, v⟫ := by
    rw [hγ_eq, InnerProductGeometry.cos_angle, div_mul_cancel₀ _ hpv, inner_neg_left,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm v u]; ring
  have htan_β : Real.tan (∠ A B C) = √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) / (‖u‖ ^ 2 - ⟪u, v⟫) := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_mul_right _ _ hpu, hsin_β, hcos_β]
  have htan_γ : Real.tan (∠ A C B) = √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) / (‖v‖ ^ 2 - ⟪u, v⟫) := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_mul_right _ _ hpv, hsin_γ, hcos_γ]
  refine ⟨hdu, hdv, ?_⟩
  rw [htan_β, htan_γ, div_mul_div_comm,
    Real.mul_self_sqrt (det_sq_pos (simplex_linearIndependent s)).le]

private lemma triangle_obtuse_angle_id (s : Affine.Simplex ℝ E2 2)
    (hobt : π / 2 < ∠ (s.points 1) (s.points 0) (s.points 2)) :
    let α := ∠ (s.points 1) (s.points 0) (s.points 2)
    let β := ∠ (s.points 0) (s.points 1) (s.points 2)
    let γ := ∠ (s.points 0) (s.points 2) (s.points 1)
    α + β + γ = π ∧ 0 < β ∧ β < π / 2 ∧ 0 < γ ∧ γ < π / 2 ∧ Real.cos α < 0 ∧
      1 - Real.tan β * Real.tan γ = (-Real.cos α) / (Real.cos β * Real.cos γ) := by
  let A := s.points 0; let B := s.points 1; let C := s.points 2
  have hnc := simplex_not_collinear s; have hne := simplex_ne_verts s
  have hβ_pos : 0 < ∠ A B C :=
    EuclideanGeometry.angle_pos_of_not_collinear (by simpa only [Set.insert_comm] using hnc)
  have hγ_pos : 0 < ∠ A C B := EuclideanGeometry.angle_pos_of_not_collinear <| by
    have heq : ({A, C, B} : Set E2) = {A, B, C} := by ext x; simp; tauto
    simpa [heq] using hnc
  have hsum : ∠ B A C + ∠ A B C + ∠ A C B = π := by
    have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C (sub_ne_zero.mp hne.1)
    rw [EuclideanGeometry.angle_comm (s.points 1) (s.points 2) (s.points 0),
      EuclideanGeometry.angle_comm (s.points 2) (s.points 0) (s.points 1)] at h; linarith
  have hβ_lt : ∠ A B C < π / 2 := by linarith
  have hγ_lt : ∠ A C B < π / 2 := by linarith
  have hcos_α : Real.cos (∠ B A C) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hobt (by linarith [Real.pi_pos])
  have hcos_β : 0 < Real.cos (∠ A B C) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ_lt⟩
  have hcos_γ : 0 < Real.cos (∠ A C B) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ_lt⟩
  refine ⟨hsum, hβ_pos, hβ_lt, hγ_pos, hγ_lt, hcos_α, ?_⟩
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    show ∠ B A C = π - (∠ A B C + ∠ A C B) from by linarith, Real.cos_pi_sub, neg_neg, Real.cos_add]
  dsimp only [A, B, C] at hcos_β hcos_γ ⊢
  field_simp [hcos_β.ne', hcos_γ.ne']

private lemma obtuse_S6_props (s : Affine.Simplex ℝ E2 2)
    (hobt : π / 2 < ∠ (s.points 1) (s.points 0) (s.points 2)) :
    let A := s.points 0; let u := s.points 1 - A; let v := s.points 2 - A
    let S6 : Set E2 := {y ∈ interior s.closedSimplex | 0 < ⟪y - A, u⟫ ∧ 0 < ⟪y - A, v⟫}
    IsOpen S6 ∧ S6 ⊆ s.closedSimplex ∧ (volume S6).toReal =
      ((‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) / ((‖u‖ ^ 2 - ⟪u, v⟫) * (‖v‖ ^ 2 - ⟪u, v⟫))) *
        (volume s.closedSimplex).toReal := by
  let A := s.points 0; let u := s.points 1 - A; let v := s.points 2 - A
  have hne := simplex_ne_verts s; have hli := simplex_linearIndependent s
  have hu : u ≠ 0 := hne.1; have hv : v ≠ 0 := hne.2.1
  have huv_neg : ⟪u, v⟫ < 0 := (pi_div_two_lt_angle_iff_inner_neg hu hv).mp hobt
  have hdu : 0 < ‖u‖ ^ 2 - ⟪u, v⟫ := by linarith [sq_pos_of_pos (norm_pos_iff.mpr hu)]
  have hdv : 0 < ‖v‖ ^ 2 - ⟪u, v⟫ := by linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]
  have hdet_eq : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := det_sq_pos hli
  let sB : ℝ := ‖u‖ ^ 2 / (‖u‖ ^ 2 - ⟪u, v⟫); let sC : ℝ := -⟪u, v⟫ / (‖v‖ ^ 2 - ⟪u, v⟫)
  have hsB_oo : sB ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sq_pos_of_pos (norm_pos_iff.mpr hu)) hdu, (div_lt_one hdu).mpr (by linarith)⟩
  have hsC_oo : sC ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos (neg_pos.mpr huv_neg) hdv,
    (div_lt_one hdv).mpr (by linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)])⟩
  have hsBC_diff : sB - sC =
      (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) / ((‖u‖ ^ 2 - ⟪u, v⟫) * (‖v‖ ^ 2 - ⟪u, v⟫)) := by
    dsimp only [sB, sC]; field_simp [hdu.ne', hdv.ne']; ring
  have hsBC_pos : 0 < sB - sC := hsBC_diff ▸ div_pos hdet_eq (mul_pos hdu hdv)
  let L := triLin u v; let M := triLin !₂[1 - sB, sB] !₂[1 - sC, sC]; let L6 := L.comp M
  have hL6_eq : L6 = triLin (L !₂[1 - sB, sB]) (L !₂[1 - sC, sC]) := triLin_comp L _ _
  have hM_det : LinearMap.det M = sC - sB := by
    dsimp only [M]; rw [det_triLin_coords]; simp; ring
  have hL6_det : LinearMap.det L6 = LinearMap.det L * (sC - sB) := by
    dsimp only [L6]; rw [LinearMap.det_comp, hM_det]
  have hpB_u : ⟪L !₂[1 - sB, sB], u⟫ = 0 := by
    dsimp only [L, triLin_apply, sB]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm u v]; field_simp [hdu.ne']; ring
  have hpC_v : ⟪L !₂[1 - sC, sC], v⟫ = 0 := by
    dsimp only [L, triLin_apply, sC]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hdv.ne']; ring
  have hpB_v : 0 < ⟪L !₂[1 - sB, sB], v⟫ := by
    have heq : ⟪L !₂[1 - sB, sB], v⟫ = (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) / (‖u‖ ^ 2 - ⟪u, v⟫) := by
      dsimp only [L, triLin_apply, sB]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hdu.ne']; ring
    rw [heq]; exact div_pos hdet_eq hdu
  have hpC_u : 0 < ⟪L !₂[1 - sC, sC], u⟫ := by
    have heq : ⟪L !₂[1 - sC, sC], u⟫ = (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) / (‖v‖ ^ 2 - ⟪u, v⟫) := by
      dsimp only [L, triLin_apply, sC]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [real_inner_comm u v]; field_simp [hdv.ne']; ring
    rw [heq]; exact div_pos hdet_eq hdv
  have hli6 : LinearIndependent ℝ ![L !₂[1 - sB, sB], L !₂[1 - sC, sC]] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congrArg (fun z ↦ ⟪z, u⟫) hg; have h1 := congrArg (fun z ↦ ⟪z, v⟫) hg
    rw [Fin.sum_univ_two] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_left, real_inner_smul_left,
      hpB_u, hpC_v, mul_zero, zero_add, add_zero, inner_zero_left] at h0 h1
    fin_cases i
    · exact (mul_eq_zero.mp h1).resolve_right hpB_v.ne'
    · exact (mul_eq_zero.mp h0).resolve_right hpC_u.ne'
  let S6 : Set E2 := {y ∈ interior s.closedSimplex | 0 < ⟪y - A, u⟫ ∧ 0 < ⟪y - A, v⟫}
  have hS6_img : S6 =
      (fun x ↦ A + triLin (L !₂[1 - sB, sB]) (L !₂[1 - sC, sC]) x) '' intStdTri2 := by
    ext y; dsimp only [S6]; rw [mem_ofPred_eq, interior_closedSimplex_eq_image s]; constructor
    · rintro ⟨⟨x, hx, hxy⟩, hyu, hyv⟩
      have hL6_inj : Function.Injective L6 := hL6_eq ▸ triLin_inj hli6
      have hM_inj : Function.Injective M := fun a b hab ↦ hL6_inj <| by
        change L (M a) = L (M b); rw [hab]
      obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hM_inj x
      have hyw : y - A = L6 w := by rw [← hxy, add_sub_cancel_left]; exact congrArg L hw.symm
      have hyw_u : ⟪y - A, u⟫ = w 1 * ⟪L !₂[1 - sC, sC], u⟫ := by
        rw [hyw, hL6_eq, triLin_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hpB_u, mul_zero, zero_add]
      have hyw_v : ⟪y - A, v⟫ = w 0 * ⟪L !₂[1 - sB, sB], v⟫ := by
        rw [hyw, hL6_eq, triLin_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hpC_v, mul_zero, add_zero]
      have hx0 : x 0 = w 0 * (1 - sB) + w 1 * (1 - sC) := by
        simpa [M, triLin_apply] using (congrArg (· (0 : Fin 2)) hw).symm
      have hx1 : x 1 = w 0 * sB + w 1 * sC := by
        simpa [M, triLin_apply] using (congrArg (· (1 : Fin 2)) hw).symm
      refine ⟨w, ⟨(mul_pos_iff_of_pos_right hpB_v).mp (hyw_v ▸ hyv),
        (mul_pos_iff_of_pos_right hpC_u).mp (hyw_u ▸ hyu), by linarith [hx.2.2]⟩, ?_⟩
      rw [← hxy, ← hL6_eq]; exact congrArg (A + L ·) hw
    · rintro ⟨w, hw, rfl⟩
      have hMw : M w ∈ intStdTri2 := by
        dsimp only [intStdTri2, M]
        simp only [mem_ofPred_eq, triLin_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        refine ⟨?_, ?_, ?_⟩
        · exact add_pos (mul_pos hw.1 (sub_pos.mpr hsB_oo.2))
            (mul_pos hw.2.1 (sub_pos.mpr hsC_oo.2))
        · exact add_pos (mul_pos hw.1 hsB_oo.1) (mul_pos hw.2.1 hsC_oo.1)
        · linarith [hw.2.2]
      refine ⟨⟨M w, hMw, by rw [← hL6_eq]; rfl⟩, ?_, ?_⟩
      · rw [add_sub_cancel_left, triLin_apply, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, hpB_u, mul_zero, zero_add]; exact mul_pos hw.2.1 hpC_u
      · rw [add_sub_cancel_left, triLin_apply, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, hpC_v, mul_zero, add_zero]; exact mul_pos hw.1 hpB_v
  let φ : E2 ≃ₜ E2 := (triLinEquiv hli6).toHomeomorph.trans (Homeomorph.addLeft A)
  have hS6_open : IsOpen S6 := by
    rw [hS6_img, show (fun x ↦ A + triLin (L !₂[1 - sB, sB]) (L !₂[1 - sC, sC]) x) = ⇑φ by rfl]
    exact φ.isOpenMap _ (interior_stdTri2_eq ▸ isOpen_interior)
  have hS6_vol : (volume S6).toReal = (sB - sC) * (volume s.closedSimplex).toReal := by
    rw [hS6_img, volume_affine_image_triLin hli6 (interior_stdTri2_eq ▸ isOpen_interior),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← hL6_eq, hL6_det, abs_mul,
      show |sC - sB| = sB - sC by rw [abs_of_neg (by linarith [hsBC_pos])]; ring,
      volume_closedSimplex_eq s]; ring
  exact ⟨hS6_open, fun _ h ↦ interior_subset h.1, hsBC_diff ▸ hS6_vol⟩

/-- **Obtuse planar triangle formula (`ConcNormals.tex`, Proposition lines 912–920)**:
if the angle at `s.points 0` is obtuse (`π / 2 < ∠ (s.points 1) (s.points 0) (s.points 2)`), then
`averageNormalCount s.closedSimplex = 4 + 2 * Real.tan β * Real.tan γ`. -/
theorem averageNormalCount_obtuseTriangle_eq
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (hobt : π / 2 < ∠ (s.points 1) (s.points 0) (s.points 2)) :
    averageNormalCount s.closedSimplex =
      4 + 2 * Real.tan (∠ (s.points 0) (s.points 1) (s.points 2)) *
        Real.tan (∠ (s.points 0) (s.points 2) (s.points 1)) := by
  classical
  let A := s.points 0; let B := s.points 1; let C := s.points 2
  let u := B - A; let v := C - A; let T := s.closedSimplex
  have hSimp := simplex_isSimplex s; have hPoly := Convex.IsSimplex.isPolytope hSimp
  have hne := simplex_ne_verts s; have hli := simplex_linearIndependent s
  obtain ⟨hdu, hdv, htan⟩ := tan_mul_tan_of_obtuse s hobt
  obtain ⟨hS6_open, hS6_sub_T, hS6_vol⟩ := obtuse_S6_props s hobt
  let S6 : Set E2 := {y ∈ interior T | 0 < ⟪y - A, u⟫ ∧ 0 < ⟪y - A, v⟫}
  have hae_T : ∀ᵐ y ∂(volume.restrict T),
      (normalCount T y : ℝ) = (4 : ℝ) + S6.indicator (fun _ ↦ (2 : ℝ)) y := by
    let N_u : Set E2 := {y | (innerSL ℝ u).toLinearMap y = ⟪u, A⟫}
    let N_v : Set E2 := {y | (innerSL ℝ v).toLinearMap y = ⟪v, A⟫}
    have hf_ne (w : E2) (hw : w ≠ 0) : (innerSL ℝ w).toLinearMap ≠ 0 :=
      fun h0 ↦ hw (by simpa using congrArg (· w) h0)
    have hnull_uv : (volume.restrict T) (N_u ∪ N_v) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (measure_union_null
        (hyperplane_null_of_linearMap_ne_zero (hf_ne u hne.1) ⟪u, A⟫)
        (hyperplane_null_of_linearMap_ne_zero (hf_ne v hne.2.1) ⟪v, A⟫)))
    have hae_n : ∀ᵐ y ∂(volume.restrict T), y ∉ N_u ∪ N_v := ae_iff.mpr <|
      measure_mono_null (fun _ hy ↦ by simpa only [mem_ofPred_eq, not_not] using hy) hnull_uv
    filter_upwards [ae_mem_interior_sdiff_bifurcationSet_restrict hPoly, hae_n] with y hy_gen hy_n
    have hnu : ⟪y - A, u⟫ ≠ 0 := fun h ↦ hy_n (Or.inl (by
      change ⟪u, y⟫ = ⟪u, A⟫; rw [← sub_eq_zero, ← inner_sub_right, real_inner_comm]; exact h))
    have hnv : ⟪y - A, v⟫ ≠ 0 := fun h ↦ hy_n (Or.inr (by
      change ⟪v, y⟫ = ⟪v, A⟫; rw [← sub_eq_zero, ← inner_sub_right, real_inner_comm]; exact h))
    have hy_int : y ∈ interior T := hy_gen.1
    rw [interior_closedSimplex_eq_image s] at hy_gen; obtain ⟨⟨x, hx, hxy⟩, hy_nbif⟩ := hy_gen
    obtain ⟨hproj_BC, hproj_AB', hproj_AC'⟩ :=
      triangle_interior_projectsTo_edges s hx hxy hdu.le hdv.le
    have hproj_AB : projectsTo (convexHull ℝ {A, B}) y ↔ 0 < ⟪y - A, u⟫ :=
      ⟨fun h ↦ lt_of_le_of_ne (hproj_AB'.mp h) hnu.symm, fun h ↦ hproj_AB'.mpr h.le⟩
    have hproj_AC : projectsTo (convexHull ℝ {A, C}) y ↔ 0 < ⟪y - A, v⟫ :=
      ⟨fun h ↦ lt_of_le_of_ne (hproj_AC'.mp h) hnv.symm, fun h ↦ hproj_AC'.mpr h.le⟩
    have hnot_both : ¬ (⟪y - A, u⟫ < 0 ∧ ⟪y - A, v⟫ < 0) := fun ⟨h1, h2⟩ ↦ by
      have hyx : y - A = x 0 • u + x 1 • v := by rw [← hxy, add_sub_cancel_left]; rfl
      have heq : x 0 * ⟪y - A, u⟫ + x 1 * ⟪y - A, v⟫ = ‖y - A‖ ^ 2 := by
        have hy_in : ⟪y - A, y - A⟫ = ⟪y - A, x 0 • u + x 1 • v⟫ := by conv_rhs => rw [← hyx]
        rw [← real_inner_self_eq_norm_sq, hy_in,
          inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hpos : 0 < ‖y - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun hya ↦ by
        have hLx0 : triLin u v x = 0 := by
          have : A + triLin u v x = y := hxy
          rw [← add_sub_cancel_left A (triLin u v x), this]; exact hya
        have hx0 := congrArg (· (0 : Fin 2)) (triLin_inj hli (hLx0.trans (map_zero _).symm))
        simp at hx0; linarith [hx.1])
      nlinarith [hx.1, hx.2.1]
    have hpe := simplex_edges_pairwise_ne s
    let E01 := convexHull ℝ {A, B}; let E02 := convexHull ℝ {A, C}; let E12 := convexHull ℝ {B, C}
    rw [normalCount_triangle_generic s ⟨hy_int, hy_nbif⟩, Set.indicator_apply]
    rcases lt_or_gt_of_ne hnu with hu_lt | hu_gt <;> rcases lt_or_gt_of_ne hnv with hv_lt | hv_gt
    · exact absurd ⟨hu_lt, hv_lt⟩ hnot_both
    · have hS : {E ∈ ({E01, E02, E12} : Set (Set E2)) | projectsTo E y} = {E02, E12} := by
        ext E; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
        exact ⟨by rintro ⟨rfl | rfl | rfl, hp⟩
                  · exact absurd (hproj_AB.mp hp) (not_lt.mpr hu_lt.le)
                  · exact Or.inl rfl
                  · exact Or.inr rfl,
          by rintro (rfl | rfl); exacts [⟨Or.inr (Or.inl rfl), hproj_AC.mpr hv_gt⟩,
            ⟨Or.inr (Or.inr rfl), hproj_BC⟩]⟩
      have hnin : y ∉ S6 := fun h ↦ (not_lt.mpr hu_lt.le) h.2.1
      rw [hS, Set.ncard_pair hpe.2.2, ite_eq_right_iff.mpr (fun h ↦ absurd h hnin)]; norm_num
    · have hS : {E ∈ ({E01, E02, E12} : Set (Set E2)) | projectsTo E y} = {E01, E12} := by
        ext E; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
        exact ⟨by rintro ⟨rfl | rfl | rfl, hp⟩; · exact Or.inl rfl
                  · exact absurd (hproj_AC.mp hp) (not_lt.mpr hv_lt.le)
                  · exact Or.inr rfl,
          by rintro (rfl | rfl); exacts [⟨Or.inl rfl, hproj_AB.mpr hu_gt⟩,
            ⟨Or.inr (Or.inr rfl), hproj_BC⟩]⟩
      have hnin : y ∉ S6 := fun h ↦ (not_lt.mpr hv_lt.le) h.2.2
      rw [hS, Set.ncard_pair hpe.2.1, ite_eq_right_iff.mpr (fun h ↦ absurd h hnin)]; norm_num
    · have hS : {E ∈ ({E01, E02, E12} : Set (Set E2)) | projectsTo E y} = {E01, E02, E12} := by
        ext E; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        rcases h with rfl | rfl | rfl
        exacts [hproj_AB.mpr hu_gt, hproj_AC.mpr hv_gt, hproj_BC]
      have hin : y ∈ S6 := ⟨hy_int, hu_gt, hv_gt⟩
      rw [hS, Set.ncard_insert_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨hpe.1, hpe.2.1⟩),
        Set.ncard_pair hpe.2.2, ite_eq_left_iff.mpr (fun h ↦ absurd hin h)]; norm_num
  have hvol_pos : 0 < (volume T).toReal := by
    rw [volume_closedSimplex_eq s]
    exact mul_pos (abs_pos.mpr (det_triLin_ne_zero hli)) volume_intStdTri2_pos.1
  rw [averageNormalCount_def, integral_congr_ae hae_T,
    integral_add (integrableOn_const (C := (4 : ℝ)) hSimp.isCompact.measure_lt_top.ne (by simp))
      ((integrableOn_const (C := (2 : ℝ)) hSimp.isCompact.measure_lt_top.ne (by simp)).indicator
        hS6_open.measurableSet),
    setIntegral_const, smul_eq_mul, Measure.real_def,
    setIntegral_indicator hS6_open.measurableSet, inter_eq_right.mpr hS6_sub_T,
    setIntegral_const, smul_eq_mul, Measure.real_def, hS6_vol]
  dsimp only [T, u, v] at hvol_pos htan ⊢
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul,
    show (volume s.closedSimplex).toReal⁻¹ *
        (((‖s.points 1 - s.points 0‖ ^ 2 * ‖s.points 2 - s.points 0‖ ^ 2 -
            ⟪s.points 1 - s.points 0, s.points 2 - s.points 0⟫ ^ 2) /
          ((‖s.points 1 - s.points 0‖ ^ 2 -
              ⟪s.points 1 - s.points 0, s.points 2 - s.points 0⟫) *
            (‖s.points 2 - s.points 0‖ ^ 2 -
              ⟪s.points 1 - s.points 0, s.points 2 - s.points 0⟫))) *
          (volume s.closedSimplex).toReal * 2) =
      2 * ((‖s.points 1 - s.points 0‖ ^ 2 * ‖s.points 2 - s.points 0‖ ^ 2 -
          ⟪s.points 1 - s.points 0, s.points 2 - s.points 0⟫ ^ 2) /
        ((‖s.points 1 - s.points 0‖ ^ 2 -
            ⟪s.points 1 - s.points 0, s.points 2 - s.points 0⟫) *
          (‖s.points 2 - s.points 0‖ ^ 2 -
            ⟪s.points 1 - s.points 0, s.points 2 - s.points 0⟫))) by
      field_simp [hvol_pos.ne'],
    mul_assoc 2, htan]

/-- **Obtuse planar triangle bounds (`ConcNormals.tex`, Proposition line 916)**:
if `π / 2 < ∠ (s.points 1) (s.points 0) (s.points 2)`, then
`4 < averageNormalCount s.closedSimplex ∧ averageNormalCount s.closedSimplex < 6`. -/
theorem averageNormalCount_obtuseTriangle_mem_Ioo
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (hobt : π / 2 < ∠ (s.points 1) (s.points 0) (s.points 2)) :
    4 < averageNormalCount s.closedSimplex ∧ averageNormalCount s.closedSimplex < 6 := by
  obtain ⟨_, hβ0, hβ, hγ0, hγ, hcos_α, hid⟩ := triangle_obtuse_angle_id s hobt
  have htan_β := Real.tan_pos_of_pos_of_lt_pi_div_two hβ0 hβ
  have htan_γ := Real.tan_pos_of_pos_of_lt_pi_div_two hγ0 hγ
  have hcos_β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ⟩
  have hcos_γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ⟩
  have hlt1 : Real.tan (∠ (s.points 0) (s.points 1) (s.points 2)) *
      Real.tan (∠ (s.points 0) (s.points 2) (s.points 1)) < 1 := by
    linarith [hid ▸ div_pos (neg_pos.mpr hcos_α) (mul_pos hcos_β hcos_γ)]
  rw [averageNormalCount_obtuseTriangle_eq s hobt]; exact ⟨by nlinarith, by linarith⟩

/-- **Exact characterization of `EN = 6` for planar triangles (`ConcNormals.tex`, line 915)**:
for a planar triangle `s`, `averageNormalCount s.closedSimplex = 6` if and only if all three
interior angles of `s` are at most `π / 2`. -/
theorem averageNormalCount_triangle_eq_six_iff
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) :
    averageNormalCount s.closedSimplex = 6 ↔
      ∠ (s.points 1) (s.points 0) (s.points 2) ≤ π / 2 ∧
      ∠ (s.points 0) (s.points 1) (s.points 2) ≤ π / 2 ∧
      ∠ (s.points 0) (s.points 2) (s.points 1) ≤ π / 2 := by
  let A := s.points 0; let B := s.points 1; let C := s.points 2; let T := s.closedSimplex
  have hPoly := Convex.IsSimplex.isPolytope (simplex_isSimplex s)
  have hne := simplex_ne_verts s; have hli := simplex_linearIndependent s
  constructor
  · intro heq; by_contra hnot; simp only [not_and_or, not_le] at hnot
    have hlt6 : averageNormalCount T < 6 := by
      rcases hnot with hα | hβ | hγ
      · exact (averageNormalCount_obtuseTriangle_mem_Ioo s hα).2
      · let s1 := s.reindex (Equiv.swap 0 1)
        have hobt1 : π / 2 < ∠ (s1.points 1) (s1.points 0) (s1.points 2) := by
          simpa [s1, Affine.Simplex.reindex, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne] using hβ
        dsimp only [T]; rw [← closedSimplex_reindex s (Equiv.swap 0 1)]
        exact (averageNormalCount_obtuseTriangle_mem_Ioo s1 hobt1).2
      · let s2 := s.reindex (Equiv.swap 0 2)
        have hobt2 : π / 2 < ∠ (s2.points 1) (s2.points 0) (s2.points 2) := by
          simpa [s2, Affine.Simplex.reindex, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne, EuclideanGeometry.angle_comm] using hγ
        dsimp only [T]; rw [← closedSimplex_reindex s (Equiv.swap 0 2)]
        exact (averageNormalCount_obtuseTriangle_mem_Ioo s2 hobt2).2
    linarith
  · rintro ⟨hα, hβ, hγ⟩; let u := B - A; let v := C - A
    have huv : 0 ≤ ⟪u, v⟫ := (angle_le_pi_div_two_iff_inner_nonneg hne.1 hne.2.1).mp hα
    have hbuv : 0 ≤ ‖u‖ ^ 2 - ⟪u, v⟫ := by
      have h := (angle_le_pi_div_two_iff_inner_nonneg (neg_ne_zero.mpr hne.1) hne.2.2).mp <| by
        simpa [EuclideanGeometry.angle, A, B, C, vsub_eq_sub] using hβ
      rwa [show -(s.points 1 - s.points 0) = -u by rfl,
        show s.points 2 - s.points 1 = v - u by dsimp only [u, v, A, B, C]; abel,
        inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, neg_sub] at h
    have hcuv : 0 ≤ ‖v‖ ^ 2 - ⟪u, v⟫ := by
      have h := (angle_le_pi_div_two_iff_inner_nonneg (neg_ne_zero.mpr hne.2.1)
        (neg_ne_zero.mpr hne.2.2)).mp <| by
        simpa [EuclideanGeometry.angle, A, B, C, vsub_eq_sub] using hγ
      rwa [show -(s.points 2 - s.points 0) = -v by rfl,
        show -(s.points 2 - s.points 1) = u - v by dsimp only [u, v, A, B, C]; abel,
        inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm u v, neg_sub] at h
    have hae : ∀ᵐ y ∂(volume.restrict T), (normalCount T y : ℝ) = 6 := by
      filter_upwards [ae_mem_interior_sdiff_bifurcationSet_restrict hPoly] with y hy
      have hy_int := hy.1; rw [interior_closedSimplex_eq_image s] at hy_int
      obtain ⟨x, hx, hxy⟩ := hy_int
      obtain ⟨hpBC, hpAB', hpAC'⟩ := triangle_interior_projectsTo_edges s hx hxy hbuv hcuv
      have hyx : y - A = x 0 • u + x 1 • v := by rw [← hxy, add_sub_cancel_left]; rfl
      obtain ⟨hi1, _, hi3, _, _, _⟩ := triangle_edge_inners hyx
      have hpAB : projectsTo (convexHull ℝ {A, B}) y :=
        hpAB'.mpr (hi1 ▸ by nlinarith [hx.1, hx.2.1, sq_nonneg ‖u‖])
      have hpAC : projectsTo (convexHull ℝ {A, C}) y :=
        hpAC'.mpr (hi3 ▸ by nlinarith [hx.1, hx.2.1, sq_nonneg ‖v‖])
      have hpe := simplex_edges_pairwise_ne s
      have hS : {E ∈ ({convexHull ℝ {A, B}, convexHull ℝ {A, C},
          convexHull ℝ {B, C}} : Set (Set E2)) | projectsTo E y} =
          {convexHull ℝ {A, B}, convexHull ℝ {A, C}, convexHull ℝ {B, C}} := by
        ext E; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl | rfl <;> assumption⟩⟩
      rw [normalCount_triangle_generic s hy, hS, Set.ncard_insert_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨hpe.1, hpe.2.1⟩),
        Set.ncard_pair hpe.2.2]; norm_num
    have hvol_pos : 0 < (volume T).toReal := by
      rw [volume_closedSimplex_eq s]
      exact mul_pos (abs_pos.mpr (det_triLin_ne_zero hli)) volume_intStdTri2_pos.1
    rw [averageNormalCount_def, integral_congr_ae hae, setIntegral_const, smul_eq_mul,
      Measure.real_def, ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]

/-- **Angle tending to `π` limit (`ConcNormals.tex`, Proposition line 916)**:
for any family of obtuse triangles whose obtuse angle tends to `π`, `averageNormalCount → 4`. -/
theorem tendsto_averageNormalCount_obtuseTriangle_pi
    {ι : Type*} {l : Filter ι}
    (s : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (hobt : ∀ᶠ k in l, π / 2 < ∠ ((s k).points 1) ((s k).points 0) ((s k).points 2))
    (hlim : Tendsto (fun k ↦ ∠ ((s k).points 1) ((s k).points 0) ((s k).points 2)) l (𝓝 π)) :
    Tendsto (fun k ↦ averageNormalCount (s k).closedSimplex) l (𝓝 4) := by
  let α : ι → ℝ := fun k ↦ ∠ ((s k).points 1) ((s k).points 0) ((s k).points 2)
  let β : ι → ℝ := fun k ↦ ∠ ((s k).points 0) ((s k).points 1) ((s k).points 2)
  let γ : ι → ℝ := fun k ↦ ∠ ((s k).points 0) ((s k).points 2) ((s k).points 1)
  have hsum (k : ι) : α k + β k + γ k = π := by
    have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi ((s k).points 2)
      (sub_ne_zero.mp (simplex_ne_verts (s k)).1)
    dsimp only [α, β, γ]; rw [EuclideanGeometry.angle_comm _ ((s k).points 2) _,
      EuclideanGeometry.angle_comm ((s k).points 2) _ _] at h; linarith
  have hpi_sub : Tendsto (fun k ↦ π - α k) l (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := π)).sub hlim
  have hβ_lim : Tendsto β l (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    hpi_sub (fun k ↦ EuclideanGeometry.angle_nonneg _ _ _) fun k ↦ by
      linarith [hsum k,
        EuclideanGeometry.angle_nonneg ((s k).points 0) ((s k).points 2) ((s k).points 1)]
  have hγ_lim : Tendsto γ l (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    hpi_sub (fun k ↦ EuclideanGeometry.angle_nonneg _ _ _) fun k ↦ by
      linarith [hsum k,
        EuclideanGeometry.angle_nonneg ((s k).points 0) ((s k).points 1) ((s k).points 2)]
  have htan0 : ContinuousAt Real.tan 0 := Real.continuousAt_tan.mpr (by simp)
  have htan_β : Tendsto (fun k ↦ Real.tan (β k)) l (𝓝 0) :=
    Real.tan_zero ▸ htan0.tendsto.comp hβ_lim
  have htan_γ : Tendsto (fun k ↦ Real.tan (γ k)) l (𝓝 0) :=
    Real.tan_zero ▸ htan0.tendsto.comp hγ_lim
  have hformula : Tendsto (fun k ↦ 4 + 2 * Real.tan (β k) * Real.tan (γ k)) l (𝓝 4) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).add
      (((tendsto_const_nhds (x := (2 : ℝ))).mul htan_β).mul htan_γ)
  refine hformula.congr' ?_
  filter_upwards [hobt] with k hk; exact (averageNormalCount_obtuseTriangle_eq (s k) hk).symm

/-- **Repaired right-angle limit (`ConcNormals.tex`, Proposition line 916)**:
when the remaining two angles `β_k, γ_k` stay bounded away from `0` (`0 < δ ≤ β_k, γ_k`) while
the obtuse angle tends to `π / 2`, `averageNormalCount → 6`. -/
theorem tendsto_averageNormalCount_obtuseTriangle_pi_div_two_of_bdd
    {ι : Type*} {l : Filter ι}
    (s : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (δ : ℝ) (hδ : 0 < δ)
    (hobt : ∀ᶠ k in l, π / 2 < ∠ ((s k).points 1) ((s k).points 0) ((s k).points 2))
    (hβ : ∀ᶠ k in l, δ ≤ ∠ ((s k).points 0) ((s k).points 1) ((s k).points 2))
    (hγ : ∀ᶠ k in l, δ ≤ ∠ ((s k).points 0) ((s k).points 2) ((s k).points 1))
    (hlim : Tendsto (fun k ↦ ∠ ((s k).points 1) ((s k).points 0) ((s k).points 2))
      l (𝓝 (π / 2))) :
    Tendsto (fun k ↦ averageNormalCount (s k).closedSimplex) l (𝓝 6) := by
  let α : ι → ℝ := fun k ↦ ∠ ((s k).points 1) ((s k).points 0) ((s k).points 2)
  let β : ι → ℝ := fun k ↦ ∠ ((s k).points 0) ((s k).points 1) ((s k).points 2)
  let γ : ι → ℝ := fun k ↦ ∠ ((s k).points 0) ((s k).points 2) ((s k).points 1)
  have hcos : Tendsto (fun k ↦ Real.cos (α k)) l (𝓝 0) :=
    Real.cos_pi_div_two ▸ Real.continuous_cos.continuousAt.tendsto.comp hlim
  have hupper : Tendsto (fun k ↦ 6 - 2 * (-Real.cos (α k)) / (Real.sin δ) ^ 2) l (𝓝 6) := by
    have h0 : Tendsto (fun k ↦ 2 * (-Real.cos (α k)) / (Real.sin δ) ^ 2) l (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hcos.neg).div_const ((Real.sin δ) ^ 2)
    simpa using (tendsto_const_nhds (x := (6 : ℝ))).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hupper tendsto_const_nhds ?_ ?_
  · filter_upwards [hobt, hβ, hγ] with k hk hβk hγk
    obtain ⟨hsum, _, hβ_lt, _, hγ_lt, hcos_α_neg, hid⟩ := triangle_obtuse_angle_id (s k) hk
    change α k + β k + γ k = π at hsum; change β k < π / 2 at hβ_lt
    change γ k < π / 2 at hγ_lt; change Real.cos (α k) < 0 at hcos_α_neg
    change 1 - Real.tan (β k) * Real.tan (γ k) =
      (-Real.cos (α k)) / (Real.cos (β k) * Real.cos (γ k)) at hid
    have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
    have hcos_β : Real.sin δ ≤ Real.cos (β k) := by
      rw [← Real.cos_pi_div_two_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith)
    have hcos_γ : Real.sin δ ≤ Real.cos (γ k) := by
      rw [← Real.cos_pi_div_two_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith)
    have hprod_le : Real.sin δ ^ 2 ≤ Real.cos (β k) * Real.cos (γ k) := by
      rw [sq]; exact mul_le_mul hcos_β hcos_γ hsin_pos.le (hsin_pos.le.trans hcos_β)
    have hdiv_le : (-Real.cos (α k)) / (Real.cos (β k) * Real.cos (γ k)) ≤
        (-Real.cos (α k)) / (Real.sin δ) ^ 2 :=
      div_le_div_of_nonneg_left (neg_nonneg.mpr hcos_α_neg.le) (sq_pos_of_pos hsin_pos) hprod_le
    have h2_le := mul_le_mul_of_nonneg_left (hid ▸ hdiv_le) (by norm_num : (0 : ℝ) ≤ 2)
    rw [mul_div_assoc', mul_sub, mul_one, ← mul_assoc] at h2_le
    rw [averageNormalCount_obtuseTriangle_eq (s k) hk]; dsimp only [α, β, γ] at h2_le ⊢; linarith
  · filter_upwards [hobt] with k hk
    exact (averageNormalCount_obtuseTriangle_mem_Ioo (s k) hk).2.le

section TriangleErratumCounterexamples

private lemma affInd_triangle_base_height {b h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    AffineIndependent ℝ (![!₂[0, 0], !₂[b, 0], !₂[-1, h]] : Fin 3 → E2) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg ⟨k, hk⟩
  have hpair : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} :=
    by decide
  have h0 : g ⟨1, by decide⟩ • (!₂[b, 0] - !₂[(0 : ℝ), 0]) +
      g ⟨2, by decide⟩ • (!₂[-1, h] - !₂[(0 : ℝ), 0]) = (0 : E2) := by
    rw [hpair, Finset.sum_pair (by decide)] at hg; simpa [vsub_eq_sub] using hg
  have hx0 := congrArg (· (0 : Fin 2)) h0; have hx1 := congrArg (· (1 : Fin 2)) h0
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, mul_zero, zero_add] at hx0 hx1
  have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp hx1).resolve_right hh.ne'
  rw [hg2, zero_mul, add_zero] at hx0
  have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp hx0).resolve_right hb.ne'
  fin_cases k
  · exact absurd rfl hk
  · exact hg1
  · exact hg2

private noncomputable def triBH {b h : ℝ} (hb : 0 < b) (hh : 0 < h) : Affine.Simplex ℝ E2 2 :=
  ⟨![!₂[0, 0], !₂[b, 0], !₂[-1, h]], affInd_triangle_base_height hb hh⟩

private lemma triBH_closedSimplex {b h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    (triBH hb hh).closedSimplex = convexHull ℝ {!₂[0, 0], !₂[b, 0], !₂[-1, h]} := by
  rw [Affine.Simplex.closedSimplex_def]; congr 1; ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, triBH]
  exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
    fun hz ↦ by rcases hz with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

private lemma triBH_cos_angle {b h : ℝ} (hb : 0 < b) :
    Real.cos (∠ (!₂[b, 0] : E2) !₂[0, 0] !₂[-1, h]) = -1 / √(h ^ 2 + 1) := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
    show !₂[b, (0 : ℝ)] - !₂[0, 0] = !₂[b, 0] by ext i; fin_cases i <;> simp,
    show !₂[-1, h] - !₂[(0 : ℝ), 0] = !₂[-1, h] by ext i; fin_cases i <;> simp, inner2]
  have hn1 : ‖(!₂[b, (0 : ℝ)] : E2)‖ = b := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq2]; simp [Real.sqrt_sq hb.le]
  have hn2 : ‖(!₂[-1, h] : E2)‖ = √(h ^ 2 + 1) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq2]; simp; ring_nf
  rw [hn1, hn2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hb.ne']; ring

private lemma triBH_obtuse {b h : ℝ} (hb : 0 < b) :
    π / 2 < ∠ (!₂[b, 0] : E2) !₂[0, 0] !₂[-1, h] := by
  rw [EuclideanGeometry.angle, pi_div_two_lt_angle_iff_inner_neg]
  · have : ⟪(!₂[b, (0 : ℝ)] : E2) -ᵥ !₂[0, 0], !₂[-1, h] -ᵥ !₂[0, 0]⟫ = -b := by
      rw [vsub_eq_sub, vsub_eq_sub, inner2]; simp
    linarith
  · intro h0; have := congrArg (· (0 : Fin 2)) h0; simp at this; linarith
  · intro h0; have := congrArg (· (0 : Fin 2)) h0; simp at this

private lemma triBH_averageNormalCount {b h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    averageNormalCount (triBH hb hh).closedSimplex =
      4 + 2 * (b ^ 2 * h ^ 2) / ((b ^ 2 + b) * (h ^ 2 + 1 + b)) := by
  have hobt : π / 2 < ∠ ((triBH hb hh).points 1) ((triBH hb hh).points 0)
      ((triBH hb hh).points 2) := by simpa [triBH] using triBH_obtuse hb
  have htan := (tan_mul_tan_of_obtuse (triBH hb hh) hobt).2.2
  rw [averageNormalCount_obtuseTriangle_eq (triBH hb hh) hobt, mul_assoc 2, htan]
  have hu2 : ‖(triBH hb hh).points 1 - (triBH hb hh).points 0‖ ^ 2 = b ^ 2 := by
    rw [norm_sq2]; simp [triBH]
  have hv2 : ‖(triBH hb hh).points 2 - (triBH hb hh).points 0‖ ^ 2 = h ^ 2 + 1 := by
    rw [norm_sq2]; simp [triBH]; ring
  have huv : ⟪(triBH hb hh).points 1 - (triBH hb hh).points 0,
      (triBH hb hh).points 2 - (triBH hb hh).points 0⟫ = -b := by rw [inner2]; simp [triBH]
  rw [hu2, hv2, huv]; ring

/-- **Erratum L916 counterexample (1) (`ConcNormals.tex`, line 916)**:
`T₁ = conv{(0,0), (1,0), (-1,1)}` and `T₂ = conv{(0,0), (10,0), (-1,1)}` both have obtuse angle
`3 * π / 4`, yet `averageNormalCount T₁ = 13 / 3 ≠ 137 / 33 = averageNormalCount T₂`. -/
theorem obtuseTriangle_same_angle_different_average :
    let T₁ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {!₂[0, 0], !₂[1, 0], !₂[-1, 1]}
    let T₂ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {!₂[0, 0], !₂[10, 0], !₂[-1, 1]}
    Convex.IsSimplex T₁ ∧ Convex.IsSimplex T₂ ∧
      ∠ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] !₂[-1, 1] = 3 * π / 4 ∧
      ∠ (!₂[10, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] !₂[-1, 1] = 3 * π / 4 ∧
      averageNormalCount T₁ = 13 / 3 ∧ averageNormalCount T₂ = 137 / 33 ∧
      averageNormalCount T₁ ≠ averageNormalCount T₂ := by
  let s1 := triBH (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  let s2 := triBH (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 1)
  have hT1 : s1.closedSimplex = convexHull ℝ {!₂[0, 0], !₂[1, 0], !₂[-1, 1]} :=
    triBH_closedSimplex _ _
  have hT2 : s2.closedSimplex = convexHull ℝ {!₂[0, 0], !₂[10, 0], !₂[-1, 1]} :=
    triBH_closedSimplex _ _
  have hang {b : ℝ} (hb : 0 < b) : ∠ (!₂[b, 0] : E2) !₂[0, 0] !₂[-1, 1] = 3 * π / 4 := by
    have hcos_eq : Real.cos (∠ (!₂[b, 0] : E2) !₂[0, 0] !₂[-1, 1]) = Real.cos (3 * π / 4) := by
      rw [triBH_cos_angle hb, show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four, show (1 : ℝ) ^ 2 + 1 = 2 by norm_num]
      have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num); field_simp; linarith
    exact Real.strictAntiOn_cos.injOn ⟨EuclideanGeometry.angle_nonneg _ _ _,
      EuclideanGeometry.angle_le_pi _ _ _⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      hcos_eq
  have havg1 : averageNormalCount s1.closedSimplex = 13 / 3 := by
    rw [triBH_averageNormalCount]; norm_num
  have havg2 : averageNormalCount s2.closedSimplex = 137 / 33 := by
    rw [triBH_averageNormalCount]; norm_num
  refine ⟨hT1 ▸ simplex_isSimplex s1, hT2 ▸ simplex_isSimplex s2, hang (by norm_num),
    hang (by norm_num), hT1 ▸ havg1, hT2 ▸ havg2, ?_⟩
  rw [← hT1, ← hT2, havg1, havg2]; norm_num

/-- **Erratum L916 counterexample (2) (`ConcNormals.tex`, line 916)**:
the sequence of obtuse triangles `T_k = conv{(0,0), (k^2, 0), (-1, k)}` (`k ≥ 2`) has obtuse
angle `α_k → (π / 2)⁺`, while `averageNormalCount (T_k) → 5 ≠ 6`. -/
theorem obtuseTriangle_tendsto_five_at_right_angle :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[(k : ℝ) ^ 2, 0]
    let C : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[-1, (k : ℝ)]
    let T : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ convexHull ℝ {A, B k, C k}
    (∀ k : ℕ, 2 ≤ k → Convex.IsSimplex (T k) ∧ π / 2 < ∠ (B k) A (C k)) ∧
      Tendsto (fun k ↦ ∠ (B k) A (C k)) atTop (𝓝 (π / 2)) ∧
      Tendsto (fun k ↦ averageNormalCount (T k)) atTop (𝓝 5) ∧
      ¬ Tendsto (fun k ↦ averageNormalCount (T k)) atTop (𝓝 6) := by
  dsimp only
  let B : ℕ → E2 := fun k ↦ !₂[(k : ℝ) ^ 2, 0]; let C : ℕ → E2 := fun k ↦ !₂[-1, (k : ℝ)]
  let T : ℕ → Set E2 := fun k ↦ convexHull ℝ {!₂[0, 0], B k, C k}
  have hk_pos (k : ℕ) (hk : 2 ≤ k) : (0 : ℝ) < (k : ℝ) ^ 2 ∧ (0 : ℝ) < (k : ℝ) :=
    ⟨by positivity, by positivity⟩
  have h1 : ∀ k : ℕ, 2 ≤ k → Convex.IsSimplex (T k) ∧ π / 2 < ∠ (B k) !₂[0, 0] (C k) := by
    intro k hk; obtain ⟨hb, hh⟩ := hk_pos k hk
    exact ⟨by dsimp only [T]; rw [← triBH_closedSimplex hb hh]
              exact simplex_isSimplex (triBH hb hh),
      triBH_obtuse hb⟩
  have hα_lim : Tendsto (fun k ↦ ∠ (B k) !₂[0, 0] (C k)) atTop (𝓝 (π / 2)) := by
    have hsq : Tendsto (fun k : ℕ ↦ √((k : ℝ) ^ 2 + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop |>.atTop_add tendsto_const_nhds)
    have hcos_lim : Tendsto (fun k : ℕ ↦ -1 / √((k : ℝ) ^ 2 + 1)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop hsq
    have hlim' :
        Tendsto (fun k : ℕ ↦ Real.arccos (-1 / √((k : ℝ) ^ 2 + 1))) atTop (𝓝 (π / 2)) := by
      rw [← Real.arccos_zero]
      exact (Real.continuous_arccos.tendsto (0 : ℝ)).comp hcos_lim
    refine hlim'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    rw [← triBH_cos_angle (hk_pos k hk).1, Real.arccos_cos (EuclideanGeometry.angle_nonneg _ _ _)
      (EuclideanGeometry.angle_le_pi _ _ _)]
  have havg_lim : Tendsto (fun k ↦ averageNormalCount (T k)) atTop (𝓝 5) := by
    have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hrat : Tendsto (fun k : ℕ ↦
        4 + (2 : ℝ) / ((1 + (k : ℝ)⁻¹ ^ 2) * (2 + (k : ℝ)⁻¹ ^ 2))) atTop (𝓝 5) := by
      have h1' : Tendsto (fun k : ℕ ↦ 1 + (k : ℝ)⁻¹ ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 2)
      have h2' : Tendsto (fun k : ℕ ↦ 2 + (k : ℝ)⁻¹ ^ 2) atTop (𝓝 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (hinv.pow 2)
      have h := (tendsto_const_nhds (x := (4 : ℝ))).add
        ((tendsto_const_nhds (x := (2 : ℝ))).div (h1'.mul h2') (by norm_num))
      rwa [show (4 : ℝ) + 2 / (1 * 2) = 5 by norm_num] at h
    refine hrat.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    obtain ⟨hb, hh⟩ := hk_pos k hk; have hk0 : (k : ℝ) ≠ 0 := by positivity
    have heq := triBH_averageNormalCount hb hh; rw [triBH_closedSimplex hb hh] at heq
    rw [heq]; field_simp [hk0]; ring
  exact ⟨h1, hα_lim, havg_lim, fun h6 ↦ by
    have := tendsto_nhds_unique havg_lim h6; norm_num at this⟩

end TriangleErratumCounterexamples

end PlanarTriangles

end Papers.arxiv_2406_01773
