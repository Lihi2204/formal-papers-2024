module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.Triangle
public import Papers.arxiv_2403_14529.PointsHull

import PaperLib.Geometry.Polygon.SignedArea

/-!
# Section 3 (Part 3): Triangles and Orthocenters (Example 11)

Formalization of Example 11 of Marko Slapar, *"Polynomial convexity with degree bounds"*
(`arXiv:2403.14529v1`, lines 457–462):
* `Papers.arxiv_2403_14529.mem_polyHullDeg₁_two_triangle_iff_orthocenter_and_acute`: for any
  non-collinear triangle $t : \mathrm{Affine.Triangle}\,\mathbb{R}\,\mathbb{C}$ and
  $w \notin \mathrm{range}\,t.\mathrm{points}$,
  $w \in \mathcal{P}_2(\mathrm{range}\,t.\mathrm{points})$ iff $w = t.\mathrm{orthocenter}$ and
  $t$ is strictly acute.
* `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_two_triangle_iff_nonacute` and
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_two_three_points_iff`: three distinct points
  in $\mathbb{C}$ are $2$-polynomially convex iff they are collinear or form a right/obtuse
  triangle.
* `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_two_insert_orthocenter`: adjoining the
  orthocenter to the vertices of an acute triangle yields a $2$-polynomially convex $4$-point set.

## Source correspondence

In `main.tex` (Section 3, `arXiv:2403.14529v1`):
* Example 11 (`main.tex:457–462`):
  `Papers.arxiv_2403_14529.mem_polyHullDeg₁_two_triangle_iff_orthocenter_and_acute`,
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_two_triangle_iff_nonacute`,
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_two_three_points_iff`,
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_two_insert_orthocenter`.

## Formalization Notes

None (Proposition 9's errata are isolated in `Papers/arxiv_2403_14529/PointsPolygon.lean`).
-/

public section

namespace Papers.arxiv_2403_14529

open Complex EuclideanGeometry InnerProductGeometry Polynomial Set
open scoped EuclideanGeometry Polynomial Real RealInnerProductSpace

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 3.5: Triangles and Orthocenters (Example 11) -/

private lemma complex_real_inner_eq (u v : ℂ) : ⟪u, v⟫ = (star u * v).re := by
  rw [Complex.inner, starRingEnd_apply, mul_comm]

private lemma lagrangeEval_three_zero (z : Fin 3 → ℂ) (w : ℂ) :
    lagrangeEval z w 0 = ((w - z 1) * (w - z 2)) / ((z 0 - z 1) * (z 0 - z 2)) := by
  have he : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  rw [lagrangeEval_apply, Lagrange.basis, Polynomial.eval_prod, he,
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, div_eq_mul_inv, mul_inv]
  ring

private lemma lagrangeEval_three_one (z : Fin 3 → ℂ) (w : ℂ) :
    lagrangeEval z w 1 = ((w - z 0) * (w - z 2)) / ((z 1 - z 0) * (z 1 - z 2)) := by
  have he : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  rw [lagrangeEval_apply, Lagrange.basis, Polynomial.eval_prod, he,
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, div_eq_mul_inv, mul_inv]
  ring

private lemma lagrangeEval_three_two (z : Fin 3 → ℂ) (w : ℂ) :
    lagrangeEval z w 2 = ((w - z 0) * (w - z 1)) / ((z 2 - z 0) * (z 2 - z 1)) := by
  have he : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [lagrangeEval_apply, Lagrange.basis, Polynomial.eval_prod, he,
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, div_eq_mul_inv, mul_inv]
  ring

private lemma mem_altitude_iff_inner_eq_zero (t : Affine.Triangle ℝ ℂ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : ℂ) :
    p ∈ t.altitude i ↔ ⟪p - t.points i, t.points j - t.points k⟫ = 0 := by
  have hcompl : ({i}ᶜ : Set (Fin 3)) = {j, k} := by
    ext m; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
  constructor
  · intro hp
    have hvsub : p -ᵥ t.points i ∈ (t.altitude i).direction :=
      AffineSubspace.vsub_mem_direction hp (t.mem_altitude i)
    have hortho := Submodule.isOrtho_iff_inner_eq.mp (t.vectorSpan_isOrtho_altitude_direction i)
    have hjk_mem : t.points j -ᵥ t.points k ∈ vectorSpan ℝ (t.points '' {i}ᶜ) := by
      rw [hcompl]
      exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ (Set.mem_insert _ _))
        (Set.mem_image_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simpa [vsub_eq_sub, real_inner_comm] using hortho _ hjk_mem _ hvsub
  · intro hinner
    rw [Affine.Simplex.altitude_def, AffineSubspace.mem_inf_iff]
    refine ⟨?_, ?_⟩
    · rw [AffineSubspace.mem_mk', direction_affineSpan, hcompl, Submodule.mem_orthogonal]
      intro u hu
      rw [Set.image_pair, mem_vectorSpan_pair] at hu
      obtain ⟨r, rfl⟩ := hu
      rw [vsub_eq_sub, vsub_eq_sub, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_comm, hinner, mul_zero]
    · have hvtop : vectorSpan ℝ (Set.range t.points) = ⊤ :=
        t.independent.vectorSpan_eq_top_of_card_eq_finrank_add_one
          (by rw [Fintype.card_fin, Complex.finrank_real_complex])
      have hne_aff : (affineSpan ℝ (Set.range t.points) : Set ℂ).Nonempty :=
        ⟨t.points 0, mem_affineSpan ℝ (Set.mem_range_self 0)⟩
      have htop : affineSpan ℝ (Set.range t.points) = ⊤ :=
        (AffineSubspace.direction_eq_top_iff_of_nonempty hne_aff).mp
          (by rwa [direction_affineSpan])
      rw [htop]; trivial

private lemma triangle_area_ne_zero (t : Affine.Triangle ℝ ℂ) :
    Complex.orientation.areaForm (t.points 1 - t.points 0) (t.points 2 - t.points 0) ≠ 0 := by
  have ht : t.points = ![t.points 0, t.points 1, t.points 2] := List.ofFn_inj.mp rfl
  have hind : AffineIndependent ℝ ![t.points 0, t.points 1, t.points 2] := by
    simpa [← ht] using t.independent
  exact (Complex.orientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mpr hind

private lemma orthocenter_lagrange_identities (t : Affine.Triangle ℝ ℂ) :
    let a := t.points 0
    let b := t.points 1
    let c := t.points 2
    let H := t.orthocenter
    let A := Complex.orientation.areaForm (b - a) (c - a)
    (H - a) = ((⟪b - a, c - a⟫ / A) : ℝ) • (I * (b - c)) ∧
    (H - b) = ((⟪a - b, c - b⟫ / A) : ℝ) • (I * (c - a)) ∧
    (H - c) = ((⟪a - c, b - c⟫ / A) : ℝ) • (I * (a - b)) := by
  intro a b c H A
  have hA_ne : A ≠ 0 := triangle_area_ne_zero t
  have hH0 : ⟪H - a, b - c⟫ = 0 :=
    (mem_altitude_iff_inner_eq_zero t (by decide) (by decide) (by decide) H).mp
      t.orthocenter_mem_altitude
  have hH1 : ⟪H - b, a - c⟫ = 0 :=
    (mem_altitude_iff_inner_eq_zero t (by decide) (by decide) (by decide) H).mp
      t.orthocenter_mem_altitude
  have hH2 : ⟪H - c, a - b⟫ = 0 :=
    (mem_altitude_iff_inner_eq_zero t (by decide) (by decide) (by decide) H).mp
      t.orthocenter_mem_altitude
  have hA_val : A = (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) := by
    dsimp [A]; rw [Complex.areaForm, starRingEnd_apply]
    simp; ring
  rw [complex_real_inner_eq] at hH0 hH1 hH2
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im] at hH0 hH1 hH2
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext <;>
      simp only [complex_real_inner_eq, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
      field_simp [hA_ne] <;> rw [hA_val]
    · linear_combination (c.im - a.im) * hH0 + (b.im - c.im) * hH1
    · linear_combination -(c.re - a.re) * hH0 - (b.re - c.re) * hH1
  · apply Complex.ext <;>
      simp only [complex_real_inner_eq, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
      field_simp [hA_ne] <;> rw [hA_val]
    · linear_combination -(c.im - b.im) * hH1 + (c.im - a.im) * hH0
    · linear_combination (c.re - b.re) * hH1 - (c.re - a.re) * hH0
  · apply Complex.ext <;>
      simp only [complex_real_inner_eq, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
      field_simp [hA_ne] <;> rw [hA_val]
    · linear_combination (a.im - c.im) * hH2 - (a.im - b.im) * hH1
    · linear_combination -(a.re - c.re) * hH2 + (a.re - b.re) * hH1

private lemma inner_pos_iff_angle_lt_pi_div_two {u v : ℂ} :
    0 < ⟪u, v⟫ ↔ InnerProductGeometry.angle u v < π / 2 := by
  constructor
  · intro hpos
    by_contra hge
    have hle : ⟪u, v⟫ ≤ 0 :=
      InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mpr (not_lt.mp hge)
    linarith
  · intro hlt
    by_contra hle
    have hge : π / 2 ≤ InnerProductGeometry.angle u v :=
      InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp (not_lt.mp hle)
    linarith

private lemma orthocenter_lagrangeEval_formulas (t : Affine.Triangle ℝ ℂ) :
    let a := t.points 0
    let b := t.points 1
    let c := t.points 2
    let H := t.orthocenter
    let A := Complex.orientation.areaForm (b - a) (c - a)
    lagrangeEval t.points H 0 = ((⟪a - b, c - b⟫ * ⟪a - c, b - c⟫ / A ^ 2 : ℝ) : ℂ) ∧
    lagrangeEval t.points H 1 = ((⟪b - a, c - a⟫ * ⟪a - c, b - c⟫ / A ^ 2 : ℝ) : ℂ) ∧
    lagrangeEval t.points H 2 = ((⟪b - a, c - a⟫ * ⟪a - b, c - b⟫ / A ^ 2 : ℝ) : ℂ) := by
  intro a b c H A
  obtain ⟨hHa, hHb, hHc⟩ := orthocenter_lagrange_identities t
  change (H - a) = ((⟪b - a, c - a⟫ / A) : ℝ) • (I * (b - c)) at hHa
  change (H - b) = ((⟪a - b, c - b⟫ / A) : ℝ) • (I * (c - a)) at hHb
  change (H - c) = ((⟪a - c, b - c⟫ / A) : ℝ) • (I * (a - b)) at hHc
  have hab : a - b ≠ 0 := sub_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hac : a - c ≠ 0 := sub_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hbc : b - c ≠ 0 := sub_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hca : c - a ≠ 0 := sub_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (triangle_area_ne_zero t)
  refine ⟨?_, ?_, ?_⟩
  · rw [lagrangeEval_three_zero]
    change (H - b) * (H - c) / ((a - b) * (a - c)) = _
    rw [hHb, hHc]
    simp only [Complex.real_smul]
    push_cast
    field_simp [hab, hac, hA_ne]
    rw [Complex.I_sq]; ring
  · rw [lagrangeEval_three_one]
    change (H - a) * (H - c) / ((b - a) * (b - c)) = _
    rw [hHa, hHc]
    simp only [Complex.real_smul]
    push_cast
    field_simp [hba, hbc, hA_ne]
    rw [Complex.I_sq]; ring
  · rw [lagrangeEval_three_two]
    change (H - a) * (H - b) / ((c - a) * (c - b)) = _
    rw [hHa, hHb]
    simp only [Complex.real_smul]
    push_cast
    field_simp [hca, hcb, hA_ne]
    rw [Complex.I_sq]; ring

/-- **Example 11 (part 1)** (`main.tex:457–459`): for any non-collinear triangle
$t : \mathrm{Affine.Triangle}\,\mathbb{R}\,\mathbb{C}$ and
$w \notin \mathrm{range}\,t.\mathrm{points}$,
$w \in \mathcal{P}_2(\mathrm{range}\,t.\mathrm{points})$ if and only if $w = t.\mathrm{orthocenter}$
and all three interior angles of $t$ are strictly acute ($< \pi / 2$). -/
theorem mem_polyHullDeg₁_two_triangle_iff_orthocenter_and_acute
    (t : Affine.Triangle ℝ ℂ) {w : ℂ} (hw : w ∉ Set.range t.points) :
    w ∈ polyHullDeg₁ (2 : ℕ∞) (Set.range t.points) ↔
      w = t.orthocenter ∧
        ∀ i : Fin 3,
          ∠ (t.points (finRotate 3 i)) (t.points i)
            (t.points ((finRotate 3).symm i)) < π / 2 := by
  have hz : Function.Injective t.points := t.independent.injective
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, mem_polyHullDeg₁_range_iff_lagrange_pos hz hw]
  set a := t.points 0
  set b := t.points 1
  set c := t.points 2
  have hab : a - b ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have hac : a - c ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have hA_ne : Complex.orientation.areaForm (b - a) (c - a) ≠ 0 := triangle_area_ne_zero t
  set A := Complex.orientation.areaForm (b - a) (c - a)
  obtain ⟨hL0_H, hL1_H, hL2_H⟩ := orthocenter_lagrangeEval_formulas t
  have hangle_iff_inner :
      (∀ i : Fin 3,
        ∠ (t.points (finRotate 3 i)) (t.points i)
          (t.points ((finRotate 3).symm i)) < π / 2) ↔
      (0 < ⟪b - a, c - a⟫ ∧ 0 < ⟪a - b, c - b⟫ ∧ 0 < ⟪a - c, b - c⟫) := by
    have hr0 : finRotate 3 0 = 1 ∧ (finRotate 3).symm 0 = 2 :=
      ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
    have hr1 : finRotate 3 1 = 2 ∧ (finRotate 3).symm 1 = 0 :=
      ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
    have hr2 : finRotate 3 2 = 0 ∧ (finRotate 3).symm 2 = 1 :=
      ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
    constructor
    · intro hall
      have h0 := hall 0; rw [hr0.1, hr0.2] at h0
      have h1 := hall 1; rw [hr1.1, hr1.2] at h1
      have h2 := hall 2; rw [hr2.1, hr2.2] at h2
      rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at h0 h1 h2
      rw [InnerProductGeometry.angle_comm] at h1
      exact ⟨inner_pos_iff_angle_lt_pi_div_two.mpr h0,
        inner_pos_iff_angle_lt_pi_div_two.mpr h1,
        inner_pos_iff_angle_lt_pi_div_two.mpr h2⟩
    · rintro ⟨hp0, hp1, hp2⟩ i
      fin_cases i <;> dsimp
      · rw [hr0.1, hr0.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
        exact inner_pos_iff_angle_lt_pi_div_two.mp hp0
      · rw [hr1.1, hr1.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
          InnerProductGeometry.angle_comm]
        exact inner_pos_iff_angle_lt_pi_div_two.mp hp1
      · rw [hr2.1, hr2.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
        exact inner_pos_iff_angle_lt_pi_div_two.mp hp2
  rw [hangle_iff_inner]
  constructor
  · intro hlag
    let x := (lagrangeEval t.points w 0).re
    let y := (lagrangeEval t.points w 1).re
    let z := (lagrangeEval t.points w 2).re
    have hx_pos : 0 < x := (hlag 0).2
    have hy_pos : 0 < y := (hlag 1).2
    have hLx : lagrangeEval t.points w 0 = (x : ℂ) := Complex.ext rfl (hlag 0).1
    have hLy : lagrangeEval t.points w 1 = (y : ℂ) := Complex.ext rfl (hlag 1).1
    have hLz : lagrangeEval t.points w 2 = (z : ℂ) := Complex.ext rfl (hlag 2).1
    have hxyz : x + y + z = 1 := by
      have hsum := sum_lagrangeEval_eq_one hz w
      rw [Fin.sum_univ_three, hLx, hLy, hLz] at hsum
      exact_mod_cast hsum
    have hw_bary : w = (x : ℂ) * a + (y : ℂ) * b + (z : ℂ) * c := by
      have hpoly : Polynomial.X =
          Lagrange.interpolate Finset.univ t.points (fun m : Fin 3 ↦ t.points m) := by
        refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hz.injOn ?_
          (Lagrange.degree_interpolate_lt _ hz.injOn) (fun m hm ↦ ?_)
        · rw [Polynomial.degree_X]; decide
        · rw [Polynomial.eval_X, Lagrange.eval_interpolate_at_node _ hz.injOn hm]
      have hev := congrArg (Polynomial.eval w) hpoly
      simp only [Polynomial.eval_X, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C] at hev
      rw [Fin.sum_univ_three] at hev
      change w = a * lagrangeEval t.points w 0 + b * lagrangeEval t.points w 1 +
        c * lagrangeEval t.points w 2 at hev
      rw [hLx, hLy, hLz] at hev
      linear_combination hev
    have hprod0 : (w - b) * (w - c) = (x : ℂ) * ((a - b) * (a - c)) := by
      have hl := hLx; rw [lagrangeEval_three_zero] at hl
      exact (div_eq_iff (mul_ne_zero hab hac)).mp hl
    have hE_zero : (x : ℂ) * (y : ℂ) * (b - a) ^ 2 + (x : ℂ) * (z : ℂ) * (c - a) ^ 2 +
        (y : ℂ) * (z : ℂ) * (b - c) ^ 2 = 0 := by
      have hxyzC : (x : ℂ) + (y : ℂ) + (z : ℂ) = 1 := by exact_mod_cast hxyz
      have hw_b : w - b = (x : ℂ) * (a - b) + (z : ℂ) * (c - b) := by
        calc w - b = ((x : ℂ) * a + (y : ℂ) * b + (z : ℂ) * c) -
              ((x : ℂ) + (y : ℂ) + (z : ℂ)) * b := by rw [hw_bary, hxyzC, one_mul]
          _ = (x : ℂ) * (a - b) + (z : ℂ) * (c - b) := by ring
      have hw_c : w - c = (x : ℂ) * (a - c) + (y : ℂ) * (b - c) := by
        calc w - c = ((x : ℂ) * a + (y : ℂ) * b + (z : ℂ) * c) -
              ((x : ℂ) + (y : ℂ) + (z : ℂ)) * c := by rw [hw_bary, hxyzC, one_mul]
          _ = (x : ℂ) * (a - c) + (y : ℂ) * (b - c) := by ring
      rw [hw_b, hw_c] at hprod0
      linear_combination -hprod0 + (x : ℂ) * (a - b) * (a - c) * hxyzC
    have halt0 : w ∈ t.altitude 0 := by
      rw [mem_altitude_iff_inner_eq_zero t (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide) w]
      have hxyzC : (x : ℂ) + (y : ℂ) + (z : ℂ) = 1 := by exact_mod_cast hxyz
      have hw_a : w - a = (y : ℂ) * (b - a) + (z : ℂ) * (c - a) := by
        calc w - a = ((x : ℂ) * a + (y : ℂ) * b + (z : ℂ) * c) -
              ((x : ℂ) + (y : ℂ) + (z : ℂ)) * a := by rw [hw_bary, hxyzC, one_mul]
          _ = (y : ℂ) * (b - a) + (z : ℂ) * (c - a) := by ring
      have him_zero : (((x : ℂ) * (y : ℂ) * (b - a) ^ 2 + (x : ℂ) * (z : ℂ) * (c - a) ^ 2 +
          (y : ℂ) * (z : ℂ) * (b - c) ^ 2) * (star (b - c)) ^ 2).im = 0 := by
        rw [hE_zero, zero_mul, Complex.zero_im]
      have him_id : (((x : ℂ) * (y : ℂ) * (b - a) ^ 2 + (x : ℂ) * (z : ℂ) * (c - a) ^ 2 +
          (y : ℂ) * (z : ℂ) * (b - c) ^ 2) * (star (b - c)) ^ 2).im =
          2 * x * A * ⟪w - a, b - c⟫ := by
        rw [hw_a, complex_real_inner_eq]
        dsimp [A]
        rw [Complex.areaForm, starRingEnd_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, pow_two]
        ring
      rw [him_id] at him_zero
      have h2xA : 2 * x * A ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hx_pos.ne') hA_ne
      exact (mul_eq_zero.mp him_zero).resolve_left h2xA
    have halt1 : w ∈ t.altitude 1 := by
      rw [mem_altitude_iff_inner_eq_zero t (i := 1) (j := 0) (k := 2)
        (by decide) (by decide) (by decide) w]
      have hxyzC : (x : ℂ) + (y : ℂ) + (z : ℂ) = 1 := by exact_mod_cast hxyz
      have hw_b : w - b = (x : ℂ) * (a - b) + (z : ℂ) * (c - b) := by
        calc w - b = ((x : ℂ) * a + (y : ℂ) * b + (z : ℂ) * c) -
              ((x : ℂ) + (y : ℂ) + (z : ℂ)) * b := by rw [hw_bary, hxyzC, one_mul]
          _ = (x : ℂ) * (a - b) + (z : ℂ) * (c - b) := by ring
      have him_zero : (((x : ℂ) * (y : ℂ) * (b - a) ^ 2 + (x : ℂ) * (z : ℂ) * (c - a) ^ 2 +
          (y : ℂ) * (z : ℂ) * (b - c) ^ 2) * (star (a - c)) ^ 2).im = 0 := by
        rw [hE_zero, zero_mul, Complex.zero_im]
      have him_id : (((x : ℂ) * (y : ℂ) * (b - a) ^ 2 + (x : ℂ) * (z : ℂ) * (c - a) ^ 2 +
          (y : ℂ) * (z : ℂ) * (b - c) ^ 2) * (star (a - c)) ^ 2).im =
          -2 * y * A * ⟪w - b, a - c⟫ := by
        rw [hw_b, complex_real_inner_eq]
        dsimp [A]
        rw [Complex.areaForm, starRingEnd_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, pow_two]
        ring
      rw [him_id] at him_zero
      have h2yA : -2 * y * A ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hy_pos.ne') hA_ne
      exact (mul_eq_zero.mp him_zero).resolve_left h2yA
    have hw_ortho : w = t.orthocenter :=
      t.eq_orthocenter_of_forall_mem_altitude (by decide : (0 : Fin 3) ≠ 1) halt0 halt1
    refine ⟨hw_ortho, ?_⟩
    subst hw_ortho
    set p₀ := ⟪b - a, c - a⟫
    set p₁ := ⟪a - b, c - b⟫
    set p₂ := ⟪a - c, b - c⟫
    have hA2_pos : 0 < A ^ 2 := sq_pos_of_ne_zero hA_ne
    have hp12 : 0 < p₁ * p₂ := by
      have h0 := (hlag 0).2
      rw [hL0_H, Complex.ofReal_re] at h0
      exact (div_pos_iff_of_pos_right hA2_pos).mp h0
    have hp02 : 0 < p₀ * p₂ := by
      have h1 := (hlag 1).2
      rw [hL1_H, Complex.ofReal_re] at h1
      exact (div_pos_iff_of_pos_right hA2_pos).mp h1
    have hp01 : 0 < p₀ * p₁ := by
      have h2 := (hlag 2).2
      rw [hL2_H, Complex.ofReal_re] at h2
      exact (div_pos_iff_of_pos_right hA2_pos).mp h2
    have hp0_add_p1 : p₀ + p₁ = ‖a - b‖ ^ 2 := by
      change ⟪b - a, c - a⟫ + ⟪a - b, c - b⟫ = ‖a - b‖ ^ 2
      rw [complex_real_inner_eq, complex_real_inner_eq, Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    have hsum_pos : 0 < p₀ + p₁ := by
      rw [hp0_add_p1]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hab)
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨rfl, hp0, hp1, hp2⟩ i
    have hA2_pos : 0 < A ^ 2 := sq_pos_of_ne_zero hA_ne
    match i with
    | 0 =>
      rw [hL0_H, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, div_pos (mul_pos hp1 hp2) hA2_pos⟩
    | 1 =>
      rw [hL1_H, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, div_pos (mul_pos hp0 hp2) hA2_pos⟩
    | 2 =>
      rw [hL2_H, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, div_pos (mul_pos hp0 hp1) hA2_pos⟩

/-- **Example 11 (part 2)** (`main.tex:458–460`): the vertex set of a non-collinear triangle
$t : \mathrm{Affine.Triangle}\,\mathbb{R}\,\mathbb{C}$ is $2$-polynomially convex if and only if
$t$ is right or obtuse (at least one interior angle is $\ge \pi / 2$). -/
theorem isPolynomiallyConvexDeg₁_two_triangle_iff_nonacute (t : Affine.Triangle ℝ ℂ) :
    IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (Set.range t.points) ↔
      ∃ i : Fin 3,
        π / 2 ≤ ∠ (t.points (finRotate 3 i)) (t.points i)
          (t.points ((finRotate 3).symm i)) := by
  constructor
  · intro hconv
    by_contra! hacute
    have hH_not : t.orthocenter ∉ Set.range t.points := by
      rintro ⟨i, hi⟩
      obtain ⟨hHa, hHb, hHc⟩ := orthocenter_lagrange_identities t
      have hbc : t.points 1 - t.points 2 ≠ 0 :=
        sub_ne_zero.mpr (t.independent.injective.ne (by decide))
      have hca : t.points 2 - t.points 0 ≠ 0 :=
        sub_ne_zero.mpr (t.independent.injective.ne (by decide))
      have hab : t.points 0 - t.points 1 ≠ 0 :=
        sub_ne_zero.mpr (t.independent.injective.ne (by decide))
      have hA_ne : Complex.orientation.areaForm (t.points 1 - t.points 0)
          (t.points 2 - t.points 0) ≠ 0 := triangle_area_ne_zero t
      fin_cases i
      · dsimp at hi
        rw [← hi, sub_self, eq_comm, smul_eq_zero] at hHa
        have hI : I * (t.points 1 - t.points 2) ≠ 0 := mul_ne_zero I_ne_zero hbc
        have h0 := (div_eq_zero_iff.mp (hHa.resolve_right hI)).resolve_right hA_ne
        have ha0 := hacute 0
        have hr0 : finRotate 3 0 = 1 ∧ (finRotate 3).symm 0 = 2 :=
          ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
        rw [hr0.1, hr0.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at ha0
        linarith [inner_pos_iff_angle_lt_pi_div_two.mpr ha0]
      · dsimp at hi
        rw [← hi, sub_self, eq_comm, smul_eq_zero] at hHb
        have hI : I * (t.points 2 - t.points 0) ≠ 0 := mul_ne_zero I_ne_zero hca
        have h0 := (div_eq_zero_iff.mp (hHb.resolve_right hI)).resolve_right hA_ne
        have ha1 := hacute 1
        have hr1 : finRotate 3 1 = 2 ∧ (finRotate 3).symm 1 = 0 :=
          ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
        rw [hr1.1, hr1.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
          InnerProductGeometry.angle_comm] at ha1
        linarith [inner_pos_iff_angle_lt_pi_div_two.mpr ha1]
      · dsimp at hi
        rw [← hi, sub_self, eq_comm, smul_eq_zero] at hHc
        have hI : I * (t.points 0 - t.points 1) ≠ 0 := mul_ne_zero I_ne_zero hab
        have h0 := (div_eq_zero_iff.mp (hHc.resolve_right hI)).resolve_right hA_ne
        have ha2 := hacute 2
        have hr2 : finRotate 3 2 = 0 ∧ (finRotate 3).symm 2 = 1 :=
          ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
        rw [hr2.1, hr2.2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at ha2
        linarith [inner_pos_iff_angle_lt_pi_div_two.mpr ha2]
    have hH_mem : t.orthocenter ∈ polyHullDeg₁ (2 : ℕ∞) (Set.range t.points) :=
      (mem_polyHullDeg₁_two_triangle_iff_orthocenter_and_acute t hH_not).mpr ⟨rfl, hacute⟩
    exact hH_not (hconv hH_mem)
  · rintro ⟨i, hge⟩ w hw_hull
    by_contra hw_not
    obtain ⟨_, hacute⟩ :=
      (mem_polyHullDeg₁_two_triangle_iff_orthocenter_and_acute t hw_not).mp hw_hull
    linarith [hacute i]

/-- **Example 11 (unified 3-point criterion)** (`main.tex:458–461`): three points
$z_0, z_1, z_2 \in \mathbb{C}$ form a $2$-polynomially convex set if and only if they are collinear
or have an angle $\ge \pi / 2$. -/
theorem isPolynomiallyConvexDeg₁_two_three_points_iff (z : Fin 3 → ℂ) :
    IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (Set.range z) ↔
      Collinear ℝ (Set.range z) ∨
        ∃ i : Fin 3, π / 2 ≤ ∠ (z (finRotate 3 i)) (z i) (z ((finRotate 3).symm i)) := by
  by_cases hcol : Collinear ℝ (Set.range z)
  · exact iff_of_true (isPolynomiallyConvexDeg₁_two_of_collinear
      (Set.finite_range z).isCompact hcol) (Or.inl hcol)
  · have hind : AffineIndependent ℝ z := affineIndependent_iff_not_collinear.mpr hcol
    let t : Affine.Triangle ℝ ℂ := ⟨z, hind⟩
    change IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (Set.range t.points) ↔ _
    rw [isPolynomiallyConvexDeg₁_two_triangle_iff_nonacute t]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hcol⟩

/-- **Example 11 (part 3)** (`main.tex:461–462`): adjoining the orthocenter to the vertices of an
acute triangle yields a $2$-polynomially convex four-point set
`insert t.orthocenter (Set.range t.points)`. -/
theorem isPolynomiallyConvexDeg₁_two_insert_orthocenter (t : Affine.Triangle ℝ ℂ)
    (hacute : ∀ i : Fin 3,
      ∠ (t.points (finRotate 3 i)) (t.points i)
        (t.points ((finRotate 3).symm i)) < π / 2) :
    IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (insert t.orthocenter (Set.range t.points)) := by
  by_cases hH_in : t.orthocenter ∈ Set.range t.points
  · rw [Set.insert_eq_of_mem hH_in]
    intro w hw_hull
    by_contra hw_not
    obtain ⟨rfl, _⟩ :=
      (mem_polyHullDeg₁_two_triangle_iff_orthocenter_and_acute t hw_not).mp hw_hull
    exact hw_not hH_in
  · have hH_hull : t.orthocenter ∈ polyHullDeg₁ (2 : ℕ∞) (Set.range t.points) :=
      (mem_polyHullDeg₁_two_triangle_iff_orthocenter_and_acute t hH_in).mpr ⟨rfl, hacute⟩
    intro w hw_ins
    rw [polyHullDeg₁_insert_eq_of_mem hH_hull] at hw_ins
    by_cases hw_range : w ∈ Set.range t.points
    · exact Set.mem_insert_of_mem _ hw_range
    · obtain ⟨rfl, _⟩ :=
        (mem_polyHullDeg₁_two_triangle_iff_orthocenter_and_acute t hw_range).mp hw_ins
      exact Set.mem_insert _ _

end Papers.arxiv_2403_14529
