module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Equable
   Parallelograms on the Eisenstein Lattice", arXiv:2401.08827,
   https://arxiv.org/abs/2401.08827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08827.Classification
public import Papers.arxiv_2401_08827.Existence
public import Papers.arxiv_2401_08827.HeightsAltitudes

/-!
# Nonexistence of ELEPs with a Vertical Diagonal

This module formalizes Section 8 (`\label{S:vertd}`, Theorem `\label{T:verd}`) of Christian Aebi
and Grant Cairns, *Equable Parallelograms on the Eisenstein Lattice* (`arXiv:2401.08827v1`),
proving that no Eisenstein lattice equable parallelogram has a vertical diagonal, and documenting
the proof-parameterization discrepancy in Section 8 (Erratum 2).

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Nonexistence of ELEPs with a vertical diagonal**:
  `not_hasVerticalDiag_of_isELEP`, `not_exists_isELEP_hasVerticalDiag`.
- **Section 8 proof-parameterization discrepancy (`README.md#formalization-notes` #2)**:
  `paperParamDiagVec_re_ne_zero`, `verticalDiagRhombus`, `isParallelogram_verticalDiagRhombus`,
  `hasVerticalDiag_verticalDiagRhombus`.

## Source correspondence

- `arXiv:2401.08827v1`:
  - Section 8 (`\label{S:vertd}`, Theorem `\label{T:verd}`): `not_hasVerticalDiag_of_isELEP`,
    `not_exists_isELEP_hasVerticalDiag`.

## Formalization Notes

- In the proof of Theorem `\label{T:verd}` (`main.tex` line 1128), the author parameterization
  places vertex $B = z\omega$ ($z \in \mathbb{N}$), whose real part is $-z/2 \ne 0$, so $OB$ is
  not vertical (`paperParamDiagVec_re_ne_zero`). Moreover, non-equable parallelograms on
  $\mathbb{Z}[\omega]$ can have vertical diagonals (`verticalDiagRhombus`). The repaired proof of
  Theorem `\label{T:verd}` uses Remark `\label{R:integers}`, Theorem `\label{T:altbd}`, and
  Corollary `\label{C:norhombus}`.
-/

@[expose] public section

namespace Papers.arxiv_2401_08827

open PaperLib PaperLib.Polygon Polygon EuclideanGeometry MeasureTheory
open scoped EuclideanGeometry Real RealInnerProductSpace

/-! ### Repaired Proof of Theorem `\label{T:verd}` -/

section VerticalDiagonal

private lemma nat_eq_two_of_nine_add_three_mul_sq {y : ℤ} {n : ℕ}
    (h : 9 + 3 * y ^ 2 = 3 * (n : ℤ) ^ 2) : n = 2 := by
  have h1 : ((n : ℤ) - y) * ((n : ℤ) + y) = 3 := by linarith
  have hq_ne : (n : ℤ) + y ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; norm_num at h1
  have hq_sq : 1 ≤ ((n : ℤ) + y) ^ 2 := by nlinarith
  have hd_sq : ((n : ℤ) - y) ^ 2 ≤ 9 := by
    have hprod_sq : (((n : ℤ) - y) * ((n : ℤ) + y)) ^ 2 = 9 := by rw [h1]; norm_num
    nlinarith [sq_nonneg ((n : ℤ) - y)]
  have hlo : -3 ≤ (n : ℤ) - y := by nlinarith
  have hhi : (n : ℤ) - y ≤ 3 := by nlinarith
  interval_cases hval : (n : ℤ) - y <;> simp_all <;> omega

private lemma not_diag_zero_two_vertical {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) (hvert : (poly 2 - poly 0) 0 = 0) : False := by
  obtain ⟨z0, hz0_eq, _, _, x0, y0, hvec0, n0, _, hnorm0⟩ := exists_int_coords_edgeVec_of_isELEP h 0
  obtain ⟨z1, hz1_eq, _, _, x1, y1, hvec1, n1, _, hnorm1⟩ := exists_int_coords_edgeVec_of_isELEP h 1
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h02_sum : poly 2 - poly 0 = poly.edgeVec 0 + poly.edgeVec 1 := by
    rw [edgeVec_def, edgeVec_def]; simp only [finRotate_apply, Fin.reduceAdd, vsub_eq_sub]; abel
  have hx_sum : x0 + x1 = 0 := by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h02_sum
    rw [hvert, hvec0, hvec1] at h0
    simp only [PiLp.add_apply, Matrix.cons_val_zero] at h0
    exact_mod_cast h0.symm
  have h02_ne : poly 2 ≠ poly 0 := fun heq ↦ by
    have hzero : poly.edgeVec 0 + poly.edgeVec 1 = 0 := by rw [← h02_sum, heq, sub_self]
    exact h.isParallelogram.areaForm_ne_zero (by
      rw [eq_neg_of_add_eq_zero_right hzero, map_neg, stdPlaneOrientation.areaForm_apply_self,
        neg_zero])
  have hdist02_pos : 0 < dist (poly 0) (poly 2) := dist_pos.mpr h02_ne.symm
  have hdist02_eq : dist (poly 0) (poly 2) = |(poly 2 - poly 0) 1| := by
    have hsq : dist (poly 0) (poly 2) ^ 2 = |(poly 2 - poly 0) 1| ^ 2 := by
      rw [dist_comm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        hvert, sq_abs]
      ring
    exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp hsq
  have harea_eq : |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| =
      |(x0 : ℝ)| * dist (poly 0) (poly 2) := by
    have h1 : poly.edgeVec 1 = (poly 2 - poly 0) - poly.edgeVec 0 := by rw [h02_sum]; abel
    rw [h1, map_sub, stdPlaneOrientation.areaForm_apply_self, sub_zero,
      stdPlaneOrientation_areaForm_apply, hvec0, hvert, hdist02_eq]
    simp [abs_mul]
  have halt0 : diagAltitude poly 0 = |(x0 : ℝ)| := by
    rw [h.isParallelogram.diagAltitude_zero,
      h.isParallelogram.measureReal_enclosedRegion_eq_abs_areaForm,
      harea_eq, mul_div_cancel_right₀ _ hdist02_pos.ne']
  obtain ⟨hshort_bd, hlong_bd⟩ := altitudes_bounds_of_isELEP h
  have halt_le_long : diagAltitude poly 0 ≤ longAltitude poly := by
    rw [longAltitude_def]; exact le_max_left _ _
  have hshort_le_alt : shortAltitude poly ≤ diagAltitude poly 0 := by
    rw [shortAltitude_def]; exact min_le_left _ _
  have hx_gt : (2 : ℝ) < |(x0 : ℝ)| := lt_of_lt_of_le hshort_bd.1 (halt0 ▸ hshort_le_alt)
  have hx_le : |(x0 : ℝ)| ≤ 2 * Real.sqrt 3 := le_trans (halt0 ▸ halt_le_long) hlong_bd.2
  have hx_lt4 : |(x0 : ℝ)| < 4 := by
    have hsq : (2 * Real.sqrt 3) ^ 2 < (4 : ℝ) ^ 2 := by
      rw [mul_pow, h3sq]; norm_num
    have hlt := (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq
    exact lt_of_le_of_lt hx_le hlt
  have hx_int : 2 < |x0| ∧ |x0| < 4 := ⟨by exact_mod_cast hx_gt, by exact_mod_cast hx_lt4⟩
  have hx0_abs : |x0| = 3 := by omega
  have hx0_sq : x0 ^ 2 = 9 := by
    have : |x0| ^ 2 = 3 ^ 2 := by rw [hx0_abs]
    simpa [sq_abs] using this
  have hx1_sq : x1 ^ 2 = 9 := by
    have hx1_eq : x1 = -x0 := by omega
    rw [hx1_eq, neg_sq, hx0_sq]
  have hnorm0_eq : 9 + 3 * y0 ^ 2 = 3 * (n0 : ℤ) ^ 2 := by
    have hval : EisensteinInt.eisensteinNorm z0 = x0 ^ 2 + 3 * y0 ^ 2 := by
      have hR : ((EisensteinInt.eisensteinNorm z0 : ℤ) : ℝ) = ((x0 ^ 2 + 3 * y0 ^ 2 : ℤ) : ℝ) := by
        rw [← EisensteinInt.norm_toComplex_sq, ← LinearIsometryEquiv.norm_map planeToComplexL2.symm,
          ← hz0_eq, hvec0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, h3sq]
        push_cast; ring
      exact Int.cast_injective hR
    linarith
  have hnorm1_eq : 9 + 3 * y1 ^ 2 = 3 * (n1 : ℤ) ^ 2 := by
    have hval : EisensteinInt.eisensteinNorm z1 = x1 ^ 2 + 3 * y1 ^ 2 := by
      have hR : ((EisensteinInt.eisensteinNorm z1 : ℤ) : ℝ) = ((x1 ^ 2 + 3 * y1 ^ 2 : ℤ) : ℝ) := by
        rw [← EisensteinInt.norm_toComplex_sq, ← LinearIsometryEquiv.norm_map planeToComplexL2.symm,
          ← hz1_eq, hvec1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, h3sq]
        push_cast; ring
      exact Int.cast_injective hR
    linarith
  have hn0_eq : n0 = 2 := nat_eq_two_of_nine_add_three_mul_sq hnorm0_eq
  have hn1_eq : n1 = 2 := nat_eq_two_of_nine_add_three_mul_sq hnorm1_eq
  have he0_len : poly.edgeLength 0 = 2 * Real.sqrt 3 := by
    have hsq : poly.edgeLength 0 ^ 2 = (2 * Real.sqrt 3) ^ 2 := by
      rw [poly.edgeLength_eq_norm_edgeVec, hvec0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, h3sq]
      have hcast : ((x0 ^ 2 + 3 * y0 ^ 2 : ℤ) : ℝ) = ((3 * (n0 : ℤ) ^ 2 : ℤ) : ℝ) := by
        rw [hx0_sq, hnorm0_eq]
      push_cast [hn0_eq] at hcast; linarith
    exact (sq_eq_sq₀ (poly.edgeLength_nonneg 0) (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3)).mp hsq
  have he1_len : poly.edgeLength 1 = 2 * Real.sqrt 3 := by
    have hsq : poly.edgeLength 1 ^ 2 = (2 * Real.sqrt 3) ^ 2 := by
      rw [poly.edgeLength_eq_norm_edgeVec, hvec1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, h3sq]
      have hcast : ((x1 ^ 2 + 3 * y1 ^ 2 : ℤ) : ℝ) = ((3 * (n1 : ℤ) ^ 2 : ℤ) : ℝ) := by
        rw [hx1_sq, hnorm1_eq]
      push_cast [hn1_eq] at hcast; linarith
    exact (sq_eq_sq₀ (poly.edgeLength_nonneg 1) (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3)).mp hsq
  exact no_eisenstein_rhombus h (he0_len.trans he1_len.symm)

/-- **Theorem `\label{T:verd}`**: no Eisenstein lattice equable parallelogram has a vertical
diagonal. -/
theorem not_hasVerticalDiag_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : ¬ HasVerticalDiag poly := by
  intro hvd
  rcases hvd with h02 | h13
  · exact not_diag_zero_two_vertical h h02
  · have hrot : IsELEP poly.rotate := (isELEP_rotate_iff poly).mpr h
    have hrot02 : (poly.rotate 2 - poly.rotate 0) 0 = 0 := by
      have h2 : poly.rotate 2 = poly 3 := by simp [rotate_apply, finRotate_apply]
      have h0 : poly.rotate 0 = poly 1 := by simp [rotate_apply, finRotate_apply]
      rw [h2, h0]; exact h13
    exact not_diag_zero_two_vertical hrot hrot02

/-- **Theorem `\label{T:verd}` (existential form)**: there does not exist an ELEP having a
vertical diagonal. -/
theorem not_exists_isELEP_hasVerticalDiag :
    ¬ ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4, IsELEP poly ∧ HasVerticalDiag poly := by
  rintro ⟨poly, h, hvd⟩
  exact not_hasVerticalDiag_of_isELEP h hvd

end VerticalDiagonal

/-! ### Section 8 Proof-Parameterization Discrepancy (`README.md#formalization-notes` #2) -/

section Section8Erratum

/-- In the proof of Theorem `\label{T:verd}` (`main.tex` line 1128), vertex $B = z\omega$
($z \in \mathbb{N}$) has real part $-z/2 \ne 0$, so the segment $OB$ is not vertical. -/
theorem paperParamDiagVec_re_ne_zero {z : ℕ} (hz : 0 < z) :
    (planeToComplexL2.symm (EisensteinInt.toComplex ⟨0, (z : ℤ)⟩)) 0 ≠ 0 := by
  simp only [planeToComplexL2_symm_apply_zero, EisensteinInt.toComplex_re, Int.cast_zero, zero_sub]
  push_cast
  have hhalf : (0 : ℝ) < (z : ℝ) / 2 := by positivity
  linarith

/-- Non-equable Eisenstein lattice rhombus with vertices $0$, $4 + 2\omega$, $2 + 4\omega$, and
$-2 + 2\omega$, which genuinely has a vertical diagonal (`2 + 4ω = 2√3 i`). -/
noncomputable def verticalDiagRhombus : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![planeToComplexL2.symm (EisensteinInt.toComplex 0),
    planeToComplexL2.symm (EisensteinInt.toComplex ⟨4, 2⟩),
    planeToComplexL2.symm (EisensteinInt.toComplex ⟨2, 4⟩),
    planeToComplexL2.symm (EisensteinInt.toComplex ⟨-2, 2⟩)]⟩

/-- `verticalDiagRhombus` is a genuine planar parallelogram with vertices on $\mathbb{Z}[\omega]$.
-/
theorem isParallelogram_verticalDiagRhombus :
    IsParallelogram verticalDiagRhombus ∧ IsEisensteinLatticePolygon verticalDiagRhombus := by
  have hv0 : verticalDiagRhombus 0 = !₂[0, 0] := by
    ext j; fin_cases j <;> simp [verticalDiagRhombus]
  have hv1 : verticalDiagRhombus 1 = !₂[3, Real.sqrt 3] := by
    ext j; fin_cases j <;> simp [verticalDiagRhombus] <;> ring
  have hv2 : verticalDiagRhombus 2 = !₂[0, 2 * Real.sqrt 3] := by
    ext j; fin_cases j <;> simp [verticalDiagRhombus] <;> ring
  have hv3 : verticalDiagRhombus 3 = !₂[-3, Real.sqrt 3] := by
    ext j; fin_cases j <;> simp [verticalDiagRhombus] <;> ring
  have h02 : verticalDiagRhombus.edgeVec 0 + verticalDiagRhombus.edgeVec 2 = 0 := by
    ext j; fin_cases j <;>
      simp [edgeVec_def, finRotate_apply, hv0, hv1, hv2, hv3]; ring
  have harea :
      stdPlaneOrientation.areaForm
        (verticalDiagRhombus.edgeVec 0) (verticalDiagRhombus.edgeVec 1) = 6 * Real.sqrt 3 := by
    simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, hv0, hv1, hv2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨isParallelogram_of_vectors h02 (by rw [harea]; positivity),
    isEisensteinLatticePolygon_iff.mpr fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨0, by simp [verticalDiagRhombus]⟩
  · exact ⟨⟨4, 2⟩, by simp [verticalDiagRhombus]⟩
  · exact ⟨⟨2, 4⟩, by simp [verticalDiagRhombus]⟩
  · exact ⟨⟨-2, 2⟩, by simp [verticalDiagRhombus]⟩

/-- `verticalDiagRhombus` has a vertical diagonal
(`(verticalDiagRhombus 2 - verticalDiagRhombus 0) 0 = 0`). -/
theorem hasVerticalDiag_verticalDiagRhombus : HasVerticalDiag verticalDiagRhombus := by
  left
  simp [verticalDiagRhombus]
  norm_num

end Section8Erratum

end Papers.arxiv_2401_08827
