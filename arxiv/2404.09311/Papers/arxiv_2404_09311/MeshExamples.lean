module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tuan Anh Dao, Murtazo Nazarov, "A nodal based high order nonlinear stabilization for finite element
approximation of Magnetohydrodynamics", arXiv:2404.09311 (v1, 2024-04-14),
https://arxiv.org/abs/2404.09311v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2404_09311.SimplicialMesh

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Concrete Simplicial `P₁` Mesh Witnesses in One and Two Dimensions

Constructs concrete conforming simplicial `P₁` meshes on genuine Euclidean simplices and proves
closed-form formulas for their cell volumes, nodal mesh quality ratios, lumped mass entries,
nodal viscosity scaling constants, shape-function gradient norms, and patch gradient indicators
from Dao–Nazarov (`arXiv:2404.09311v1`, 2024-04-14), proved under standard Lean axioms:

1. **One-dimensional interval simplex and uniform mesh (`euclideanIntervalSimplex`,
   `uniformIntervalMesh`)**: exact cell length `|K| = h`, unit nodal mesh quality `ϰ_i = 1`,
   exact shape-function gradient norm `|∇φ_j| = h⁻¹`, patch gradient indicator `Φ_i = h⁻¹`,
   patch element count `Nel(S_i)` (`2` at interior nodes `0 < i < n` and `1` at boundary nodes
   `0` and `n`), lumped mass `m_i` (`h` at interior nodes and `h / 2` at boundary nodes), and
   interior nodal viscosity scaling constant `C_i = 1 / (2 h)`.
2. **Two-dimensional unit-square triangulation (`unitSquareTwoTriMesh`)**: conforming two-triangle
   mesh of `[0, 1]²` with exact cell areas `|K| = 1 / 2` and unit nodal mesh quality `ϰ_i = 1`.
3. **Two-dimensional obtuse single-triangle mesh (`obtuseSingleTriMesh2D`)**: triangle with
   vertices `(0, 0)`, `(1, 0)`, `(1/2, 1/4)`, exact area `|K| = 1 / 8`, exact shape-function
   gradient norms `|∇φ₀| = |∇φ₁| = √5` and `|∇φ₂| = 4`, and patch gradient indicators
   `Φ₀ = Φ₁ = 4` and `Φ₂ = √5`.

## Source correspondence

* Staged source `mhd2.tex`: Section 2.1,
  Section 3 (`\label{eq:Phi}`, Remark 3.1), and Appendix A
  (`\label{eq:quality}`, Theorem A.1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_09311

open MeasureTheory Set FiniteElement
open scoped RealInnerProductSpace

noncomputable section

private lemma mk2DSimplex_indep (p0 p1 p2 : EuclideanSpace ℝ (Fin 2))
    (hdet : (p1.ofLp 0 - p0.ofLp 0) * (p2.ofLp 1 - p0.ofLp 1) -
      (p2.ofLp 0 - p0.ofLp 0) * (p1.ofLp 1 - p0.ofLp 1) ≠ 0) :
    AffineIndependent ℝ ![p0, p1, p2] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have h0 : g 0 * (p1.ofLp 0 - p0.ofLp 0) + g 1 * (p2.ofLp 0 - p0.ofLp 0) = 0 := by
    simpa [Fin.sum_univ_two, finSuccAboveEquiv_apply] using
      congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hg
  have h1 : g 0 * (p1.ofLp 1 - p0.ofLp 1) + g 1 * (p2.ofLp 1 - p0.ofLp 1) = 0 := by
    simpa [Fin.sum_univ_two, finSuccAboveEquiv_apply] using
      congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hg
  have hg0 : g 0 * ((p1.ofLp 0 - p0.ofLp 0) * (p2.ofLp 1 - p0.ofLp 1) -
      (p2.ofLp 0 - p0.ofLp 0) * (p1.ofLp 1 - p0.ofLp 1)) = 0 := by
    linear_combination (p2.ofLp 1 - p0.ofLp 1) * h0 - (p2.ofLp 0 - p0.ofLp 0) * h1
  have hg1 : g 1 * ((p1.ofLp 0 - p0.ofLp 0) * (p2.ofLp 1 - p0.ofLp 1) -
      (p2.ofLp 0 - p0.ofLp 0) * (p1.ofLp 1 - p0.ofLp 1)) = 0 := by
    linear_combination (p1.ofLp 0 - p0.ofLp 0) * h1 - (p1.ofLp 1 - p0.ofLp 1) * h0
  fin_cases j
  · exact (mul_eq_zero.mp hg0).resolve_right hdet
  · exact (mul_eq_zero.mp hg1).resolve_right hdet

private lemma volume_real_closedInterior_of_matrix2D
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hpts : ∀ a : Fin 3,
      T.points a = WithLp.toLp 2 (A.mulVec (refTriangle2D.points a).ofLp)) :
    volume.real T.closedInterior = |A.det| / 2 := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (e : (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ Matrix.toLin' A ∘ₗ
      (e.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 2 → ℝ))
  have hf_pts : range T.points = f '' range refTriangle2D.points := by
    ext y; simp only [mem_range, mem_image]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨refTriangle2D.points a, ⟨a, rfl⟩, (hpts a).symm.trans ha⟩,
      fun ⟨_, ⟨a, rfl⟩, hy⟩ ↦ ⟨a, (hpts a).trans hy⟩⟩
  have himg : T.closedInterior = f '' refTriangle2D.closedInterior := by
    rw [← T.convexHull_eq_closedInterior, ← refTriangle2D.convexHull_eq_closedInterior, hf_pts,
      ← f.image_convexHull]
  have hdet : LinearMap.det f = A.det := by
    dsimp [f]; rw [LinearMap.det_conj, LinearMap.det_toLin']
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) T.closedInterior =
      ENNReal.ofReal |A.det| * volume refTriangle2D.closedInterior := by
    rw [himg, Measure.addHaar_image_linearMap volume f refTriangle2D.closedInterior, hdet]
  rw [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ← measureReal_def, volume_real_closedInterior_refTriangle2D]
  ring

namespace SimplicialP1Mesh

private lemma maxPatchVol_eq_of_cellVol_const {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq κ] [DecidableEq ι] (M : SimplicialP1Mesh d κ ι) {v : ℝ}
    (hv : ∀ K, M.cellVol K = v) (i : ι) : M.maxPatchVol i = v := by
  rw [maxPatchVol_def]
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun K _ ↦ (hv K).le) ?_
  obtain ⟨K, hK⟩ := M.patchCells_nonempty i
  exact (hv K).symm.le.trans (Finset.le_sup' _ hK)

private lemma minPatchVol_eq_of_cellVol_const {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq κ] [DecidableEq ι] (M : SimplicialP1Mesh d κ ι) {v : ℝ}
    (hv : ∀ K, M.cellVol K = v) (i : ι) : M.minPatchVol i = v := by
  rw [minPatchVol_def]
  refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun K _ ↦ (hv K).symm.le)
  obtain ⟨K, hK⟩ := M.patchCells_nonempty i
  exact (Finset.inf'_le _ hK).trans (hv K).le

/-! ### 1. One-Dimensional Interval Simplex and Uniform Mesh -/

/-- Nondegenerate one-dimensional simplex `[a, b]` in `EuclideanSpace ℝ (Fin 1)` for `a < b`. -/
def euclideanIntervalSimplex {a b : ℝ} (hab : a < b) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1 where
  points := ![WithLp.toLp 2 ![a], WithLp.toLp 2 ![b]]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 2),
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 2))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    have h0 : g 0 * (b - a) = 0 := by
      have hg0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hg
      simpa [finSuccAboveEquiv_apply] using hg0
    fin_cases j
    exact (mul_eq_zero.mp h0).resolve_right (sub_pos.mpr hab).ne'

@[simp] theorem euclideanIntervalSimplex_points {a b : ℝ} (hab : a < b) :
    (euclideanIntervalSimplex hab).points = ![WithLp.toLp 2 ![a], WithLp.toLp 2 ![b]] := by rfl

/-- Coordinate characterization of `(euclideanIntervalSimplex hab).closedInterior` as `[a, b]`. -/
theorem mem_closedInterior_euclideanIntervalSimplex_iff {a b : ℝ} (hab : a < b)
    (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ (euclideanIntervalSimplex hab).closedInterior ↔ x.ofLp 0 ∈ Icc a b := by
  let S := euclideanIntervalSimplex hab
  rw [← S.convexHull_eq_closedInterior, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw0, hw1, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    have hcoord : (∑ i ∈ s, w i • S.points i).ofLp 0 = ∑ i ∈ s, w i * (S.points i).ofLp 0 := by
      simp [WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    rw [hcoord]
    refine ⟨by
        calc a = ∑ i ∈ s, w i * a := by rw [← Finset.sum_mul, hw1, one_mul]
          _ ≤ ∑ i ∈ s, w i * (S.points i).ofLp 0 := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (by fin_cases i <;> simp [S, hab.le]) (hw0 i hi),
      by
        calc ∑ i ∈ s, w i * (S.points i).ofLp 0 ≤ ∑ i ∈ s, w i * b := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (by fin_cases i <;> simp [S, hab.le]) (hw0 i hi)
          _ = b := by rw [← Finset.sum_mul, hw1, one_mul]⟩
  · rintro ⟨hax, hxb⟩
    have hba : 0 < b - a := sub_pos.mpr hab
    let t : ℝ := (x.ofLp 0 - a) / (b - a)
    refine ⟨Finset.univ, ![1 - t, t], ?_, by simp [Fin.sum_univ_two], ?_⟩
    · intro i _
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) hba.le
      have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith)
      fin_cases i <;> simp <;> linarith
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_two]),
        Fin.sum_univ_two]
      ext m; fin_cases m
      simp only [Fin.zero_eta, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, S, euclideanIntervalSimplex_points]
      dsimp only [t]; field_simp [hba.ne']; ring

/-- Exact one-dimensional Lebesgue length `b - a` of `euclideanIntervalSimplex hab`. -/
@[simp] theorem volume_real_euclideanIntervalSimplex {a b : ℝ} (hab : a < b) :
    volume.real (euclideanIntervalSimplex hab).closedInterior = b - a := by
  let S := euclideanIntervalSimplex hab
  let rect : Set (Fin 1 → ℝ) := univ.pi fun _ ↦ Icc a b
  have hpre : (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹' rect = S.closedInterior := by
    ext x; rw [mem_closedInterior_euclideanIntervalSimplex_iff]
    simp only [mem_preimage, mem_univ_pi, Fin.forall_fin_one, rect]; rfl
  have hm : MeasurableSet rect := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 1))) S.closedInterior =
      ENNReal.ofReal (b - a) := by
    let e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
    rw [← hpre, e.measure_preimage hm.nullMeasurableSet]
    change (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)) rect = _
    rw [Measure.pi_pi]; simp [Real.volume_Icc]
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]

/-- Canonical uniform one-dimensional mesh of `n ≥ 1` equal intervals of width `h > 0` on
`[0, n h]`, instantiating `SimplicialP1Mesh` on genuine Euclidean interval simplices. -/
def uniformIntervalMesh {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n] :
    SimplicialP1Mesh 1 (Fin n) (Fin (n + 1)) where
  cell K :=
    euclideanIntervalSimplex (a := (K : ℝ) * h) (b := ((K : ℝ) + 1) * h) (by linarith)
  node i := WithLp.toLp 2 ![(i : ℝ) * h]
  vert K a := if a = 0 then K.castSucc else K.succ
  cell_points_eq K a := by
    fin_cases a <;> ext m <;> fin_cases m
    · change (K : ℝ) * h = ((K.castSucc : ℕ) : ℝ) * h; rw [Fin.val_castSucc]
    · change ((K : ℝ) + 1) * h = ((K.succ : ℕ) : ℝ) * h
      rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  vert_injective K a b hab := by
    fin_cases a <;> fin_cases b <;> first | rfl | (have h0 := congrArg Fin.val hab; simp at h0)
  cellVol_pos K := by rw [volume_real_euclideanIntervalSimplex]; linarith
  vertex_covered i := by
    refine Fin.lastCases ?_ (fun j ↦ ⟨j, (0 : Fin 2), by simp⟩) i
    refine ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩, (1 : Fin 2), ?_⟩
    ext; simp only [Fin.reduceEq, ↓reduceIte, Fin.val_succ, Fin.val_last]
    exact Nat.sub_add_cancel (NeZero.pos n)

@[simp] theorem uniformIntervalMesh_cell {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n] (K : Fin n) :
    (uniformIntervalMesh hh n).cell K =
      euclideanIntervalSimplex (a := (K : ℝ) * h) (b := ((K : ℝ) + 1) * h) (by linarith) := by rfl
@[simp] theorem uniformIntervalMesh_node {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    (i : Fin (n + 1)) : (uniformIntervalMesh hh n).node i = WithLp.toLp 2 ![(i : ℝ) * h] := by rfl
@[simp] theorem uniformIntervalMesh_vert {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    (K : Fin n) (a : Fin 2) :
    (uniformIntervalMesh hh n).vert K a = if a = 0 then K.castSucc else K.succ := by rfl

/-- Every cell of `uniformIntervalMesh hh n` has exact length `h`. -/
@[simp] theorem uniformIntervalMesh_cellVol {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n] (K : Fin n) :
    (uniformIntervalMesh hh n).cellVol K = h := by
  rw [cellVol_def, uniformIntervalMesh_cell, volume_real_euclideanIntervalSimplex]; ring

@[simp] theorem uniformIntervalMesh_maxPatchVol {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    (i : Fin (n + 1)) : (uniformIntervalMesh hh n).maxPatchVol i = h :=
  maxPatchVol_eq_of_cellVol_const (uniformIntervalMesh hh n) (uniformIntervalMesh_cellVol hh n) i
@[simp] theorem uniformIntervalMesh_minPatchVol {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    (i : Fin (n + 1)) : (uniformIntervalMesh hh n).minPatchVol i = h :=
  minPatchVol_eq_of_cellVol_const (uniformIntervalMesh hh n) (uniformIntervalMesh_cellVol hh n) i

/-- Every node of `uniformIntervalMesh hh n` has exact mesh quality `ϰ_i = 1`. -/
@[simp] theorem uniformIntervalMesh_meshQuality {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    (i : Fin (n + 1)) : (uniformIntervalMesh hh n).meshQuality i = 1 := by
  rw [meshQuality_def, uniformIntervalMesh_maxPatchVol, uniformIntervalMesh_minPatchVol,
    div_self hh.ne']

/-- Exact gradient norm `‖cellShapeGrad K j‖ = h⁻¹` on every cell `K` containing vertex `j` of
`uniformIntervalMesh hh n`. -/
theorem uniformIntervalMesh_norm_cellShapeGrad {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    {K : Fin n} {j : Fin (n + 1)} (hK : K ∈ (uniformIntervalMesh hh n).patchCells j) :
    ‖(uniformIntervalMesh hh n).cellShapeGrad K j‖ = h⁻¹ := by
  obtain ⟨a, ha⟩ := ((uniformIntervalMesh hh n).mem_cellVerts_iff).mp
    (((uniformIntervalMesh hh n).mem_patchCells_iff).mp hK)
  rw [← ha, (uniformIntervalMesh hh n).cellShapeGrad_vert]
  let T := (uniformIntervalMesh hh n).cell K
  have h01 := inner_affineGrad_sub (barycentricCoord T a) (T.points 0) (T.points 1)
  have hdiff : T.points 1 - T.points 0 = WithLp.toLp 2 ![h] := by
    ext m; fin_cases m; simp [T, uniformIntervalMesh_cell]; ring
  rw [hdiff, PiLp.inner_apply, Fin.sum_univ_one] at h01
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    barycentricCoord_apply_vertex] at h01
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
  fin_cases a
  · change |(affineGrad (barycentricCoord T 0)).ofLp 0| = h⁻¹
    simp only [Fin.zero_eta, Fin.reduceEq, ↓reduceIte, zero_sub] at h01
    have hval : (affineGrad (barycentricCoord T 0)).ofLp 0 = -h⁻¹ := by
      field_simp [hh.ne']; linarith
    rw [hval, abs_neg, abs_of_pos (inv_pos.mpr hh)]
  · change |(affineGrad (barycentricCoord T 1)).ofLp 0| = h⁻¹
    simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, sub_zero] at h01
    have hval : (affineGrad (barycentricCoord T 1)).ofLp 0 = h⁻¹ := by
      field_simp [hh.ne']; linarith
    rw [hval, abs_of_pos (inv_pos.mpr hh)]

/-- Exact shape-function gradient norm `|∇φ_j| = h⁻¹` on `uniformIntervalMesh hh n`. -/
@[simp] theorem uniformIntervalMesh_shapeGradNorm {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    (j : Fin (n + 1)) : (uniformIntervalMesh hh n).shapeGradNorm j = h⁻¹ := by
  rw [shapeGradNorm_def]
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun K hK ↦
    (uniformIntervalMesh_norm_cellShapeGrad hh n hK).le) ?_
  obtain ⟨K, hK⟩ := (uniformIntervalMesh hh n).patchCells_nonempty j
  exact (uniformIntervalMesh_norm_cellShapeGrad hh n hK).symm.le.trans
    (Finset.le_sup' (fun K ↦ ‖(uniformIntervalMesh hh n).cellShapeGrad K j‖) hK)

/-- Exact patch gradient indicator `Φ_i = h⁻¹` at every node of `uniformIntervalMesh hh n`. -/
@[simp] theorem uniformIntervalMesh_patchGradIndicator {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    (i : Fin (n + 1)) : patchGradIndicator (uniformIntervalMesh hh n) i = h⁻¹ := by
  rw [patchGradIndicator_def]
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun j _ ↦
    (uniformIntervalMesh_shapeGradNorm hh n j).le) ?_
  obtain ⟨j, hj⟩ := (uniformIntervalMesh hh n).patchNeighbors_nonempty i
  exact (uniformIntervalMesh_shapeGradNorm hh n j).symm.le.trans (Finset.le_sup' _ hj)

private lemma mem_patchCells_uniformIntervalMesh_iff {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    (i : Fin (n + 1)) (K : Fin n) :
    K ∈ (uniformIntervalMesh hh n).patchCells i ↔ K.val = i.val ∨ K.val + 1 = i.val := by
  rw [mem_patchCells_iff, mem_cellVerts_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
  · fin_cases a <;> [left; right] <;> simpa [uniformIntervalMesh_vert] using congrArg Fin.val ha
  · rintro (h0 | h1)
    · exact ⟨0, Fin.ext (by simpa [uniformIntervalMesh_vert] using h0)⟩
    · exact ⟨1, Fin.ext (by simpa [uniformIntervalMesh_vert] using h1)⟩

/-- Patch element count `Nel(S_i)` on `uniformIntervalMesh hh n`: `2` at interior nodes
`0 < i < n` and `1` at the endpoints `0` and `n`. -/
theorem uniformIntervalMesh_nel {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n] (i : Fin (n + 1)) :
    (uniformIntervalMesh hh n).nel i = if 0 < i.val ∧ i.val < n then 2 else 1 := by
  rw [nel_def]
  split_ifs with hi
  · let K₀ : Fin n := ⟨i.val - 1, by omega⟩
    let K₁ : Fin n := ⟨i.val, hi.2⟩
    have hset : (uniformIntervalMesh hh n).patchCells i = {K₀, K₁} := by
      ext K; rw [mem_patchCells_uniformIntervalMesh_iff, Finset.mem_insert, Finset.mem_singleton]
      simp only [Fin.ext_iff, K₀, K₁]; omega
    have hne : K₀ ≠ K₁ := fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp [K₀, K₁] at hv; omega
    rw [hset, Finset.card_pair hne]
  · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · let K₀ : Fin n := ⟨0, NeZero.pos n⟩
      have hset : (uniformIntervalMesh hh n).patchCells i = {K₀} := by
        ext K; rw [mem_patchCells_uniformIntervalMesh_iff, Finset.mem_singleton, Fin.ext_iff]
        dsimp [K₀]; omega
      rw [hset, Finset.card_singleton]
    · have hin : i.val = n := by omega
      let K₁ : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      have hset : (uniformIntervalMesh hh n).patchCells i = {K₁} := by
        ext K; rw [mem_patchCells_uniformIntervalMesh_iff, Finset.mem_singleton, Fin.ext_iff]
        have hK := K.isLt; dsimp [K₁]; omega
      rw [hset, Finset.card_singleton]

/-- Every interior node `0 < i < n` of `uniformIntervalMesh hh n` belongs to `2` cells. -/
theorem uniformIntervalMesh_nel_interior {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    {i : Fin (n + 1)} (hi0 : 0 < i.val) (hin : i.val < n) :
    (uniformIntervalMesh hh n).nel i = 2 := by
  rw [uniformIntervalMesh_nel, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi0, hin⟩ h]

/-- Left boundary node `0` of `uniformIntervalMesh hh n` belongs to `1` cell. -/
@[simp] theorem uniformIntervalMesh_nel_zero {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n] :
    (uniformIntervalMesh hh n).nel 0 = 1 := by rw [uniformIntervalMesh_nel]; simp

/-- Right boundary node `Fin.last n` of `uniformIntervalMesh hh n` belongs to `1` cell. -/
@[simp] theorem uniformIntervalMesh_nel_last {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n] :
    (uniformIntervalMesh hh n).nel (Fin.last n) = 1 := by rw [uniformIntervalMesh_nel]; simp

/-- Closed-form lumped mass `m_i` on `uniformIntervalMesh hh n`: `h` at interior nodes
`0 < i < n` and `h / 2` at the boundary nodes `0` and `n`. -/
theorem uniformIntervalMesh_lumpedMass {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    (i : Fin (n + 1)) :
    (uniformIntervalMesh hh n).lumpedMass i =
      if 0 < i.val ∧ i.val < n then h else h / 2 := by
  rw [lumpedMass_eq_sum_cellVol_div]; simp_rw [uniformIntervalMesh_cellVol]
  rw [Finset.sum_const, ← nel_def, uniformIntervalMesh_nel, nsmul_eq_mul]; split_ifs <;> linarith

/-- Exact lumped mass `m_i = h` at every interior node `0 < i < n` of `uniformIntervalMesh hh n`. -/
theorem uniformIntervalMesh_lumpedMass_interior {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    {i : Fin (n + 1)} (hi0 : 0 < i.val) (hin : i.val < n) :
    (uniformIntervalMesh hh n).lumpedMass i = h := by
  rw [uniformIntervalMesh_lumpedMass, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi0, hin⟩ h]

/-- Exact lumped mass `m_0 = h / 2` at the left boundary node of `uniformIntervalMesh hh n`. -/
@[simp] theorem uniformIntervalMesh_lumpedMass_zero {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n] :
    (uniformIntervalMesh hh n).lumpedMass 0 = h / 2 := by rw [uniformIntervalMesh_lumpedMass]; simp

/-- Exact lumped mass `m_n = h / 2` at the right boundary node of `uniformIntervalMesh hh n`. -/
@[simp] theorem uniformIntervalMesh_lumpedMass_last {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n] :
    (uniformIntervalMesh hh n).lumpedMass (Fin.last n) = h / 2 := by
  rw [uniformIntervalMesh_lumpedMass]; simp

/-- Exact nodal viscosity scaling constant `C_i = 1 / (2 h)` at every interior node `0 < i < n`
of `uniformIntervalMesh hh n`. -/
theorem uniformIntervalMesh_nodalViscosityConst_interior {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    {i : Fin (n + 1)} (hi0 : 0 < i.val) (hin : i.val < n) :
    nodalViscosityConst (uniformIntervalMesh hh n) i = 1 / (2 * h) := by
  rw [nodalViscosityConst_eq_inv_gnAlpha, uniformIntervalMesh_nel_interior hh n hi0 hin,
    uniformIntervalMesh_minPatchVol, gnAlpha_def]
  field_simp [hh.ne']; ring

/-- Exact 1D equilateral pullback Jacobian operator identity `J_K ∘L J_Kᵀ = h² • id` on every cell
`K` of `uniformIntervalMesh hh n` (Remark 3.1). -/
theorem uniformIntervalMesh_jacobian_comp_adj {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n] (K : Fin n) :
    ((equilateralAffineEquiv ((uniformIntervalMesh hh n).cell K)).toContinuousAffineEquiv
      ).toContinuousAffineMap.contLinear.comp
        ((uniformIntervalMesh hh n).cellJacobianAdj K) =
      (h ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  let M := uniformIntervalMesh hh n
  let J := ((equilateralAffineEquiv (M.cell K)).toContinuousAffineEquiv
    ).toContinuousAffineMap.contLinear
  have h1 : ⟪M.cellJacobianAdj K (M.cellShapeGrad K (M.vert K 1)),
      M.cellJacobianAdj K (M.cellShapeGrad K (M.vert K 1))⟫ = 1 := by
    rw [M.cellShapeGrad_vert, M.cellJacobianAdj_def,
      inner_adjoint_equilateralAffineEquiv_barycentricCoord, gnGamma_def]
    norm_num
  have hg1 : M.cellShapeGrad K (M.vert K 1) = h⁻¹ • WithLp.toLp 2 ![(1 : ℝ)] := by
    let T := M.cell K
    have h01 := inner_affineGrad_sub (barycentricCoord T 1) (T.points 0) (T.points 1)
    have hdiff : T.points 1 - T.points 0 = WithLp.toLp 2 ![h] := by
      ext m; fin_cases m; simp [T, M, uniformIntervalMesh_cell]; ring
    rw [hdiff, PiLp.inner_apply, Fin.sum_univ_one] at h01
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      barycentricCoord_apply_vertex, Fin.reduceEq, ↓reduceIte, sub_zero] at h01
    rw [M.cellShapeGrad_vert]
    ext m; fin_cases m
    change (affineGrad (barycentricCoord T 1)).ofLp 0 = h⁻¹ * 1
    field_simp [hh.ne']; linarith
  have he : ⟪M.cellJacobianAdj K (WithLp.toLp 2 ![(1 : ℝ)]),
      M.cellJacobianAdj K (WithLp.toLp 2 ![(1 : ℝ)])⟫ = h ^ 2 := by
    rw [hg1, map_smul, real_inner_smul_left, real_inner_smul_right] at h1
    field_simp [hh.ne'] at h1; nlinarith
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro w
  have hu : u = u.ofLp 0 • WithLp.toLp 2 ![(1 : ℝ)] := by ext m; fin_cases m; simp
  have hw : w = w.ofLp 0 • WithLp.toLp 2 ![(1 : ℝ)] := by ext m; fin_cases m; simp
  change ⟪J (M.cellJacobianAdj K u), w⟫ = ⟪(h ^ 2) • u, w⟫
  rw [show J = ((M.cellJacobianAdj K).adjoint) by
    rw [M.cellJacobianAdj_def, ContinuousLinearMap.adjoint_adjoint],
    ContinuousLinearMap.adjoint_inner_left]
  nth_rw 1 [hu, hw]
  rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, he,
    real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_one]
  simp [RCLike.inner_apply]; ring

/-! ### 2. Two-Dimensional Unit-Square Triangulation -/

private def lowerUnitTri : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  ⟨![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]],
    mk2DSimplex_indep _ _ _ (by norm_num)⟩
private def upperUnitTri : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  ⟨![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]],
    mk2DSimplex_indep _ _ _ (by norm_num)⟩

private lemma volume_real_lowerUnitTri : volume.real lowerUnitTri.closedInterior = 1 / 2 := by
  have h := volume_real_closedInterior_of_matrix2D lowerUnitTri
    (Matrix.of ![![(1 : ℝ), 1], ![0, 1]]) fun a ↦ by
      fin_cases a <;> ext j <;> fin_cases j <;> simp [lowerUnitTri, Matrix.mulVec, dotProduct]
  rw [h, Matrix.det_fin_two_of]; norm_num

private lemma volume_real_upperUnitTri : volume.real upperUnitTri.closedInterior = 1 / 2 := by
  have h := volume_real_closedInterior_of_matrix2D upperUnitTri
    (Matrix.of ![![(1 : ℝ), 0], ![1, 1]]) fun a ↦ by
      fin_cases a <;> ext j <;> fin_cases j <;> simp [upperUnitTri, Matrix.mulVec, dotProduct]
  rw [h, Matrix.det_fin_two_of]; norm_num

/-- Nondegenerate two-dimensional conforming triangulation of the unit square `[0, 1]²` into two
right triangles sharing the diagonal `((0, 0), (1, 1))`, with vertices `(0, 0)`, `(1, 0)`,
`(1, 1)`, `(0, 1)`. -/
def unitSquareTwoTriMesh : SimplicialP1Mesh 2 (Fin 2) (Fin 4) where
  cell K := if K = 0 then lowerUnitTri else upperUnitTri
  node := ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]]
  vert K := if K = 0 then ![0, 1, 2] else ![0, 2, 3]
  cell_points_eq K a := by fin_cases K <;> fin_cases a <;> rfl
  vert_injective K a b hab := by fin_cases K <;> fin_cases a <;> fin_cases b <;> simp_all
  cellVol_pos K := by
    fin_cases K
    · change 0 < volume.real lowerUnitTri.closedInterior; rw [volume_real_lowerUnitTri]; norm_num
    · change 0 < volume.real upperUnitTri.closedInterior; rw [volume_real_upperUnitTri]; norm_num
  vertex_covered i := by
    fin_cases i
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩
    · exact ⟨1, 2, rfl⟩

@[simp] theorem unitSquareTwoTriMesh_node :
    unitSquareTwoTriMesh.node = ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]] := by rfl
@[simp] theorem unitSquareTwoTriMesh_vert (K : Fin 2) :
    unitSquareTwoTriMesh.vert K = if K = 0 then ![0, 1, 2] else ![0, 2, 3] := by rfl

/-- Both right-triangle cells of `unitSquareTwoTriMesh` have exact planar area `1 / 2`. -/
@[simp] theorem unitSquareTwoTriMesh_cellVol (K : Fin 2) :
    unitSquareTwoTriMesh.cellVol K = 1 / 2 := by
  rw [cellVol_def]; fin_cases K
  · exact volume_real_lowerUnitTri
  · exact volume_real_upperUnitTri

/-- Every vertex of `unitSquareTwoTriMesh` has exact nodal mesh quality `ϰ_i = 1`. -/
@[simp] theorem unitSquareTwoTriMesh_meshQuality (i : Fin 4) :
    unitSquareTwoTriMesh.meshQuality i = 1 := by
  rw [meshQuality_def,
    maxPatchVol_eq_of_cellVol_const unitSquareTwoTriMesh unitSquareTwoTriMesh_cellVol i,
    minPatchVol_eq_of_cellVol_const unitSquareTwoTriMesh unitSquareTwoTriMesh_cellVol i]
  norm_num

/-! ### 3. Two-Dimensional Obtuse Single-Triangle Mesh -/

private def obtuseTri2D : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  ⟨![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, 1 / 4]],
    mk2DSimplex_indep _ _ _ (by norm_num)⟩

private lemma volume_real_obtuseTri2D : volume.real obtuseTri2D.closedInterior = 1 / 8 := by
  have h := volume_real_closedInterior_of_matrix2D obtuseTri2D
    (Matrix.of ![![(1 : ℝ), 1 / 2], ![0, 1 / 4]]) fun a ↦ by
      fin_cases a <;> ext j <;> fin_cases j <;> simp [obtuseTri2D, Matrix.mulVec, dotProduct]
  rw [h, Matrix.det_fin_two_of]; norm_num

/-- Single-triangle two-dimensional obtuse mesh with vertices `(0, 0)`, `(1, 0)`, `(1/2, 1/4)`,
where `‖∇φ₂‖ = 4` strictly exceeds `‖∇φ₀‖ = ‖∇φ₁‖ = √5`. -/
def obtuseSingleTriMesh2D : SimplicialP1Mesh 2 (Fin 1) (Fin 3) where
  cell _ := obtuseTri2D
  node := ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, 1 / 4]]
  vert _ a := a
  cell_points_eq _ _ := rfl
  vert_injective _ _ _ h := h
  cellVol_pos _ := by rw [volume_real_obtuseTri2D]; norm_num
  vertex_covered i := ⟨0, i, rfl⟩

@[simp] theorem obtuseSingleTriMesh2D_node :
    obtuseSingleTriMesh2D.node = ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![1 / 2, 1 / 4]] := by rfl
@[simp] theorem obtuseSingleTriMesh2D_vert (K : Fin 1) (a : Fin 3) :
    obtuseSingleTriMesh2D.vert K a = a := by rfl
@[simp] theorem obtuseSingleTriMesh2D_cell_points (K : Fin 1) (a : Fin 3) :
    (obtuseSingleTriMesh2D.cell K).points a = obtuseSingleTriMesh2D.node a := by rfl
@[simp] theorem obtuseSingleTriMesh2D_cellVerts (K : Fin 1) :
    obtuseSingleTriMesh2D.cellVerts K = Finset.univ := by ext v; simp [mem_cellVerts_iff]
@[simp] theorem obtuseSingleTriMesh2D_patchCells (v : Fin 3) :
    obtuseSingleTriMesh2D.patchCells v = {0} := by ext K; fin_cases K; simp [mem_patchCells_iff]
@[simp] theorem obtuseSingleTriMesh2D_nel (v : Fin 3) :
    obtuseSingleTriMesh2D.nel v = 1 := by simp [nel_def]

/-- Exact planar area `|K| = 1 / 8` of the single cell of `obtuseSingleTriMesh2D`. -/
@[simp] theorem obtuseSingleTriMesh2D_cellVol (K : Fin 1) :
    obtuseSingleTriMesh2D.cellVol K = 1 / 8 := by rw [cellVol_def]; exact volume_real_obtuseTri2D

@[simp] theorem obtuseSingleTriMesh2D_meshQuality (v : Fin 3) :
    obtuseSingleTriMesh2D.meshQuality v = 1 := by
  rw [meshQuality_def, maxPatchVol_def, minPatchVol_def]; simp

private lemma obtuseSingleTriMesh2D_affineGrad_coords (p : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    (affineGrad p).ofLp 0 = p (obtuseTri2D.points 1) - p (obtuseTri2D.points 0) ∧
    (affineGrad p).ofLp 1 = 4 * (p (obtuseTri2D.points 2) - p (obtuseTri2D.points 0)) -
      2 * (p (obtuseTri2D.points 1) - p (obtuseTri2D.points 0)) := by
  have h01 := inner_affineGrad_sub p (obtuseTri2D.points 0) (obtuseTri2D.points 1)
  have h02 := inner_affineGrad_sub p (obtuseTri2D.points 0) (obtuseTri2D.points 2)
  have hv0 : obtuseTri2D.points 0 = 0 := by ext i; fin_cases i <;> rfl
  have hv1 : obtuseTri2D.points 1 = WithLp.toLp 2 ![(1 : ℝ), 0] := rfl
  have hv2 : obtuseTri2D.points 2 = WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 4] := rfl
  rw [hv0, hv1, sub_zero, PiLp.inner_apply, Fin.sum_univ_two] at h01
  rw [hv0, hv2, sub_zero, PiLp.inner_apply, Fin.sum_univ_two] at h02
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] at h01 h02
  rw [hv0, hv1, hv2]; exact ⟨by linarith, by linarith⟩

/-- Exact gradient vector `∇φ₀ = (-1, -2)` on `obtuseSingleTriMesh2D`. -/
@[simp] theorem obtuseSingleTriMesh2D_cellShapeGrad_zero :
    obtuseSingleTriMesh2D.cellShapeGrad 0 0 = WithLp.toLp 2 ![-1, -2] := by
  have hc := obtuseSingleTriMesh2D_affineGrad_coords (barycentricCoord obtuseTri2D 0)
  simp only [barycentricCoord_apply_vertex, Fin.reduceEq, ↓reduceIte] at hc
  rw [show obtuseSingleTriMesh2D.cellShapeGrad 0 0 =
    affineGrad (barycentricCoord obtuseTri2D 0) from obtuseSingleTriMesh2D.cellShapeGrad_vert 0 0]
  ext j; fin_cases j
  · simpa using hc.1
  · change (affineGrad (barycentricCoord obtuseTri2D 0)).ofLp 1 = -2; rw [hc.2]; norm_num

/-- Exact gradient vector `∇φ₁ = (1, -2)` on `obtuseSingleTriMesh2D`. -/
@[simp] theorem obtuseSingleTriMesh2D_cellShapeGrad_one :
    obtuseSingleTriMesh2D.cellShapeGrad 0 1 = WithLp.toLp 2 ![1, -2] := by
  have hc := obtuseSingleTriMesh2D_affineGrad_coords (barycentricCoord obtuseTri2D 1)
  simp only [barycentricCoord_apply_vertex, Fin.reduceEq, ↓reduceIte] at hc
  rw [show obtuseSingleTriMesh2D.cellShapeGrad 0 1 =
    affineGrad (barycentricCoord obtuseTri2D 1) from obtuseSingleTriMesh2D.cellShapeGrad_vert 0 1]
  ext j; fin_cases j
  · simpa using hc.1
  · change (affineGrad (barycentricCoord obtuseTri2D 1)).ofLp 1 = -2; rw [hc.2]; norm_num

/-- Exact gradient vector `∇φ₂ = (0, 4)` on `obtuseSingleTriMesh2D`. -/
@[simp] theorem obtuseSingleTriMesh2D_cellShapeGrad_two :
    obtuseSingleTriMesh2D.cellShapeGrad 0 2 = WithLp.toLp 2 ![0, 4] := by
  have hc := obtuseSingleTriMesh2D_affineGrad_coords (barycentricCoord obtuseTri2D 2)
  simp only [barycentricCoord_apply_vertex, Fin.reduceEq, ↓reduceIte] at hc
  rw [show obtuseSingleTriMesh2D.cellShapeGrad 0 2 =
    affineGrad (barycentricCoord obtuseTri2D 2) from obtuseSingleTriMesh2D.cellShapeGrad_vert 0 2]
  ext j; fin_cases j
  · simpa using hc.1
  · change (affineGrad (barycentricCoord obtuseTri2D 2)).ofLp 1 = 4; rw [hc.2]; norm_num

/-- Exact shape-function gradient norm `|∇φ₀| = √5` on `obtuseSingleTriMesh2D`. -/
@[simp] theorem obtuseSingleTriMesh2D_shapeGradNorm_zero :
    obtuseSingleTriMesh2D.shapeGradNorm 0 = Real.sqrt 5 := by
  rw [shapeGradNorm_def]; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, sq_abs]; norm_num

/-- Exact shape-function gradient norm `|∇φ₁| = √5` on `obtuseSingleTriMesh2D`. -/
@[simp] theorem obtuseSingleTriMesh2D_shapeGradNorm_one :
    obtuseSingleTriMesh2D.shapeGradNorm 1 = Real.sqrt 5 := by
  rw [shapeGradNorm_def]; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, sq_abs]; norm_num

/-- Exact shape-function gradient norm `|∇φ₂| = 4` on `obtuseSingleTriMesh2D`. -/
@[simp] theorem obtuseSingleTriMesh2D_shapeGradNorm_two :
    obtuseSingleTriMesh2D.shapeGradNorm 2 = 4 := by
  rw [shapeGradNorm_def]
  simp only [obtuseSingleTriMesh2D_patchCells, Finset.sup'_singleton,
    obtuseSingleTriMesh2D_cellShapeGrad_two, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [show (0 : ℝ) ^ 2 + 4 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_five_lt_four : Real.sqrt 5 < 4 := by
  have hsq : Real.sqrt 5 ^ 2 < 4 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

/-- Exact patch gradient indicator `Φ₀ = 4` on `obtuseSingleTriMesh2D`. -/
@[simp] theorem obtuseSingleTriMesh2D_patchGradIndicator_zero :
    patchGradIndicator obtuseSingleTriMesh2D 0 = 4 := by
  have hnb : obtuseSingleTriMesh2D.patchNeighbors 0 = {1, 2} := by
    ext j; fin_cases j <;> simp [mem_patchNeighbors_iff, mem_patchVerts_iff]
  simp [patchGradIndicator_def, hnb, sqrt_five_lt_four.le]

/-- Exact patch gradient indicator `Φ₁ = 4` on `obtuseSingleTriMesh2D`. -/
@[simp] theorem obtuseSingleTriMesh2D_patchGradIndicator_one :
    patchGradIndicator obtuseSingleTriMesh2D 1 = 4 := by
  have hnb : obtuseSingleTriMesh2D.patchNeighbors 1 = {0, 2} := by
    ext j; fin_cases j <;> simp [mem_patchNeighbors_iff, mem_patchVerts_iff]
  simp [patchGradIndicator_def, hnb, sqrt_five_lt_four.le]

/-- Exact patch gradient indicator `Φ₂ = √5` on `obtuseSingleTriMesh2D`. -/
@[simp] theorem obtuseSingleTriMesh2D_patchGradIndicator_two :
    patchGradIndicator obtuseSingleTriMesh2D 2 = Real.sqrt 5 := by
  have hnb : obtuseSingleTriMesh2D.patchNeighbors 2 = {0, 1} := by
    ext j; fin_cases j <;> simp [mem_patchNeighbors_iff, mem_patchVerts_iff]
  simp [patchGradIndicator_def, hnb]

end SimplicialP1Mesh

end

end Papers.arxiv_2404_09311
