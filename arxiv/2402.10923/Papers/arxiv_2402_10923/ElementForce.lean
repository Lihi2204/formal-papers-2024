module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Wu, "Simulating Irregular Symmetry
   Breaking in Gut Cross Sections Using a Novel Energy-Optimization Approach in
   Growth-Elasticity", arXiv:2402.10923, https://arxiv.org/abs/2402.10923. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2402_10923.ElementDefs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Affine $P_1$ Triangle Element Energy, Nodal Force, and Bubnov–Galerkin Equivalence

This module formalizes uniform-strain planar triangular finite-element energy integration,
closed-form nodal energy gradients and forces, outward-normal Cauchy traction, and $P_1$
Bubnov–Galerkin weak residual equivalence in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_10923.triBaryCoord`, `Papers.arxiv_2402_10923.triBaryCoord_apply_vertex`,
  `Papers.arxiv_2402_10923.sum_triBaryCoord`,
  `Papers.arxiv_2402_10923.sum_triBaryCoord_smul_self`
- `Papers.arxiv_2402_10923.elemAffineMotion`,
  `Papers.arxiv_2402_10923.elemAffineMotion_eq_sum_triBaryCoord`,
  `Papers.arxiv_2402_10923.deformationMatrix_elemAffineMotion`,
  `Papers.arxiv_2402_10923.deformationMatrix_triBaryCoord_smul`
- `Papers.arxiv_2402_10923.triDomain`, `Papers.arxiv_2402_10923.volume_triDomain`,
  `Papers.arxiv_2402_10923.volume_toReal_triDomain_of_counterclockwise`,
  `Papers.arxiv_2402_10923.freeTractionEnergy_triDomain_elemAffineMotion`
- `Papers.arxiv_2402_10923.det_smul_triEdgeMat_update_zero_mul_inv`,
  `Papers.arxiv_2402_10923.frobInner_vecMulVec`,
  `Papers.arxiv_2402_10923.appendixA_nodal_grad_chain`,
  `Papers.arxiv_2402_10923.hasFDerivAt_elemEnergy_nodal`,
  `Papers.arxiv_2402_10923.hasGradientAt_elemEnergy_nodal`,
  `Papers.arxiv_2402_10923.gradient_elemEnergy_nodal`
- `Papers.arxiv_2402_10923.oppEdgeOutwardNormal`,
  `Papers.arxiv_2402_10923.elemNodalForce_eq_half_norm_smul_cauchyStress`,
  `Papers.arxiv_2402_10923.oppEdgePerp_eq_det_smul_inv_transpose`,
  `Papers.arxiv_2402_10923.bubnovGalerkin_residual_eq_inner_elemNodalGradFormula`

## Source correspondence

Section 3.1 (`\label{Energy_d}`, lines 327–337), Section 3.2 (`\label{force}`, lines 340–351),
and Appendix A (lines 585–602) of
`elsarticle-template-harv_hidden.tex` (`arXiv:2402.10923`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_10923

open MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma elasticDeformation_elemDeformationGrad_eq
    (X φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    elasticDeformation (elemDeformationGrad X φ) G = elemElasticDeformation X φ G := by
  rw [elemElasticDeformation_def, elasticDeformation_def, elemDeformationGrad_def]

private lemma toEuclideanLin_comp_apply (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) = Matrix.toEuclideanLin (A * B) x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul]

private lemma toEuclideanLin_smul_apply (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin (c • A) x = c • Matrix.toEuclideanLin A x := by
  ext i; simp [Matrix.toLpLin_apply]

/-! ### 1. Affine $P_1$ Lagrange Interpolation, Uniform Strain, and Triangle Lebesgue Area -/

/-- Affine $P_1$ barycentric (Lagrange) basis coordinate associated with vertex `k` of `X`. -/
def triBaryCoord (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3)
    (Y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (triEdgeMat X 0).det) * ⟪oppEdgePerp X k, Y - X (triVertexMinus k)⟫_ℝ

/-- Definitional formula for `triBaryCoord`. -/
lemma triBaryCoord_def (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3)
    (Y : EuclideanSpace ℝ (Fin 2)) : triBaryCoord X k Y =
      (1 / (triEdgeMat X 0).det) * ⟪oppEdgePerp X k, Y - X (triVertexMinus k)⟫_ℝ := by rfl

/-- Pairing `oppEdgePerp v k` with `v k - v (triVertexMinus k)` yields `(triEdgeMat v 0).det`. -/
theorem inner_oppEdgePerp_vertex_sub_triVertexMinus (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (k : Fin 3) : ⟪oppEdgePerp v k, v k - v (triVertexMinus k)⟫_ℝ = (triEdgeMat v 0).det := by
  rw [← det_triEdgeMat_eq v k, PiLp.inner_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  simp only [oppEdgePerp_apply_zero, oppEdgePerp_apply_one, PiLp.sub_apply,
    triEdgeMat_apply_zero, triEdgeMat_apply_one, RCLike.inner_apply, RCLike.conj_to_real]; ring

/-- Pairing `oppEdgePerp v k` with `v (triVertexMinus k) - v k` yields `-(triEdgeMat v 0).det`. -/
theorem inner_oppEdgePerp_triVertexMinus_sub_vertex (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (k : Fin 3) : ⟪oppEdgePerp v k, v (triVertexMinus k) - v k⟫_ℝ = -(triEdgeMat v 0).det := by
  have hsub : v (triVertexMinus k) - v k = -(v k - v (triVertexMinus k)) := by abel
  rw [hsub, inner_neg_right, inner_oppEdgePerp_vertex_sub_triVertexMinus]

/-- On a nondegenerate triangle, `triBaryCoord X k` takes value `1` at vertex `X k`. -/
@[simp] theorem triBaryCoord_self {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) (k : Fin 3) : triBaryCoord X k (X k) = 1 := by
  rw [triBaryCoord_def, inner_oppEdgePerp_vertex_sub_triVertexMinus]; field_simp [hX]

/-- Kronecker-delta nodal property `triBaryCoord X j (X k) = if j = k then 1 else 0`. -/
theorem triBaryCoord_apply_vertex {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) (j k : Fin 3) :
    triBaryCoord X j (X k) = if j = k then 1 else 0 := by
  rcases eq_or_eq_triVertexMinus_or_eq_triVertexPlus k j with rfl | rfl | rfl
  · simp [triBaryCoord_self hX]
  · simp [triBaryCoord_def, (triVertexMinus_ne_self j).symm]
  · simp [triBaryCoord_def, inner_oppEdgePerp_self_edge, (triVertexPlus_ne_self j).symm]

/-- Partition-of-unity identity $\sum_{k=0}^2 \lambda_k(Y) = 1$ on a nondegenerate triangle. -/
theorem sum_triBaryCoord {X : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hX : (triEdgeMat X 0).det ≠ 0)
    (Y : EuclideanSpace ℝ (Fin 2)) : ∑ k : Fin 3, triBaryCoord X k Y = 1 := by
  have hsum : ∑ k : Fin 3, ⟪oppEdgePerp X k, Y - X (triVertexMinus k)⟫_ℝ =
      (triEdgeMat X 0).det := by
    rw [Fin.sum_univ_three]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
      oppEdgePerp_apply_zero, oppEdgePerp_apply_one, PiLp.sub_apply, Matrix.det_fin_two,
      triEdgeMat_apply_zero, triEdgeMat_apply_one, triVertexMinus_zero, triVertexPlus_zero,
      triVertexMinus_one, triVertexPlus_one, triVertexMinus_two, triVertexPlus_two]; ring
  simp only [triBaryCoord_def, ← Finset.mul_sum, hsum]; field_simp [hX]

/-- Exact affine reproduction $\sum_{k=0}^2 \lambda_k(Y) X^k = Y$ on a nondegenerate triangle. -/
theorem sum_triBaryCoord_smul_self {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) (Y : EuclideanSpace ℝ (Fin 2)) :
    ∑ k : Fin 3, triBaryCoord X k Y • X k = Y := by
  have hcoord (i : Fin 2) :
      (∑ k : Fin 3, ⟪oppEdgePerp X k, Y - X (triVertexMinus k)⟫_ℝ • X k) i =
        (triEdgeMat X 0).det * Y i := by
    revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    · simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
        oppEdgePerp_apply_zero, oppEdgePerp_apply_one, PiLp.sub_apply, Matrix.det_fin_two,
        triEdgeMat_apply_zero, triEdgeMat_apply_one, triVertexMinus_zero, triVertexPlus_zero,
        triVertexMinus_one, triVertexPlus_one, triVertexMinus_two, triVertexPlus_two]; ring
  ext i
  have hpull : (∑ k : Fin 3, triBaryCoord X k Y • X k) i = (1 / (triEdgeMat X 0).det) *
      (∑ k : Fin 3, ⟪oppEdgePerp X k, Y - X (triVertexMinus k)⟫_ℝ • X k) i := by
    simp only [triBaryCoord_def, mul_smul, ← Finset.smul_sum, PiLp.smul_apply, smul_eq_mul]
  rw [hpull, hcoord i]; field_simp [hX]

/-- Affine $P_1$ element motion $\varphi_h(Y) = \mathbf{F}^\alpha (Y - X^0) + \varphi^0$. -/
def elemAffineMotion (X φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (Y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin (elemDeformationGrad X φ) (Y - X 0) + φ 0

/-- Definitional formula for `elemAffineMotion`. -/
lemma elemAffineMotion_def (X φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (Y : EuclideanSpace ℝ (Fin 2)) : elemAffineMotion X φ Y =
      Matrix.toEuclideanLin (elemDeformationGrad X φ) (Y - X 0) + φ 0 := by rfl

/-- Applying `elemDeformationGrad X φ` to `X j - X k` yields `φ j - φ k`. -/
theorem toEuclideanLin_elemDeformationGrad_sub {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (j k : Fin 3) :
    Matrix.toEuclideanLin (elemDeformationGrad X φ) (X j - X k) = φ j - φ k := by
  have hXk : IsUnit (triEdgeMat X k).det := by
    rw [det_triEdgeMat_eq]; exact isUnit_iff_ne_zero.mpr hX
  have hmul : elemDeformationGrad X φ * triEdgeMat X k = triEdgeMat φ k := by
    rw [← elemDeformationGrad_eq_mul_inv hX φ k, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hXk, Matrix.mul_one]
  rcases eq_or_eq_triVertexMinus_or_eq_triVertexPlus j k with rfl | rfl | rfl
  · simp
  · ext i; simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct] using congrFun (congrFun hmul i) 0
  · ext i; simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct] using congrFun (congrFun hmul i) 1

/-- Exact nodal interpolation `elemAffineMotion X φ (X k) = φ k` for nondegenerate `X`. -/
@[simp] theorem elemAffineMotion_vertex {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    elemAffineMotion X φ (X k) = φ k := by
  rw [elemAffineMotion_def, toEuclideanLin_elemDeformationGrad_sub hX φ k 0, sub_add_cancel]

/-- Expansion of `elemAffineMotion X φ` in the affine $P_1$ Lagrange basis `triBaryCoord X`. -/
theorem elemAffineMotion_eq_sum_triBaryCoord {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (Y : EuclideanSpace ℝ (Fin 2)) :
    elemAffineMotion X φ Y = ∑ k : Fin 3, triBaryCoord X k Y • φ k := by
  let L := Matrix.toEuclideanLin (elemDeformationGrad X φ)
  have hY : Y - X 0 = ∑ k : Fin 3, triBaryCoord X k Y • (X k - X 0) := by
    conv_lhs =>
      rw [← sum_triBaryCoord_smul_self hX Y, ← one_smul ℝ (X 0), ← sum_triBaryCoord hX Y]
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  calc elemAffineMotion X φ Y = L (Y - X 0) + (∑ k : Fin 3, triBaryCoord X k Y) • φ 0 := by
        rw [elemAffineMotion_def, sum_triBaryCoord hX Y, one_smul]
    _ = ∑ k : Fin 3, triBaryCoord X k Y • (L (X k - X 0) + φ 0) := by
        rw [hY, map_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_add]
    _ = ∑ k : Fin 3, triBaryCoord X k Y • φ k := Finset.sum_congr rfl fun k _ ↦ by
        rw [← elemAffineMotion_def, elemAffineMotion_vertex hX φ k]

/-- When `φ = X` on a nondegenerate triangle, `elemAffineMotion X X` is the identity map. -/
@[simp] theorem elemAffineMotion_self {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) (Y : EuclideanSpace ℝ (Fin 2)) :
    elemAffineMotion X X Y = Y := by
  rw [elemAffineMotion_eq_sum_triBaryCoord hX X Y, sum_triBaryCoord_smul_self hX Y]

/-- Uniform strain: `Matrix.deformationMatrix (elemAffineMotion X φ) Y` equals
`elemDeformationGrad X φ`. -/
@[simp] theorem deformationMatrix_elemAffineMotion (X φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (Y : EuclideanSpace ℝ (Fin 2)) :
    Matrix.deformationMatrix (elemAffineMotion X φ) Y = elemDeformationGrad X φ := by
  have heq : elemAffineMotion X φ = fun Z ↦ Matrix.toEuclideanLin (elemDeformationGrad X φ) Z +
      (φ 0 - Matrix.toEuclideanLin (elemDeformationGrad X φ) (X 0)) := by
    ext Z i; simp [elemAffineMotion_def, map_sub]; ring
  rw [heq, Matrix.deformationMatrix_affine]

/-- Deformation gradient of `Z ↦ triBaryCoord X k Z • v` as an outer product with
`oppEdgePerp`. -/
theorem deformationMatrix_triBaryCoord_smul (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (k : Fin 3) (v Y : EuclideanSpace ℝ (Fin 2)) :
    Matrix.deformationMatrix (fun Z ↦ triBaryCoord X k Z • v) Y =
      (1 / (triEdgeMat X 0).det) • Matrix.vecMulVec v.ofLp (oppEdgePerp X k).ofLp := by
  let A := (1 / (triEdgeMat X 0).det) • Matrix.vecMulVec v.ofLp (oppEdgePerp X k).ofLp
  have heq : (fun Z ↦ triBaryCoord X k Z • v) = fun Z ↦
      Matrix.toEuclideanLin A Z + (-Matrix.toEuclideanLin A (X (triVertexMinus k))) := by
    ext Z i
    simp only [triBaryCoord_def, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.neg_apply,
      A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.vecMulVec_apply, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
      RCLike.conj_to_real]; ring
  rw [heq, Matrix.deformationMatrix_affine]

/-- Planar triangle domain $\Omega^\alpha = \mathrm{conv}\{v^0, v^1, v^2\}$. -/
def triDomain (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {X 0, X 1, X 2}

/-- Definitional formula for `triDomain`. -/
lemma triDomain_def (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triDomain X = convexHull ℝ {X 0, X 1, X 2} := by rfl

private lemma volume_image_add_left_euclid2 (a : EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) : volume ((fun y ↦ a + y) '' s) = volume s := by
  have h : (fun y ↦ a + y) '' s = (fun y ↦ -a + y) ⁻¹' s := by
    ext y; exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hy ↦ ⟨-a + y, hy, by abel⟩⟩
  rw [h, measure_preimage_add]

private lemma volume_unitSimplex2 :
    volume (convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 (1 : ℝ),
      EuclideanSpace.single 1 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ENNReal.ofReal (1 / 2) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let z0 : EuclideanSpace ℝ (Fin 2) := 0
  set T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({z0, e0, e1} : Set _)
  have hT_eq : T = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} := by
    ext y; refine ⟨fun hy ↦ convexHull_min
      (s := ({z0, e0, e1} : Set (EuclideanSpace ℝ (Fin 2))))
      (t := {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 0 + w 1 ≤ 1})
      (fun w hw ↦ ?_) (fun u hu v hv a b ha hb _ ↦ ?_) hy, ?_⟩
    · rcases (by simpa using hw : w = z0 ∨ w = e0 ∨ w = e1) with rfl | rfl | rfl <;>
        simp [z0, e0, e1]
    · simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2.1, hv.2.1],
        by nlinarith [hu.2.2, hv.2.2]⟩
    · rintro ⟨h0, h1, hsum⟩
      convert (convex_convexHull ℝ ({z0, e0, e1} : Set _)).sum_mem
        (t := (Finset.univ : Finset (Fin 3))) (w := ![1 - y 0 - y 1, y 0, y 1])
        (z := ![z0, e0, e1]) (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith)
        (by simp [Fin.sum_univ_three]; ring)
        (fun i _ ↦ by fin_cases i <;> exact subset_convexHull ℝ _ (by simp)) using 1
      ext i; fin_cases i <;> simp [Fin.sum_univ_three, z0, e0, e1]
  set c : EuclideanSpace ℝ (Fin 2) := e0 + e1
  set T' : Set (EuclideanSpace ℝ (Fin 2)) := (fun y ↦ c - y) '' T
  have hc : c 0 = 1 ∧ c 1 = 1 := by simp [c, e0, e1]
  have hT'_eq : T' = {y : EuclideanSpace ℝ (Fin 2) | y 0 ≤ 1 ∧ y 1 ≤ 1 ∧ 1 ≤ y 0 + y 1} := by
    ext y; simp only [T', mem_image, hT_eq, Set.mem_ofPred_eq]
    refine ⟨fun ⟨w, ⟨h1, h2, h3⟩, hw⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ⟨c - y, ?_, sub_sub_self c y⟩⟩
    · subst hw; simp only [PiLp.sub_apply, hc.1, hc.2]
      exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [PiLp.sub_apply, hc.1, hc.2]; exact ⟨by linarith, by linarith, by linarith⟩
  have hvol_T' : volume T' = volume T := by
    have hmap : T' = (fun y ↦ c + y) ''
        ((-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) '' T) := by
      ext y; exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨-w, ⟨w, hw, by simp⟩, by abel⟩,
        by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, by abel⟩⟩
    have hdet : LinearMap.det
        (-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, map_neg,
        LinearMap.toMatrix_id, Matrix.det_fin_two]; norm_num
    rw [hmap, volume_image_add_left_euclid2, Measure.addHaar_image_linearMap, hdet]; simp
  have hunion : T ∪ T' = WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext y; simp only [mem_union, hT_eq, hT'_eq, Set.mem_ofPred_eq, mem_preimage, mem_univ_pi,
      Fin.forall_fin_two, mem_Icc]
    refine ⟨?_, fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
      (le_total (y 0 + y 1) 1).imp (fun h ↦ ⟨h1, h3, h⟩) (fun h ↦ ⟨h2, h4, h⟩)⟩
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hvol_sq : volume (T ∪ T') = 1 := by
    rw [hunion, (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]
  have hinter_zero : volume (T ∩ T') = 0 := by
    let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj 0).toLinearMap + (EuclideanSpace.proj 1).toLinearMap
    have hker_ne : LinearMap.ker φ ≠ ⊤ := fun htop ↦ by
      have h0 : φ e0 = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top); simp [φ, e0] at h0
    refine measure_mono_null (t := (fun y ↦ e0 + y) '' (LinearMap.ker φ : Set _))
      (fun y hy ↦ ?_) ?_
    · rw [hT_eq] at hy; rcases hy with ⟨hy1, hy2⟩; rw [hT'_eq] at hy2
      refine ⟨y - e0, ?_, by abel⟩; change φ (y - e0) = 0
      have hval : φ (y - e0) = (y 0 - 1) + y 1 := by simp [φ, e0]
      linarith [hy1.2.2, hy2.2.2]
    · rw [volume_image_add_left_euclid2]; exact Measure.addHaar_submodule volume _ hker_ne
  have hT'_meas : MeasurableSet T' := by
    rw [hT'_eq]
    have hc0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      (EuclideanSpace.proj 0).continuous
    have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
      (EuclideanSpace.proj 1).continuous
    simpa only [Set.ofPred_and] using (isClosed_le hc0 continuous_const).measurableSet.inter
      ((isClosed_le hc1 continuous_const).measurableSet.inter
        (isClosed_le continuous_const (hc0.fun_add hc1)).measurableSet)
  have hadd := measure_union_add_inter (μ := volume) T hT'_meas
  rw [hvol_sq, hinter_zero, add_zero, hvol_T', ← two_mul] at hadd
  calc
    volume T = (2 : ENNReal)⁻¹ * (2 * volume T) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = ENNReal.ofReal (1 / 2) := by
      rw [← hadd, mul_one, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num

/-- Exact planar Lebesgue measure $\mathrm{vol}(\mathrm{conv}\{X^0, X^1, X^2\}) =
|\det \mathbf{M}^\alpha| / 2$. -/
theorem volume_triDomain (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    volume (triDomain X) = ENNReal.ofReal (|(triEdgeMat X 0).det| / 2) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin (triEdgeMat X 0)
  have hLe0 : L e0 = X 1 - X 0 := by ext i; simp [L, e0, Matrix.toLpLin_apply]
  have hLe1 : L e1 = X 2 - X 0 := by ext i; simp [L, e1, Matrix.toLpLin_apply]
  have himg_set :
      (fun w ↦ X 0 + w) '' (L '' ({(0 : EuclideanSpace ℝ (Fin 2)), e0, e1} : Set _)) =
        {X 0, X 1, X 2} := by ext w; simp [map_zero, hLe0, hLe1]
  have hconv_eq : triDomain X = (fun w ↦ X 0 + w) ''
      (L '' convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e0, e1} : Set _)) := by
    have htr : (fun w ↦ X 0 + w) =
        (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (X 0)).toAffineMap := by rfl
    rw [triDomain_def, ← himg_set, htr, ← AffineMap.image_convexHull,
      ← LinearMap.image_convexHull]
  have hdet : LinearMap.det L = (triEdgeMat X 0).det := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, LinearMap.toMatrix_apply, Matrix.toLpLin_apply]
  rw [hconv_eq, volume_image_add_left_euclid2, Measure.addHaar_image_linearMap, hdet,
    volume_unitSimplex2, ← ENNReal.ofReal_mul (abs_nonneg _)]; ring_nf

/-- On a counterclockwise triangle `X`, `(volume (triDomain X)).toReal = triSignedArea X`. -/
theorem volume_toReal_triDomain_of_counterclockwise {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : IsCounterclockwiseTri X) : (volume (triDomain X)).toReal = triSignedArea X := by
  rw [volume_triDomain, ENNReal.toReal_ofReal (by positivity),
    abs_of_pos (isCounterclockwiseTri_iff.mp hX), triSignedArea_def]; ring

/-- Continuum-to-discrete uniform-strain element energy identity on `triDomain X`. -/
theorem freeTractionEnergy_triDomain_elemAffineMotion
    (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ) {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : IsCounterclockwiseTri X) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    freeTractionEnergy (triDomain X) W (fun _ ↦ G) (elemAffineMotion X φ) =
      elemEnergy W X G φ := by
  rw [freeTractionEnergy_def]
  simp only [deformationMatrix_elemAffineMotion, elasticDeformation_elemDeformationGrad_eq]
  rw [MeasureTheory.setIntegral_const, Measure.real_def,
    volume_toReal_triDomain_of_counterclockwise hX, smul_eq_mul, elemEnergy_def]; ring

/-! ### 2. Exact Nodal Energy Gradient and Step-by-Step Derivation -/

/-- Affine decomposition of `triEdgeMat` under perturbing vertex `k` from `φ k` to `ψ`. -/
theorem triEdgeMat_update_eq_add (φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (k j : Fin 3) (ψ : EuclideanSpace ℝ (Fin 2)) :
    triEdgeMat (Function.update φ k ψ) j =
      triEdgeMat φ j + triEdgeMat (Function.update 0 k (ψ - φ k)) j := by
  let z0 : Fin 3 → EuclideanSpace ℝ (Fin 2) := 0
  have hup (m : Fin 3) : Function.update φ k ψ m = φ m + Function.update z0 k (ψ - φ k) m := by
    by_cases hmk : m = k <;> simp [z0, hmk]
  ext r c; fin_cases c <;> simp [hup, z0] <;> ring

/-- Affine decomposition of `elemElasticDeformation` under perturbing vertex `k` to `ψ`. -/
theorem elemElasticDeformation_update_eq_add
    (X φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (k : Fin 3) (ψ : EuclideanSpace ℝ (Fin 2)) :
    elemElasticDeformation X (Function.update φ k ψ) G =
      elemElasticDeformation X φ G +
        elemElasticDeformation X (Function.update 0 k (ψ - φ k)) G := by
  rw [elemElasticDeformation_def, elemElasticDeformation_def, elemElasticDeformation_def,
    triEdgeMat_update_eq_add, add_mul, add_mul]

/-- Adjugate/opposing-edge outer-product identity for the nodal edge variation at vertex `k`. -/
theorem triEdgeMat_update_zero_mul_adjugate (φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    triEdgeMat (Function.update 0 k v) k * (triEdgeMat φ k).adjugate =
      Matrix.vecMulVec v.ofLp (oppEdgePerp φ k).ofLp := by
  have hminus : (Function.update (0 : Fin 3 → EuclideanSpace ℝ (Fin 2)) k v)
      (triVertexMinus k) = 0 := by simp [Function.update_of_ne (triVertexMinus_ne_self k)]
  have hplus : (Function.update (0 : Fin 3 → EuclideanSpace ℝ (Fin 2)) k v)
      (triVertexPlus k) = 0 := by simp [Function.update_of_ne (triVertexPlus_ne_self k)]
  ext i j; revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
  · rw [Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, triEdgeMat_apply_zero, triEdgeMat_apply_one,
      hminus, hplus, Function.update_self, PiLp.zero_apply, zero_sub, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecMulVec_apply, oppEdgePerp_apply_zero,
      oppEdgePerp_apply_one]; ring

/-- Determinant-scaled inverse identity on any nondegenerate deformed triangle `φ`. -/
theorem det_smul_triEdgeMat_update_zero_mul_inv {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hφ : (triEdgeMat φ 0).det ≠ 0) (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    (triEdgeMat φ k).det • (triEdgeMat (Function.update 0 k v) k * (triEdgeMat φ k)⁻¹) =
      Matrix.vecMulVec v.ofLp (oppEdgePerp φ k).ofLp := by
  have hdet_k : (triEdgeMat φ k).det ≠ 0 := by rwa [det_triEdgeMat_eq]
  rw [Matrix.inv_def, Ring.inverse_eq_inv, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ hdet_k, one_smul, triEdgeMat_update_zero_mul_adjugate]

/-- Frobenius inner product of `S` against `Matrix.vecMulVec v.ofLp u.ofLp` equals
`⟪Matrix.toEuclideanLin S u, v⟫_ℝ`. -/
theorem frobInner_vecMulVec (S : Matrix (Fin 2) (Fin 2) ℝ)
    (v u : EuclideanSpace ℝ (Fin 2)) :
    Matrix.frobInner S (Matrix.vecMulVec v.ofLp u.ofLp) = ⟪Matrix.toEuclideanLin S u, v⟫_ℝ := by
  rw [Matrix.frobInner_fin_two, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real]; ring

private lemma frobInner_mul_right_fin_two (A H B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.frobInner A (H * B) = Matrix.frobInner (A * Bᵀ) H := by
  rw [Matrix.frobInner_def, Matrix.frobInner_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Complete chain of Frobenius inner-product identities reducing the directional variation of
`elemEnergy` at node `k` in direction `v` to `⟪elemNodalGradFormula W X G φ k, v⟫_ℝ`. -/
theorem appendixA_nodal_grad_chain (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    {X : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hX : (triEdgeMat X 0).det ≠ 0)
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hφ : (triEdgeMat φ 0).det ≠ 0)
    (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    let Fe := elemElasticDeformation X φ G
    let dm := triEdgeMat (Function.update 0 k v) k
    let m := triEdgeMat φ k
    let s1 := growthJacobian G *
      Matrix.frobInner (matrixGrad W Fe) (elemElasticDeformation X (Function.update 0 k v) G) *
      triSignedArea X
    let s2 := growthJacobian G *
      Matrix.frobInner (matrixGrad W Fe) (dm * (triEdgeMat X k)⁻¹ * G⁻¹) * triSignedArea X
    let s3 := growthJacobian G *
      Matrix.frobInner (matrixGrad W Fe * Feᵀ) (dm * m⁻¹) * triSignedArea X
    let s4 := Matrix.frobInner ((growthJacobian G * Fe.det * triSignedArea X) • cauchyStress W Fe)
      (dm * m⁻¹)
    let s5 := Matrix.frobInner (triSignedArea φ • cauchyStress W Fe) (dm * m⁻¹)
    let s6 := (1 / 2) * Matrix.frobInner (cauchyStress W Fe) (m.det • (dm * m⁻¹))
    s1 = s2 ∧ s2 = s3 ∧ s3 = s4 ∧ s4 = s5 ∧ s5 = s6 ∧
      s6 = ⟪elemNodalGradFormula W X G φ k, v⟫_ℝ := by
  intro Fe dm m s1 s2 s3 s4 s5 s6
  have hmk : IsUnit m.det := by
    change IsUnit (triEdgeMat φ k).det; rw [det_triEdgeMat_eq]; exact isUnit_iff_ne_zero.mpr hφ
  have hFe_eq : Fe = m * (triEdgeMat X k)⁻¹ * G⁻¹ := by
    change elemElasticDeformation X φ G = _
    rw [elemElasticDeformation_def, ← elemDeformationGrad_def,
      ← elemDeformationGrad_eq_mul_inv hX φ k]
  have hdFe_eq : elemElasticDeformation X (Function.update 0 k v) G =
      dm * (triEdgeMat X k)⁻¹ * G⁻¹ := by
    rw [elemElasticDeformation_def, ← elemDeformationGrad_def,
      ← elemDeformationGrad_eq_mul_inv hX (Function.update 0 k v) k]
  have hm_factor : dm * (triEdgeMat X k)⁻¹ * G⁻¹ = (dm * m⁻¹) * Fe := by
    calc dm * (triEdgeMat X k)⁻¹ * G⁻¹ = dm * ((m⁻¹ * m) * (triEdgeMat X k)⁻¹ * G⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hmk, Matrix.one_mul, Matrix.mul_assoc]
      _ = (dm * m⁻¹) * Fe := by rw [hFe_eq]; simp only [Matrix.mul_assoc]
  have hJg_ne : growthJacobian G ≠ 0 := by rwa [growthJacobian_def]
  have hFe_det_ne : Fe.det ≠ 0 := by
    change (elemElasticDeformation X φ G).det ≠ 0
    rw [det_elemElasticDeformation hX hG φ]; exact div_ne_zero hφ (mul_ne_zero hJg_ne hX)
  have hcauchy : matrixGrad W Fe * Feᵀ = Fe.det • cauchyStress W Fe := by
    rw [cauchyStress_def, smul_inv_smul₀ hFe_det_ne]
  have hA0_ne : triSignedArea X ≠ 0 := by
    rw [triSignedArea_def]; exact mul_ne_zero (by norm_num) hX
  have harea : growthJacobian G * Fe.det * triSignedArea X = triSignedArea φ :=
    ((div_eq_iff hA0_ne).mp (triSignedArea_div_eq_growthJacobian_mul_det hX hG φ)).symm
  refine ⟨by dsimp [s1, s2]; rw [hdFe_eq],
    by dsimp [s2, s3]; rw [hm_factor, frobInner_mul_right_fin_two], ?_,
    by dsimp [s4, s5]; rw [harea], ?_, ?_⟩
  · dsimp [s3, s4]; rw [hcauchy, Matrix.frobInner_smul_left, Matrix.frobInner_smul_left]; ring
  · dsimp [s5, s6]
    rw [triSignedArea_eq_half_det φ k, Matrix.frobInner_smul_left, Matrix.frobInner_smul_right]
    ring
  · dsimp [s6]; rw [det_smul_triEdgeMat_update_zero_mul_inv hφ k v, frobInner_vecMulVec,
      elemNodalGradFormula_def, inner_smul_left, RCLike.conj_to_real]

private def nodalElasticDeformationCLM (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  let z0 : Fin 3 → EuclideanSpace ℝ (Fin 2) := 0
  LinearMap.mkContinuous
    { toFun := fun v ↦ elemElasticDeformation X (Function.update z0 k v) G
      map_add' := fun v₁ v₂ ↦ by
        have hup (j : Fin 3) : Function.update z0 k (v₁ + v₂) j =
            Function.update z0 k v₁ j + Function.update z0 k v₂ j := by
          by_cases hjk : j = k <;> simp [z0, hjk]
        have htri : triEdgeMat (Function.update z0 k (v₁ + v₂)) 0 =
            triEdgeMat (Function.update z0 k v₁) 0 + triEdgeMat (Function.update z0 k v₂) 0 := by
          ext r c; fin_cases c <;> simp [hup] <;> ring
        rw [elemElasticDeformation_def, elemElasticDeformation_def, elemElasticDeformation_def,
          htri, add_mul, add_mul]
      map_smul' := fun c v ↦ by
        have hup (j : Fin 3) : Function.update z0 k (c • v) j = c • Function.update z0 k v j := by
          by_cases hjk : j = k <;> simp [z0, hjk]
        have htri : triEdgeMat (Function.update z0 k (c • v)) 0 =
            c • triEdgeMat (Function.update z0 k v) 0 := by
          ext r s; fin_cases s <;> simp [hup, mul_sub]
        simp only [RingHom.id_apply, elemElasticDeformation_def, htri, smul_mul_assoc] }
    (2 * ‖(triEdgeMat X 0)⁻¹ * G⁻¹‖)
    fun v ↦ by
      have htri_norm : ‖triEdgeMat (Function.update z0 k v) 0‖ ≤ 2 * ‖v‖ := by
        have hsq : ‖triEdgeMat (Function.update z0 k v) 0‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
          rw [← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_self_fin_two,
            EuclideanSpace.norm_eq]
          fin_cases k <;>
          · dsimp; simp [z0, Fin.sum_univ_two, mul_pow,
              Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
            nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        exact le_of_sq_le_sq hsq (by positivity)
      change ‖elemElasticDeformation X (Function.update z0 k v) G‖ ≤ _
      rw [elemElasticDeformation_def, Matrix.mul_assoc]
      exact (Matrix.frobenius_norm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right htri_norm (norm_nonneg _)).trans_eq (by ring))

@[simp] private lemma nodalElasticDeformationCLM_apply
    (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    nodalElasticDeformationCLM X G k v = elemElasticDeformation X (Function.update 0 k v) G := by
  rfl

/-- Exact Fréchet derivative of `elemEnergy W X G` with respect to nodal position `φ k`. -/
theorem hasFDerivAt_elemEnergy_nodal {W : Matrix (Fin 2) (Fin 2) ℝ → ℝ}
    {X : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hX : (triEdgeMat X 0).det ≠ 0)
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hφ : (triEdgeMat φ 0).det ≠ 0)
    (k : Fin 3) (hW : DifferentiableAt ℝ W (elemElasticDeformation X φ G)) :
    HasFDerivAt (fun ψ : EuclideanSpace ℝ (Fin 2) ↦ elemEnergy W X G (Function.update φ k ψ))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (elemNodalGradFormula W X G φ k))
      (φ k) := by
  let L := nodalElasticDeformationCLM X G k
  have haff : HasFDerivAt
      (fun ψ : EuclideanSpace ℝ (Fin 2) ↦ elemElasticDeformation X (Function.update φ k ψ) G)
      L (φ k) := by
    have heq : (fun ψ ↦ elemElasticDeformation X (Function.update φ k ψ) G) =
        fun ψ ↦ elemElasticDeformation X φ G + (L ψ - L (φ k)) := by
      ext ψ r c; rw [elemElasticDeformation_update_eq_add,
        ← nodalElasticDeformationCLM_apply X G k (ψ - φ k), map_sub]
    rw [heq]; exact ((L.hasFDerivAt (x := φ k)).sub_const (L (φ k))).const_add _
  have hW' : DifferentiableAt ℝ W (elemElasticDeformation X (Function.update φ k (φ k)) G) := by
    rwa [Function.update_eq_self]
  have hW_comp : HasFDerivAt
      (fun ψ ↦ W (elemElasticDeformation X (Function.update φ k ψ) G))
      ((frobInnerSL (matrixGrad W (elemElasticDeformation X φ G))).comp L) (φ k) := by
    have hc := (hasFDerivAt_matrixGrad hW').comp (φ k) haff
    rw [Function.update_eq_self] at hc; exact hc
  simp only [elemEnergy_def]
  have hE : HasFDerivAt
      (fun ψ ↦ growthJacobian G * W (elemElasticDeformation X (Function.update φ k ψ) G) *
        triSignedArea X)
      (triSignedArea X • (growthJacobian G •
        ((frobInnerSL (matrixGrad W (elemElasticDeformation X φ G))).comp L))) (φ k) := by
    simpa [mul_comm (triSignedArea X), smul_eq_mul] using
      (hW_comp.const_mul (growthJacobian G)).mul_const (triSignedArea X)
  refine hE.congr_fderiv ?_; ext v
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := appendixA_nodal_grad_chain W hX hG hφ k v
  have hchain := (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, frobInnerSL_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, L, nodalElasticDeformationCLM_apply]; linarith [hchain]

/-- Exact Riemannian gradient of `elemEnergy W X G` with respect to nodal position `φ k`. -/
theorem hasGradientAt_elemEnergy_nodal {W : Matrix (Fin 2) (Fin 2) ℝ → ℝ}
    {X : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hX : (triEdgeMat X 0).det ≠ 0)
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hφ : (triEdgeMat φ 0).det ≠ 0)
    (k : Fin 3) (hW : DifferentiableAt ℝ W (elemElasticDeformation X φ G)) :
    HasGradientAt (fun ψ : EuclideanSpace ℝ (Fin 2) ↦ elemEnergy W X G (Function.update φ k ψ))
      (elemNodalGradFormula W X G φ k) (φ k) := by
  exact hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_elemEnergy_nodal hX hG hφ k hW)

/-- Closed-form evaluation of `gradient` of `elemEnergy W X G` with respect to `φ k`. -/
theorem gradient_elemEnergy_nodal {W : Matrix (Fin 2) (Fin 2) ℝ → ℝ}
    {X : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hX : (triEdgeMat X 0).det ≠ 0)
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hφ : (triEdgeMat φ 0).det ≠ 0)
    (k : Fin 3) (hW : DifferentiableAt ℝ W (elemElasticDeformation X φ G)) :
    gradient (fun ψ : EuclideanSpace ℝ (Fin 2) ↦ elemEnergy W X G (Function.update φ k ψ))
      (φ k) = elemNodalGradFormula W X G φ k := by
  exact (hasGradientAt_elemEnergy_nodal hX hG hφ k hW).gradient

/-- Translational invariance: the three nodal energy gradients on any element sum to `0`. -/
@[simp] theorem sum_elemNodalGradFormula (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    ∑ k : Fin 3, elemNodalGradFormula W X G φ k = 0 := by
  simp only [elemNodalGradFormula_def, ← Finset.smul_sum, ← map_sum, sum_oppEdgePerp, map_zero,
    smul_zero]

/-- Mechanical self-equilibration: the three nodal forces on any element sum to `0`. -/
@[simp] theorem sum_elemNodalForce (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    ∑ k : Fin 3, elemNodalForce W X G φ k = 0 := by
  simp [elemNodalForce_def, Finset.sum_neg_distrib]

/-! ### 3. Outward Unit Normal Traction and Bubnov–Galerkin $P_1$ Residual Equivalence -/

/-- Outward unit normal $\mathbf{n} = -\varphi^{k\perp,\alpha} / \|\varphi^{k\perp,\alpha}\|$
along the edge opposing vertex `k` of a counterclockwise planar triangle `φ`. -/
def oppEdgeOutwardNormal (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 2) := -(‖oppEdgePerp φ k‖⁻¹ • oppEdgePerp φ k)

/-- Definitional formula for `oppEdgeOutwardNormal`. -/
lemma oppEdgeOutwardNormal_def (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    oppEdgeOutwardNormal φ k = -(‖oppEdgePerp φ k‖⁻¹ • oppEdgePerp φ k) := by rfl

/-- On any nondegenerate triangle, every opposing-edge orthogonal vector `oppEdgePerp φ k` is
nonzero. -/
theorem oppEdgePerp_ne_zero {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hφ : (triEdgeMat φ 0).det ≠ 0) (k : Fin 3) : oppEdgePerp φ k ≠ 0 := by
  intro hzero; apply hφ
  rw [← inner_oppEdgePerp_vertex_sub_triVertexMinus φ k, hzero, inner_zero_left]

/-- On any strictly counterclockwise triangle, `oppEdgePerp φ k ≠ 0`. -/
theorem IsCounterclockwiseTri.oppEdgePerp_ne_zero {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsCounterclockwiseTri φ) (k : Fin 3) : oppEdgePerp φ k ≠ 0 := by
  exact Papers.arxiv_2402_10923.oppEdgePerp_ne_zero (isCounterclockwiseTri_iff.mp hφ).ne' k

/-- Unit norm `‖oppEdgeOutwardNormal φ k‖ = 1` on any nondegenerate triangle `φ`. -/
@[simp] theorem norm_oppEdgeOutwardNormal {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hφ : (triEdgeMat φ 0).det ≠ 0) (k : Fin 3) : ‖oppEdgeOutwardNormal φ k‖ = 1 := by
  have hne : ‖oppEdgePerp φ k‖ ≠ 0 := norm_ne_zero_iff.mpr (oppEdgePerp_ne_zero hφ k)
  rw [oppEdgeOutwardNormal_def, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne]

/-- Unit norm `‖oppEdgeOutwardNormal φ k‖ = 1` on any counterclockwise triangle `φ`. -/
theorem IsCounterclockwiseTri.norm_oppEdgeOutwardNormal {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsCounterclockwiseTri φ) (k : Fin 3) : ‖oppEdgeOutwardNormal φ k‖ = 1 := by
  exact Papers.arxiv_2402_10923.norm_oppEdgeOutwardNormal
    (isCounterclockwiseTri_iff.mp hφ).ne' k

/-- Orthogonality of `oppEdgeOutwardNormal φ k` to the opposing edge vector. -/
@[simp] theorem inner_oppEdgeOutwardNormal_self_edge (φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (k : Fin 3) :
    ⟪oppEdgeOutwardNormal φ k, φ (triVertexPlus k) - φ (triVertexMinus k)⟫_ℝ = 0 := by
  rw [oppEdgeOutwardNormal_def, inner_neg_left, inner_smul_left,
    inner_oppEdgePerp_self_edge, mul_zero, neg_zero]

/-- Strict outward orientation of `oppEdgeOutwardNormal φ k` on a counterclockwise triangle. -/
theorem IsCounterclockwiseTri.inner_oppEdgeOutwardNormal_pos
    {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hφ : IsCounterclockwiseTri φ) (k : Fin 3) :
    0 < ⟪oppEdgeOutwardNormal φ k, φ (triVertexMinus k) - φ k⟫_ℝ := by
  have hdet : 0 < (triEdgeMat φ 0).det := isCounterclockwiseTri_iff.mp hφ
  have hnorm : 0 < ‖oppEdgePerp φ k‖ := norm_pos_iff.mpr (hφ.oppEdgePerp_ne_zero k)
  rw [oppEdgeOutwardNormal_def, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
    inner_oppEdgePerp_triVertexMinus_sub_vertex, mul_neg, neg_neg]
  exact mul_pos (inv_pos.mpr hnorm) hdet

/-- Half-edge Cauchy traction representation of the nodal mechanical force whenever
`(triEdgeMat φ 0).det ≠ 0`. -/
theorem elemNodalForce_eq_half_norm_smul_cauchyStress (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hφ : (triEdgeMat φ 0).det ≠ 0) (k : Fin 3) :
    elemNodalForce W X G φ k = ((1 / 2) * ‖oppEdgePerp φ k‖) •
      Matrix.toEuclideanLin (cauchyStress W (elemElasticDeformation X φ G))
        (oppEdgeOutwardNormal φ k) := by
  have hne : ‖oppEdgePerp φ k‖ ≠ 0 := norm_ne_zero_iff.mpr (oppEdgePerp_ne_zero hφ k)
  rw [oppEdgeOutwardNormal_def, map_neg, map_smul, smul_neg, smul_smul, mul_assoc,
    mul_inv_cancel₀ hne, mul_one, elemNodalForce_def, elemNodalGradFormula_def]

/-- Counterclockwise specialization of `elemNodalForce_eq_half_norm_smul_cauchyStress`. -/
theorem IsCounterclockwiseTri.elemNodalForce_eq_half_norm_smul_cauchyStress
    (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ) (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsCounterclockwiseTri φ) (k : Fin 3) :
    elemNodalForce W X G φ k = ((1 / 2) * ‖oppEdgePerp φ k‖) •
      Matrix.toEuclideanLin (cauchyStress W (elemElasticDeformation X φ G))
        (oppEdgeOutwardNormal φ k) := by
  exact Papers.arxiv_2402_10923.elemNodalForce_eq_half_norm_smul_cauchyStress W X G
    (isCounterclockwiseTri_iff.mp hφ).ne' k

/-- Discrete Nanson edge-normal transport on a planar triangle: `oppEdgePerp φ k` equals
$(\det \mathbf{F}^\alpha) (\mathbf{F}^\alpha)^{-\mathsf{T}}$ applied to `oppEdgePerp X k`. -/
theorem oppEdgePerp_eq_det_smul_inv_transpose {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hφ : (triEdgeMat φ 0).det ≠ 0) (k : Fin 3) :
    oppEdgePerp φ k = (elemDeformationGrad X φ).det •
      Matrix.toEuclideanLin (elemDeformationGrad X φ)⁻¹ᵀ (oppEdgePerp X k) := by
  set F := elemDeformationGrad X φ with hF_def
  have hF_det : F.det ≠ 0 := by
    rw [hF_def, elemDeformationGrad_def, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]; exact mul_ne_zero hφ (inv_ne_zero hX)
  have hedge : φ (triVertexPlus k) - φ (triVertexMinus k) =
      Matrix.toEuclideanLin F (X (triVertexPlus k) - X (triVertexMinus k)) := by
    rw [hF_def, toEuclideanLin_elemDeformationGrad_sub hX φ (triVertexPlus k) (triVertexMinus k)]
  have hJ : Matrix.rotQuarterFinTwo * F = F.adjugateᵀ * Matrix.rotQuarterFinTwo := by
    calc Matrix.rotQuarterFinTwo * F =
          (Matrix.rotQuarterFinTwo * F * Matrix.rotQuarterFinTwoᵀ) * Matrix.rotQuarterFinTwo := by
            rw [Matrix.mul_assoc, Matrix.rotQuarterFinTwo_transpose_mul_self, Matrix.mul_one]
      _ = F.adjugateᵀ * Matrix.rotQuarterFinTwo := by
            rw [← Matrix.cofactorFinTwo_eq_rotQuarterFinTwo_conj,
              Matrix.cofactorFinTwo_eq_transpose_adjugate]
  have hadj : F.adjugateᵀ = F.det • F⁻¹ᵀ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.transpose_smul, smul_smul,
      mul_inv_cancel₀ hF_det, one_smul]
  rw [oppEdgePerp_def, hedge, toEuclideanLin_comp_apply, hJ, hadj, Matrix.smul_mul,
    toEuclideanLin_smul_apply, ← toEuclideanLin_comp_apply, ← oppEdgePerp_def]

/-- Exact Bubnov–Galerkin $P_1$ weak residual equivalence on `triDomain X`: integrating the
first Piola–Kirchhoff stress against `Matrix.deformationMatrix` of `Z ↦ triBaryCoord X k Z • v`
equals `⟪elemNodalGradFormula W X G φ k, v⟫_ℝ`. -/
theorem bubnovGalerkin_residual_eq_inner_elemNodalGradFormula
    (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ) {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : IsCounterclockwiseTri X) {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hφ : (triEdgeMat φ 0).det ≠ 0)
    (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    (∫ Y in triDomain X,
        Matrix.frobInner (firstPiolaKirchhoff W (elemElasticDeformation X φ G) G)
          (Matrix.deformationMatrix (fun Z ↦ triBaryCoord X k Z • v) Y)) =
      ⟪elemNodalGradFormula W X G φ k, v⟫_ℝ := by
  set F := elemDeformationGrad X φ with hF_def
  have hX_det : (triEdgeMat X 0).det ≠ 0 := (isCounterclockwiseTri_iff.mp hX).ne'
  have hF_det : F.det ≠ 0 := by
    rw [hF_def, elemDeformationGrad_def, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]; exact mul_ne_zero hφ (inv_ne_zero hX_det)
  have hFe_eq : elemElasticDeformation X φ G = elasticDeformation F G := by
    rw [hF_def, elasticDeformation_elemDeformationGrad_eq]
  have hFe_det : (elasticDeformation F G).det ≠ 0 := by
    rw [← hFe_eq, det_elemElasticDeformation hX_det hG φ]
    have hJg : growthJacobian G ≠ 0 := by rwa [growthJacobian_def]
    exact div_ne_zero hφ (mul_ne_zero hJg hX_det)
  have hFF : Fᵀ * F⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF_det),
      Matrix.transpose_one]
  have hnanson : oppEdgePerp X k = F.det⁻¹ • Matrix.toEuclideanLin Fᵀ (oppEdgePerp φ k) := by
    have h1 := oppEdgePerp_eq_det_smul_inv_transpose hX_det hφ k; rw [← hF_def] at h1
    have h2 : Matrix.toEuclideanLin Fᵀ (oppEdgePerp φ k) = F.det • oppEdgePerp X k := by
      rw [h1, map_smul, toEuclideanLin_comp_apply, hFF, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [h2, smul_smul, inv_mul_cancel₀ hF_det, one_smul]
  have houter : Matrix.vecMulVec v.ofLp (oppEdgePerp X k).ofLp =
      F.det⁻¹ • (Matrix.vecMulVec v.ofLp (oppEdgePerp φ k).ofLp * F) := by
    rw [hnanson]; ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply]; ring
  simp only [deformationMatrix_triBaryCoord_smul, hFe_eq]
  rw [MeasureTheory.setIntegral_const, Measure.real_def,
    volume_toReal_triDomain_of_counterclockwise hX, smul_eq_mul, Matrix.frobInner_smul_right,
    triSignedArea_def]
  have hcancel : (1 / 2) * (triEdgeMat X 0).det *
      ((1 / (triEdgeMat X 0).det) *
        Matrix.frobInner (firstPiolaKirchhoff W (elasticDeformation F G) G)
          (Matrix.vecMulVec v.ofLp (oppEdgePerp X k).ofLp)) =
      (1 / 2) * Matrix.frobInner (firstPiolaKirchhoff W (elasticDeformation F G) G)
        (Matrix.vecMulVec v.ofLp (oppEdgePerp X k).ofLp) := by field_simp [hX_det]
  rw [hcancel, houter, Matrix.frobInner_smul_right, frobInner_mul_right_fin_two,
    ← Matrix.frobInner_smul_left, ← piolaTransform_def,
    piolaTransform_firstPiolaKirchhoff W hG hFe_det, frobInner_vecMulVec,
    elemNodalGradFormula_def, hFe_eq, inner_smul_left, RCLike.conj_to_real]

end Papers.arxiv_2402_10923
