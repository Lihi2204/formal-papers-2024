module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salah Eddargani, Carla Manni, Hendrik
   Speleers, "Quadrature rules for splines of high smoothness on uniformly refined triangles",
   arXiv:2412.06678, https://arxiv.org/abs/2412.06678, DOI: https://doi.org/10.1090/mcom/4058.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06678.Defs

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Clough--Tocher and Uniform Powell--Sabin Splits, Median Coordinates, and Spline Lifting

This module formalizes the geometric splits $\Delta_{\mathrm{CT}}$ and $\Delta_{\mathrm{PS}}$ from
Section 2.3 (`\label{sec:prelim}`, lines 415--479) of Eddargani, Manni, and Speleers
(`arXiv:2412.06678`), together with their associated spline spaces, $\mathfrak{S}_3$ symmetry
actions, conformal integral decompositions, and median-line smoothing cofactor bridges:

1. **Edge midpoints, median affine functionals, and median polynomial coordinates**:
   `edgeMidpoint`, `medianLine`, and `medianAlgEquiv` (the degree-preserving algebra
   automorphism of `MvPolynomial (Fin 2) ℝ` sending the three concurrent median forms
   $\alpha_1 - \alpha_2, \alpha_2 - \alpha_0, \alpha_0 - \alpha_1$ to $X_0, X_1, -(X_0 + X_1)$).
2. **Clough--Tocher 3-split $\Delta_{\mathrm{CT}}$ and $\mathbb{S}^\rho_d(\Delta_{\mathrm{CT}})$**:
   `cloughTocherSplit`, micro-triangle area $|T| / 3$, barycentric sign-chamber descriptions of
   closed and open micro-triangles, `triDomain_cloughTocherSplit`, pairwise shared interior
   segments, `isConformalTriangulation_cloughTocherSplit`, `ctSplineSpace`, and `ctSplineFunSet`.
3. **Uniform Powell--Sabin 6-split $\Delta_{\mathrm{PS}}$ and
   $\mathbb{S}^\rho_d(\Delta_{\mathrm{PS}})$**:
   `powellSabinSplit`, micro-triangle area $|T| / 6$, barycentric chamber descriptions of all six
   closed and open micro-triangles, `triDomain_powellSabinSplit`, pairwise intersections (six
   interior median rays and `{type0Point T}`), `isConformalTriangulation_powellSabinSplit`,
   `psSplineSpace`, and `psSplineFunSet`.
4. **Conformal integral decomposition, $\mathfrak{S}_3$ invariance, and split-line cofactor
   divisibility**:
   `openSimplex_ae_eq_closedSimplex`, `setIntegral_conformal_sum`,
   `setIntegral_congr_on_openSimplex`, `permOnTriangle_mem_ctSplineSpace`,
   `permOnTriangle_mem_psSplineSpace`, and `dvd_pow_of_normAreaSpline_across_line`.

## Main declarations

- `Papers.arxiv_2412_06678.edgeMidpoint`, `Papers.arxiv_2412_06678.medianLine`,
  `Papers.arxiv_2412_06678.medianAlgEquiv`.
- `Papers.arxiv_2412_06678.cloughTocherSplit`,
  `Papers.arxiv_2412_06678.isConformalTriangulation_cloughTocherSplit`,
  `Papers.arxiv_2412_06678.ctSplineSpace`, `Papers.arxiv_2412_06678.ctSplineFunSet`.
- `Papers.arxiv_2412_06678.powellSabinSplit`,
  `Papers.arxiv_2412_06678.isConformalTriangulation_powellSabinSplit`,
  `Papers.arxiv_2412_06678.psSplineSpace`, `Papers.arxiv_2412_06678.psSplineFunSet`.
- `Papers.arxiv_2412_06678.setIntegral_conformal_sum`,
  `Papers.arxiv_2412_06678.setIntegral_congr_on_openSimplex`,
  `Papers.arxiv_2412_06678.dvd_pow_of_normAreaSpline_across_line`.

## Source correspondence

- `EMS_MCOM_final.tex`, Section 2.3 (lines 415--479), Section 3
  (line 482), and Section 4 (line 650).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06678

open Finset MeasureTheory Set WithLp
open scoped Topology

/-! ### 1. Planar Triangle Constructor, Edge Midpoints, and Median Coordinates -/

section MedianCoordinates

/-- Three planar points with non-zero signed area are affinely independent over `ℝ`. -/
theorem affineIndependent_of_signedArea_ne_zero {u v w : EuclideanSpace ℝ (Fin 2)}
    (h : SimplexSpline.signedArea u v w ≠ 0) :
    AffineIndependent ℝ ![u, v, w] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![u, v, w] (0 : Fin 3),
    Fintype.linearIndependent_iff]
  intro c hc
  let i₁ : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩
  let i₂ : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
  have hsum : ∑ i : {j : Fin 3 // j ≠ 0}, c i • (![u, v, w] i.1 -ᵥ ![u, v, w] 0) =
      c i₁ • (v - u) + c i₂ • (w - u) := by
    rw [Finset.sum_eq_add i₁ i₂ (by decide)]
    · rfl
    · rintro ⟨j, hj⟩ _ ⟨h₁, h₂⟩
      exfalso; fin_cases j
      · exact hj rfl
      · exact h₁ rfl
      · exact h₂ rfl
    · simp
    · simp
  rw [hsum] at hc
  have hc0 : c i₁ * (v 0 - u 0) + c i₂ * (w 0 - u 0) = 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hc
  have hc1 : c i₁ * (v 1 - u 1) + c i₂ * (w 1 - u 1) = 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc
  have hdet : (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) ≠ 0 := by
    intro h0; apply h; rw [SimplexSpline.signedArea_def, h0, zero_div]
  have hci1 : c i₁ = 0 := by
    have hmul : c i₁ * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
      linear_combination (w 1 - u 1) * hc0 - (w 0 - u 0) * hc1
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  have hci2 : c i₂ = 0 := by
    have hmul : c i₂ * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
      linear_combination -(v 1 - u 1) * hc0 + (v 0 - u 0) * hc1
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  rintro ⟨j, hj⟩
  fin_cases j
  · exact absurd rfl hj
  · exact hci1
  · exact hci2

/-- Construct a planar `Affine.Triangle` from vertices `u, v, w` with `signedArea u v w ≠ 0`. -/
noncomputable def mkTriangleOfSignedArea (u v w : EuclideanSpace ℝ (Fin 2))
    (h : SimplexSpline.signedArea u v w ≠ 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![u, v, w], affineIndependent_of_signedArea_ne_zero h⟩

@[simp]
theorem mkTriangleOfSignedArea_points_zero (u v w : EuclideanSpace ℝ (Fin 2))
    (h : SimplexSpline.signedArea u v w ≠ 0) :
    (mkTriangleOfSignedArea u v w h).points 0 = u := by rfl

@[simp]
theorem mkTriangleOfSignedArea_points_one (u v w : EuclideanSpace ℝ (Fin 2))
    (h : SimplexSpline.signedArea u v w ≠ 0) :
    (mkTriangleOfSignedArea u v w h).points 1 = v := by rfl

@[simp]
theorem mkTriangleOfSignedArea_points_two (u v w : EuclideanSpace ℝ (Fin 2))
    (h : SimplexSpline.signedArea u v w ≠ 0) :
    (mkTriangleOfSignedArea u v w h).points 2 = w := by rfl

/-- Midpoint $\frac{1}{2}(p_i + p_{i+1})$ of the $i$-th edge of `T` (`0 ↦ p_{1,2}`, `1 ↦ p_{2,3}`,
`2 ↦ p_{3,1}`). -/
noncomputable def edgeMidpoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • T.points i + (1 / 2 : ℝ) • T.points (i + 1)

theorem edgeMidpoint_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    edgeMidpoint T i = (1 / 2 : ℝ) • T.points i + (1 / 2 : ℝ) • T.points (i + 1) := by rfl

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Barycentric coordinates of `edgeMidpoint T i`. -/
@[simp]
theorem baryCoord_edgeMidpoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (j i : Fin 3) :
    baryCoord T j (edgeMidpoint T i) =
      if j = i ∨ j = i + 1 then (1 / 2 : ℝ) else 0 := by
  have ht {P : Prop} [Decidable P] (h : P) : (if P then (1 / 2 : ℝ) else 0) = 1 / 2 :=
    ite_eq_left_of_eq_true _ _ (eq_true h)
  have hf {P : Prop} [Decidable P] (h : ¬ P) : (if P then (1 / 2 : ℝ) else 0) = 0 :=
    ite_eq_right_of_eq_false _ _ (eq_false h)
  have hpt : edgeMidpoint T i = Quadrature.triPoint T
      (fun k ↦ if k = i ∨ k = i + 1 then (1 / 2 : ℝ) else 0) := by
    rw [edgeMidpoint_def, Quadrature.triPoint_def, Fin.sum_univ_three]
    fin_cases i <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
    · rw [ht (by decide), ht (by decide), hf (by decide)]; module
    · rw [hf (by decide), ht (by decide), ht (by decide)]; module
    · rw [ht (by decide), hf (by decide), ht (by decide)]; module
  have hsum : ∑ k : Fin 3, (if k = i ∨ k = i + 1 then (1 / 2 : ℝ) else 0) = 1 := by
    fin_cases i <;> norm_num [Fin.sum_univ_three]
  rw [hpt, baryCoord_triPoint T hsum j]

/-- Every edge midpoint of `T` belongs to `T.closedSimplex`. -/
theorem edgeMidpoint_mem_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : edgeMidpoint T i ∈ T.closedSimplex := by
  rw [mem_closedSimplex_iff_baryCoord_nonneg]
  intro j; rw [baryCoord_edgeMidpoint]; split_ifs <;> norm_num

/-- Median affine functional $\ell_i \colon \mathbb{R}^2 \to \mathbb{R}$ vanishing along the median
from vertex `T.points i` through `Quadrature.type0Point T` to `edgeMidpoint T (i + 1)`:
`ℓ_0 = α_1 - α_2`, `ℓ_1 = α_2 - α_0`, `ℓ_2 = α_0 - α_1`. -/
noncomputable def medianLine (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  baryCoord T (i + 1) - baryCoord T (i + 2)

theorem medianLine_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    medianLine T i = baryCoord T (i + 1) - baryCoord T (i + 2) := by rfl

@[simp]
theorem medianLine_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    medianLine T i x = baryCoord T (i + 1) x - baryCoord T (i + 2) x := by
  rw [medianLine_def]; rfl

/-- All three median affine functionals vanish at the barycenter `Quadrature.type0Point T`. -/
theorem medianLine_type0Point (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    medianLine T i (Quadrature.type0Point T) = 0 := by
  simp [medianLine_apply]

/-- `medianLine T i` vanishes at vertex `T.points i`. -/
theorem medianLine_point_self (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    medianLine T i (T.points i) = 0 := by
  fin_cases i <;> simp [medianLine_apply]

/-- `medianLine T i` vanishes at the opposite edge midpoint `edgeMidpoint T (i + 1)`. -/
theorem medianLine_edgeMidpoint_opp (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    medianLine T i (edgeMidpoint T (i + 1)) = 0 := by
  fin_cases i <;> simp [medianLine_apply]

/-- Cyclic syzygy of the three median affine functionals: $\ell_0 + \ell_1 + \ell_2 = 0$. -/
theorem sum_medianLine_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, medianLine T i x = 0 := by
  rw [Fin.sum_univ_three]
  simp only [medianLine_apply]
  change (baryCoord T 1 x - baryCoord T 2 x) + (baryCoord T 2 x - baryCoord T 0 x) +
    (baryCoord T 0 x - baryCoord T 1 x) = 0
  ring

/-- Every median affine functional has non-zero linear part. -/
theorem medianLine_linear_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    (medianLine T i).linear ≠ 0 := by
  intro h0
  have heq := (medianLine T i).map_vadd (T.points i) (T.points (i + 1) - T.points i)
  have hval : medianLine T i (T.points (i + 1)) = 1 := by
    fin_cases i <;> simp [medianLine_apply]
  simp [h0, vadd_eq_add, sub_add_cancel, hval] at heq

private lemma medianCoord_det_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let w₀ := (2 / 3 : ℝ) • T.points 1 - (1 / 3 : ℝ) • T.points 0 - (1 / 3 : ℝ) • T.points 2
    let w₁ := (1 / 3 : ℝ) • T.points 1 + (1 / 3 : ℝ) • T.points 2 - (2 / 3 : ℝ) • T.points 0
    w₀ 0 * w₁ 1 - w₁ 0 * w₀ 1 ≠ 0 := by
  intro w₀ w₁
  have hD := signedArea_points_ne_zero T
  have hid : w₀ 0 * w₁ 1 - w₁ 0 * w₀ 1 =
      (2 / 3 : ℝ) * SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2) := by
    simp only [w₀, w₁, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      SimplexSpline.signedArea_def]
    ring
  rw [hid]
  exact mul_ne_zero (by norm_num) hD

/-- Degree-preserving algebra equivalence on `MvPolynomial (Fin 2) ℝ` centered at
`Quadrature.type0Point T` that sends `affineToMvPoly (medianLine T 0)` to `X 0`,
`affineToMvPoly (medianLine T 1)` to `X 1`, and `affineToMvPoly (medianLine T 2)` to
`-(X 0 + X 1)`. -/
noncomputable def medianAlgEquiv (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  let c := Quadrature.type0Point T
  let w₀ := (2 / 3 : ℝ) • T.points 1 - (1 / 3 : ℝ) • T.points 0 - (1 / 3 : ℝ) • T.points 2
  let w₁ := (1 / 3 : ℝ) • T.points 1 + (1 / 3 : ℝ) • T.points 2 - (2 / 3 : ℝ) • T.points 0
  SimplexSpline.affineAlgEquiv2 (c 0) (c 1) (w₀ 0) (w₁ 0) (w₀ 1) (w₁ 1)
    (medianCoord_det_ne_zero T)

/-- `medianAlgEquiv T` preserves `MvPolynomial.totalDegree`. -/
@[simp]
theorem totalDegree_medianAlgEquiv (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : MvPolynomial (Fin 2) ℝ) :
    (medianAlgEquiv T P).totalDegree = P.totalDegree :=
  SimplexSpline.totalDegree_affineAlgEquiv2 _ _ _ _ _ _ (medianCoord_det_ne_zero T) P

/-- `medianAlgEquiv T.symm` also preserves `MvPolynomial.totalDegree`. -/
@[simp]
theorem totalDegree_medianAlgEquiv_symm (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : MvPolynomial (Fin 2) ℝ) :
    ((medianAlgEquiv T).symm P).totalDegree = P.totalDegree := by
  conv_rhs => rw [← (medianAlgEquiv T).apply_symm_apply P]
  exact (totalDegree_medianAlgEquiv T _).symm

private lemma baryCoord_medianParam (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (u t : ℝ) :
    let c := Quadrature.type0Point T
    let w₀ := (2 / 3 : ℝ) • T.points 1 - (1 / 3 : ℝ) • T.points 0 - (1 / 3 : ℝ) • T.points 2
    let w₁ := (1 / 3 : ℝ) • T.points 1 + (1 / 3 : ℝ) • T.points 2 - (2 / 3 : ℝ) • T.points 0
    let z : EuclideanSpace ℝ (Fin 2) := toLp 2
      ![c 0 + w₀ 0 * u + w₁ 0 * t, c 1 + w₀ 1 * u + w₁ 1 * t]
    baryCoord T 0 z = (1 - u - 2 * t) / 3 ∧
    baryCoord T 1 z = (1 + 2 * u + t) / 3 ∧
    baryCoord T 2 z = (1 - u + t) / 3 := by
  intro c w₀ w₁ z
  let α : Fin 3 → ℝ := fun j ↦ match j with
    | 0 => (1 - u - 2 * t) / 3
    | 1 => (1 + 2 * u + t) / 3
    | 2 => (1 - u + t) / 3
  have hα : ∑ j : Fin 3, α j = 1 := by
    rw [Fin.sum_univ_three]; dsimp only [α]; ring
  have hz : z = Quadrature.triPoint T α := by
    ext m
    rw [Quadrature.triPoint_def, Fin.sum_univ_three]
    dsimp only [α]
    fin_cases m <;>
      simp only [z, c, w₀, w₁, Quadrature.type0Point_def, Quadrature.triPoint_def,
        Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] <;> ring
  rw [hz]
  exact ⟨baryCoord_triPoint T hα 0, baryCoord_triPoint T hα 1, baryCoord_triPoint T hα 2⟩

/-- `medianAlgEquiv T` maps `affineToMvPoly (medianLine T 0)` to `MvPolynomial.X 0`. -/
@[simp]
theorem medianAlgEquiv_medianLine_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    medianAlgEquiv T (SimplexSpline.affineToMvPoly (medianLine T 0)) = MvPolynomial.X 0 := by
  apply MvPolynomial.funext; intro v
  rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
  dsimp only [medianAlgEquiv]
  rw [SimplexSpline.eval_affineAlgEquiv2]
  obtain ⟨h0, h1, h2⟩ := baryCoord_medianParam T (v 0) (v 1)
  set w₀ := (2 / 3 : ℝ) • T.points 1 - (1 / 3 : ℝ) • T.points 0 - (1 / 3 : ℝ) • T.points 2
  set w₁ := (1 / 3 : ℝ) • T.points 1 + (1 / 3 : ℝ) • T.points 2 - (2 / 3 : ℝ) • T.points 0
  let z : EuclideanSpace ℝ (Fin 2) := toLp 2
    ![(Quadrature.type0Point T) 0 + w₀ 0 * v 0 + w₁ 0 * v 1,
      (Quadrature.type0Point T) 1 + w₀ 1 * v 0 + w₁ 1 * v 1]
  have hev : MvPolynomial.eval (fun i ↦ z i) (SimplexSpline.affineToMvPoly (medianLine T 0)) =
      medianLine T 0 z := SimplexSpline.polyEval2_affineToMvPoly (medianLine T 0) z
  have hfun : (fun i : Fin 2 ↦ z i) =
      ![(Quadrature.type0Point T) 0 + w₀ 0 * v 0 + w₁ 0 * v 1,
        (Quadrature.type0Point T) 1 + w₀ 1 * v 0 + w₁ 1 * v 1] := by
    ext i; fin_cases i <;> rfl
  rw [← hfun, hev, medianLine_apply]
  change baryCoord T 1 z - baryCoord T 2 z = MvPolynomial.eval ![v 0, v 1] (MvPolynomial.X 0)
  rw [h1, h2, MvPolynomial.eval_X, Matrix.cons_val_zero]; ring

/-- `medianAlgEquiv T` maps `affineToMvPoly (medianLine T 1)` to `MvPolynomial.X 1`. -/
@[simp]
theorem medianAlgEquiv_medianLine_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    medianAlgEquiv T (SimplexSpline.affineToMvPoly (medianLine T 1)) = MvPolynomial.X 1 := by
  apply MvPolynomial.funext; intro v
  rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
  dsimp only [medianAlgEquiv]
  rw [SimplexSpline.eval_affineAlgEquiv2]
  obtain ⟨h0, h1, h2⟩ := baryCoord_medianParam T (v 0) (v 1)
  set w₀ := (2 / 3 : ℝ) • T.points 1 - (1 / 3 : ℝ) • T.points 0 - (1 / 3 : ℝ) • T.points 2
  set w₁ := (1 / 3 : ℝ) • T.points 1 + (1 / 3 : ℝ) • T.points 2 - (2 / 3 : ℝ) • T.points 0
  let z : EuclideanSpace ℝ (Fin 2) := toLp 2
    ![(Quadrature.type0Point T) 0 + w₀ 0 * v 0 + w₁ 0 * v 1,
      (Quadrature.type0Point T) 1 + w₀ 1 * v 0 + w₁ 1 * v 1]
  have hev : MvPolynomial.eval (fun i ↦ z i) (SimplexSpline.affineToMvPoly (medianLine T 1)) =
      medianLine T 1 z := SimplexSpline.polyEval2_affineToMvPoly (medianLine T 1) z
  have hfun : (fun i : Fin 2 ↦ z i) =
      ![(Quadrature.type0Point T) 0 + w₀ 0 * v 0 + w₁ 0 * v 1,
        (Quadrature.type0Point T) 1 + w₀ 1 * v 0 + w₁ 1 * v 1] := by
    ext i; fin_cases i <;> rfl
  rw [← hfun, hev, medianLine_apply]
  change baryCoord T 2 z - baryCoord T 0 z = MvPolynomial.eval ![v 0, v 1] (MvPolynomial.X 1)
  rw [h2, h0, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

/-- `medianAlgEquiv T` maps `affineToMvPoly (medianLine T 2)` to `-(MvPolynomial.X 0 + X 1)`. -/
@[simp]
theorem medianAlgEquiv_medianLine_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    medianAlgEquiv T (SimplexSpline.affineToMvPoly (medianLine T 2)) =
      -(MvPolynomial.X 0 + MvPolynomial.X 1) := by
  have hsum : SimplexSpline.affineToMvPoly (medianLine T 0) +
      SimplexSpline.affineToMvPoly (medianLine T 1) +
      SimplexSpline.affineToMvPoly (medianLine T 2) = 0 := by
    apply SimplexSpline.polyEval2_injective
    ext x
    simp only [map_add, map_zero, Pi.add_apply, Pi.zero_apply,
      SimplexSpline.polyEval2_affineToMvPoly]
    have hx := sum_medianLine_apply T x
    rw [Fin.sum_univ_three] at hx
    linarith
  have h2 : SimplexSpline.affineToMvPoly (medianLine T 2) =
      -(SimplexSpline.affineToMvPoly (medianLine T 0) +
        SimplexSpline.affineToMvPoly (medianLine T 1)) := by
    linear_combination hsum
  rw [h2, map_neg, map_add, medianAlgEquiv_medianLine_zero, medianAlgEquiv_medianLine_one]

end MedianCoordinates

/-! ### 2. Clough--Tocher 3-Split $\Delta_{\mathrm{CT}}$ and Spline Space -/

section CloughTocherSplit

private lemma signedArea_ct_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    SimplexSpline.signedArea (T.points i) (T.points (i + 1)) (Quadrature.type0Point T) =
      SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2) / 3 := by
  rw [Quadrature.type0Point_def, Quadrature.triPoint_def, Fin.sum_univ_three]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
      SimplexSpline.signedArea_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    ring

private lemma signedArea_ct_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    SimplexSpline.signedArea (T.points i) (T.points (i + 1)) (Quadrature.type0Point T) ≠ 0 := by
  rw [signedArea_ct_eq]
  exact div_ne_zero (signedArea_points_ne_zero T) (by norm_num)

/-- The Clough--Tocher 3-split $\Delta_{\mathrm{CT}}$ of a planar triangle `T`, decomposing `T`
into the three micro-triangles $\langle p_i, p_{i+1}, p_c \rangle$ (`i : Fin 3`). -/
noncomputable def cloughTocherSplit (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkTriangleOfSignedArea (T.points i) (T.points (i + 1)) (Quadrature.type0Point T)
    (signedArea_ct_ne_zero T i)

@[simp]
theorem cloughTocherSplit_points_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : (cloughTocherSplit T i).points 0 = T.points i := by rfl

@[simp]
theorem cloughTocherSplit_points_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : (cloughTocherSplit T i).points 1 = T.points (i + 1) := by rfl

@[simp]
theorem cloughTocherSplit_points_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : (cloughTocherSplit T i).points 2 = Quadrature.type0Point T := by rfl

/-- Each Clough--Tocher micro-triangle has area `triAreaOf T / 3`. -/
@[simp]
theorem triAreaOf_cloughTocherSplit (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : triAreaOf (cloughTocherSplit T i) = triAreaOf T / 3 := by
  rw [triAreaOf_def, triAreaOf_def, SimplexSpline.triArea_def, SimplexSpline.triArea_def,
    cloughTocherSplit_points_zero, cloughTocherSplit_points_one, cloughTocherSplit_points_two,
    signedArea_ct_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]

/-- Barycentric coordinates of `x` with respect to `cloughTocherSplit T i` expressed in terms of
`baryCoord T`. -/
theorem baryCoord_cloughTocherSplit (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    baryCoord (cloughTocherSplit T i) 0 x = baryCoord T i x - baryCoord T (i + 2) x ∧
    baryCoord (cloughTocherSplit T i) 1 x = baryCoord T (i + 1) x - baryCoord T (i + 2) x ∧
    baryCoord (cloughTocherSplit T i) 2 x = 3 * baryCoord T (i + 2) x := by
  let β : Fin 3 → ℝ := fun j ↦ match j with
    | 0 => baryCoord T i x - baryCoord T (i + 2) x
    | 1 => baryCoord T (i + 1) x - baryCoord T (i + 2) x
    | 2 => 3 * baryCoord T (i + 2) x
  have hsumT := sum_baryCoord T x
  rw [Fin.sum_univ_three] at hsumT
  have hβ1 : ∑ j : Fin 3, β j = 1 := by
    rw [Fin.sum_univ_three]; dsimp only [β]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] <;>
      linarith
  have hpt : Quadrature.triPoint (cloughTocherSplit T i) β = x := by
    conv_rhs => rw [← triPoint_baryCoord T x]
    rw [Quadrature.triPoint_def, Quadrature.triPoint_def, Fin.sum_univ_three, Fin.sum_univ_three,
      cloughTocherSplit_points_zero, cloughTocherSplit_points_one, cloughTocherSplit_points_two,
      Quadrature.type0Point_def, Quadrature.triPoint_def, Fin.sum_univ_three]
    dsimp only [β]
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]; module)
  have e0 := baryCoord_triPoint (cloughTocherSplit T i) hβ1 0
  have e1 := baryCoord_triPoint (cloughTocherSplit T i) hβ1 1
  have e2 := baryCoord_triPoint (cloughTocherSplit T i) hβ1 2
  rw [hpt] at e0 e1 e2
  exact ⟨e0, e1, e2⟩

/-- Closed-simplex membership in `cloughTocherSplit T i`: `0 ≤ α_{i+2} ≤ α_i, α_{i+1}`. -/
theorem mem_cloughTocherSplit_closedSimplex_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (cloughTocherSplit T i).closedSimplex ↔
      0 ≤ baryCoord T (i + 2) x ∧
      baryCoord T (i + 2) x ≤ baryCoord T i x ∧
      baryCoord T (i + 2) x ≤ baryCoord T (i + 1) x := by
  rw [mem_closedSimplex_iff_baryCoord_nonneg, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := baryCoord_cloughTocherSplit T i x
  rw [h0, h1, h2]
  exact ⟨fun ⟨a0, a1, a2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨ha, hb, hc⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Open-simplex membership in `cloughTocherSplit T i`: `0 < α_{i+2} < α_i, α_{i+1}`. -/
theorem mem_cloughTocherSplit_openSimplex_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (cloughTocherSplit T i).openSimplex ↔
      0 < baryCoord T (i + 2) x ∧
      baryCoord T (i + 2) x < baryCoord T i x ∧
      baryCoord T (i + 2) x < baryCoord T (i + 1) x := by
  rw [mem_openSimplex_iff_baryCoord_pos, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := baryCoord_cloughTocherSplit T i x
  rw [h0, h1, h2]
  exact ⟨fun ⟨a0, a1, a2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨ha, hb, hc⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Every Clough--Tocher micro-triangle is contained in `T.closedSimplex`. -/
theorem cloughTocherSplit_subset_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : (cloughTocherSplit T i).closedSimplex ⊆ T.closedSimplex := by
  intro x hx
  obtain ⟨ha, hb, hc⟩ := (mem_cloughTocherSplit_closedSimplex_iff T i).mp hx
  rw [mem_closedSimplex_iff_baryCoord_nonneg, forall_fin_three]
  fin_cases i <;> dsimp only at ha hb hc <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
      at ha hb hc <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The three Clough--Tocher micro-triangles cover `T.closedSimplex`. -/
theorem triDomain_cloughTocherSplit (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    SimplexSpline.triDomain (cloughTocherSplit T) = T.closedSimplex := by
  refine Subset.antisymm
    (Set.iUnion_subset fun i ↦ cloughTocherSplit_subset_closedSimplex T i) fun x hx ↦ ?_
  have h0 := (mem_closedSimplex_iff_baryCoord_nonneg T).mp hx
  rw [SimplexSpline.mem_triDomain_iff]
  by_cases h20 : baryCoord T 2 x ≤ baryCoord T 0 x
  · by_cases h21 : baryCoord T 2 x ≤ baryCoord T 1 x
    · refine ⟨0, (mem_cloughTocherSplit_closedSimplex_iff T 0).mpr ?_⟩
      simp only [Fin.isValue, Fin.reduceAdd]; exact ⟨h0 2, h20, h21⟩
    · refine ⟨2, (mem_cloughTocherSplit_closedSimplex_iff T 2).mpr ?_⟩
      simp only [Fin.isValue, Fin.reduceAdd]; exact ⟨h0 1, by linarith, by linarith⟩
  · by_cases h01 : baryCoord T 0 x ≤ baryCoord T 1 x
    · refine ⟨1, (mem_cloughTocherSplit_closedSimplex_iff T 1).mpr ?_⟩
      simp only [Fin.isValue, Fin.reduceAdd]; exact ⟨h0 0, h01, by linarith⟩
    · refine ⟨2, (mem_cloughTocherSplit_closedSimplex_iff T 2).mpr ?_⟩
      simp only [Fin.isValue, Fin.reduceAdd]; exact ⟨h0 1, by linarith, by linarith⟩

/-- Shared interior edge of `(cloughTocherSplit T i)` and `(cloughTocherSplit T (i + 2))`:
it equals `segment ℝ (T.points i) (Quadrature.type0Point T)`. -/
theorem cloughTocherSplit_inter_prev (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    (cloughTocherSplit T i).closedSimplex ∩ (cloughTocherSplit T (i + 2)).closedSimplex =
      segment ℝ (T.points i) (Quadrature.type0Point T) := by
  refine Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨ha1, hb1, hc1⟩ := (mem_cloughTocherSplit_closedSimplex_iff T i).mp hx1
    obtain ⟨ha2, hb2, hc2⟩ := (mem_cloughTocherSplit_closedSimplex_iff T (i + 2)).mp hx2
    have heq : baryCoord T (i + 1) x = baryCoord T (i + 2) x := by
      fin_cases i <;> dsimp only at hb2 hc1 ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
          at hb2 hc1 ⊢ <;>
        linarith
    have hsumT := sum_baryCoord T x
    rw [Fin.sum_univ_three] at hsumT
    have hsum3 : (baryCoord T i x - baryCoord T (i + 2) x) + 3 * baryCoord T (i + 2) x = 1 := by
      fin_cases i <;> dsimp only at heq ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
          at heq ⊢ <;>
        linarith
    refine ⟨baryCoord T i x - baryCoord T (i + 2) x, 3 * baryCoord T (i + 2) x,
      by linarith, by linarith, hsum3, ?_⟩
    conv_rhs => rw [← triPoint_baryCoord T x]
    rw [Quadrature.triPoint_def, Fin.sum_univ_three, Quadrature.type0Point_def,
      Quadrature.triPoint_def, Fin.sum_univ_three]
    fin_cases i <;> dsimp only at heq ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
        at heq ⊢ <;>
      rw [heq] <;> module
  · refine ⟨?_, ?_⟩
    · exact convex_iff_segment_subset.mp (cloughTocherSplit T i).convex_closedSimplex
        (by rw [← cloughTocherSplit_points_zero T i]
            exact (cloughTocherSplit T i).point_mem_closedSimplex 0)
        (by rw [← cloughTocherSplit_points_two T i]
            exact (cloughTocherSplit T i).point_mem_closedSimplex 2) hx
    · have hp1 : T.points i = (cloughTocherSplit T (i + 2)).points 1 := by
        fin_cases i <;> rfl
      exact convex_iff_segment_subset.mp (cloughTocherSplit T (i + 2)).convex_closedSimplex
        (by rw [hp1]; exact (cloughTocherSplit T (i + 2)).point_mem_closedSimplex 1)
        (by rw [← cloughTocherSplit_points_two T (i + 2)]
            exact (cloughTocherSplit T (i + 2)).point_mem_closedSimplex 2) hx

/-- `cloughTocherSplit T` is a conformal planar triangulation. -/
theorem isConformalTriangulation_cloughTocherSplit
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    SimplexSpline.IsConformalTriangulation (cloughTocherSplit T) := by
  intro i j hij
  have hedge (m : Fin 3) :
      s(T.points m, Quadrature.type0Point T) ∈
        SimplexSpline.triEdgeSet (cloughTocherSplit T m) ∧
      s(T.points m, Quadrature.type0Point T) ∈
        SimplexSpline.triEdgeSet (cloughTocherSplit T (m + 2)) := by
    refine ⟨?_, ?_⟩
    · rw [SimplexSpline.mem_triEdgeSet_iff]
      right; right
      rw [cloughTocherSplit_points_two, cloughTocherSplit_points_zero, Sym2.eq_swap]
    · rw [SimplexSpline.mem_triEdgeSet_iff]
      right; left
      have hp : (cloughTocherSplit T (m + 2)).points 1 = T.points m := by fin_cases m <;> rfl
      rw [hp, cloughTocherSplit_points_two]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inr (Or.inr ⟨T.points 1, Quadrature.type0Point T, (hedge 1).2, (hedge 1).1,
      (Set.inter_comm _ _).trans (cloughTocherSplit_inter_prev T 1)⟩)
  · exact Or.inr (Or.inr ⟨T.points 0, Quadrature.type0Point T, (hedge 0).1, (hedge 0).2,
      cloughTocherSplit_inter_prev T 0⟩)
  · exact Or.inr (Or.inr ⟨T.points 1, Quadrature.type0Point T, (hedge 1).1, (hedge 1).2,
      cloughTocherSplit_inter_prev T 1⟩)
  · exact absurd rfl hij
  · exact Or.inr (Or.inr ⟨T.points 2, Quadrature.type0Point T, (hedge 2).2, (hedge 2).1,
      (Set.inter_comm _ _).trans (cloughTocherSplit_inter_prev T 2)⟩)
  · exact Or.inr (Or.inr ⟨T.points 0, Quadrature.type0Point T, (hedge 0).2, (hedge 0).1,
      (Set.inter_comm _ _).trans (cloughTocherSplit_inter_prev T 0)⟩)
  · exact Or.inr (Or.inr ⟨T.points 2, Quadrature.type0Point T, (hedge 2).1, (hedge 2).2,
      cloughTocherSplit_inter_prev T 2⟩)
  · exact absurd rfl hij

/-- Clough--Tocher spline space $\mathbb{S}^\rho_d(\Delta_{\mathrm{CT}})$ on `T.closedSimplex`. -/
noncomputable def ctSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    Submodule ℝ (T.closedSimplex → ℝ) :=
  splineSpace T (cloughTocherSplit T) ρ d

theorem ctSplineSpace_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    ctSplineSpace T ρ d = splineSpace T (cloughTocherSplit T) ρ d := by rfl

/-- Ambient function set on `ℝ²` restricting to `ctSplineSpace T ρ d` on `T.closedSimplex`. -/
noncomputable def ctSplineFunSet (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  splineFunSet T (cloughTocherSplit T) ρ d

theorem ctSplineFunSet_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    ctSplineFunSet T ρ d = splineFunSet T (cloughTocherSplit T) ρ d := by rfl

end CloughTocherSplit

/-! ### 3. Uniform Powell--Sabin 6-Split $\Delta_{\mathrm{PS}}$ and Spline Space -/

section PowellSabinSplit

/-- Ordered triple `(a, b, c)` of vertex indices of `T` corresponding to each of the six
Powell--Sabin chambers `α_a ≥ α_b ≥ α_c`:
`0 ↦ (0,1,2)`, `1 ↦ (1,0,2)`, `2 ↦ (1,2,0)`, `3 ↦ (2,1,0)`, `4 ↦ (2,0,1)`, `5 ↦ (0,2,1)`. -/
def psChamber (τ : Fin 6) : Fin 3 × Fin 3 × Fin 3 :=
  match τ with
  | 0 => (0, 1, 2) | 1 => (1, 0, 2) | 2 => (1, 2, 0)
  | 3 => (2, 1, 0) | 4 => (2, 0, 1) | 5 => (0, 2, 1)

theorem psChamber_def (τ : Fin 6) : psChamber τ =
    match τ with
    | 0 => (0, 1, 2) | 1 => (1, 0, 2) | 2 => (1, 2, 0)
    | 3 => (2, 1, 0) | 4 => (2, 0, 1) | 5 => (0, 2, 1) := by rfl

private lemma signedArea_ps_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (τ : Fin 6) :
    let u := match τ with
      | 0 => T.points 0
      | 1 => edgeMidpoint T 0
      | 2 => T.points 1
      | 3 => edgeMidpoint T 1
      | 4 => T.points 2
      | 5 => edgeMidpoint T 2
    let v := match τ with
      | 0 => edgeMidpoint T 0
      | 1 => T.points 1
      | 2 => edgeMidpoint T 1
      | 3 => T.points 2
      | 4 => edgeMidpoint T 2
      | 5 => T.points 0
    SimplexSpline.signedArea u v (Quadrature.type0Point T) =
      SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2) / 6 := by
  intro u v
  dsimp only [u, v]
  rw [Quadrature.type0Point_def, Quadrature.triPoint_def, Fin.sum_univ_three]
  fin_cases τ <;>
    simp only [Fin.isValue, edgeMidpoint_def, Fin.reduceAdd, SimplexSpline.signedArea_def,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    ring

private lemma signedArea_ps_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (τ : Fin 6) :
    let u := match τ with
      | 0 => T.points 0
      | 1 => edgeMidpoint T 0
      | 2 => T.points 1
      | 3 => edgeMidpoint T 1
      | 4 => T.points 2
      | 5 => edgeMidpoint T 2
    let v := match τ with
      | 0 => edgeMidpoint T 0
      | 1 => T.points 1
      | 2 => edgeMidpoint T 1
      | 3 => T.points 2
      | 4 => edgeMidpoint T 2
      | 5 => T.points 0
    SimplexSpline.signedArea u v (Quadrature.type0Point T) ≠ 0 := by
  intro u v
  rw [signedArea_ps_eq T τ]
  exact div_ne_zero (signedArea_points_ne_zero T) (by norm_num)

/-- The uniform Powell--Sabin 6-split $\Delta_{\mathrm{PS}}$ of a planar triangle `T` into six
positively oriented micro-triangles around `Quadrature.type0Point T`:
`0 ↦ ⟨p₀, p₀₁, p_c⟩`, `1 ↦ ⟨p₀₁, p₁, p_c⟩`, `2 ↦ ⟨p₁, p₁₂, p_c⟩`, `3 ↦ ⟨p₁₂, p₂, p_c⟩`,
`4 ↦ ⟨p₂, p₂₀, p_c⟩`, `5 ↦ ⟨p₂₀, p₀, p_c⟩`. -/
noncomputable def powellSabinSplit (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (τ : Fin 6) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkTriangleOfSignedArea
    (match τ with
      | 0 => T.points 0
      | 1 => edgeMidpoint T 0
      | 2 => T.points 1
      | 3 => edgeMidpoint T 1
      | 4 => T.points 2
      | 5 => edgeMidpoint T 2)
    (match τ with
      | 0 => edgeMidpoint T 0
      | 1 => T.points 1
      | 2 => edgeMidpoint T 1
      | 3 => T.points 2
      | 4 => edgeMidpoint T 2
      | 5 => T.points 0)
    (Quadrature.type0Point T)
    (signedArea_ps_ne_zero T τ)

@[simp]
theorem powellSabinSplit_points_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (τ : Fin 6) : (powellSabinSplit T τ).points 2 = Quadrature.type0Point T := by rfl

/-- Each uniform Powell--Sabin micro-triangle has area `triAreaOf T / 6`. -/
@[simp]
theorem triAreaOf_powellSabinSplit (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (τ : Fin 6) : triAreaOf (powellSabinSplit T τ) = triAreaOf T / 6 := by
  rw [triAreaOf_def, triAreaOf_def, SimplexSpline.triArea_def, SimplexSpline.triArea_def]
  dsimp only [powellSabinSplit]
  rw [mkTriangleOfSignedArea_points_zero, mkTriangleOfSignedArea_points_one,
    mkTriangleOfSignedArea_points_two, signedArea_ps_eq T τ, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]

/-- Barycentric coordinates of `x` with respect to `powellSabinSplit T τ` in terms of
`psChamber τ`. -/
theorem baryCoord_powellSabinSplit (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (τ : Fin 6) (x : EuclideanSpace ℝ (Fin 2)) :
    (if τ.val % 2 = 0 then
      baryCoord (powellSabinSplit T τ) 0 x =
        baryCoord T (psChamber τ).1 x - baryCoord T (psChamber τ).2.1 x ∧
      baryCoord (powellSabinSplit T τ) 1 x =
        2 * (baryCoord T (psChamber τ).2.1 x - baryCoord T (psChamber τ).2.2 x)
    else
      baryCoord (powellSabinSplit T τ) 0 x =
        2 * (baryCoord T (psChamber τ).2.1 x - baryCoord T (psChamber τ).2.2 x) ∧
      baryCoord (powellSabinSplit T τ) 1 x =
        baryCoord T (psChamber τ).1 x - baryCoord T (psChamber τ).2.1 x) ∧
    baryCoord (powellSabinSplit T τ) 2 x = 3 * baryCoord T (psChamber τ).2.2 x := by
  have hsumT := sum_baryCoord T x
  rw [Fin.sum_univ_three] at hsumT
  fin_cases τ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
    dsimp only [Fin.zero_eta, Fin.isValue, psChamber]
    let β : Fin 3 → ℝ := fun j ↦ match j with
      | 0 => baryCoord T 0 x - baryCoord T 1 x
      | 1 => 2 * (baryCoord T 1 x - baryCoord T 2 x)
      | 2 => 3 * baryCoord T 2 x
    have hβ1 : ∑ j : Fin 3, β j = 1 := by rw [Fin.sum_univ_three]; dsimp only [β]; linarith
    have hpt : Quadrature.triPoint (powellSabinSplit T 0) β = x := by
      conv_rhs => rw [← triPoint_baryCoord T x]
      rw [Quadrature.triPoint_def, Quadrature.triPoint_def, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only [powellSabinSplit, β]
      simp only [mkTriangleOfSignedArea_points_zero, mkTriangleOfSignedArea_points_one,
        mkTriangleOfSignedArea_points_two, edgeMidpoint_def, Quadrature.type0Point_def,
        Quadrature.triPoint_def, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd]
      module
    have e0 := baryCoord_triPoint (powellSabinSplit T 0) hβ1 0
    have e1 := baryCoord_triPoint (powellSabinSplit T 0) hβ1 1
    have e2 := baryCoord_triPoint (powellSabinSplit T 0) hβ1 2
    rw [hpt] at e0 e1 e2; exact ⟨⟨e0, e1⟩, e2⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    dsimp only [Fin.mk_one, Fin.isValue, psChamber]
    let β : Fin 3 → ℝ := fun j ↦ match j with
      | 0 => 2 * (baryCoord T 0 x - baryCoord T 2 x)
      | 1 => baryCoord T 1 x - baryCoord T 0 x
      | 2 => 3 * baryCoord T 2 x
    have hβ1 : ∑ j : Fin 3, β j = 1 := by rw [Fin.sum_univ_three]; dsimp only [β]; linarith
    have hpt : Quadrature.triPoint (powellSabinSplit T 1) β = x := by
      conv_rhs => rw [← triPoint_baryCoord T x]
      rw [Quadrature.triPoint_def, Quadrature.triPoint_def, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only [powellSabinSplit, β]
      simp only [mkTriangleOfSignedArea_points_zero, mkTriangleOfSignedArea_points_one,
        mkTriangleOfSignedArea_points_two, edgeMidpoint_def, Quadrature.type0Point_def,
        Quadrature.triPoint_def, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd]
      module
    have e0 := baryCoord_triPoint (powellSabinSplit T 1) hβ1 0
    have e1 := baryCoord_triPoint (powellSabinSplit T 1) hβ1 1
    have e2 := baryCoord_triPoint (powellSabinSplit T 1) hβ1 2
    rw [hpt] at e0 e1 e2; exact ⟨⟨e0, e1⟩, e2⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
    dsimp only [Fin.reduceFinMk, Fin.isValue, psChamber]
    let β : Fin 3 → ℝ := fun j ↦ match j with
      | 0 => baryCoord T 1 x - baryCoord T 2 x
      | 1 => 2 * (baryCoord T 2 x - baryCoord T 0 x)
      | 2 => 3 * baryCoord T 0 x
    have hβ1 : ∑ j : Fin 3, β j = 1 := by rw [Fin.sum_univ_three]; dsimp only [β]; linarith
    have hpt : Quadrature.triPoint (powellSabinSplit T 2) β = x := by
      conv_rhs => rw [← triPoint_baryCoord T x]
      rw [Quadrature.triPoint_def, Quadrature.triPoint_def, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only [powellSabinSplit, β]
      simp only [mkTriangleOfSignedArea_points_zero, mkTriangleOfSignedArea_points_one,
        mkTriangleOfSignedArea_points_two, edgeMidpoint_def, Quadrature.type0Point_def,
        Quadrature.triPoint_def, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd]
      module
    have e0 := baryCoord_triPoint (powellSabinSplit T 2) hβ1 0
    have e1 := baryCoord_triPoint (powellSabinSplit T 2) hβ1 1
    have e2 := baryCoord_triPoint (powellSabinSplit T 2) hβ1 2
    rw [hpt] at e0 e1 e2; exact ⟨⟨e0, e1⟩, e2⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    dsimp only [Fin.reduceFinMk, Fin.isValue, psChamber]
    let β : Fin 3 → ℝ := fun j ↦ match j with
      | 0 => 2 * (baryCoord T 1 x - baryCoord T 0 x)
      | 1 => baryCoord T 2 x - baryCoord T 1 x
      | 2 => 3 * baryCoord T 0 x
    have hβ1 : ∑ j : Fin 3, β j = 1 := by rw [Fin.sum_univ_three]; dsimp only [β]; linarith
    have hpt : Quadrature.triPoint (powellSabinSplit T 3) β = x := by
      conv_rhs => rw [← triPoint_baryCoord T x]
      rw [Quadrature.triPoint_def, Quadrature.triPoint_def, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only [powellSabinSplit, β]
      simp only [mkTriangleOfSignedArea_points_zero, mkTriangleOfSignedArea_points_one,
        mkTriangleOfSignedArea_points_two, edgeMidpoint_def, Quadrature.type0Point_def,
        Quadrature.triPoint_def, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd]
      module
    have e0 := baryCoord_triPoint (powellSabinSplit T 3) hβ1 0
    have e1 := baryCoord_triPoint (powellSabinSplit T 3) hβ1 1
    have e2 := baryCoord_triPoint (powellSabinSplit T 3) hβ1 2
    rw [hpt] at e0 e1 e2; exact ⟨⟨e0, e1⟩, e2⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
    dsimp only [Fin.reduceFinMk, Fin.isValue, psChamber]
    let β : Fin 3 → ℝ := fun j ↦ match j with
      | 0 => baryCoord T 2 x - baryCoord T 0 x
      | 1 => 2 * (baryCoord T 0 x - baryCoord T 1 x)
      | 2 => 3 * baryCoord T 1 x
    have hβ1 : ∑ j : Fin 3, β j = 1 := by rw [Fin.sum_univ_three]; dsimp only [β]; linarith
    have hpt : Quadrature.triPoint (powellSabinSplit T 4) β = x := by
      conv_rhs => rw [← triPoint_baryCoord T x]
      rw [Quadrature.triPoint_def, Quadrature.triPoint_def, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only [powellSabinSplit, β]
      simp only [mkTriangleOfSignedArea_points_zero, mkTriangleOfSignedArea_points_one,
        mkTriangleOfSignedArea_points_two, edgeMidpoint_def, Quadrature.type0Point_def,
        Quadrature.triPoint_def, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd]
      module
    have e0 := baryCoord_triPoint (powellSabinSplit T 4) hβ1 0
    have e1 := baryCoord_triPoint (powellSabinSplit T 4) hβ1 1
    have e2 := baryCoord_triPoint (powellSabinSplit T 4) hβ1 2
    rw [hpt] at e0 e1 e2; exact ⟨⟨e0, e1⟩, e2⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    dsimp only [Fin.reduceFinMk, Fin.isValue, psChamber]
    let β : Fin 3 → ℝ := fun j ↦ match j with
      | 0 => 2 * (baryCoord T 2 x - baryCoord T 1 x)
      | 1 => baryCoord T 0 x - baryCoord T 2 x
      | 2 => 3 * baryCoord T 1 x
    have hβ1 : ∑ j : Fin 3, β j = 1 := by rw [Fin.sum_univ_three]; dsimp only [β]; linarith
    have hpt : Quadrature.triPoint (powellSabinSplit T 5) β = x := by
      conv_rhs => rw [← triPoint_baryCoord T x]
      rw [Quadrature.triPoint_def, Quadrature.triPoint_def, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only [powellSabinSplit, β]
      simp only [mkTriangleOfSignedArea_points_zero, mkTriangleOfSignedArea_points_one,
        mkTriangleOfSignedArea_points_two, edgeMidpoint_def, Quadrature.type0Point_def,
        Quadrature.triPoint_def, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd]
      module
    have e0 := baryCoord_triPoint (powellSabinSplit T 5) hβ1 0
    have e1 := baryCoord_triPoint (powellSabinSplit T 5) hβ1 1
    have e2 := baryCoord_triPoint (powellSabinSplit T 5) hβ1 2
    rw [hpt] at e0 e1 e2; exact ⟨⟨e0, e1⟩, e2⟩

/-- Closed-simplex membership in `powellSabinSplit T τ` via the ordered barycentric chamber
`0 ≤ α_c ≤ α_b ≤ α_a` for `(a, b, c) = psChamber τ`. -/
theorem mem_powellSabinSplit_closedSimplex_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (τ : Fin 6)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (powellSabinSplit T τ).closedSimplex ↔
      0 ≤ baryCoord T (psChamber τ).2.2 x ∧
        baryCoord T (psChamber τ).2.2 x ≤ baryCoord T (psChamber τ).2.1 x ∧
        baryCoord T (psChamber τ).2.1 x ≤ baryCoord T (psChamber τ).1 x := by
  have hb := baryCoord_powellSabinSplit T τ x
  rw [mem_closedSimplex_iff_baryCoord_nonneg, forall_fin_three]
  fin_cases τ <;> dsimp only at hb ⊢
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))] at hb
    dsimp only [psChamber] at hb ⊢; rw [hb.1.1, hb.1.2, hb.2]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at hb
    dsimp only [psChamber] at hb ⊢; rw [hb.1.1, hb.1.2, hb.2]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))] at hb
    dsimp only [psChamber] at hb ⊢; rw [hb.1.1, hb.1.2, hb.2]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at hb
    dsimp only [psChamber] at hb ⊢; rw [hb.1.1, hb.1.2, hb.2]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))] at hb
    dsimp only [psChamber] at hb ⊢; rw [hb.1.1, hb.1.2, hb.2]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at hb
    dsimp only [psChamber] at hb ⊢; rw [hb.1.1, hb.1.2, hb.2]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Open-simplex membership in `powellSabinSplit T τ` via the strict barycentric chamber
`0 < α_c < α_b < α_a` for `(a, b, c) = psChamber τ`. -/
theorem mem_powellSabinSplit_openSimplex_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (τ : Fin 6)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (powellSabinSplit T τ).openSimplex ↔
      0 < baryCoord T (psChamber τ).2.2 x ∧
        baryCoord T (psChamber τ).2.2 x < baryCoord T (psChamber τ).2.1 x ∧
        baryCoord T (psChamber τ).2.1 x < baryCoord T (psChamber τ).1 x := by
  have hb := baryCoord_powellSabinSplit T τ x
  rw [mem_openSimplex_iff_baryCoord_pos, forall_fin_three]
  fin_cases τ <;> dsimp only at hb ⊢
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))] at hb
    dsimp only [psChamber] at hb ⊢; rw [hb.1.1, hb.1.2, hb.2]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at hb
    dsimp only [psChamber] at hb ⊢; rw [hb.1.1, hb.1.2, hb.2]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))] at hb
    dsimp only [psChamber] at hb ⊢; rw [hb.1.1, hb.1.2, hb.2]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at hb
    dsimp only [psChamber] at hb ⊢; rw [hb.1.1, hb.1.2, hb.2]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))] at hb
    dsimp only [psChamber] at hb ⊢; rw [hb.1.1, hb.1.2, hb.2]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at hb
    dsimp only [psChamber] at hb ⊢; rw [hb.1.1, hb.1.2, hb.2]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Every Powell--Sabin micro-triangle is contained in `T.closedSimplex`. -/
theorem powellSabinSplit_subset_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (τ : Fin 6) :
    (powellSabinSplit T τ).closedSimplex ⊆ T.closedSimplex := by
  intro x hx
  have hm := (mem_powellSabinSplit_closedSimplex_iff T τ).mp hx
  rw [mem_closedSimplex_iff_baryCoord_nonneg, forall_fin_three]
  fin_cases τ <;> dsimp only [psChamber] at hm <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The six Powell--Sabin micro-triangles cover `T.closedSimplex`. -/
theorem triDomain_powellSabinSplit (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    SimplexSpline.triDomain (powellSabinSplit T) = T.closedSimplex := by
  refine Subset.antisymm
    (Set.iUnion_subset fun τ ↦ powellSabinSplit_subset_closedSimplex T τ) fun x hx ↦ ?_
  rw [← triDomain_cloughTocherSplit T, SimplexSpline.mem_triDomain_iff] at hx
  rw [SimplexSpline.mem_triDomain_iff]
  obtain ⟨i, hi⟩ := hx
  obtain ⟨ha, hb, hc⟩ := (mem_cloughTocherSplit_closedSimplex_iff T i).mp hi
  fin_cases i <;> dsimp only at ha hb hc <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] at ha hb hc
  · by_cases h01 : baryCoord T 1 x ≤ baryCoord T 0 x
    · exact ⟨0, (mem_powellSabinSplit_closedSimplex_iff T 0).mpr ⟨ha, hc, h01⟩⟩
    · refine ⟨1, (mem_powellSabinSplit_closedSimplex_iff T 1).mpr ?_⟩
      dsimp only [psChamber]; exact ⟨ha, hb, by linarith⟩
  · by_cases h12 : baryCoord T 2 x ≤ baryCoord T 1 x
    · exact ⟨2, (mem_powellSabinSplit_closedSimplex_iff T 2).mpr ⟨ha, hc, h12⟩⟩
    · refine ⟨3, (mem_powellSabinSplit_closedSimplex_iff T 3).mpr ?_⟩
      dsimp only [psChamber]; exact ⟨ha, hb, by linarith⟩
  · by_cases h20 : baryCoord T 0 x ≤ baryCoord T 2 x
    · exact ⟨4, (mem_powellSabinSplit_closedSimplex_iff T 4).mpr ⟨ha, hc, h20⟩⟩
    · refine ⟨5, (mem_powellSabinSplit_closedSimplex_iff T 5).mpr ?_⟩
      dsimp only [psChamber]; exact ⟨ha, hb, by linarith⟩

/-- Shared interior ray between `powellSabinSplit T (2 * i)` and `powellSabinSplit T (2 * i + 1)`
(`0 ↔ 1`, `2 ↔ 3`, `4 ↔ 5`): `segment ℝ (edgeMidpoint T i) (Quadrature.type0Point T)`. -/
theorem powellSabinSplit_inter_midpointRay (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    (powellSabinSplit T ⟨2 * i.val, by omega⟩).closedSimplex ∩
        (powellSabinSplit T ⟨2 * i.val + 1, by omega⟩).closedSimplex =
      segment ℝ (edgeMidpoint T i) (Quadrature.type0Point T) := by
  refine Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_) (fun x hx ↦ ?_)
  · have hsumT := sum_baryCoord T x
    rw [Fin.sum_univ_three] at hsumT
    fin_cases i
    · obtain ⟨ha1, hb1, hc1⟩ := (mem_powellSabinSplit_closedSimplex_iff T 0).mp hx1
      obtain ⟨_, _, hc2⟩ := (mem_powellSabinSplit_closedSimplex_iff T 1).mp hx2
      dsimp only [psChamber] at ha1 hb1 hc1 hc2
      have heq : baryCoord T 0 x = baryCoord T 1 x := by linarith
      refine ⟨2 * (baryCoord T 1 x - baryCoord T 2 x), 3 * baryCoord T 2 x,
        by linarith, by linarith, by linarith, ?_⟩
      conv_rhs => rw [← triPoint_baryCoord T x]
      simp only [Fin.zero_eta, Fin.isValue, edgeMidpoint_def, Fin.reduceAdd,
        Quadrature.type0Point_def, Quadrature.triPoint_def, Fin.sum_univ_three, heq]
      module
    · obtain ⟨ha1, hb1, hc1⟩ := (mem_powellSabinSplit_closedSimplex_iff T 2).mp hx1
      obtain ⟨_, _, hc2⟩ := (mem_powellSabinSplit_closedSimplex_iff T 3).mp hx2
      dsimp only [psChamber] at ha1 hb1 hc1 hc2
      have heq : baryCoord T 1 x = baryCoord T 2 x := by linarith
      refine ⟨2 * (baryCoord T 2 x - baryCoord T 0 x), 3 * baryCoord T 0 x,
        by linarith, by linarith, by linarith, ?_⟩
      conv_rhs => rw [← triPoint_baryCoord T x]
      simp only [Fin.mk_one, Fin.isValue, edgeMidpoint_def, Fin.reduceAdd,
        Quadrature.type0Point_def, Quadrature.triPoint_def, Fin.sum_univ_three, heq]
      module
    · obtain ⟨ha1, hb1, hc1⟩ := (mem_powellSabinSplit_closedSimplex_iff T 4).mp hx1
      obtain ⟨_, _, hc2⟩ := (mem_powellSabinSplit_closedSimplex_iff T 5).mp hx2
      dsimp only [psChamber] at ha1 hb1 hc1 hc2
      have heq : baryCoord T 2 x = baryCoord T 0 x := by linarith
      refine ⟨2 * (baryCoord T 0 x - baryCoord T 1 x), 3 * baryCoord T 1 x,
        by linarith, by linarith, by linarith, ?_⟩
      conv_rhs => rw [← triPoint_baryCoord T x]
      simp only [Fin.reduceFinMk, Fin.isValue, edgeMidpoint_def, Fin.reduceAdd,
        Quadrature.type0Point_def, Quadrature.triPoint_def, Fin.sum_univ_three, heq]
      module
  · fin_cases i
    · exact ⟨convex_iff_segment_subset.mp (powellSabinSplit T 0).convex_closedSimplex
        ((powellSabinSplit T 0).point_mem_closedSimplex 1)
        ((powellSabinSplit T 0).point_mem_closedSimplex 2) hx,
       convex_iff_segment_subset.mp (powellSabinSplit T 1).convex_closedSimplex
        ((powellSabinSplit T 1).point_mem_closedSimplex 0)
        ((powellSabinSplit T 1).point_mem_closedSimplex 2) hx⟩
    · exact ⟨convex_iff_segment_subset.mp (powellSabinSplit T 2).convex_closedSimplex
        ((powellSabinSplit T 2).point_mem_closedSimplex 1)
        ((powellSabinSplit T 2).point_mem_closedSimplex 2) hx,
       convex_iff_segment_subset.mp (powellSabinSplit T 3).convex_closedSimplex
        ((powellSabinSplit T 3).point_mem_closedSimplex 0)
        ((powellSabinSplit T 3).point_mem_closedSimplex 2) hx⟩
    · exact ⟨convex_iff_segment_subset.mp (powellSabinSplit T 4).convex_closedSimplex
        ((powellSabinSplit T 4).point_mem_closedSimplex 1)
        ((powellSabinSplit T 4).point_mem_closedSimplex 2) hx,
       convex_iff_segment_subset.mp (powellSabinSplit T 5).convex_closedSimplex
        ((powellSabinSplit T 5).point_mem_closedSimplex 0)
        ((powellSabinSplit T 5).point_mem_closedSimplex 2) hx⟩

/-- Shared interior ray between `powellSabinSplit T` across vertex medians (`0 ↔ 5`, `2 ↔ 1`,
`4 ↔ 3`): `segment ℝ (T.points i) (Quadrature.type0Point T)`. -/
theorem powellSabinSplit_inter_vertexRay (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    (powellSabinSplit T ⟨2 * i.val, by omega⟩).closedSimplex ∩
        (powellSabinSplit T (⟨2 * i.val, by omega⟩ - 1)).closedSimplex =
      segment ℝ (T.points i) (Quadrature.type0Point T) := by
  refine Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_) (fun x hx ↦ ?_)
  · have hsumT := sum_baryCoord T x
    rw [Fin.sum_univ_three] at hsumT
    fin_cases i
    · obtain ⟨ha1, hb1, hc1⟩ := (mem_powellSabinSplit_closedSimplex_iff T 0).mp hx1
      obtain ⟨_, hb2, _⟩ := (mem_powellSabinSplit_closedSimplex_iff T 5).mp hx2
      dsimp only [psChamber] at ha1 hb1 hc1 hb2
      have heq : baryCoord T 1 x = baryCoord T 2 x := by linarith
      refine ⟨baryCoord T 0 x - baryCoord T 2 x, 3 * baryCoord T 2 x,
        by linarith, by linarith, by linarith, ?_⟩
      conv_rhs => rw [← triPoint_baryCoord T x]
      simp only [Fin.zero_eta, Fin.isValue, Quadrature.type0Point_def, Quadrature.triPoint_def,
        Fin.sum_univ_three, heq]
      module
    · obtain ⟨ha1, hb1, hc1⟩ := (mem_powellSabinSplit_closedSimplex_iff T 2).mp hx1
      obtain ⟨_, hb2, _⟩ := (mem_powellSabinSplit_closedSimplex_iff T 1).mp hx2
      dsimp only [psChamber] at ha1 hb1 hc1 hb2
      have heq : baryCoord T 2 x = baryCoord T 0 x := by linarith
      refine ⟨baryCoord T 1 x - baryCoord T 0 x, 3 * baryCoord T 0 x,
        by linarith, by linarith, by linarith, ?_⟩
      conv_rhs => rw [← triPoint_baryCoord T x]
      simp only [Fin.mk_one, Fin.isValue, Quadrature.type0Point_def, Quadrature.triPoint_def,
        Fin.sum_univ_three, heq]
      module
    · obtain ⟨ha1, hb1, hc1⟩ := (mem_powellSabinSplit_closedSimplex_iff T 4).mp hx1
      obtain ⟨_, hb2, _⟩ := (mem_powellSabinSplit_closedSimplex_iff T 3).mp hx2
      dsimp only [psChamber] at ha1 hb1 hc1 hb2
      have heq : baryCoord T 0 x = baryCoord T 1 x := by linarith
      refine ⟨baryCoord T 2 x - baryCoord T 1 x, 3 * baryCoord T 1 x,
        by linarith, by linarith, by linarith, ?_⟩
      conv_rhs => rw [← triPoint_baryCoord T x]
      simp only [Fin.reduceFinMk, Fin.isValue, Quadrature.type0Point_def, Quadrature.triPoint_def,
        Fin.sum_univ_three, heq]
      module
  · fin_cases i
    · exact ⟨convex_iff_segment_subset.mp (powellSabinSplit T 0).convex_closedSimplex
        ((powellSabinSplit T 0).point_mem_closedSimplex 0)
        ((powellSabinSplit T 0).point_mem_closedSimplex 2) hx,
       convex_iff_segment_subset.mp (powellSabinSplit T 5).convex_closedSimplex
        ((powellSabinSplit T 5).point_mem_closedSimplex 1)
        ((powellSabinSplit T 5).point_mem_closedSimplex 2) hx⟩
    · exact ⟨convex_iff_segment_subset.mp (powellSabinSplit T 2).convex_closedSimplex
        ((powellSabinSplit T 2).point_mem_closedSimplex 0)
        ((powellSabinSplit T 2).point_mem_closedSimplex 2) hx,
       convex_iff_segment_subset.mp (powellSabinSplit T 1).convex_closedSimplex
        ((powellSabinSplit T 1).point_mem_closedSimplex 1)
        ((powellSabinSplit T 1).point_mem_closedSimplex 2) hx⟩
    · exact ⟨convex_iff_segment_subset.mp (powellSabinSplit T 4).convex_closedSimplex
        ((powellSabinSplit T 4).point_mem_closedSimplex 0)
        ((powellSabinSplit T 4).point_mem_closedSimplex 2) hx,
       convex_iff_segment_subset.mp (powellSabinSplit T 3).convex_closedSimplex
        ((powellSabinSplit T 3).point_mem_closedSimplex 1)
        ((powellSabinSplit T 3).point_mem_closedSimplex 2) hx⟩

/-- Any two non-adjacent Powell--Sabin micro-triangles intersect strictly at the barycenter
`{Quadrature.type0Point T}`. -/
theorem powellSabinSplit_inter_nonadj (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {τ₁ τ₂ : Fin 6} (hne : τ₁ ≠ τ₂) (hnext : τ₂ ≠ τ₁ + 1) (hprev : τ₁ ≠ τ₂ + 1) :
    (powellSabinSplit T τ₁).closedSimplex ∩ (powellSabinSplit T τ₂).closedSimplex =
      {Quadrature.type0Point T} := by
  refine Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_) (fun x hx ↦ ?_)
  · rw [Set.mem_singleton_iff]
    have hsumT := sum_baryCoord T x
    rw [Fin.sum_univ_three] at hsumT
    have hm1 := (mem_powellSabinSplit_closedSimplex_iff T τ₁).mp hx1
    have hm2 := (mem_powellSabinSplit_closedSimplex_iff T τ₂).mp hx2
    have hthird : baryCoord T 0 x = 1 / 3 ∧ baryCoord T 1 x = 1 / 3 ∧ baryCoord T 2 x = 1 / 3 := by
      revert hne hnext hprev hm1 hm2
      fin_cases τ₁ <;> fin_cases τ₂ <;> intro hne hnext hprev hm1 hm2
      all_goals try exact absurd rfl hne
      all_goals try exact absurd rfl hnext
      all_goals try exact absurd rfl hprev
      all_goals
        dsimp only [psChamber] at hm1 hm2
        exact ⟨by linarith, by linarith, by linarith⟩
    conv_lhs => rw [← triPoint_baryCoord T x]
    rw [Quadrature.type0Point_def]
    congr 1; ext j; fin_cases j <;> simp [hthird.1, hthird.2.1, hthird.2.2]
  · rw [Set.mem_singleton_iff.mp hx]
    exact ⟨powellSabinSplit_points_two T τ₁ ▸ (powellSabinSplit T τ₁).point_mem_closedSimplex 2,
      powellSabinSplit_points_two T τ₂ ▸ (powellSabinSplit T τ₂).point_mem_closedSimplex 2⟩

/-- `powellSabinSplit T` is a conformal planar triangulation. -/
theorem isConformalTriangulation_powellSabinSplit
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    SimplexSpline.IsConformalTriangulation (powellSabinSplit T) := by
  intro τ₁ τ₂ hne
  by_cases hnext : τ₂ = τ₁ + 1
  · subst hnext
    fin_cases τ₁
    · exact Or.inr (Or.inr ⟨edgeMidpoint T 0, Quadrature.type0Point T,
        by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit],
        by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit, Sym2.eq_swap],
        powellSabinSplit_inter_midpointRay T 0⟩)
    · exact Or.inr (Or.inr ⟨T.points 1, Quadrature.type0Point T,
        by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit],
        by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit, Sym2.eq_swap],
        (Set.inter_comm _ _).trans (powellSabinSplit_inter_vertexRay T 1)⟩)
    · exact Or.inr (Or.inr ⟨edgeMidpoint T 1, Quadrature.type0Point T,
        by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit],
        by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit, Sym2.eq_swap],
        powellSabinSplit_inter_midpointRay T 1⟩)
    · exact Or.inr (Or.inr ⟨T.points 2, Quadrature.type0Point T,
        by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit],
        by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit, Sym2.eq_swap],
        (Set.inter_comm _ _).trans (powellSabinSplit_inter_vertexRay T 2)⟩)
    · exact Or.inr (Or.inr ⟨edgeMidpoint T 2, Quadrature.type0Point T,
        by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit],
        by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit, Sym2.eq_swap],
        powellSabinSplit_inter_midpointRay T 2⟩)
    · exact Or.inr (Or.inr ⟨T.points 0, Quadrature.type0Point T,
        by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit],
        by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit, Sym2.eq_swap],
        (Set.inter_comm _ _).trans (powellSabinSplit_inter_vertexRay T 0)⟩)
  · by_cases hprev : τ₁ = τ₂ + 1
    · subst hprev
      fin_cases τ₂
      · exact Or.inr (Or.inr ⟨edgeMidpoint T 0, Quadrature.type0Point T,
          by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit, Sym2.eq_swap],
          by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit],
          (Set.inter_comm _ _).trans (powellSabinSplit_inter_midpointRay T 0)⟩)
      · exact Or.inr (Or.inr ⟨T.points 1, Quadrature.type0Point T,
          by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit, Sym2.eq_swap],
          by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit],
          powellSabinSplit_inter_vertexRay T 1⟩)
      · exact Or.inr (Or.inr ⟨edgeMidpoint T 1, Quadrature.type0Point T,
          by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit, Sym2.eq_swap],
          by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit],
          (Set.inter_comm _ _).trans (powellSabinSplit_inter_midpointRay T 1)⟩)
      · exact Or.inr (Or.inr ⟨T.points 2, Quadrature.type0Point T,
          by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit, Sym2.eq_swap],
          by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit],
          powellSabinSplit_inter_vertexRay T 2⟩)
      · exact Or.inr (Or.inr ⟨edgeMidpoint T 2, Quadrature.type0Point T,
          by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit, Sym2.eq_swap],
          by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit],
          (Set.inter_comm _ _).trans (powellSabinSplit_inter_midpointRay T 2)⟩)
      · exact Or.inr (Or.inr ⟨T.points 0, Quadrature.type0Point T,
          by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit, Sym2.eq_swap],
          by simp [SimplexSpline.mem_triEdgeSet_iff, powellSabinSplit],
          powellSabinSplit_inter_vertexRay T 0⟩)
    · exact Or.inr (Or.inl ⟨Quadrature.type0Point T,
        powellSabinSplit_points_two T τ₁ ▸ SimplexSpline.point_mem_triVertexSet _ 2,
        powellSabinSplit_points_two T τ₂ ▸ SimplexSpline.point_mem_triVertexSet _ 2,
        powellSabinSplit_inter_nonadj T hne hnext hprev⟩)

/-- Uniform Powell--Sabin spline space $\mathbb{S}^\rho_d(\Delta_{\mathrm{PS}})$ on
`T.closedSimplex`. -/
noncomputable def psSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    Submodule ℝ (T.closedSimplex → ℝ) :=
  splineSpace T (powellSabinSplit T) ρ d

theorem psSplineSpace_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    psSplineSpace T ρ d = splineSpace T (powellSabinSplit T) ρ d := by rfl

/-- Ambient function set on `ℝ²` restricting to `psSplineSpace T ρ d` on `T.closedSimplex`. -/
noncomputable def psSplineFunSet (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  splineFunSet T (powellSabinSplit T) ρ d

theorem psSplineFunSet_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    psSplineFunSet T ρ d = splineFunSet T (powellSabinSplit T) ρ d := by rfl

end PowellSabinSplit

/-! ### 4. Conformal Integral Decomposition, $\mathfrak{S}_3$ Symmetry, and Cofactor Bridge -/

section IntegrationSymmetryAndCofactor

/-- For any planar triangle `S`, `S.openSimplex` and `S.closedSimplex` are a.e. equal under 2D
Lebesgue measure. -/
theorem openSimplex_ae_eq_closedSimplex (S : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    S.openSimplex =ᵐ[volume] S.closedSimplex := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr S.openSimplex_subset_closedSimplex, measure_empty]
  · have hfr : S.closedSimplex \ S.openSimplex = frontier S.closedSimplex := by
      rw [frontier, S.isClosed_closedSimplex.closure_eq, Affine.Simplex.openSimplex_def]
    rw [hfr]
    exact S.convex_closedSimplex.addHaar_frontier volume

/-- Integrating over `S.openSimplex` agrees with integrating over `S.closedSimplex`. -/
theorem setIntegral_openSimplex_eq_closedSimplex
    (S : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x in S.openSimplex, f x = ∫ x in S.closedSimplex, f x :=
  MeasureTheory.setIntegral_congr_set (openSimplex_ae_eq_closedSimplex S)

/-- For any finite cover `Δ` of `T.closedSimplex` by planar triangles, `⋃ τ, (Δ τ).openSimplex` is
a.e. equal to `T.closedSimplex`. -/
theorem iUnion_openSimplex_ae_eq_closedSimplex {κ : Type*} [Finite κ]
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hdom : SimplexSpline.triDomain Δ = T.closedSimplex) :
    (⋃ τ, (Δ τ).openSimplex) =ᵐ[volume] T.closedSimplex := by
  cases nonempty_fintype κ
  have h1 : (⋃ τ ∈ (Set.univ : Set κ), (Δ τ).openSimplex) =ᵐ[volume]
      ⋃ τ ∈ (Set.univ : Set κ), (Δ τ).closedSimplex :=
    MeasureTheory.ae_eq_set_biUnion (Set.univ : Set κ).to_countable fun τ _ ↦
      openSimplex_ae_eq_closedSimplex (Δ τ)
  have h2 : (⋃ τ, (Δ τ).closedSimplex) = T.closedSimplex := by
    rw [← hdom]; ext x; simp [SimplexSpline.mem_triDomain_iff]
  simpa [h2] using h1

/-- **Almost-everywhere integral congruence from open micro-triangles**: if `Δ` is a finite cover
of `T.closedSimplex` and `f, g` agree on `(Δ τ).openSimplex` for every `τ`, then `f` and `g` have
the same set integral over `T.closedSimplex`. -/
theorem setIntegral_congr_on_openSimplex {κ : Type*} [Finite κ]
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hdom : SimplexSpline.triDomain Δ = T.closedSimplex)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (heq : ∀ τ, ∀ x ∈ (Δ τ).openSimplex, f x = g x) :
    ∫ x in T.closedSimplex, f x = ∫ x in T.closedSimplex, g x := by
  have hae := iUnion_openSimplex_ae_eq_closedSimplex T hdom
  rw [← MeasureTheory.setIntegral_congr_set hae, ← MeasureTheory.setIntegral_congr_set hae]
  refine MeasureTheory.setIntegral_congr_fun
    (MeasurableSet.iUnion fun τ ↦ (Δ τ).measurableSet_openSimplex) fun x hx ↦ ?_
  obtain ⟨τ, hτ⟩ := Set.mem_iUnion.mp hx
  exact heq τ x hτ

/-- **Conformal integral decomposition**: for any finite conformal triangulation `Δ` of
`T.closedSimplex` and `IntegrableOn f T.closedSimplex`, the integral of `f` over `T.closedSimplex`
equals the sum of its integrals over `(Δ τ).closedSimplex`. -/
theorem setIntegral_conformal_sum {κ : Type*} [Fintype κ]
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation Δ)
    (hdom : SimplexSpline.triDomain Δ = T.closedSimplex)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IntegrableOn f T.closedSimplex) :
    ∫ x in T.closedSimplex, f x = ∑ τ : κ, ∫ x in (Δ τ).closedSimplex, f x := by
  have hae := iUnion_openSimplex_ae_eq_closedSimplex T hdom
  rw [← MeasureTheory.setIntegral_congr_set hae,
    show (⋃ τ, (Δ τ).openSimplex) = ⋃ τ ∈ (Finset.univ : Finset κ), (Δ τ).openSimplex by simp,
    MeasureTheory.integral_biUnion_finset Finset.univ
      (fun τ _ ↦ (Δ τ).measurableSet_openSimplex)
      (fun τ₁ _ τ₂ _ hne ↦ SimplexSpline.openSimplex_disjoint_of_ne hconf hne)
      (fun τ _ ↦ hf.mono_set <| (Δ τ).openSimplex_subset_closedSimplex.trans <|
        hdom ▸ Set.subset_iUnion (fun i ↦ (Δ i).closedSimplex) τ)]
  refine Finset.sum_congr rfl fun τ _ ↦ setIntegral_openSimplex_eq_closedSimplex (Δ τ) f

/-- Pulling back a polynomial function in `SimplexSpline.polyFun2 d` along any affine map stays in
`SimplexSpline.polyFun2 d`. -/
theorem comp_affineMap_mem_polyFun2 {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : p ∈ SimplexSpline.polyFun2 d) :
    (p ∘ φ) ∈ SimplexSpline.polyFun2 d := by
  obtain ⟨P, hP, rfl⟩ := SimplexSpline.mem_polyFun2_iff.mp hp
  let f : Fin 2 → MvPolynomial (Fin 2) ℝ := fun k ↦
    SimplexSpline.affineToMvPoly ((EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap.toAffineMap.comp φ)
  have hfdeg : ∀ k : Fin 2, (f k).totalDegree ≤ 1 := fun k ↦
    SimplexSpline.totalDegree_affineToMvPoly_le _
  refine SimplexSpline.mem_polyFun2_iff.mpr
    ⟨MvPolynomial.aeval f P, MvPolynomial.aeval_mem_restrictTotalDegree hfdeg hP, ?_⟩
  ext x
  rw [Function.comp_apply, SimplexSpline.polyEval2_apply, SimplexSpline.polyEval2_apply]
  have hcomp :
      (MvPolynomial.eval (fun i ↦ x i)).comp (MvPolynomial.aeval f).toRingHom =
        MvPolynomial.eval (fun k ↦ φ x k) := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun k ↦ ?_)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
      MvPolynomial.eval_X, f]
    exact SimplexSpline.polyEval2_affineToMvPoly
      ((EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap.toAffineMap.comp φ) x
  exact congrArg (fun ψ : MvPolynomial (Fin 2) ℝ →+* ℝ ↦ ψ P) hcomp

/-- $\mathfrak{S}_3$ action on functions on `T.closedSimplex` induced by `Quadrature.triPermEquiv`.
-/
noncomputable def permOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (s : T.closedSimplex → ℝ) : T.closedSimplex → ℝ :=
  fun x ↦ s ⟨Quadrature.triPermEquiv T σ x.1,
    (Quadrature.triPermEquiv_mem_closedSimplex_iff T σ).mpr x.2⟩

@[simp]
theorem permOnTriangle_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (s : T.closedSimplex → ℝ) (x : T.closedSimplex) :
    permOnTriangle T σ s x = s ⟨Quadrature.triPermEquiv T σ x.1,
      (Quadrature.triPermEquiv_mem_closedSimplex_iff T σ).mpr x.2⟩ := by rfl

/-- Zero extension intertwines `permOnTriangle T σ` with precomposition by `triPermEquiv T σ`. -/
theorem extendZeroLinear_permOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (s : T.closedSimplex → ℝ) :
    extendZeroLinear T (permOnTriangle T σ s) =
      extendZeroLinear T s ∘ Quadrature.triPermEquiv T σ := by
  ext x
  by_cases hx : x ∈ T.closedSimplex
  · have hx' : Quadrature.triPermEquiv T σ x ∈ T.closedSimplex :=
      (Quadrature.triPermEquiv_mem_closedSimplex_iff T σ).mpr hx
    simp [hx, hx']
  · have hx' : Quadrature.triPermEquiv T σ x ∉ T.closedSimplex :=
      mt (Quadrature.triPermEquiv_mem_closedSimplex_iff T σ).mp hx
    simp [hx, hx']

/-- `Quadrature.triPermEquiv T σ` maps every Clough--Tocher micro-triangle into another
Clough--Tocher micro-triangle. -/
theorem exists_cloughTocherSplit_perm (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (τ : Fin 3) :
    ∃ τ' : Fin 3, ∀ x ∈ (cloughTocherSplit T τ).closedSimplex,
      Quadrature.triPermEquiv T σ x ∈ (cloughTocherSplit T τ').closedSimplex := by
  let c : Fin 3 := σ (τ + 2)
  let τ' : Fin 3 := c - 2
  refine ⟨τ', fun x hx ↦ ?_⟩
  obtain ⟨ha, hb, hc⟩ := (mem_cloughTocherSplit_closedSimplex_iff T τ).mp hx
  rw [mem_cloughTocherSplit_closedSimplex_iff]
  have hc_eq : τ' + 2 = σ (τ + 2) := sub_add_cancel c 2
  have h1_all : ∀ m : Fin 3, m ≠ m + 2 := by decide
  have h2_all : ∀ m : Fin 3, m + 1 ≠ m + 2 := by decide
  have hs1 : σ.symm τ' ≠ τ + 2 := fun e ↦
    h1_all τ' (by rw [hc_eq, ← e, σ.apply_symm_apply])
  have hs2 : σ.symm (τ' + 1) ≠ τ + 2 := fun e ↦
    h2_all τ' (by rw [hc_eq, ← e, σ.apply_symm_apply])
  rw [baryCoord_triPermEquiv, baryCoord_triPermEquiv, baryCoord_triPermEquiv, hc_eq,
    σ.symm_apply_apply]
  have hle : ∀ m : Fin 3, m ≠ τ + 2 → baryCoord T (τ + 2) x ≤ baryCoord T m x := by
    intro m hm
    fin_cases τ <;> fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
        at hb hc hm ⊢
    all_goals try exact absurd rfl hm
    all_goals first | exact hb | exact hc
  exact ⟨ha, hle _ hs1, hle _ hs2⟩

/-- `ctSplineSpace T ρ d` is invariant under `permOnTriangle T σ` for all `σ ∈ S₃`. -/
theorem permOnTriangle_mem_ctSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) {ρ d : ℕ} {s : T.closedSimplex → ℝ}
    (hs : s ∈ ctSplineSpace T ρ d) :
    permOnTriangle T σ s ∈ ctSplineSpace T ρ d := by
  rw [ctSplineSpace_def, mem_splineSpace_iff] at hs ⊢
  obtain ⟨F, hFs, hFr, hFp⟩ := hs
  have hcont_aff : ContDiff ℝ (⊤ : WithTop ℕ∞) (Quadrature.triPermEquiv T σ) := by
    rw [show (Quadrature.triPermEquiv T σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        fun x ↦ (Quadrature.triPermEquiv T σ).linear.toContinuousLinearEquiv x +
          Quadrature.triPermEquiv T σ 0 from funext fun x ↦ by
      simpa [vadd_eq_add] using (Quadrature.triPermEquiv T σ).map_vadd 0 x]
    exact (Quadrature.triPermEquiv T σ).linear.toContinuousLinearEquiv.contDiff.add contDiff_const
  refine ⟨F ∘ Quadrature.triPermEquiv T σ,
    fun x ↦ hFs ⟨_, (Quadrature.triPermEquiv_mem_closedSimplex_iff T σ).mpr x.2⟩,
    hFr.comp (hcont_aff.of_le le_top).contDiffOn
      (fun _ hx ↦ (Quadrature.triPermEquiv_mem_closedSimplex_iff T σ).mpr hx),
    fun τ ↦ ?_⟩
  obtain ⟨τ', hτ'⟩ := exists_cloughTocherSplit_perm T σ τ
  obtain ⟨p, hp, hpeq⟩ := hFp τ'
  exact ⟨p ∘ (Quadrature.triPermEquiv T σ).toAffineMap,
    comp_affineMap_mem_polyFun2 (Quadrature.triPermEquiv T σ).toAffineMap hp,
    fun x hx ↦ hpeq (Quadrature.triPermEquiv T σ x) (hτ' x hx)⟩

/-- `Quadrature.triPermEquiv T σ` maps every Powell--Sabin micro-triangle into another
Powell--Sabin micro-triangle. -/
theorem exists_powellSabinSplit_perm (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (τ : Fin 6) :
    ∃ τ' : Fin 6, ∀ x ∈ (powellSabinSplit T τ).closedSimplex,
      Quadrature.triPermEquiv T σ x ∈ (powellSabinSplit T τ').closedSimplex := by
  let a := (psChamber τ).1
  let b := (psChamber τ).2.1
  let c := (psChamber τ).2.2
  have hch_all : ∀ t : Fin 6, (psChamber t).1 ≠ (psChamber t).2.1 ∧
      (psChamber t).2.1 ≠ (psChamber t).2.2 ∧ (psChamber t).1 ≠ (psChamber t).2.2 := by decide
  obtain ⟨hab, hbc, hac⟩ := hch_all τ
  have hex : ∃ τ' : Fin 6, psChamber τ' = (σ a, σ b, σ c) := by
    have h1 : σ a ≠ σ b := σ.injective.ne hab
    have h2 : σ b ≠ σ c := σ.injective.ne hbc
    have h3 : σ a ≠ σ c := σ.injective.ne hac
    revert h1 h2 h3
    generalize σ a = u, σ b = v, σ c = w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> intro h1 h2 h3
    all_goals try exact absurd rfl h1
    all_goals try exact absurd rfl h2
    all_goals try exact absurd rfl h3
    exacts [⟨0, rfl⟩, ⟨5, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩]
  obtain ⟨τ', hτ'⟩ := hex
  refine ⟨τ', fun x hx ↦ ?_⟩
  have hm := (mem_powellSabinSplit_closedSimplex_iff T τ).mp hx
  rw [mem_powellSabinSplit_closedSimplex_iff, hτ', baryCoord_triPermEquiv, baryCoord_triPermEquiv,
    baryCoord_triPermEquiv, σ.symm_apply_apply, σ.symm_apply_apply, σ.symm_apply_apply]
  exact hm

/-- `psSplineSpace T ρ d` is invariant under `permOnTriangle T σ` for all `σ ∈ S₃`. -/
theorem permOnTriangle_mem_psSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) {ρ d : ℕ} {s : T.closedSimplex → ℝ}
    (hs : s ∈ psSplineSpace T ρ d) :
    permOnTriangle T σ s ∈ psSplineSpace T ρ d := by
  rw [psSplineSpace_def, mem_splineSpace_iff] at hs ⊢
  obtain ⟨F, hFs, hFr, hFp⟩ := hs
  have hcont_aff : ContDiff ℝ (⊤ : WithTop ℕ∞) (Quadrature.triPermEquiv T σ) := by
    rw [show (Quadrature.triPermEquiv T σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        fun x ↦ (Quadrature.triPermEquiv T σ).linear.toContinuousLinearEquiv x +
          Quadrature.triPermEquiv T σ 0 from funext fun x ↦ by
      simpa [vadd_eq_add] using (Quadrature.triPermEquiv T σ).map_vadd 0 x]
    exact (Quadrature.triPermEquiv T σ).linear.toContinuousLinearEquiv.contDiff.add contDiff_const
  refine ⟨F ∘ Quadrature.triPermEquiv T σ,
    fun x ↦ hFs ⟨_, (Quadrature.triPermEquiv_mem_closedSimplex_iff T σ).mpr x.2⟩,
    hFr.comp (hcont_aff.of_le le_top).contDiffOn
      (fun _ hx ↦ (Quadrature.triPermEquiv_mem_closedSimplex_iff T σ).mpr hx),
    fun τ ↦ ?_⟩
  obtain ⟨τ', hτ'⟩ := exists_powellSabinSplit_perm T σ τ
  obtain ⟨p, hp, hpeq⟩ := hFp τ'
  exact ⟨p ∘ (Quadrature.triPermEquiv T σ).toAffineMap,
    comp_affineMap_mem_polyFun2 (Quadrature.triPermEquiv T σ).toAffineMap hp,
    fun x hx ↦ hpeq (Quadrature.triPermEquiv T σ x) (hτ' x hx)⟩

/-- **Split-line smoothing cofactor bridge for `normAreaSpline`**: if `W` is an open neighborhood
of `x₀` with `ℓ x₀ = 0` (`ℓ.linear ≠ 0`), `normAreaSpline T K` agrees with `polyEval2 Ppos` on
`W ∩ {ℓ > 0}` and with `polyEval2 Pneg` on `W ∩ {ℓ < 0}`, `x₀` lies on no other knotline of `K`,
and `knotCountOnLine K ℓ + ρ ≤ d + 1`, then `(affineToMvPoly ℓ) ^ (ρ + 1)` divides `Ppos - Pneg`. -/
theorem dvd_pow_of_normAreaSpline_across_line
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d ρ : ℕ}
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀W : x₀ ∈ W) (hx₀ : ℓ x₀ = 0)
    (hother : ∀ a b : Fin (d + 3), K a ≠ K b → ¬ (ℓ (K a) = 0 ∧ ℓ (K b) = 0) →
      SimplexSpline.signedArea (K a) (K b) x₀ ≠ 0)
    (hmult : SimplexSpline.knotCountOnLine K ℓ + ρ ≤ d + 1)
    {Ppos Pneg : MvPolynomial (Fin 2) ℝ}
    (hpos : ∀ x ∈ W, 0 < ℓ x → normAreaSpline T K x = SimplexSpline.polyEval2 Ppos x)
    (hneg : ∀ x ∈ W, ℓ x < 0 → normAreaSpline T K x = SimplexSpline.polyEval2 Pneg x) :
    (SimplexSpline.affineToMvPoly ℓ) ^ (ρ + 1) ∣ (Ppos - Pneg) := by
  obtain ⟨ε, hε, hcd⟩ := SimplexSpline.contDiffOn_areaSpline_across_line (triAreaOf T) K hℓ hx₀
    hother (by omega)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := W ∩ Metric.ball x₀ ε
  have hU : IsOpen U := hW.inter Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := ⟨hx₀W, Metric.mem_ball_self hε⟩
  have hcd_ρ : ContDiffOn ℝ ρ (normAreaSpline T K) U := by
    rw [show normAreaSpline T K = SimplexSpline.areaSpline (triAreaOf T) K from
      funext (normAreaSpline_def T K)]
    exact (hcd.mono Set.inter_subset_right).of_le (by exact_mod_cast (by omega :
      ρ ≤ d + 1 - SimplexSpline.knotCountOnLine K ℓ))
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), ℓ.linear u ≠ 0 := by
    by_contra! hall; exact hℓ (LinearMap.ext hall)
  let v : EuclideanSpace ℝ (Fin 2) := if 0 < ℓ.linear u then u else -u
  have hv_pos : 0 < ℓ.linear v := by
    dsimp [v]; split_ifs with h
    · exact h
    · simp only [map_neg, Left.neg_pos_iff]; exact lt_of_le_of_ne (not_lt.mp h) hu
  have hon_line : ∀ x ∈ U, ℓ x = 0 → normAreaSpline T K x = SimplexSpline.polyEval2 Ppos x := by
    intro x hxU hx0
    have hcont_line : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
    have htend0 : Filter.Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
      simpa using (hcont_line.continuousAt (x := (0 : ℝ))).tendsto
    have htend_pos : Filter.Tendsto (fun t : ℝ ↦ x + t • v) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 x) :=
      htend0.mono_left nhdsWithin_le_nhds
    have hmemU : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), x + t • v ∈ U :=
      htend_pos.eventually (hU.mem_nhds hxU)
    have hev : (fun t : ℝ ↦ normAreaSpline T K (x + t • v)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun t ↦ SimplexSpline.polyEval2 Ppos (x + t • v) := by
      filter_upwards [hmemU, self_mem_nhdsWithin] with t htU (ht : 0 < t)
      have hℓt : 0 < ℓ (x + t • v) := by
        have h1 := ℓ.map_vadd x (t • v)
        simp only [vadd_eq_add, hx0, map_smul, smul_eq_mul, add_zero] at h1
        rw [add_comm x, h1]; exact mul_pos ht hv_pos
      exact hpos (x + t • v) htU.1 hℓt
    have hc1 := (hcd_ρ.continuousOn.continuousAt (hU.mem_nhds hxU)).tendsto.comp htend_pos
    have hc2 := ((SimplexSpline.contDiff_polyEval2 Ppos).continuous.continuousAt.tendsto).comp
      htend_pos
    exact tendsto_nhds_unique hc1 (hc2.congr' hev.symm)
  have hpiece : ContDiffOn ℝ ρ
      (fun x ↦ if 0 ≤ ℓ x then SimplexSpline.polyEval2 (Ppos - Pneg) x else 0) U := by
    refine (hcd_ρ.sub ((SimplexSpline.contDiff_polyEval2 Pneg).of_le le_top).contDiffOn).congr
      fun x hxU ↦ ?_
    rcases lt_trichotomy (ℓ x) 0 with hlt | heq | hgt
    · simp only [not_le.mpr hlt, ↓reduceIte, hneg x hxU.1 hlt, sub_self]
    · simp only [heq.symm.le, ↓reduceIte, hon_line x hxU heq, map_sub, Pi.sub_apply]
    · simp only [hgt.le, ↓reduceIte, hpos x hxU.1 hgt, map_sub, Pi.sub_apply]
  exact SimplexSpline.dvd_pow_of_contDiffOn_piecewise_line hℓ hU ⟨x₀, hx₀U, hx₀⟩ hpiece

end IntegrationSymmetryAndCofactor

end Papers.arxiv_2412_06678
