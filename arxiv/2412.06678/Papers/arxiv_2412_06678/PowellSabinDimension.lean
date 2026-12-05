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

public import Papers.arxiv_2412_06678.StarDimension

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Dimension of Spline Spaces on the Uniform Powell--Sabin 6-Split

This module proves Proposition 4.1 (`\label{eq:PS-dim-full}`, lines 651--669) and the odd-degree
maximal-smoothness dimension identity from Remark 4.7 (line 788) of Eddargani, Manni, and Speleers
(`arXiv:2412.06678`) from first principles under standard Lean axioms (without axiomatizing
Theorem 9.3 of Lai and Schumaker):

1. **Smoothing cofactors across the six interior rays of $\Delta_{\mathrm{PS}}$**:
   Around `Quadrature.type0Point T`, the six interior rays of `powellSabinSplit T` form three
   collinear pairs along `medianLine T 0`, `medianLine T 1`, and `medianLine T 2`. Extracting
   smoothing cofactors across the three vertex rays (`Qv`) and three midpoint rays (`Qm`) and
   telescoping around the 6-cycle yields `Qv - Qm ∈ medianSyzygy T ρ (d - ρ - 1)` with `Qm`
   unconstrained, establishing the linear equivalence `psSplineEquiv`.
2. **Exact dimension formulas**:
   - `psSplineSpace_eq_polyOnTriangle_of_le`: $\mathbb{S}^\rho_d(\Delta_{\mathrm{PS}}) =
     \mathbb{P}_d(T)$ whenever $d \le \rho$.
   - `finrank_psSplineSpace` and `finrank_psSplineSpace_int`:
     $$\dim \mathbb{S}^\rho_d(\Delta_{\mathrm{PS}}) = \binom{\rho+2}{2} +
       6 \binom{d-\rho+1}{2} + \sum_{j=1}^{d-\rho} \max\{\rho + 1 - 2j, 0\}.$$
   - `finrank_psSplineSpace_maxSmooth`: $\dim \mathbb{S}^{2r-1}_{2r}(\Delta_{\mathrm{PS}}) =
     \dim \mathbb{P}_{2r}(T) + 3$ for $r \ge 1$, with explicit values $9, 18, 31$ for $r = 1, 2, 3$
     (`finrank_psSplineSpace_examples`, line 668).
   - `finrank_psSplineSpace_odd` (Remark 4.7, line 788):
     $\dim \mathbb{S}^{2r}_{2r+1}(\Delta_{\mathrm{PS}}) = \dim \mathbb{P}_{2r+1}(T) + 3$ for
     $r \ge 1$.

## Main declarations

- `Papers.arxiv_2412_06678.psSplineSpace_eq_polyOnTriangle_of_le`
- `Papers.arxiv_2412_06678.psSplineEquiv`
- `Papers.arxiv_2412_06678.instModuleFinitePsSplineSpace`
- `Papers.arxiv_2412_06678.finrank_psSplineSpace`
- `Papers.arxiv_2412_06678.finrank_psSplineSpace_int`
- `Papers.arxiv_2412_06678.finrank_psSplineSpace_maxSmooth`
- `Papers.arxiv_2412_06678.finrank_psSplineSpace_examples`
- `Papers.arxiv_2412_06678.finrank_psSplineSpace_odd`

## Source correspondence

- `EMS_MCOM_final.tex`, Proposition 4.1 (`\label{eq:PS-dim-full}`,
  lines 651--669) and Remark 4.7 (line 788).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06678

open Finset Set

section PowellSabinDimension

private noncomputable def psVertOpen (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < baryCoord T (i + 1) x ∧ 0 < baryCoord T (i + 2) x ∧
    baryCoord T (i + 1) x < baryCoord T i x ∧ baryCoord T (i + 2) x < baryCoord T i x}

private noncomputable def psMidOpen (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < baryCoord T i x ∧
    baryCoord T i x < baryCoord T (i + 1) x ∧ baryCoord T i x < baryCoord T (i + 2) x}

private lemma isOpen_psVertOpen (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    IsOpen (psVertOpen T i) :=
  (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter <|
    (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter <|
      (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
        (SimplexSpline.contDiff_affineMap _).continuous).inter
      (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
        (SimplexSpline.contDiff_affineMap _).continuous)

private lemma isOpen_psMidOpen (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    IsOpen (psMidOpen T i) :=
  (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter <|
    (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
      (SimplexSpline.contDiff_affineMap _).continuous).inter
    (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
      (SimplexSpline.contDiff_affineMap _).continuous)

private lemma exists_mem_psVertOpen_median_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : ∃ x₀ ∈ psVertOpen T i, medianLine T i x₀ = 0 := by
  let w : Fin 3 → ℝ := fun k ↦ if k = i then (2 / 3 : ℝ) else 1 / 6
  have hw : ∑ k : Fin 3, w k = 1 := by fin_cases i <;> norm_num [w, Fin.sum_univ_three]
  refine ⟨Quadrature.triPoint T w, ?_, ?_⟩
  · change 0 < baryCoord T _ _ ∧ 0 < baryCoord T _ _ ∧
      baryCoord T _ _ < baryCoord T _ _ ∧ baryCoord T _ _ < baryCoord T _ _
    simp only [baryCoord_triPoint T hw]; fin_cases i <;> norm_num [w]
  · simp only [medianLine_apply, baryCoord_triPoint T hw]; fin_cases i <;> norm_num [w]

private lemma exists_mem_psMidOpen_median_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : ∃ x₀ ∈ psMidOpen T i, medianLine T i x₀ = 0 := by
  let w : Fin 3 → ℝ := fun k ↦ if k = i then (1 / 6 : ℝ) else 5 / 12
  have hw : ∑ k : Fin 3, w k = 1 := by fin_cases i <;> norm_num [w, Fin.sum_univ_three]
  refine ⟨Quadrature.triPoint T w, ?_, ?_⟩
  · change 0 < baryCoord T _ _ ∧ baryCoord T _ _ < baryCoord T _ _ ∧
      baryCoord T _ _ < baryCoord T _ _
    simp only [baryCoord_triPoint T hw]; fin_cases i <;> norm_num [w]
  · simp only [medianLine_apply, baryCoord_triPoint T hw]; fin_cases i <;> norm_num [w]

private lemma psVertOpen_subset_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : psVertOpen T i ⊆ T.closedSimplex := fun x ⟨h1, h2, h3, _⟩ ↦ by
  rw [mem_closedSimplex_iff_baryCoord_nonneg]; intro j
  fin_cases i <;> fin_cases j <;> dsimp only at h1 h2 h3 ⊢ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
      at h1 h2 h3 ⊢ <;> linarith

private lemma psMidOpen_subset_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : psMidOpen T i ⊆ T.closedSimplex := fun x ⟨h1, h2, h3⟩ ↦ by
  rw [mem_closedSimplex_iff_baryCoord_nonneg]; intro j
  fin_cases i <;> fin_cases j <;> dsimp only at h1 h2 h3 ⊢ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
      at h1 h2 h3 ⊢ <;> linarith

private def psVertPosIdx : Fin 3 → Fin 6 | 0 => 0 | 1 => 2 | 2 => 4
private def psVertNegIdx : Fin 3 → Fin 6 | 0 => 5 | 1 => 1 | 2 => 3
private def psMidPosIdx : Fin 3 → Fin 6 | 0 => 2 | 1 => 4 | 2 => 0
private def psMidNegIdx : Fin 3 → Fin 6 | 0 => 3 | 1 => 5 | 2 => 1

private lemma psVertOpen_mem_sides (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ psVertOpen T i) :
    (0 ≤ medianLine T i x → x ∈ (powellSabinSplit T (psVertPosIdx i)).closedSimplex) ∧
    (medianLine T i x < 0 → x ∈ (powellSabinSplit T (psVertNegIdx i)).closedSimplex) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · rw [medianLine_apply] at hm
    fin_cases i <;> dsimp only [psVertPosIdx] at h1 h2 h3 h4 hm ⊢ <;>
      rw [mem_powellSabinSplit_closedSimplex_iff, psChamber_def] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
        at h1 h2 h3 h4 hm ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  · rw [medianLine_apply] at hm
    fin_cases i <;> dsimp only [psVertNegIdx] at h1 h2 h3 h4 hm ⊢ <;>
      rw [mem_powellSabinSplit_closedSimplex_iff, psChamber_def] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
        at h1 h2 h3 h4 hm ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith⟩

private lemma psMidOpen_mem_sides (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ psMidOpen T i) :
    (0 ≤ medianLine T i x → x ∈ (powellSabinSplit T (psMidPosIdx i)).closedSimplex) ∧
    (medianLine T i x < 0 → x ∈ (powellSabinSplit T (psMidNegIdx i)).closedSimplex) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · rw [medianLine_apply] at hm
    fin_cases i <;> dsimp only [psMidPosIdx] at h1 h2 h3 hm ⊢ <;>
      rw [mem_powellSabinSplit_closedSimplex_iff, psChamber_def] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
        at h1 h2 h3 hm ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  · rw [medianLine_apply] at hm
    fin_cases i <;> dsimp only [psMidNegIdx] at h1 h2 h3 hm ⊢ <;>
      rw [mem_powellSabinSplit_closedSimplex_iff, psChamber_def] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
        at h1 h2 h3 hm ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith⟩

private lemma ps_piecewise_contDiffOn (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {ρ d : ℕ} (s : splineSpace T (powellSabinSplit T) ρ d)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_sub : U ⊆ T.closedSimplex)
    (i : Fin 3) (τpos τneg : Fin 6)
    (hpos : ∀ x ∈ U, 0 ≤ medianLine T i x → x ∈ (powellSabinSplit T τpos).closedSimplex)
    (hneg : ∀ x ∈ U, medianLine T i x < 0 → x ∈ (powellSabinSplit T τneg).closedSimplex) :
    let P := piecePolyMap T (powellSabinSplit T) (powellSabinSplit_subset_closedSimplex T) ρ d
    ContDiffOn ℝ ρ
      (fun x ↦ if 0 ≤ medianLine T i x then
        SimplexSpline.polyEval2 ((P τpos s).1 - (P τneg s).1) x else 0) U := by
  intro P
  obtain ⟨F, hFs, hFr, _⟩ := (mem_splineSpace_iff T).mp s.2
  refine ((hFr.mono hU_sub).sub
    ((SimplexSpline.contDiff_polyEval2 (P τneg s).1).of_le le_top).contDiffOn).congr fun x hx ↦ ?_
  have hxT := hU_sub hx
  by_cases hm : 0 ≤ medianLine T i x
  · have hp := piecePolyMap_eval T (powellSabinSplit T)
      (powellSabinSplit_subset_closedSimplex T) s τpos (hpos x hx hm)
    simp only [hm, ↓reduceIte, hFs ⟨x, hxT⟩, hp, map_sub, Pi.sub_apply, P]
  · have hn := piecePolyMap_eval T (powellSabinSplit T)
      (powellSabinSplit_subset_closedSimplex T) s τneg (hneg x hx (not_le.mp hm))
    simp only [hm, ↓reduceIte, hFs ⟨x, hxT⟩, hn, P, sub_self]

/-- When `d ≤ ρ`, `psSplineSpace T ρ d` collapses to `polyOnTriangle T d`. -/
theorem psSplineSpace_eq_polyOnTriangle_of_le (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {ρ d : ℕ} (hdr : d ≤ ρ) : psSplineSpace T ρ d = polyOnTriangle T d := by
  rw [psSplineSpace_def]
  refine le_antisymm (fun s hs ↦ ?_) (polyOnTriangle_le_splineSpace T (powellSabinSplit T) ρ d)
  let s' : splineSpace T (powellSabinSplit T) ρ d := ⟨s, hs⟩
  let P := piecePolyMap T (powellSabinSplit T) (powellSabinSplit_subset_closedSimplex T) ρ d
  have hv_eq : ∀ i : Fin 3, (P (psVertPosIdx i) s').1 = (P (psVertNegIdx i) s').1 := fun i ↦
    sub_eq_zero.mp <| SimplexSpline.eq_zero_of_contDiffOn_piecewise_line_of_le hdr
      (medianLine_linear_ne_zero T i) (isOpen_psVertOpen T i)
      (exists_mem_psVertOpen_median_zero T i)
      (Submodule.sub_mem _ (P _ s').2 (P _ s').2)
      (ps_piecewise_contDiffOn T s' (psVertOpen_subset_closedSimplex T i) i _ _
        (fun x hx ↦ (psVertOpen_mem_sides T i hx).1)
        (fun x hx ↦ (psVertOpen_mem_sides T i hx).2))
  have hm_eq : ∀ i : Fin 3, (P (psMidPosIdx i) s').1 = (P (psMidNegIdx i) s').1 := fun i ↦
    sub_eq_zero.mp <| SimplexSpline.eq_zero_of_contDiffOn_piecewise_line_of_le hdr
      (medianLine_linear_ne_zero T i) (isOpen_psMidOpen T i)
      (exists_mem_psMidOpen_median_zero T i)
      (Submodule.sub_mem _ (P _ s').2 (P _ s').2)
      (ps_piecewise_contDiffOn T s' (psMidOpen_subset_closedSimplex T i) i _ _
        (fun x hx ↦ (psMidOpen_mem_sides T i hx).1)
        (fun x hx ↦ (psMidOpen_mem_sides T i hx).2))
  have h05 : (P 5 s').1 = (P 0 s').1 := (hv_eq 0).symm
  have h01 : (P 1 s').1 = (P 0 s').1 := (hm_eq 2).symm
  have h21 : (P 2 s').1 = (P 0 s').1 := (hv_eq 1).trans h01
  have h23 : (P 3 s').1 = (P 0 s').1 := (hm_eq 0).symm.trans h21
  have h45 : (P 4 s').1 = (P 0 s').1 := (hm_eq 1).trans h05
  refine (mem_polyOnTriangle_iff T).mpr ⟨SimplexSpline.polyEval2 (P 0 s').1,
    SimplexSpline.mem_polyFun2_iff.mpr ⟨(P 0 s').1, (P 0 s').2, rfl⟩, ?_⟩
  ext ⟨x, hx⟩
  have hx' := hx
  rw [← triDomain_powellSabinSplit T, SimplexSpline.mem_triDomain_iff] at hx'
  obtain ⟨τ, hτ⟩ := hx'
  have hval := piecePolyMap_eval T (powellSabinSplit T)
    (powellSabinSplit_subset_closedSimplex T) s' τ hτ
  rw [restrictTriangle_apply]
  change SimplexSpline.polyEval2 (P 0 s').1 x = s'.1 ⟨x, hx⟩
  rw [hval]
  fin_cases τ
  · rfl
  · change _ = SimplexSpline.polyEval2 (P 1 s').1 x; rw [h01]
  · change _ = SimplexSpline.polyEval2 (P 2 s').1 x; rw [h21]
  · change _ = SimplexSpline.polyEval2 (P 3 s').1 x; rw [h23]
  · change _ = SimplexSpline.polyEval2 (P 4 s').1 x; rw [h45]
  · change _ = SimplexSpline.polyEval2 (P 5 s').1 x; rw [h05]

private def psAdjMedIdx (τ : Fin 6) : Fin 3 :=
  match τ with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 1 | 5 => 0

private lemma ps_median_zero_on_adj_inter (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (τ : Fin 6) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (powellSabinSplit T τ).closedSimplex ∩
      (powellSabinSplit T (τ + 1)).closedSimplex) :
    medianLine T (psAdjMedIdx τ) x = 0 := by
  have hseg_v : ∀ (i : Fin 3),
      x ∈ segment ℝ (T.points i) (Quadrature.type0Point T) → medianLine T i x = 0 := by
    rintro i ⟨a, b, _, _, hab, rfl⟩
    rw [show a • T.points i + b • Quadrature.type0Point T =
        AffineMap.lineMap (Quadrature.type0Point T) (T.points i) a by
      rw [AffineMap.lineMap_apply_module, show 1 - a = b by linarith, add_comm]]
    rw [AffineMap.apply_lineMap, medianLine_type0Point, medianLine_point_self]; simp
  have hseg_m : ∀ (i : Fin 3),
      x ∈ segment ℝ (edgeMidpoint T i) (Quadrature.type0Point T) →
      medianLine T (i + 2) x = 0 := by
    rintro i ⟨a, b, _, _, hab, rfl⟩
    rw [show a • edgeMidpoint T i + b • Quadrature.type0Point T =
        AffineMap.lineMap (Quadrature.type0Point T) (edgeMidpoint T i) a by
      rw [AffineMap.lineMap_apply_module, show 1 - a = b by linarith, add_comm]]
    rw [AffineMap.apply_lineMap, medianLine_type0Point]
    have hm0 : medianLine T (i + 2) (edgeMidpoint T i) = 0 := by
      fin_cases i <;> simp [medianLine_apply]
    rw [hm0]; simp
  fin_cases τ
  · exact hseg_m 0 ((powellSabinSplit_inter_midpointRay T 0) ▸ hx)
  · exact hseg_v 1 ((powellSabinSplit_inter_vertexRay T 1) ▸ ⟨hx.2, hx.1⟩)
  · exact hseg_m 1 ((powellSabinSplit_inter_midpointRay T 1) ▸ hx)
  · exact hseg_v 2 ((powellSabinSplit_inter_vertexRay T 2) ▸ ⟨hx.2, hx.1⟩)
  · exact hseg_m 2 ((powellSabinSplit_inter_midpointRay T 2) ▸ hx)
  · exact hseg_v 0 ((powellSabinSplit_inter_vertexRay T 0) ▸ ⟨hx.2, hx.1⟩)

/-- **Syzygy-decomposed linear isomorphism for `psSplineSpace T ρ d` (`0 ≤ ρ < d`)**:
extracting the three midpoint-ray smoothing cofactors
`Qm : Fin 3 → restrictTotalDegree (d - ρ - 1)`, the base piece `P 0`, and the cofactor difference
`Qv - Qm ∈ medianSyzygy T ρ (d - ρ - 1)` yields an ℝ-linear equivalence. -/
noncomputable def psSplineEquiv (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {ρ d : ℕ}
    (hdr : ρ < d) :
    psSplineSpace T ρ d ≃ₗ[ℝ]
      (Fin 3 → MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - ρ - 1)) ×
        (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d × medianSyzygy T ρ (d - ρ - 1)) := by
  refine (LinearEquiv.ofEq (R := ℝ) (psSplineSpace T ρ d)
    (splineSpace T (powellSabinSplit T) ρ d) (psSplineSpace_def T ρ d)).trans
    (?_ : splineSpace T (powellSabinSplit T) ρ d ≃ₗ[ℝ] _)
  let P := piecePolyMap T (powellSabinSplit T) (powellSabinSplit_subset_closedSimplex T) ρ d
  let L : Fin 3 → MvPolynomial (Fin 2) ℝ := fun i ↦
    (SimplexSpline.affineToMvPoly (medianLine T i)) ^ (ρ + 1)
  have hcof_ray : ∀ (s : splineSpace T (powellSabinSplit T) ρ d) (i : Fin 3) (τpos τneg : Fin 6)
      {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
      (hex : ∃ x₀ ∈ U, medianLine T i x₀ = 0) (hU_sub : U ⊆ T.closedSimplex)
      (hpos : ∀ x ∈ U, 0 ≤ medianLine T i x → x ∈ (powellSabinSplit T τpos).closedSimplex)
      (hneg : ∀ x ∈ U, medianLine T i x < 0 → x ∈ (powellSabinSplit T τneg).closedSimplex),
      ∃! Q : MvPolynomial (Fin 2) ℝ,
        Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - ρ - 1) ∧
        (P τpos s).1 - (P τneg s).1 = Q * L i := by
    intro s i τpos τneg U hU hex hU_sub hpos hneg
    obtain ⟨Q, ⟨hQdeg, hQeq, _⟩, hQuniq⟩ :=
      SimplexSpline.existsUnique_cofactor_of_contDiffOn_piecewise_line hdr
        (medianLine_linear_ne_zero T i) hU hex
        (Submodule.sub_mem _ (P τpos s).2 (P τneg s).2)
        (ps_piecewise_contDiffOn T s hU_sub i τpos τneg hpos hneg)
    refine ⟨Q, ⟨hQdeg, hQeq⟩, fun Q' ⟨hQ'deg, hQ'eq⟩ ↦ hQuniq Q' ⟨hQ'deg, hQ'eq, fun x ↦ ?_⟩⟩
    by_cases hm : 0 ≤ medianLine T i x
    · simp only [hm, ↓reduceIte, hQ'eq, SimplexSpline.polyEval2_mul, SimplexSpline.polyEval2_pow,
        SimplexSpline.polyEval2_affineToMvPoly, SimplexSpline.posPow_of_nonneg hm, L]
    · simp only [hm, ↓reduceIte, SimplexSpline.posPow_of_neg (not_le.mp hm), mul_zero]
  have hcof_v : ∀ (s : splineSpace T (powellSabinSplit T) ρ d) (i : Fin 3),
      ∃! Q : MvPolynomial (Fin 2) ℝ,
        Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - ρ - 1) ∧
        (P (psVertPosIdx i) s).1 - (P (psVertNegIdx i) s).1 = Q * L i :=
    fun s i ↦ hcof_ray s i _ _ (isOpen_psVertOpen T i) (exists_mem_psVertOpen_median_zero T i)
      (psVertOpen_subset_closedSimplex T i)
      (fun x hx ↦ (psVertOpen_mem_sides T i hx).1)
      (fun x hx ↦ (psVertOpen_mem_sides T i hx).2)
  have hcof_m : ∀ (s : splineSpace T (powellSabinSplit T) ρ d) (i : Fin 3),
      ∃! Q : MvPolynomial (Fin 2) ℝ,
        Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - ρ - 1) ∧
        (P (psMidPosIdx i) s).1 - (P (psMidNegIdx i) s).1 = Q * L i :=
    fun s i ↦ hcof_ray s i _ _ (isOpen_psMidOpen T i) (exists_mem_psMidOpen_median_zero T i)
      (psMidOpen_subset_closedSimplex T i)
      (fun x hx ↦ (psMidOpen_mem_sides T i hx).1)
      (fun x hx ↦ (psMidOpen_mem_sides T i hx).2)
  let Qv : splineSpace T (powellSabinSplit T) ρ d → Fin 3 →
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - ρ - 1) :=
    fun s i ↦ ⟨(hcof_v s i).choose, (hcof_v s i).choose_spec.1.1⟩
  let Qm : splineSpace T (powellSabinSplit T) ρ d → Fin 3 →
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - ρ - 1) :=
    fun s i ↦ ⟨(hcof_m s i).choose, (hcof_m s i).choose_spec.1.1⟩
  have hQv_eq : ∀ s i, (P (psVertPosIdx i) s).1 - (P (psVertNegIdx i) s).1 = (Qv s i).1 * L i :=
    fun s i ↦ (hcof_v s i).choose_spec.1.2
  have hQm_eq : ∀ s i, (P (psMidPosIdx i) s).1 - (P (psMidNegIdx i) s).1 = (Qm s i).1 * L i :=
    fun s i ↦ (hcof_m s i).choose_spec.1.2
  have hS_syz : ∀ s, (Qv s - Qm s) ∈ medianSyzygy T ρ (d - ρ - 1) := fun s ↦ by
    rw [mem_medianSyzygy_iff, Fin.sum_univ_three]
    have v0 := hQv_eq s 0; have v1 := hQv_eq s 1; have v2 := hQv_eq s 2
    have m0 := hQm_eq s 0; have m1 := hQm_eq s 1; have m2 := hQm_eq s 2
    dsimp only [psVertPosIdx, psVertNegIdx, psMidPosIdx, psMidNegIdx, L] at v0 v1 v2 m0 m1 m2
    simp only [Pi.sub_apply, Submodule.coe_sub]
    linear_combination (m0 - v0) + (m1 - v1) + (m2 - v2)
  have hQv_add : ∀ s₁ s₂ i, Qv (s₁ + s₂) i = Qv s₁ i + Qv s₂ i := fun s₁ s₂ i ↦ Subtype.ext <|
    (hcof_v (s₁ + s₂) i).unique (hcof_v (s₁ + s₂) i).choose_spec.1
      ⟨Submodule.add_mem _ (Qv s₁ i).2 (Qv s₂ i).2, by
        simp only [map_add, Submodule.coe_add, add_mul]
        linear_combination hQv_eq s₁ i + hQv_eq s₂ i⟩
  have hQm_add : ∀ s₁ s₂ i, Qm (s₁ + s₂) i = Qm s₁ i + Qm s₂ i := fun s₁ s₂ i ↦ Subtype.ext <|
    (hcof_m (s₁ + s₂) i).unique (hcof_m (s₁ + s₂) i).choose_spec.1
      ⟨Submodule.add_mem _ (Qm s₁ i).2 (Qm s₂ i).2, by
        simp only [map_add, Submodule.coe_add, add_mul]
        linear_combination hQm_eq s₁ i + hQm_eq s₂ i⟩
  have hQv_smul : ∀ (r : ℝ) s i, Qv (r • s) i = r • Qv s i := fun r s i ↦ Subtype.ext <|
    (hcof_v (r • s) i).unique (hcof_v (r • s) i).choose_spec.1
      ⟨Submodule.smul_mem _ r (Qv s i).2, by
        simp only [map_smul, Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul]
        linear_combination MvPolynomial.C r * hQv_eq s i⟩
  have hQm_smul : ∀ (r : ℝ) s i, Qm (r • s) i = r • Qm s i := fun r s i ↦ Subtype.ext <|
    (hcof_m (r • s) i).unique (hcof_m (r • s) i).choose_spec.1
      ⟨Submodule.smul_mem _ r (Qm s i).2, by
        simp only [map_smul, Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul]
        linear_combination MvPolynomial.C r * hQm_eq s i⟩
  let buildPieces :
      (Fin 3 → MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - ρ - 1)) ×
        (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d × medianSyzygy T ρ (d - ρ - 1)) →
      Fin 6 → MvPolynomial (Fin 2) ℝ :=
    fun ⟨M, P₀, S⟩ τ ↦ match τ with
      | 0 => P₀.1
      | 1 => P₀.1 - (M 2).1 * L 2
      | 2 => P₀.1 - (M 2).1 * L 2 + ((M 1).1 + (S.1 1).1) * L 1
      | 3 => P₀.1 - (M 2).1 * L 2 + ((M 1).1 + (S.1 1).1) * L 1 - (M 0).1 * L 0
      | 4 => P₀.1 + (S.1 2).1 * L 2 + ((M 1).1 + (S.1 1).1) * L 1 - (M 0).1 * L 0
      | 5 => P₀.1 - ((M 0).1 + (S.1 0).1) * L 0
  have hprod_deg : ∀ {R : MvPolynomial (Fin 2) ℝ}
      (_ : R ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - ρ - 1)) (j : Fin 3),
      R * L j ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := fun {R} hR j ↦ by
    rw [MvPolynomial.mem_restrictTotalDegree] at hR ⊢
    have hLj : (L j).totalDegree ≤ ρ + 1 := (MvPolynomial.totalDegree_pow _ _).trans <| by
      have h1 := SimplexSpline.totalDegree_affineToMvPoly_le (medianLine T j)
      exact (Nat.mul_le_mul_left (ρ + 1) h1).trans (by omega)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hbuild_deg : ∀ w τ, buildPieces w τ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := by
    rintro ⟨M, P₀, S⟩ τ
    have hm0 := hprod_deg (M 0).2 0
    have hm2 := hprod_deg (M 2).2 2
    have hms0 := hprod_deg (Submodule.add_mem _ (M 0).2 (S.1 0).2) 0
    have hms1 := hprod_deg (Submodule.add_mem _ (M 1).2 (S.1 1).2) 1
    have hs2 := hprod_deg (S.1 2).2 2
    fin_cases τ
    · exact P₀.2
    · exact Submodule.sub_mem _ P₀.2 hm2
    · exact Submodule.add_mem _ (Submodule.sub_mem _ P₀.2 hm2) hms1
    · exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ P₀.2 hm2) hms1) hm0
    · exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ P₀.2 hs2) hms1) hm0
    · exact Submodule.sub_mem _ P₀.2 hms0
  have hbuild_v : ∀ w i,
      buildPieces w (psVertPosIdx i) - buildPieces w (psVertNegIdx i) =
        ((w.1 i).1 + (w.2.2.1 i).1) * L i := by
    rintro ⟨M, P₀, S⟩ i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, buildPieces, psVertPosIdx,
        psVertNegIdx] <;> ring
  have hbuild_m : ∀ w i,
      buildPieces w (psMidPosIdx i) - buildPieces w (psMidNegIdx i) = (w.1 i).1 * L i := by
    rintro ⟨M, P₀, S⟩ i
    have hsyz := (mem_medianSyzygy_iff T).mp S.2
    rw [Fin.sum_univ_three] at hsyz
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, buildPieces, psMidPosIdx,
        psMidNegIdx, L]
    · ring
    · linear_combination hsyz
    · ring
  have hbuild_spline : ∀ w,
      ∃ s : splineSpace T (powellSabinSplit T) ρ d,
        ∀ τ (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ (powellSabinSplit T τ).closedSimplex),
          s.1 ⟨x, powellSabinSplit_subset_closedSimplex T τ hx⟩ =
            SimplexSpline.polyEval2 (buildPieces w τ) x := by
    intro w
    classical
    let A : Fin 6 → Set (EuclideanSpace ℝ (Fin 2)) := fun τ ↦ (powellSabinSplit T τ).closedSimplex
    let g : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ := fun τ ↦
      SimplexSpline.polyEval2 (buildPieces w τ)
    have hadj_poly : ∀ τ : Fin 6, ∃ Q : MvPolynomial (Fin 2) ℝ,
        buildPieces w τ - buildPieces w (τ + 1) = Q * L (psAdjMedIdx τ) := by
      intro τ
      fin_cases τ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
          psAdjMedIdx]
      · exact ⟨(w.1 2).1, hbuild_m w 2⟩
      · exact ⟨-((w.1 1).1 + (w.2.2.1 1).1), by
          have h := hbuild_v w 1; dsimp only [psVertPosIdx, psVertNegIdx] at h
          linear_combination -h⟩
      · exact ⟨(w.1 0).1, hbuild_m w 0⟩
      · exact ⟨-((w.1 2).1 + (w.2.2.1 2).1), by
          have h := hbuild_v w 2; dsimp only [psVertPosIdx, psVertNegIdx] at h
          linear_combination -h⟩
      · exact ⟨(w.1 1).1, hbuild_m w 1⟩
      · exact ⟨-((w.1 0).1 + (w.2.2.1 0).1), by
          have h := hbuild_v w 0; dsimp only [psVertPosIdx, psVertNegIdx] at h
          linear_combination -h⟩
    have hadj : ∀ (τ : Fin 6), ∀ k ≤ ρ, ∀ x ∈ A τ ∩ A (τ + 1),
        iteratedFDeriv ℝ k (g τ) x = iteratedFDeriv ℝ k (g (τ + 1)) x := by
      intro τ k hk x hx
      obtain ⟨Q, hQ⟩ := hadj_poly τ
      have hℓ0 : medianLine T (psAdjMedIdx τ) x = 0 := ps_median_zero_on_adj_inter T τ hx
      have hdiff : g τ = g (τ + 1) + SimplexSpline.polyEval2
          (Q * (SimplexSpline.affineToMvPoly (medianLine T (psAdjMedIdx τ))) ^ (ρ + 1)) := by
        dsimp only [g, L] at hQ ⊢; rw [← hQ, map_sub]; ext y; simp
      rw [hdiff, iteratedFDeriv_add_apply
          ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top)
          ((SimplexSpline.contDiff_polyEval2 _).contDiffAt.of_le le_top),
        iteratedFDeriv_mul_affineToMvPoly_pow_eq_zero
          (medianLine_linear_ne_zero T (psAdjMedIdx τ)) Q hk hℓ0,
        add_zero]
    have hc_mem : ∀ τ : Fin 6, Quadrature.type0Point T ∈ A τ := fun τ ↦
      powellSabinSplit_points_two T τ ▸ (powellSabinSplit T τ).point_mem_closedSimplex 2
    have hc_eq0 : ∀ (τ : Fin 6), ∀ k ≤ ρ,
        iteratedFDeriv ℝ k (g τ) (Quadrature.type0Point T) =
          iteratedFDeriv ℝ k (g 0) (Quadrature.type0Point T) := by
      intro τ k hk
      have e0 := hadj 0 k hk _ ⟨hc_mem 0, hc_mem 1⟩
      have e1 := hadj 1 k hk _ ⟨hc_mem 1, hc_mem 2⟩
      have e2 := hadj 2 k hk _ ⟨hc_mem 2, hc_mem 3⟩
      have e3 := hadj 3 k hk _ ⟨hc_mem 3, hc_mem 4⟩
      have e4 := hadj 4 k hk _ ⟨hc_mem 4, hc_mem 5⟩
      fin_cases τ
      · rfl
      · exact e0.symm
      · exact (e0.trans e1).symm
      · exact ((e0.trans e1).trans e2).symm
      · exact (((e0.trans e1).trans e2).trans e3).symm
      · exact ((((e0.trans e1).trans e2).trans e3).trans e4).symm
    have hinter : ∀ τ₁ τ₂, ∀ k ≤ ρ, ∀ x ∈ A τ₁ ∩ A τ₂,
        iteratedFDeriv ℝ k (g τ₁) x = iteratedFDeriv ℝ k (g τ₂) x := by
      intro τ₁ τ₂ k hk x hx
      by_cases h12 : τ₁ = τ₂
      · subst h12; rfl
      · by_cases hnext : τ₂ = τ₁ + 1
        · subst hnext; exact hadj τ₁ k hk x hx
        · by_cases hprev : τ₁ = τ₂ + 1
          · subst hprev; exact (hadj τ₂ k hk x ⟨hx.2, hx.1⟩).symm
          · have hx_c : x = Quadrature.type0Point T := Set.mem_singleton_iff.mp
              ((powellSabinSplit_inter_nonadj T h12 hnext hprev) ▸ hx)
            rw [hx_c, hc_eq0 τ₁ k hk, hc_eq0 τ₂ k hk]
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      if hx : ∃ τ : Fin 6, x ∈ A τ then g (Classical.choose hx) x else 0
    have hF_agree : ∀ τ, ∀ x ∈ A τ, F x = g τ x := fun τ x hx ↦ by
      have hex : ∃ t : Fin 6, x ∈ A t := ⟨τ, hx⟩
      simp only [F, hex, ↓reduceDIte]
      have h0 := hinter (Classical.choose hex) τ 0 (Nat.zero_le ρ) x ⟨Classical.choose_spec hex, hx⟩
      simpa [iteratedFDeriv_zero_eq_comp] using congrArg (fun m ↦ m Fin.elim0) h0
    have hF_cd : ContDiffOn ℝ ρ F T.closedSimplex := by
      rw [← triDomain_powellSabinSplit T]
      exact contDiffOn_of_piecewise_closed A
        (fun τ ↦ (powellSabinSplit T τ).isClosed_closedSimplex) ρ F g
        (fun τ ↦ (SimplexSpline.contDiff_polyEval2 _).of_le le_top) hF_agree hinter
    exact ⟨⟨fun x ↦ F x.1, (mem_splineSpace_iff T).mpr ⟨F, fun _ ↦ rfl, hF_cd, fun τ ↦
      ⟨g τ, SimplexSpline.mem_polyFun2_iff.mpr ⟨buildPieces w τ, hbuild_deg w τ, rfl⟩,
        hF_agree τ⟩⟩⟩, fun τ x hx ↦ hF_agree τ x hx⟩
  exact
    { toFun := fun s ↦ (Qm s, (P 0 s, ⟨Qv s - Qm s, hS_syz s⟩))
      map_add' := fun s₁ s₂ ↦ Prod.ext (funext (hQm_add s₁ s₂)) <|
        Prod.ext (map_add (P 0) s₁ s₂) <| Subtype.ext <| funext fun i ↦ by
          simp only [Prod.snd_add, Submodule.coe_add, Pi.sub_apply, Pi.add_apply, hQv_add, hQm_add]
          abel
      map_smul' := fun r s ↦ Prod.ext (funext (hQm_smul r s)) <|
        Prod.ext (map_smul (P 0) r s) <| Subtype.ext <| funext fun i ↦ by
          simp only [RingHom.id_apply, Prod.smul_snd, Submodule.coe_smul_of_tower, Pi.sub_apply,
            Pi.smul_apply, hQv_smul, hQm_smul, smul_sub]
      invFun := fun w ↦ (hbuild_spline w).choose
      left_inv := fun s ↦ by
        let w := (Qm s, (P 0 s, (⟨Qv s - Qm s, hS_syz s⟩ : medianSyzygy T ρ (d - ρ - 1))))
        let s' := (hbuild_spline w).choose
        have hs' := (hbuild_spline w).choose_spec
        refine sub_eq_zero.mp (eq_zero_of_piecePolyMap_eq_zero T (powellSabinSplit T)
          (triDomain_powellSabinSplit T) (powellSabinSplit_subset_closedSimplex T) fun τ ↦ ?_)
        ext1
        refine SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
          (isOpen_openSimplex_triangle (powellSabinSplit T τ))
          (openSimplex_nonempty_triangle (powellSabinSplit T τ)) fun x hx ↦ ?_
        have hxc := (powellSabinSplit T τ).openSimplex_subset_closedSimplex hx
        have hev' := piecePolyMap_eval T (powellSabinSplit T)
          (powellSabinSplit_subset_closedSimplex T) s' τ hxc
        have hev := piecePolyMap_eval T (powellSabinSplit T)
          (powellSabinSplit_subset_closedSimplex T) s τ hxc
        have hpi : buildPieces w τ = (P τ s).1 := by
          have v0 := hQv_eq s 0; have v1 := hQv_eq s 1; have v2 := hQv_eq s 2
          have m0 := hQm_eq s 0; have m2 := hQm_eq s 2
          dsimp only [psVertPosIdx, psVertNegIdx, psMidPosIdx, psMidNegIdx, L] at v0 v1 v2 m0 m2
          fin_cases τ <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, buildPieces, w, L,
              Pi.sub_apply, Submodule.coe_sub]
          · linear_combination m2
          · linear_combination m2 - v1
          · linear_combination m2 - v1 + m0
          · linear_combination m2 - v1 + m0 - v2
          · linear_combination v0
        change SimplexSpline.polyEval2 (P τ (s' - s)).1 x = 0
        rw [map_sub, Submodule.coe_sub, map_sub, Pi.sub_apply, ← hev', ← hev, hs' τ x hxc, hpi,
          hev, sub_self]
      right_inv := fun w ↦ by
        let s := (hbuild_spline w).choose
        have hs := (hbuild_spline w).choose_spec
        have hPs : ∀ τ : Fin 6, (P τ s).1 = buildPieces w τ := fun τ ↦ by
          refine sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
            (isOpen_openSimplex_triangle (powellSabinSplit T τ))
            (openSimplex_nonempty_triangle (powellSabinSplit T τ)) fun x hx ↦ ?_
          have hxc := (powellSabinSplit T τ).openSimplex_subset_closedSimplex hx
          have hev := piecePolyMap_eval T (powellSabinSplit T)
            (powellSabinSplit_subset_closedSimplex T) s τ hxc
          rw [map_sub, Pi.sub_apply, ← hev, hs τ x hxc, sub_self]
        have hQm_w : ∀ i : Fin 3, Qm s i = w.1 i := fun i ↦ Subtype.ext <|
          (hcof_m s i).unique (hcof_m s i).choose_spec.1
            ⟨(w.1 i).2, by rw [hPs, hPs, hbuild_m w i]⟩
        have hQv_w : ∀ i : Fin 3, Qv s i = w.1 i + w.2.2.1 i := fun i ↦ Subtype.ext <|
          (hcof_v s i).unique (hcof_v s i).choose_spec.1
            ⟨Submodule.add_mem _ (w.1 i).2 (w.2.2.1 i).2, by
              rw [hPs, hPs, hbuild_v w i, Submodule.coe_add]⟩
        refine Prod.ext (funext hQm_w) (Prod.ext (Subtype.ext (hPs 0)) ?_)
        refine Subtype.ext (funext fun i ↦ ?_)
        change (Qv s - Qm s) i = w.2.2.1 i
        rw [Pi.sub_apply, hQv_w i, hQm_w i, add_sub_cancel_left] }

/-- `psSplineSpace T ρ d` is finite-dimensional over `ℝ` for all `ρ, d : ℕ`. -/
instance instModuleFinitePsSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ρ d : ℕ) : Module.Finite ℝ (psSplineSpace T ρ d) := by
  by_cases hdr : ρ < d
  · exact Module.Finite.equiv (psSplineEquiv T hdr).symm
  · rw [psSplineSpace_eq_polyOnTriangle_of_le T (not_lt.mp hdr)]
    infer_instance

/-- **Proposition 4.1 (`\label{eq:PS-dim-full}`, `ℕ` formulation)**: exact dimension of
`psSplineSpace T ρ d` for `0 ≤ ρ < d`. -/
theorem finrank_psSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {ρ d : ℕ}
    (hdr : ρ < d) :
    Module.finrank ℝ (psSplineSpace T ρ d) =
      (ρ + 2).choose 2 + 6 * (d - ρ + 1).choose 2 +
        ∑ j ∈ Finset.Icc 1 (d - ρ), ((ρ + 1) - 2 * j) := by
  rw [(psSplineEquiv T hdr).finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    TauCeti.finrank_restrictTotalDegree, Fintype.card_fin,
    show d - ρ - 1 + 2 = d - ρ + 1 by omega,
    ← (ctSplineEquiv T hdr).finrank_eq, finrank_ctSplineSpace T hdr]
  omega

/-- **Proposition 4.1 (`\label{eq:PS-dim-full}`, `ℤ` formulation with explicit `max`)**:
for `0 ≤ ρ < d`,
$$\dim \mathbb{S}^\rho_d(\Delta_{\mathrm{PS}}) = \binom{\rho+2}{2} +
  6 \binom{d-\rho+1}{2} + \sum_{j=1}^{d-\rho} \max\{\rho + 1 - 2j, 0\}.$$ -/
theorem finrank_psSplineSpace_int (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {ρ d : ℕ}
    (hdr : ρ < d) :
    (Module.finrank ℝ (psSplineSpace T ρ d) : ℤ) =
      ((ρ + 2).choose 2 : ℤ) + 6 * ((d - ρ + 1).choose 2 : ℤ) +
        ∑ j ∈ Finset.Icc 1 (d - ρ), max ((ρ : ℤ) + 1 - 2 * (j : ℤ)) 0 := by
  rw [finrank_psSplineSpace T hdr]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  omega

/-- **Maximal-smoothness even-degree dimension on $\Delta_{\mathrm{PS}}$ (line 664)**: for every
`r ≥ 1`, $\dim \mathbb{S}^{2r-1}_{2r}(\Delta_{\mathrm{PS}}) = \dim \mathbb{P}_{2r}(T) + 3$. -/
theorem finrank_psSplineSpace_maxSmooth (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank ℝ (psSplineSpace T (2 * r - 1) (2 * r)) =
      Module.finrank ℝ (polyOnTriangle T (2 * r)) + 3 := by
  have hchoose : (2 * r + 2).choose 2 = (2 * r + 1).choose 2 + (2 * r + 1) := by
    rw [Nat.choose_succ_succ' (2 * r + 1) 1, Nat.choose_one_right, add_comm]
  rw [finrank_psSplineSpace T (by omega : 2 * r - 1 < 2 * r), finrank_polyOnTriangle,
    show 2 * r - 1 + 2 = 2 * r + 1 by omega,
    show 2 * r - (2 * r - 1) = 1 by omega,
    Finset.Icc_self, Finset.sum_singleton, hchoose]
  have hc2 : (1 + 1).choose 2 = 1 := by decide
  rw [hc2]
  omega

/-- **Explicit dimensions of $\mathbb{S}^{2r-1}_{2r}(\Delta_{\mathrm{PS}})$ for $r = 1, 2, 3$
(line 668)**: $6 + 3 = 9$, $15 + 3 = 18$, and $28 + 3 = 31$. -/
theorem finrank_psSplineSpace_examples (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Module.finrank ℝ (psSplineSpace T 1 2) = 9 ∧
    Module.finrank ℝ (psSplineSpace T 3 4) = 18 ∧
    Module.finrank ℝ (psSplineSpace T 5 6) = 31 := by
  have h1 := finrank_psSplineSpace_maxSmooth T (le_refl 1)
  have h2 := finrank_psSplineSpace_maxSmooth T (by norm_num : 1 ≤ 2)
  have h3 := finrank_psSplineSpace_maxSmooth T (by norm_num : 1 ≤ 3)
  rw [finrank_polyOnTriangle] at h1 h2 h3
  exact ⟨by rw [h1]; decide, by rw [h2]; decide, by rw [h3]; decide⟩

/-- **Maximal-smoothness odd-degree dimension on $\Delta_{\mathrm{PS}}$ (Remark 4.7, line 788)**:
for every `r ≥ 1`,
$\dim \mathbb{S}^{2r}_{2r+1}(\Delta_{\mathrm{PS}}) = \dim \mathbb{P}_{2r+1}(T) + 3$. -/
theorem finrank_psSplineSpace_odd (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank ℝ (psSplineSpace T (2 * r) (2 * r + 1)) =
      Module.finrank ℝ (polyOnTriangle T (2 * r + 1)) + 3 := by
  have hchoose : (2 * r + 3).choose 2 = (2 * r + 2).choose 2 + (2 * r + 2) := by
    rw [Nat.choose_succ_succ' (2 * r + 2) 1, Nat.choose_one_right, add_comm]
  rw [finrank_psSplineSpace T (by omega : 2 * r < 2 * r + 1), finrank_polyOnTriangle,
    show 2 * r + 1 - 2 * r = 1 by omega,
    show 2 * r + 1 + 2 = 2 * r + 3 by omega,
    Finset.Icc_self, Finset.sum_singleton, hchoose]
  have hc2 : (1 + 1).choose 2 = 1 := by decide
  rw [hc2]
  omega

end PowellSabinDimension

end Papers.arxiv_2412_06678
