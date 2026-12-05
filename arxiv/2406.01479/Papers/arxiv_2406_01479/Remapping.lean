module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu,
   Jianxian Qiu, "Non-splitting Eulerian-Lagrangian WENO schemes for two-dimensional nonlinear
   convection-diffusion equations", arXiv:2406.01479, https://arxiv.org/abs/2406.01479. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.BilinearMap
public import PaperLib.NumericalAnalysis.SemiLagrangian.MeanShiftRemap
public import Papers.arxiv_2406_01479.WenoZQAccuracy

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Semi-Lagrangian WENO-ZQ Remapping, Mass Conservation, and Third-Order Accuracy

Formalization of the three-step spatial flux discretization and conservative WENO-ZQ remapping
procedure on deformed Lagrangian cells (`arXiv:2406.01479v1`, Section 2.2.1):

1. **Step 1 & Step 2.1–2.3 (Eulerian candidates & deformed-cell integrals)**:
   uniform Eulerian cell geometry (`uniformCellCenterX`, `uniformCellCenterY`,
   `uniformEulerianCell`), extraction of local $3 \times 3$ stencil vectors (`gridStencilAvg`),
   candidate Eulerian WENO-ZQ polynomials (`candidateWenoPoly`), and integrals over deformed
   Lagrangian cells (`deformedCellIntegral`, `candidateDeformedIntegral`).
2. **Step 2.2 & Step 2.4 (Intersecting stencil cells & closest-mass selection)**:
   intersecting cell predicate (`IntersectsDeformedCell`), nonemptiness inside bounding
   rectangles (`exists_intersecting_cell_of_mem_rectSet`), and existence of a candidate cell
   minimizing $|\widetilde{u}_{i,j}^{p,q} - \widetilde{u}_{i,j}|$
   (`IsClosestStencilCell`, `exists_closestStencilCell`).
3. **Step 2.5 & Step 3 (Conservative remapping polynomial & upwind flux)**:
   mean-shift remapping operator (`elWenoRemapPoly`), membership in the local $P^2$ polynomial
   space (`elWenoRemapPoly_polyEval_eq`), upwind boundary trace (`elUpwindTrace`), linear edge
   upwind flux (`elLinearUpwindEdgeFlux`), Lax–Friedrichs upwind flux (`elUpwindNumericalFlux`),
   and inter-element face conservation (`elLinearUpwindEdgeFlux_conservative`,
   `elUpwindNumericalFlux_conservative`).
4. **Proposition 1**:
   exact local mass conservation (`elWenoRemapPoly_integral_eq`,
   `elWenoRemapPoly_deformedCellIntegral_eq`) and global conservation over finite partitions
   (`sum_elWenoRemapPoly_integral_eq`).
5. **Proposition 2**:
   general accuracy transfer (`abs_elWenoRemapPoly_sub_le_of_poly_err`,
   `abs_elWenoRemapPoly_integral_sub_le`), $O(h^3)$ third-order pointwise accuracy on both
   in-cell (`abs_elWenoRemapPoly_wenoZQ_sub_le`) and shifted (`abs_wenoZQReconPoly_sub_le_shifted`,
   `abs_elWenoRemapPoly_wenoZQ_sub_le_shifted`) Lagrangian cells, and $L^\infty(K)$ / $L^2(K)$
   minimum-discrepancy optimality (`abs_elWenoRemapPoly_sub_cand_le`,
   `integral_sq_elWenoRemapPoly_sub_le`).

## Main declarations

- Step 1 & Step 2.1–2.4: `Papers.arxiv_2406_01479.uniformCellCenterX`,
  `Papers.arxiv_2406_01479.uniformCellCenterY`,
  `Papers.arxiv_2406_01479.uniformEulerianCell`,
  `Papers.arxiv_2406_01479.deformedCellIntegral`,
  `Papers.arxiv_2406_01479.gridStencilAvg`,
  `Papers.arxiv_2406_01479.candidateWenoPoly`,
  `Papers.arxiv_2406_01479.candidateDeformedIntegral`,
  `Papers.arxiv_2406_01479.IntersectsDeformedCell`,
  `Papers.arxiv_2406_01479.exists_intersecting_cell_of_mem_rectSet`,
  `Papers.arxiv_2406_01479.IsClosestStencilCell`,
  `Papers.arxiv_2406_01479.exists_closestStencilCell`.
- Step 2.5 & Step 3: `Papers.arxiv_2406_01479.elWenoRemapPoly`,
  `Papers.arxiv_2406_01479.elWenoRemapPoly_polyEval_eq`,
  `Papers.arxiv_2406_01479.elUpwindTrace`,
  `Papers.arxiv_2406_01479.elLinearUpwindEdgeFlux`,
  `Papers.arxiv_2406_01479.elLinearUpwindEdgeFlux_conservative`,
  `Papers.arxiv_2406_01479.elUpwindNumericalFlux`,
  `Papers.arxiv_2406_01479.elUpwindNumericalFlux_conservative`.
- Proposition 1:
  `Papers.arxiv_2406_01479.elWenoRemapPoly_integral_eq`,
  `Papers.arxiv_2406_01479.elWenoRemapPoly_deformedCellIntegral_eq`,
  `Papers.arxiv_2406_01479.sum_elWenoRemapPoly_integral_eq`.
- Proposition 2:
  `Papers.arxiv_2406_01479.abs_elWenoRemapPoly_sub_le_of_poly_err`,
  `Papers.arxiv_2406_01479.abs_elWenoRemapPoly_integral_sub_le`,
  `Papers.arxiv_2406_01479.abs_wenoZQReconPoly_sub_le_shifted`,
  `Papers.arxiv_2406_01479.abs_elWenoRemapPoly_wenoZQ_sub_le`,
  `Papers.arxiv_2406_01479.abs_elWenoRemapPoly_wenoZQ_integral_sub_le`,
  `Papers.arxiv_2406_01479.abs_elWenoRemapPoly_wenoZQ_sub_le_shifted`,
  `Papers.arxiv_2406_01479.abs_elWenoRemapPoly_wenoZQ_integral_sub_le_shifted`,
  `Papers.arxiv_2406_01479.abs_elWenoRemapPoly_sub_cand_le`,
  `Papers.arxiv_2406_01479.integral_sq_elWenoRemapPoly_sub_le`.

## Source correspondence

- `method.tex`, Section 2.2.1:
  - Step 1 & Step 2.1–2.3: `uniformCellCenterX`,
    `uniformCellCenterY`, `uniformEulerianCell`, `deformedCellIntegral`, `gridStencilAvg`,
    `candidateWenoPoly`, `candidateDeformedIntegral`.
  - Step 2.2 & Step 2.4: `IntersectsDeformedCell`, `exists_intersecting_cell_of_mem_rectSet`,
    `IsClosestStencilCell`, `exists_closestStencilCell`.
  - Step 2.5: `elWenoRemapPoly`,
    `elWenoRemapPoly_polyEval_eq`.
  - Step 3: `elUpwindTrace`, `elLinearUpwindEdgeFlux`,
    `elLinearUpwindEdgeFlux_conservative`, `elUpwindNumericalFlux`,
    `elUpwindNumericalFlux_conservative`.
  - Proposition 1 (`\label{prop:mass_conservation}`, "Mass conservation for the remapping
    method"): `elWenoRemapPoly_integral_eq`, `elWenoRemapPoly_deformedCellIntegral_eq`,
    `sum_elWenoRemapPoly_integral_eq`.
  - Proposition 2 (`\label{prop:accuracy_remapping}`, "Accuracy of the remapping method"):
    `abs_elWenoRemapPoly_sub_le_of_poly_err`, `abs_elWenoRemapPoly_integral_sub_le`,
    `abs_wenoZQReconPoly_sub_le_shifted`, `abs_elWenoRemapPoly_wenoZQ_sub_le`,
    `abs_elWenoRemapPoly_wenoZQ_integral_sub_le`, `abs_elWenoRemapPoly_wenoZQ_sub_le_shifted`,
    `abs_elWenoRemapPoly_wenoZQ_integral_sub_le_shifted`, `abs_elWenoRemapPoly_sub_cand_le`,
    `integral_sq_elWenoRemapPoly_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_01479

open MeasureTheory Set NumericalAnalysis

/-! ### 1. Step 1 & Step 2.1–2.3: Uniform Eulerian Grid Candidates & Deformed-Cell Integrals -/

section Step1And2Candidates

/-- Uniform Eulerian cell center `x`-coordinate $x_p = x_0 + p\,\Delta x$. -/
def uniformCellCenterX (x0 dx : ℝ) (p : ℤ) : ℝ :=
  x0 + (p : ℝ) * dx

/-- Uniform Eulerian cell center `y`-coordinate $y_q = y_0 + q\,\Delta y$. -/
def uniformCellCenterY (y0 dy : ℝ) (q : ℤ) : ℝ :=
  y0 + (q : ℝ) * dy

/-- Uniform Eulerian finite-volume cell $I_{p,q}$ centered at $(x_0 + p\,\Delta x,
y_0 + q\,\Delta y)$. -/
noncomputable def uniformEulerianCell (x0 y0 dx dy : ℝ) (p q : ℤ) : Set (ℝ × ℝ) :=
  eulerianCellCenterRect (uniformCellCenterX x0 dx p) (uniformCellCenterY y0 dy q) dx dy

/-- Exact two-dimensional Lebesgue integral $\iint_K u(x, y)\,dx\,dy$ over a deformed Lagrangian
cell `K` (`arXiv:2406.01479v1`, Section 2.2.1 Step 2.1). -/
noncomputable def deformedCellIntegral (K : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p in K, u p

/-- Local $3 \times 3$ stencil vector extracted from global grid cell averages `ubarGrid` around
index `(p, q)`. -/
def gridStencilAvg (ubarGrid : ℤ × ℤ → ℝ) (p q : ℤ) (s : Fin 9) : ℝ :=
  ubarGrid (p + (wenoZQStencilOffset s).1, q + (wenoZQStencilOffset s).2)

/-- Candidate Eulerian WENO-ZQ reconstruction polynomial $u^{\mathrm{WENO}}_{p,q}$ on cell
`(p, q)` of a uniform grid `(x0, y0, dx, dy)`. -/
noncomputable def candidateWenoPoly (x0 y0 dx dy ε : ℝ) (γ : Fin 9 → ℝ)
    (ubarGrid : ℤ × ℤ → ℝ) (p q : ℤ) : ℝ × ℝ → ℝ :=
  wenoZQReconPoly (uniformCellCenterX x0 dx p) (uniformCellCenterY y0 dy q)
    dx dy ε γ (gridStencilAvg ubarGrid p q)

/-- Step 2.3 integral $\widetilde{u}_{i,j}^{p,q} := \iint_K u^{\mathrm{WENO}}_{p,q}(x, y)\,dx\,dy$
of the candidate polynomial from cell `(p, q)` over a deformed cell `K`. -/
noncomputable def candidateDeformedIntegral (K : Set (ℝ × ℝ)) (x0 y0 dx dy ε : ℝ)
    (γ : Fin 9 → ℝ) (ubarGrid : ℤ × ℤ → ℝ) (p q : ℤ) : ℝ :=
  ∫ r in K, candidateWenoPoly x0 y0 dx dy ε γ ubarGrid p q r

theorem uniformCellCenterX_def (x0 dx : ℝ) (p : ℤ) :
    uniformCellCenterX x0 dx p = x0 + (p : ℝ) * dx := rfl

theorem uniformCellCenterY_def (y0 dy : ℝ) (q : ℤ) :
    uniformCellCenterY y0 dy q = y0 + (q : ℝ) * dy := rfl

theorem uniformEulerianCell_def (x0 y0 dx dy : ℝ) (p q : ℤ) :
    uniformEulerianCell x0 y0 dx dy p q =
      eulerianCellCenterRect (uniformCellCenterX x0 dx p) (uniformCellCenterY y0 dy q) dx dy :=
  rfl

theorem deformedCellIntegral_def (K : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) :
    deformedCellIntegral K u = ∫ p in K, u p := rfl

theorem gridStencilAvg_def (ubarGrid : ℤ × ℤ → ℝ) (p q : ℤ) (s : Fin 9) :
    gridStencilAvg ubarGrid p q s =
      ubarGrid (p + (wenoZQStencilOffset s).1, q + (wenoZQStencilOffset s).2) := rfl

theorem candidateWenoPoly_def (x0 y0 dx dy ε : ℝ) (γ : Fin 9 → ℝ)
    (ubarGrid : ℤ × ℤ → ℝ) (p q : ℤ) :
    candidateWenoPoly x0 y0 dx dy ε γ ubarGrid p q =
      wenoZQReconPoly (uniformCellCenterX x0 dx p) (uniformCellCenterY y0 dy q)
        dx dy ε γ (gridStencilAvg ubarGrid p q) := rfl

theorem candidateDeformedIntegral_def (K : Set (ℝ × ℝ)) (x0 y0 dx dy ε : ℝ)
    (γ : Fin 9 → ℝ) (ubarGrid : ℤ × ℤ → ℝ) (p q : ℤ) :
    candidateDeformedIntegral K x0 y0 dx dy ε γ ubarGrid p q =
      ∫ r in K, candidateWenoPoly x0 y0 dx dy ε γ ubarGrid p q r := rfl

/-- When `ubarGrid` holds exact uniform cell averages of `u`, `gridStencilAvg` agrees with
`wenoZQStencilAvg` at `(uniformCellCenterX x0 dx p, uniformCellCenterY y0 dy q)`. -/
theorem gridStencilAvg_rectCellAvg_eq (x0 y0 dx dy : ℝ) (u : ℝ × ℝ → ℝ) (p q : ℤ) :
    gridStencilAvg
        (fun c ↦ rectCellAvg (uniformCellCenterX x0 dx c.1) (uniformCellCenterY y0 dy c.2)
          dx dy u) p q =
      wenoZQStencilAvg (uniformCellCenterX x0 dx p) (uniformCellCenterY y0 dy q) dx dy u := by
  ext s
  simp only [gridStencilAvg_def, wenoZQStencilAvg_def, uniformCellCenterX_def,
    uniformCellCenterY_def, Int.cast_add]
  rw [show x0 + ((p : ℝ) + (wenoZQStencilOffset s).1) * dx =
        (x0 + (p : ℝ) * dx) + (wenoZQStencilOffset s).1 * dx by ring,
      show y0 + ((q : ℝ) + (wenoZQStencilOffset s).2) * dy =
        (y0 + (q : ℝ) * dy) + (wenoZQStencilOffset s).2 * dy by ring]

private lemma continuous_wenoZQPolyEval (xi yj dx dy : ℝ) (a : Fin 6 → ℝ) :
    Continuous (wenoZQPolyEval xi yj dx dy a) := by
  have hbasis : ∀ l : Fin 6, Continuous (wenoZQBasis xi yj dx dy l) := by
    intro l
    fin_cases l
    · exact continuous_const
    · exact (continuous_fst.sub continuous_const).div_const _
    · exact (continuous_snd.sub continuous_const).div_const _
    · exact (((continuous_fst.sub continuous_const).div_const _).pow 2).sub continuous_const
    · exact ((continuous_fst.sub continuous_const).div_const _).mul
        ((continuous_snd.sub continuous_const).div_const _)
    · exact (((continuous_snd.sub continuous_const).div_const _).pow 2).sub continuous_const
  have heq : wenoZQPolyEval xi yj dx dy a =
      fun p ↦ ∑ l : Fin 6, a l * wenoZQBasis xi yj dx dy l p := rfl
  rw [heq]
  exact continuous_finsetSum Finset.univ fun l _ ↦ continuous_const.mul (hbasis l)

/-- Every WENO-ZQ reconstruction polynomial `wenoZQReconPoly` is continuous on `ℝ × ℝ`. -/
theorem continuous_wenoZQReconPoly (xi yj dx dy ε : ℝ) (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) :
    Continuous (wenoZQReconPoly xi yj dx dy ε γ ubar) := by
  rw [wenoZQReconPoly_eq_polyEval]
  exact continuous_wenoZQPolyEval xi yj dx dy _

/-- Every WENO-ZQ reconstruction polynomial `wenoZQReconPoly` is Lebesgue integrable on any
measurable bounded subset `K ⊆ ℝ × ℝ`. -/
theorem integrableOn_wenoZQReconPoly {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_bdd : Bornology.IsBounded K)
    (xi yj dx dy ε : ℝ) (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) :
    IntegrableOn (wenoZQReconPoly xi yj dx dy ε γ ubar) K volume :=
  (continuous_wenoZQReconPoly xi yj dx dy ε γ ubar).continuousOn.integrableOn_of_subset_isCompact
    hK_bdd.isCompact_closure hK_meas subset_closure
    (ne_top_of_le_ne_top hK_bdd.isCompact_closure.measure_ne_top (measure_mono subset_closure))

/-- Every candidate WENO-ZQ polynomial `candidateWenoPoly` is Lebesgue integrable on any
measurable bounded subset `K ⊆ ℝ × ℝ`. -/
theorem integrableOn_candidateWenoPoly {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_bdd : Bornology.IsBounded K)
    (x0 y0 dx dy ε : ℝ) (γ : Fin 9 → ℝ) (ubarGrid : ℤ × ℤ → ℝ) (p q : ℤ) :
    IntegrableOn (candidateWenoPoly x0 y0 dx dy ε γ ubarGrid p q) K volume :=
  integrableOn_wenoZQReconPoly hK_meas hK_bdd _ _ dx dy ε γ _

end Step1And2Candidates

/-! ### 2. Step 2.2 & Step 2.4: Intersecting Stencil Cells & Closest-Mass Selection -/

section Step2Selection

/-- Step 2.2 intersecting cell predicate: Eulerian cell $I_{p,q}$ has nonempty intersection with
the deformed Lagrangian cell `K`. -/
def IntersectsDeformedCell (x0 y0 dx dy : ℝ) (K : Set (ℝ × ℝ)) (c : ℤ × ℤ) : Prop :=
  (uniformEulerianCell x0 y0 dx dy c.1 c.2 ∩ K).Nonempty

theorem intersectsDeformedCell_def (x0 y0 dx dy : ℝ) (K : Set (ℝ × ℝ)) (c : ℤ × ℤ) :
    IntersectsDeformedCell x0 y0 dx dy K c =
      (uniformEulerianCell x0 y0 dx dy c.1 c.2 ∩ K).Nonempty := rfl

private lemma exists_int_cell_containing (x0 : ℝ) {dx : ℝ} (hdx : 0 < dx) (x : ℝ) :
    ∃ p : ℤ, x0 + (p : ℝ) * dx - dx / 2 ≤ x ∧ x ≤ x0 + (p : ℝ) * dx + dx / 2 := by
  refine ⟨⌊(x - x0) / dx + 1 / 2⌋, ?_, ?_⟩
  · have hfl : (⌊(x - x0) / dx + 1 / 2⌋ : ℝ) ≤ (x - x0) / dx + 1 / 2 := Int.floor_le _
    have hmul := mul_le_mul_of_nonneg_right hfl hdx.le
    rw [add_mul, div_mul_cancel₀ _ hdx.ne'] at hmul
    linarith
  · have hlt : (x - x0) / dx + 1 / 2 < (⌊(x - x0) / dx + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := mul_le_mul_of_nonneg_right hlt.le hdx.le
    rw [add_mul, add_mul, div_mul_cancel₀ _ hdx.ne', one_mul] at hmul
    linarith

/-- Any nonempty deformed cell `K` contained in `rectSet xL xR yB yT` intersects at least one
uniform Eulerian cell `(p, q)` within the explicit finite index box
`[⌊(xL - x0)/dx - 1/2⌋, ⌈(xR - x0)/dx + 1/2⌉] × [⌊(yB - y0)/dy - 1/2⌋, ⌈(yT - y0)/dy + 1/2⌉]`. -/
theorem exists_intersecting_cell_of_mem_rectSet {x0 y0 dx dy xL xR yB yT : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) {K : Set (ℝ × ℝ)} (hK_ne : K.Nonempty)
    (hK_sub : K ⊆ rectSet xL xR yB yT) :
    ∃ c ∈ Finset.Icc ⌊(xL - x0) / dx - 1 / 2⌋ ⌈(xR - x0) / dx + 1 / 2⌉ ×ˢ
          Finset.Icc ⌊(yB - y0) / dy - 1 / 2⌋ ⌈(yT - y0) / dy + 1 / 2⌉,
      IntersectsDeformedCell x0 y0 dx dy K c := by
  obtain ⟨r, hrK⟩ := hK_ne
  have hrR := hK_sub hrK
  rw [mem_rectSet_iff] at hrR
  obtain ⟨p, hpL, hpR⟩ := exists_int_cell_containing x0 hdx r.1
  obtain ⟨q, hqB, hqT⟩ := exists_int_cell_containing y0 hdy r.2
  refine ⟨(p, q), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
    Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, ⟨r, ?_, hrK⟩⟩
  · refine Int.floor_le_iff.mpr ?_
    have h1 : (xL - x0) / dx - 1 / 2 ≤ (p : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hdx]; linarith [hrR.1.1]
    push_cast
    linarith
  · refine Int.le_ceil_iff.mpr ?_
    have h1 : (p : ℝ) * dx ≤ xR - x0 + dx / 2 := by linarith [hpL, hrR.1.2]
    have h2 : (p : ℝ) ≤ (xR - x0) / dx + 1 / 2 := by
      have hdiv := div_le_div_of_nonneg_right h1 hdx.le
      rw [mul_div_cancel_right₀ _ hdx.ne', add_div] at hdiv
      have hhalf : (dx / 2) / dx = 1 / 2 := by field_simp [hdx.ne']
      linarith
    push_cast
    linarith
  · refine Int.floor_le_iff.mpr ?_
    have h1 : (yB - y0) / dy - 1 / 2 ≤ (q : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hdy]; linarith [hrR.2.1]
    push_cast
    linarith
  · refine Int.le_ceil_iff.mpr ?_
    have h1 : (q : ℝ) * dy ≤ yT - y0 + dy / 2 := by linarith [hqB, hrR.2.2]
    have h2 : (q : ℝ) ≤ (yT - y0) / dy + 1 / 2 := by
      have hdiv := div_le_div_of_nonneg_right h1 hdy.le
      rw [mul_div_cancel_right₀ _ hdy.ne', add_div] at hdiv
      have hhalf : (dy / 2) / dy = 1 / 2 := by field_simp [hdy.ne']
      linarith
    push_cast
    linarith
  · rw [uniformEulerianCell_def, mem_eulerianCellCenterRect, uniformCellCenterX_def,
      uniformCellCenterY_def]
    exact ⟨⟨hpL, hpR⟩, ⟨hqB, hqT⟩⟩

/-- Step 2.4 closest-mass stencil cell selection predicate: `c ∈ Kset` minimizes
`|candVal d - targetM|` over all `d ∈ Kset`. -/
def IsClosestStencilCell (Kset : Finset (ℤ × ℤ)) (candVal : ℤ × ℤ → ℝ)
    (targetM : ℝ) (c : ℤ × ℤ) : Prop :=
  c ∈ Kset ∧ ∀ d ∈ Kset, |candVal c - targetM| ≤ |candVal d - targetM|

theorem isClosestStencilCell_def (Kset : Finset (ℤ × ℤ)) (candVal : ℤ × ℤ → ℝ)
    (targetM : ℝ) (c : ℤ × ℤ) :
    IsClosestStencilCell Kset candVal targetM c =
      (c ∈ Kset ∧ ∀ d ∈ Kset, |candVal c - targetM| ≤ |candVal d - targetM|) := rfl

/-- Step 2.4 existence theorem: on any nonempty finite stencil set `Kset`, there exists an index
`(p̃, q̃)` minimizing `|candVal d - targetM|`. -/
theorem exists_closestStencilCell {Kset : Finset (ℤ × ℤ)} (hK : Kset.Nonempty)
    (candVal : ℤ × ℤ → ℝ) (targetM : ℝ) :
    ∃ c, IsClosestStencilCell Kset candVal targetM c :=
  Finset.exists_min_image Kset (fun d ↦ |candVal d - targetM|) hK

end Step2Selection

/-! ### 3. Step 2.5 & Step 3: Conservative Remapping Polynomial & Upwind Fluxes -/

section Step25AndStep3Flux

/-- Step 2.5 conservative remapping polynomial on deformed Lagrangian cell `K`:
$\widetilde{u}^{\mathrm{WENO}}_{i,j}(x, y) :=
p_{\mathrm{Cand}}(x, y) - \frac{1}{|K|}\int_K p_{\mathrm{Cand}} + \frac{1}{|K|} M$
(`arXiv:2406.01479v1`, Section 2.2.1). -/
noncomputable def elWenoRemapPoly (K : Set (ℝ × ℝ)) (pCand : ℝ × ℝ → ℝ) (targetM : ℝ)
    (x : ℝ × ℝ) : ℝ :=
  cellMeanShiftRemap K pCand targetM x

theorem elWenoRemapPoly_def (K : Set (ℝ × ℝ)) (pCand : ℝ × ℝ → ℝ) (targetM : ℝ) (x : ℝ × ℝ) :
    elWenoRemapPoly K pCand targetM x =
      pCand x - (∫ y in K, pCand y) / volume.real K + targetM / volume.real K := rfl

/-- Applying `elWenoRemapPoly` to a local $P^2$ polynomial `wenoZQPolyEval xi yj dx dy a` yields
another $P^2$ polynomial obtained by shifting the constant-mode coefficient `a 0`. -/
theorem elWenoRemapPoly_polyEval_eq (K : Set (ℝ × ℝ)) (xi yj dx dy : ℝ) (a : Fin 6 → ℝ)
    (targetM : ℝ) (x : ℝ × ℝ) :
    let shift := (targetM - ∫ y in K, wenoZQPolyEval xi yj dx dy a y) / volume.real K
    elWenoRemapPoly K (wenoZQPolyEval xi yj dx dy a) targetM x =
      wenoZQPolyEval xi yj dx dy (Function.update a 0 (a 0 + shift)) x := by
  intro shift
  rw [elWenoRemapPoly_def, wenoZQPolyEval_def, wenoZQPolyEval_def,
    Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 6) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 6) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 6) ≠ 0),
    Function.update_of_ne (by decide : (4 : Fin 6) ≠ 0),
    Function.update_of_ne (by decide : (5 : Fin 6) ≠ 0),
    wenoZQBasis_zero, mul_one, shift]
  ring

/-- Step 3 upwind boundary trace $\widetilde{u}_{i,j}^{\mathrm{up}}$ selecting interior state
`uInt` when normal relative velocity $W > 0$ and exterior state `uExt` when $W \le 0$
(`arXiv:2406.01479v1`, Section 2.2.1 Step 3). -/
noncomputable def elUpwindTrace (W uInt uExt : ℝ) : ℝ :=
  if 0 < W then uInt else uExt

/-- Step 3 linear upwind numerical edge flux $\hat{F} = W\,\widetilde{u}_{i,j}^{\mathrm{up}}$
(`arXiv:2406.01479v1`, Section 2.2.1 Step 3). -/
noncomputable def elLinearUpwindEdgeFlux (W uInt uExt : ℝ) : ℝ :=
  W * elUpwindTrace W uInt uExt

/-- Lax–Friedrichs / Rusanov upwind numerical flux
$\frac{1}{2}(F(u^-) + F(u^+) - \alpha_{\max}(u^+ - u^-))$ on a shared cell face with left and
right traces `uMinus`, `uPlus`. -/
noncomputable def elUpwindNumericalFlux (F : ℝ → ℝ) (αMax uMinus uPlus : ℝ) : ℝ :=
  (1 / 2) * (F uMinus + F uPlus - αMax * (uPlus - uMinus))

theorem elUpwindTrace_def (W uInt uExt : ℝ) :
    elUpwindTrace W uInt uExt = if 0 < W then uInt else uExt := rfl

theorem elLinearUpwindEdgeFlux_def (W uInt uExt : ℝ) :
    elLinearUpwindEdgeFlux W uInt uExt = W * elUpwindTrace W uInt uExt := rfl

theorem elUpwindNumericalFlux_def (F : ℝ → ℝ) (αMax uMinus uPlus : ℝ) :
    elUpwindNumericalFlux F αMax uMinus uPlus =
      (1 / 2) * (F uMinus + F uPlus - αMax * (uPlus - uMinus)) := rfl

/-- Single-valued inter-element conservation of the linear upwind edge flux: across a shared
face where outward normal velocities satisfy $W_L + W_R = 0$ and left/right interior and exterior
traces swap, `elLinearUpwindEdgeFlux W_L u_L u_R + elLinearUpwindEdgeFlux W_R u_R u_L = 0`. -/
theorem elLinearUpwindEdgeFlux_conservative {W_L W_R : ℝ} (hW : W_L + W_R = 0) (u_L u_R : ℝ) :
    elLinearUpwindEdgeFlux W_L u_L u_R + elLinearUpwindEdgeFlux W_R u_R u_L = 0 := by
  have hWR : W_R = -W_L := by linarith
  rw [hWR, elLinearUpwindEdgeFlux_def, elLinearUpwindEdgeFlux_def, elUpwindTrace_def,
    elUpwindTrace_def]
  rcases lt_trichotomy W_L 0 with hlt | rfl | hgt
  · have h1 : ¬ (0 < W_L) := not_lt.mpr hlt.le
    have h2 : 0 < -W_L := neg_pos.mpr hlt
    simp only [h1, h2, ↓reduceIte]
    ring
  · simp
  · have h1 : 0 < W_L := hgt
    have h2 : ¬ (0 < -W_L) := not_lt.mpr (neg_nonpos.mpr hgt.le)
    simp only [h1, h2, ↓reduceIte]
    ring

/-- Single-valued inter-element conservation of `elUpwindNumericalFlux`: across a shared face
where the outward normal reverses sign (`F_R = -F_L`), left and right numerical fluxes sum to `0`
(and vanish individually when `uMinus = uPlus` and `F_L uMinus + F_R uMinus = 0`). -/
theorem elUpwindNumericalFlux_conservative (F : ℝ → ℝ) (αMax uMinus uPlus : ℝ) :
    elUpwindNumericalFlux F αMax uMinus uPlus +
      elUpwindNumericalFlux (-F) αMax uPlus uMinus = 0 := by
  simp only [elUpwindNumericalFlux_def, Pi.neg_apply]
  ring

end Step25AndStep3Flux

/-! ### 4. Proposition 1: Exact Local and Global Mass Conservation -/

section Proposition1MassConservation

/-- **Proposition 1 (`\label{prop:mass_conservation}` — Local Mass Conservation)**: for any
deformed cell `K` of finite positive Lebesgue measure and any integrable candidate polynomial
`pCand`, the integral of `elWenoRemapPoly K pCand targetM` over `K` equals `targetM`. -/
theorem elWenoRemapPoly_integral_eq {K : Set (ℝ × ℝ)}
    (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {pCand : ℝ × ℝ → ℝ} (hpCand : IntegrableOn pCand K volume) (targetM : ℝ) :
    ∫ x in K, elWenoRemapPoly K pCand targetM x = targetM :=
  integral_cellMeanShiftRemap hK_fin hK_pos hpCand targetM

/-- **Proposition 1 (`\label{prop:mass_conservation}` — Consistency with `deformedCellIntegral`)**:
local integrals of $\widetilde{u}^{\mathrm{WENO}}_{i,j}$ over $\widetilde{I}_{i,j}(t)$ match
$\iint_{\widetilde{I}_{i,j}(t)} u^{\mathrm{WENO}}(x, y)\,dx\,dy$. -/
theorem elWenoRemapPoly_deformedCellIntegral_eq {K : Set (ℝ × ℝ)}
    (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {pCand : ℝ × ℝ → ℝ} (hpCand : IntegrableOn pCand K volume) (uWeno : ℝ × ℝ → ℝ) :
    ∫ x in K, elWenoRemapPoly K pCand (deformedCellIntegral K uWeno) x =
      deformedCellIntegral K uWeno :=
  integral_cellMeanShiftRemap hK_fin hK_pos hpCand (deformedCellIntegral K uWeno)

/-- **Proposition 1 (`\label{prop:mass_conservation}` — Global Mass Conservation)**: summing the
remapped cell integrals over any finite collection `S` of Lagrangian cells conserves total mass. -/
theorem sum_elWenoRemapPoly_integral_eq {ι : Type*} (S : Finset ι)
    (K : ι → Set (ℝ × ℝ)) (pCand : ι → ℝ × ℝ → ℝ) (targetM : ι → ℝ) (totalMass : ℝ)
    (hK_fin : ∀ idx ∈ S, volume (K idx) ≠ ⊤)
    (hK_pos : ∀ idx ∈ S, 0 < volume.real (K idx))
    (hpCand : ∀ idx ∈ S, IntegrableOn (pCand idx) (K idx) volume)
    (hmass : ∑ idx ∈ S, targetM idx = totalMass) :
    ∑ idx ∈ S, ∫ x in K idx, elWenoRemapPoly (K idx) (pCand idx) (targetM idx) x = totalMass := by
  calc
    ∑ idx ∈ S, ∫ x in K idx, elWenoRemapPoly (K idx) (pCand idx) (targetM idx) x
      = ∑ idx ∈ S, targetM idx :=
        Finset.sum_congr rfl fun idx hidx ↦
          elWenoRemapPoly_integral_eq (hK_fin idx hidx) (hK_pos idx hidx) (hpCand idx hidx) _
    _ = totalMass := hmass

end Proposition1MassConservation

/-! ### 5. Proposition 2: Third-Order Accuracy & Minimum-Discrepancy Optimality -/

section Proposition2Accuracy

/-- General pointwise accuracy transfer for `elWenoRemapPoly`: if `|pCand - u| ≤ ε₁` on `K` and
`|targetM - ∫_K u| ≤ ε₀ * volume.real K`, then `|elWenoRemapPoly K pCand targetM x - u x| ≤
2 * ε₁ + ε₀` for every `x ∈ K`. -/
theorem abs_elWenoRemapPoly_sub_le_of_poly_err {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {pCand u : ℝ × ℝ → ℝ} (hpCand : IntegrableOn pCand K volume) (hu : IntegrableOn u K volume)
    {targetM ε₁ ε₀ : ℝ} (hp_err : ∀ y ∈ K, |pCand y - u y| ≤ ε₁)
    (hM_err : |targetM - ∫ y in K, u y| ≤ ε₀ * volume.real K)
    {x : ℝ × ℝ} (hx : x ∈ K) :
    |elWenoRemapPoly K pCand targetM x - u x| ≤ 2 * ε₁ + ε₀ :=
  abs_cellMeanShiftRemap_sub_le_of_mean_error hK_meas hK_fin hK_pos hpCand hu hp_err hM_err hx

/-- Pointwise accuracy transfer when `targetM = deformedCellIntegral K uWeno` with
`|uWeno - u| ≤ ε₀` on `K`. -/
theorem abs_elWenoRemapPoly_integral_sub_le {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {pCand u uWeno : ℝ × ℝ → ℝ} (hpCand : IntegrableOn pCand K volume)
    (hu : IntegrableOn u K volume) (huWeno : IntegrableOn uWeno K volume)
    {ε₁ ε₀ : ℝ} (hp_err : ∀ y ∈ K, |pCand y - u y| ≤ ε₁)
    (huWeno_err : ∀ y ∈ K, |uWeno y - u y| ≤ ε₀)
    {x : ℝ × ℝ} (hx : x ∈ K) :
    |elWenoRemapPoly K pCand (deformedCellIntegral K uWeno) x - u x| ≤ 2 * ε₁ + ε₀ :=
  abs_cellMeanShiftRemap_integral_sub_le hK_meas hK_fin hK_pos hpCand hu huWeno
    hp_err huWeno_err hx

private lemma abs_wenoZQOptPoly_sub_le_shifted {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₃ c : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₃ : 0 ≤ M₃) (hc : 0 ≤ c) (hu : ContDiff ℝ 3 u)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ max (3 / 2) c * dx → |q.2 - yj| ≤ max (3 / 2) c * dy →
        |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {p : ℝ × ℝ} (hpx : |p.1 - xi| ≤ c * dx) (hpy : |p.2 - yj| ≤ c * dy) :
    |wenoZQOptPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy u) p - u p| ≤
      ((9 / 16) * (4 / 3 + 2 * c + 5 * c ^ 2) + c ^ 3 / 6) * M₃ * (dx + dy) ^ 3 := by
  let ubar := wenoZQStencilAvg xi yj dx dy u
  let aT := taylor2Coeffs u xi yj dx dy
  let T₂ := wenoZQPolyEval xi yj dx dy aT
  have hder3_st : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃ := by
    intro l₁ l₂ hl q hqx hqy
    exact hder3 l₁ l₂ hl q
      (hqx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdx.le))
      (hqy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdy.le))
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
    abs_optCoeffs_sub_taylor2Coeffs_le xi yj hdx hdy hM₃ hu hder3_st
  have hμ : |(p.1 - xi) / dx| ≤ c := by
    rw [abs_div, abs_of_pos hdx, div_le_iff₀ hdx]; exact hpx
  have hν : |(p.2 - yj) / dy| ≤ c := by
    rw [abs_div, abs_of_pos hdy, div_le_iff₀ hdy]; exact hpy
  have hb3 : |wenoZQBasis xi yj dx dy 3 p| ≤ c ^ 2 + 1 / 12 := by
    rw [wenoZQBasis_three, abs_le]
    have hsq : ((p.1 - xi) / dx) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs ((p.1 - xi) / dx)]; exact pow_le_pow_left₀ (abs_nonneg _) hμ 2
    constructor <;> linarith [sq_nonneg ((p.1 - xi) / dx), sq_nonneg c]
  have hb4 : |wenoZQBasis xi yj dx dy 4 p| ≤ c ^ 2 := by
    rw [wenoZQBasis_four, abs_mul]
    calc
      |(p.1 - xi) / dx| * |(p.2 - yj) / dy| ≤ c * c :=
        mul_le_mul hμ hν (abs_nonneg _) hc
      _ = c ^ 2 := by ring
  have hb5 : |wenoZQBasis xi yj dx dy 5 p| ≤ c ^ 2 + 1 / 12 := by
    rw [wenoZQBasis_five, abs_le]
    have hsq : ((p.2 - yj) / dy) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs ((p.2 - yj) / dy)]; exact pow_le_pow_left₀ (abs_nonneg _) hν 2
    constructor <;> linarith [sq_nonneg ((p.2 - yj) / dy), sq_nonneg c]
  have hdiff_pol : |wenoZQOptPoly xi yj dx dy ubar p - T₂ p| ≤
      (9 / 16) * (4 / 3 + 2 * c + 5 * c ^ 2) * M₃ * (dx + dy) ^ 3 := by
    rw [wenoZQOptPoly_def, ← wenoZQPolyEval_sub, wenoZQPolyEval_def]
    simp only [Fin.sum_univ_six, Pi.sub_apply]
    have htri := Finset.abs_sum_le_sum_abs
      (fun l : Fin 6 ↦ (wenoZQOptCoeffs ubar l - aT l) * wenoZQBasis xi yj dx dy l p) Finset.univ
    simp only [Fin.sum_univ_six, abs_mul] at htri
    calc
      |(wenoZQOptCoeffs ubar 0 - aT 0) * wenoZQBasis xi yj dx dy 0 p +
          (wenoZQOptCoeffs ubar 1 - aT 1) * wenoZQBasis xi yj dx dy 1 p +
          (wenoZQOptCoeffs ubar 2 - aT 2) * wenoZQBasis xi yj dx dy 2 p +
          (wenoZQOptCoeffs ubar 3 - aT 3) * wenoZQBasis xi yj dx dy 3 p +
          (wenoZQOptCoeffs ubar 4 - aT 4) * wenoZQBasis xi yj dx dy 4 p +
          (wenoZQOptCoeffs ubar 5 - aT 5) * wenoZQBasis xi yj dx dy 5 p|
        ≤ |wenoZQOptCoeffs ubar 0 - aT 0| * |wenoZQBasis xi yj dx dy 0 p| +
            |wenoZQOptCoeffs ubar 1 - aT 1| * |wenoZQBasis xi yj dx dy 1 p| +
            |wenoZQOptCoeffs ubar 2 - aT 2| * |wenoZQBasis xi yj dx dy 2 p| +
            |wenoZQOptCoeffs ubar 3 - aT 3| * |wenoZQBasis xi yj dx dy 3 p| +
            |wenoZQOptCoeffs ubar 4 - aT 4| * |wenoZQBasis xi yj dx dy 4 p| +
            |wenoZQOptCoeffs ubar 5 - aT 5| * |wenoZQBasis xi yj dx dy 5 p| := htri
      _ = |wenoZQOptCoeffs ubar 0 - aT 0| * 1 +
            |wenoZQOptCoeffs ubar 1 - aT 1| * |(p.1 - xi) / dx| +
            |wenoZQOptCoeffs ubar 2 - aT 2| * |(p.2 - yj) / dy| +
            |wenoZQOptCoeffs ubar 3 - aT 3| * |wenoZQBasis xi yj dx dy 3 p| +
            |wenoZQOptCoeffs ubar 4 - aT 4| * |wenoZQBasis xi yj dx dy 4 p| +
            |wenoZQOptCoeffs ubar 5 - aT 5| * |wenoZQBasis xi yj dx dy 5 p| := by
            simp [wenoZQBasis_zero, wenoZQBasis_one, wenoZQBasis_two]
      _ ≤ ((9 / 16) * M₃ * (dx + dy) ^ 3) * 1 +
            ((9 / 16) * M₃ * (dx + dy) ^ 3) * c +
            ((9 / 16) * M₃ * (dx + dy) ^ 3) * c +
            (2 * ((9 / 16) * M₃ * (dx + dy) ^ 3)) * (c ^ 2 + 1 / 12) +
            ((9 / 16) * M₃ * (dx + dy) ^ 3) * c ^ 2 +
            (2 * ((9 / 16) * M₃ * (dx + dy) ^ 3)) * (c ^ 2 + 1 / 12) := by gcongr
      _ = (9 / 16) * (4 / 3 + 2 * c + 5 * c ^ 2) * M₃ * (dx + dy) ^ 3 := by ring
  have hpx_max : |p.1 - xi| ≤ max (3 / 2) c * dx :=
    hpx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdx.le)
  have hpy_max : |p.2 - yj| ≤ max (3 / 2) c * dy :=
    hpy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdy.le)
  have htay : |T₂ p - u p| ≤ (c ^ 3 / 6) * M₃ * (dx + dy) ^ 3 := by
    rw [abs_sub_comm]
    have hrem := taylor_2d_deg2_remainder hM₃ hu hder3 hpx_max hpy_max
    rw [← taylor2Poly_eq u xi yj hdx.ne' hdy.ne'] at hrem
    calc
      |u p - T₂ p| ≤ M₃ * (|p.1 - xi| + |p.2 - yj|) ^ 3 / 6 := hrem
      _ ≤ M₃ * (c * dx + c * dy) ^ 3 / 6 := by gcongr
      _ = (c ^ 3 / 6) * M₃ * (dx + dy) ^ 3 := by ring
  calc
    |wenoZQOptPoly xi yj dx dy ubar p - u p|
      = |(wenoZQOptPoly xi yj dx dy ubar p - T₂ p) + (T₂ p - u p)| := by ring_nf
    _ ≤ |wenoZQOptPoly xi yj dx dy ubar p - T₂ p| + |T₂ p - u p| := abs_add_le _ _
    _ ≤ (9 / 16) * (4 / 3 + 2 * c + 5 * c ^ 2) * M₃ * (dx + dy) ^ 3 +
          (c ^ 3 / 6) * M₃ * (dx + dy) ^ 3 := add_le_add hdiff_pol htay
    _ = ((9 / 16) * (4 / 3 + 2 * c + 5 * c ^ 2) + c ^ 3 / 6) * M₃ * (dx + dy) ^ 3 := by ring

private lemma abs_wenoZQDirPoly_sub_le_shifted {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₂ c : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₂ : 0 ≤ M₂) (hu : ContDiff ℝ 2 u)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ max (3 / 2) c * dx → |q.2 - yj| ≤ max (3 / 2) c * dy →
        |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (k : Fin 8) {p : ℝ × ℝ} (hpx : |p.1 - xi| ≤ c * dx) (hpy : |p.2 - yj| ≤ c * dy) :
    |wenoZQDirPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy u) k p - u p| ≤
      ((9 / 8) * (1 + 4 * c) + c ^ 2 / 2) * M₂ * (dx + dy) ^ 2 := by
  let ubar := wenoZQStencilAvg xi yj dx dy u
  let bT := taylor1Coeffs u xi yj dx dy
  let T₁ := wenoZQPolyEval xi yj dx dy bT
  have hder2_st : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂ := by
    intro l₁ l₂ hl q hqx hqy
    exact hder2 l₁ l₂ hl q
      (hqx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdx.le))
      (hqy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdy.le))
  obtain ⟨h0, h1, h2⟩ := abs_dirCoeffs_sub_taylor1Coeffs_le xi yj hdx hdy hM₂ hu hder2_st k
  have hμ : |(p.1 - xi) / dx| ≤ c := by
    rw [abs_div, abs_of_pos hdx, div_le_iff₀ hdx]; exact hpx
  have hν : |(p.2 - yj) / dy| ≤ c := by
    rw [abs_div, abs_of_pos hdy, div_le_iff₀ hdy]; exact hpy
  have hb3 : (wenoZQDirCoeffs ubar k - bT) 3 = 0 := by simp [bT]
  have hb4 : (wenoZQDirCoeffs ubar k - bT) 4 = 0 := by simp [bT]
  have hb5 : (wenoZQDirCoeffs ubar k - bT) 5 = 0 := by simp [bT]
  have hdiff_pol : |wenoZQDirPoly xi yj dx dy ubar k p - T₁ p| ≤
      (9 / 8) * (1 + 4 * c) * M₂ * (dx + dy) ^ 2 := by
    rw [wenoZQDirPoly_def, ← wenoZQPolyEval_sub, wenoZQPolyEval_def, Fin.sum_univ_six]
    simp only [hb3, hb4, hb5, zero_mul, add_zero, Pi.sub_apply, wenoZQBasis_zero,
      wenoZQBasis_one, wenoZQBasis_two, mul_one]
    have h12 : |(wenoZQDirCoeffs ubar k 0 - bT 0) +
        (wenoZQDirCoeffs ubar k 1 - bT 1) * ((p.1 - xi) / dx) +
        (wenoZQDirCoeffs ubar k 2 - bT 2) * ((p.2 - yj) / dy)| ≤
        |wenoZQDirCoeffs ubar k 0 - bT 0| +
        |wenoZQDirCoeffs ubar k 1 - bT 1| * |(p.1 - xi) / dx| +
        |wenoZQDirCoeffs ubar k 2 - bT 2| * |(p.2 - yj) / dy| := by
      have ha := abs_add_le ((wenoZQDirCoeffs ubar k 0 - bT 0) +
        (wenoZQDirCoeffs ubar k 1 - bT 1) * ((p.1 - xi) / dx))
        ((wenoZQDirCoeffs ubar k 2 - bT 2) * ((p.2 - yj) / dy))
      have hb := abs_add_le (wenoZQDirCoeffs ubar k 0 - bT 0)
        ((wenoZQDirCoeffs ubar k 1 - bT 1) * ((p.1 - xi) / dx))
      simp only [abs_mul] at ha hb; linarith
    have h1m : |wenoZQDirCoeffs ubar k 1 - bT 1| * |(p.1 - xi) / dx| ≤
        (2 * ((9 / 8) * M₂ * (dx + dy) ^ 2)) * c :=
      mul_le_mul h1 hμ (abs_nonneg _) (by positivity)
    have h2m : |wenoZQDirCoeffs ubar k 2 - bT 2| * |(p.2 - yj) / dy| ≤
        (2 * ((9 / 8) * M₂ * (dx + dy) ^ 2)) * c :=
      mul_le_mul h2 hν (abs_nonneg _) (by positivity)
    linarith [show ((9 / 8) * M₂ * (dx + dy) ^ 2) +
        (2 * ((9 / 8) * M₂ * (dx + dy) ^ 2)) * c +
        (2 * ((9 / 8) * M₂ * (dx + dy) ^ 2)) * c =
      (9 / 8) * (1 + 4 * c) * M₂ * (dx + dy) ^ 2 by ring]
  have hpx_max : |p.1 - xi| ≤ max (3 / 2) c * dx :=
    hpx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdx.le)
  have hpy_max : |p.2 - yj| ≤ max (3 / 2) c * dy :=
    hpy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdy.le)
  have htay : |T₁ p - u p| ≤ (c ^ 2 / 2) * M₂ * (dx + dy) ^ 2 := by
    rw [abs_sub_comm]
    have hrem := taylor_2d_deg1_remainder hM₂ hu hder2 hpx_max hpy_max
    rw [← taylor1Poly_eq u xi yj hdx.ne' hdy.ne'] at hrem
    calc
      |u p - T₁ p| ≤ M₂ * (|p.1 - xi| + |p.2 - yj|) ^ 2 / 2 := hrem
      _ ≤ M₂ * (c * dx + c * dy) ^ 2 / 2 := by gcongr
      _ = (c ^ 2 / 2) * M₂ * (dx + dy) ^ 2 := by ring
  calc
    |wenoZQDirPoly xi yj dx dy ubar k p - u p|
      = |(wenoZQDirPoly xi yj dx dy ubar k p - T₁ p) + (T₁ p - u p)| := by ring_nf
    _ ≤ |wenoZQDirPoly xi yj dx dy ubar k p - T₁ p| + |T₁ p - u p| := abs_add_le _ _
    _ ≤ (9 / 8) * (1 + 4 * c) * M₂ * (dx + dy) ^ 2 + (c ^ 2 / 2) * M₂ * (dx + dy) ^ 2 :=
        add_le_add hdiff_pol htay
    _ = ((9 / 8) * (1 + 4 * c) + c ^ 2 / 2) * M₂ * (dx + dy) ^ 2 := by ring

private lemma abs_weno_blend_err {ε : ℝ} {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : 0 < γ 0)
    (ubar : Fin 9 → ℝ) (δw e_opt e_dir : ℝ) (hδw : 0 ≤ δw) (he_opt : 0 ≤ e_opt)
    (he_dir : 0 ≤ e_dir)
    (hw : ∀ l : Fin 9, |wenoZQWeight ε γ ubar l - γ l| ≤ δw)
    (a_opt : ℝ) (ha_opt : |a_opt| ≤ e_opt)
    (a_dir : Fin 8 → ℝ) (ha_dir : ∀ k : Fin 8, |a_dir k| ≤ e_dir) :
    |a_opt + (wenoZQWeight ε γ ubar 0 - γ 0) *
          ((γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k) +
        ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k| ≤
      e_opt + δw * ((e_opt + e_dir) / γ 0 + 8 * e_dir) := by
  have hγ_tail_le : ∑ k : Fin 8, γ k.succ ≤ 1 := by
    have : γ 0 + ∑ k : Fin 8, γ k.succ = 1 := by rw [← Fin.sum_univ_succ, hsum]
    linarith [hγ 0]
  have hsum_dir : ∑ k : Fin 8, (γ k.succ / γ 0) * |a_dir k| ≤ e_dir / γ 0 := by
    calc
      ∑ k : Fin 8, (γ k.succ / γ 0) * |a_dir k|
        ≤ ∑ k : Fin 8, (γ k.succ / γ 0) * e_dir :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (ha_dir k) (div_nonneg (hγ k.succ) hγ0.le)
      _ = ((∑ k : Fin 8, γ k.succ) / γ 0) * e_dir := by rw [← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ (1 / γ 0) * e_dir :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ_tail_le hγ0.le) he_dir
      _ = e_dir / γ 0 := by ring
  have hcent_bd : |(γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k| ≤
      (e_opt + e_dir) / γ 0 := by
    have htri := abs_sub ((γ 0)⁻¹ * a_opt) (∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k)
    have hsum_abs : |∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k| ≤
        ∑ k : Fin 8, (γ k.succ / γ 0) * |a_dir k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (div_nonneg (hγ k.succ) hγ0.le)]
    have h1 : |(γ 0)⁻¹ * a_opt| ≤ e_opt / γ 0 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hγ0), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ha_opt hγ0.le
    calc
      |(γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k|
        ≤ e_opt / γ 0 + e_dir / γ 0 := by linarith
      _ = (e_opt + e_dir) / γ 0 := by ring
  have htail_bd : |∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k| ≤
      δw * (8 * e_dir) := by
    calc
      |∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k|
        ≤ ∑ k : Fin 8, |(wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 8, |wenoZQWeight ε γ ubar k.succ - γ k.succ| * |a_dir k| := by
          refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ ∑ _k : Fin 8, δw * e_dir :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul (hw k.succ) (ha_dir k) (abs_nonneg _) hδw
      _ = δw * (8 * e_dir) := by simp [Finset.sum_const]; ring
  have htri3 : |a_opt + (wenoZQWeight ε γ ubar 0 - γ 0) *
          ((γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k) +
        ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k| ≤
      |a_opt| + |wenoZQWeight ε γ ubar 0 - γ 0| *
          |(γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k| +
        |∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k| := by
    have ha := abs_add_le
      (a_opt + (wenoZQWeight ε γ ubar 0 - γ 0) *
        ((γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k))
      (∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k)
    have hb := abs_add_le a_opt
      ((wenoZQWeight ε γ ubar 0 - γ 0) *
        ((γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k))
    rw [abs_mul] at hb; linarith
  have hmid : |wenoZQWeight ε γ ubar 0 - γ 0| *
      |(γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k| ≤
      δw * ((e_opt + e_dir) / γ 0) :=
    mul_le_mul (hw 0) hcent_bd (abs_nonneg _) hδw
  have _ := he_opt
  linarith [show e_opt + δw * ((e_opt + e_dir) / γ 0) + δw * (8 * e_dir) =
    e_opt + δw * ((e_opt + e_dir) / γ 0 + 8 * e_dir) by ring]

/-- Explicit third-order $O((dx + dy)^3)$ WENO-ZQ reconstruction error envelope on a shifted
box `[xi - c * dx, xi + c * dx] × [yj - c * dy, yj + c * dy]`. -/
noncomputable def wenoZQShiftedErrorBound (dx dy M₁ M₂ M₃ ε γ0 c : ℝ) : ℝ :=
  let h := dx + dy
  let Cτ₃ := 9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * h +
      39 * M₂ ^ 2 * h + 48 * M₂ * M₃ * h ^ 2 + 32 * M₃ ^ 2 * h ^ 3
  let Cω := 2 * (Cτ₃ ^ ((5 : ℝ) / 4) / ε)
  let Copt := ((9 / 16) * (4 / 3 + 2 * c + 5 * c ^ 2) + c ^ 3 / 6) * M₃ * h ^ 3
  let Cdir := ((9 / 8) * (1 + 4 * c) + c ^ 2 / 2) * M₂ * h ^ 2
  Copt + Cω * h ^ ((15 : ℝ) / 4) * ((Copt + Cdir) / γ0 + 8 * Cdir)

theorem wenoZQShiftedErrorBound_def (dx dy M₁ M₂ M₃ ε γ0 c : ℝ) :
    wenoZQShiftedErrorBound dx dy M₁ M₂ M₃ ε γ0 c =
      (((9 / 16) * (4 / 3 + 2 * c + 5 * c ^ 2) + c ^ 3 / 6) * M₃ * (dx + dy) ^ 3) +
        (2 * ((9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * (dx + dy) +
          39 * M₂ ^ 2 * (dx + dy) + 48 * M₂ * M₃ * (dx + dy) ^ 2 +
          32 * M₃ ^ 2 * (dx + dy) ^ 3) ^ ((5 : ℝ) / 4) / ε)) * (dx + dy) ^ ((15 : ℝ) / 4) *
          ((((9 / 16) * (4 / 3 + 2 * c + 5 * c ^ 2) + c ^ 3 / 6) * M₃ * (dx + dy) ^ 3 +
            ((9 / 8) * (1 + 4 * c) + c ^ 2 / 2) * M₂ * (dx + dy) ^ 2) / γ0 +
            8 * (((9 / 8) * (1 + 4 * c) + c ^ 2 / 2) * M₂ * (dx + dy) ^ 2)) := rfl

/-- Third-order $O((dx + dy)^3)$ pointwise error of `wenoZQReconPoly` on any shifted box
`|p.1 - xi| ≤ c * dx`, `|p.2 - yj| ≤ c * dy` around cell center `(xi, yj)`. -/
theorem abs_wenoZQReconPoly_sub_le_shifted {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : 0 < γ 0)
    {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₁ M₂ M₃ c : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hc : 0 ≤ c)
    (hu : ContDiff ℝ 3 u)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ max (3 / 2) c * dx → |q.2 - yj| ≤ max (3 / 2) c * dy →
        |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ max (3 / 2) c * dx → |q.2 - yj| ≤ max (3 / 2) c * dy →
        |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {p : ℝ × ℝ} (hpx : |p.1 - xi| ≤ c * dx) (hpy : |p.2 - yj| ≤ c * dy) :
    |wenoZQReconPoly xi yj dx dy ε γ (wenoZQStencilAvg xi yj dx dy u) p - u p| ≤
      wenoZQShiftedErrorBound dx dy M₁ M₂ M₃ ε (γ 0) c := by
  dsimp only [wenoZQShiftedErrorBound]
  set h := dx + dy
  set Cτ₃ := 9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * h +
      39 * M₂ ^ 2 * h + 48 * M₂ * M₃ * h ^ 2 + 32 * M₃ ^ 2 * h ^ 3
  set Cω := 2 * (Cτ₃ ^ ((5 : ℝ) / 4) / ε)
  set Copt := ((9 / 16) * (4 / 3 + 2 * c + 5 * c ^ 2) + c ^ 3 / 6) * M₃ * h ^ 3
  set Cdir := ((9 / 8) * (1 + 4 * c) + c ^ 2 / 2) * M₂ * h ^ 2
  let ubar := wenoZQStencilAvg xi yj dx dy u
  have hCτ_nn : 0 ≤ Cτ₃ := by positivity
  have hh_nn : 0 ≤ h := (add_pos hdx hdy).le
  have hder2_st : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂ := by
    intro l₁ l₂ hl q hqx hqy
    exact hder2 l₁ l₂ hl q
      (hqx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdx.le))
      (hqy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdy.le))
  have hder3_st : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃ := by
    intro l₁ l₂ hl q hqx hqy
    exact hder3 l₁ l₂ hl q
      (hqx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdx.le))
      (hqy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdy.le))
  rw [wenoZQReconPoly_sub_exact xi yj dx dy hε hγ hsum hγ0.ne' ubar (u p) p]
  refine (abs_weno_blend_err hγ hsum hγ0 ubar (Cω * h ^ ((15 : ℝ) / 4))
    Copt Cdir
    (mul_nonneg (by positivity) (Real.rpow_nonneg hh_nn _))
    (by positivity) (by positivity)
    (abs_wenoZQWeight_sub_gamma_le_fixedEps hε hγ hsum xi yj hdx hdy hM₁ hM₂ hM₃ hu
      hder1 hder2_st hder3_st)
    (wenoZQOptPoly xi yj dx dy ubar p - u p)
    (abs_wenoZQOptPoly_sub_le_shifted xi yj hdx hdy hM₃ hc hu hder3 hpx hpy)
    (fun k ↦ wenoZQDirPoly xi yj dx dy ubar k p - u p)
    (fun k ↦ abs_wenoZQDirPoly_sub_le_shifted xi yj hdx hdy hM₂
      (hu.of_le (by norm_num)) hder2 k hpx hpy)).trans_eq ?_
  ring

private lemma abs_wenoZQReconPoly_sub_le_of_mem_box {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : 0 < γ 0)
    {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₁ M₂ M₃ c : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hc : 0 ≤ c)
    (hu : ContDiff ℝ 3 u)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ max (3 / 2) c * dx → |q.2 - yj| ≤ max (3 / 2) c * dy →
        |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ max (3 / 2) c * dx → |q.2 - yj| ≤ max (3 / 2) c * dy →
        |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (xi - c * dx) (xi + c * dx) ×ˢ Set.Icc (yj - c * dy) (yj + c * dy)) :
    |wenoZQReconPoly xi yj dx dy ε γ (wenoZQStencilAvg xi yj dx dy u) p - u p| ≤
      wenoZQShiftedErrorBound dx dy M₁ M₂ M₃ ε (γ 0) c := by
  simp only [mem_prod, mem_Icc] at hp
  exact abs_wenoZQReconPoly_sub_le_shifted hε hγ hsum hγ0 xi yj hdx hdy hM₁ hM₂ hM₃ hc hu
    hder1 hder2 hder3
    (abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    (abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)

/-- **Proposition 2 (`\label{prop:accuracy_remapping}` — In-Cell $O(h^3)$ Pointwise Accuracy)**:
when the deformed cell `K` lies inside `eulerianCellCenterRect xi yj dx dy` and
`|targetM - ∫_K u| ≤ ε₀ * volume.real K`, the remapped WENO-ZQ polynomial satisfies the explicit
$O((dx + dy)^3) + \varepsilon_0$ pointwise bound on `K`. -/
theorem abs_elWenoRemapPoly_wenoZQ_sub_le {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : 0 < γ 0)
    {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₁ M₂ M₃ targetM ε₀ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hu : ContDiff ℝ 3 u)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    (hK_sub : K ⊆ eulerianCellCenterRect xi yj dx dy)
    (hM_err : |targetM - ∫ y in K, u y| ≤ ε₀ * volume.real K)
    {x : ℝ × ℝ} (hx : x ∈ K) :
    let h := dx + dy
    let Cτ₃ := 9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * h +
        39 * M₂ ^ 2 * h + 48 * M₂ * M₃ * h ^ 2 + 32 * M₃ ^ 2 * h ^ 3
    let Cω := 2 * (Cτ₃ ^ ((5 : ℝ) / 4) / ε)
    let ε₁ := 3 * M₃ * h ^ 3 +
        Cω * h ^ ((15 : ℝ) / 4) * ((3 * M₃ * h ^ 3 + 4 * M₂ * h ^ 2) / γ 0 + 32 * M₂ * h ^ 2)
    |elWenoRemapPoly K
        (wenoZQReconPoly xi yj dx dy ε γ (wenoZQStencilAvg xi yj dx dy u)) targetM x - u x| ≤
      2 * ε₁ + ε₀ := by
  have hrect_comp : IsCompact (eulerianCellCenterRect xi yj dx dy) :=
    isCompact_Icc.prod isCompact_Icc
  exact abs_elWenoRemapPoly_sub_le_of_poly_err hK_meas hK_fin hK_pos
    (integrableOn_wenoZQReconPoly hK_meas (hrect_comp.isBounded.subset hK_sub) xi yj dx dy ε γ _)
    (hu.continuous.continuousOn.integrableOn_of_subset_isCompact
      hrect_comp hK_meas hK_sub hK_fin)
    (fun y hy ↦ abs_wenoZQReconPoly_sub_le hε hγ hsum hγ0 xi yj hdx hdy hM₁ hM₂ hM₃ hu
      hder1 hder2 hder3 (hK_sub hy))
    hM_err hx

/-- **Proposition 2 (`\label{prop:accuracy_remapping}` — In-Cell $O(h^3)$ Accuracy with
`deformedCellIntegral K uWeno`)**: corollary of `abs_elWenoRemapPoly_wenoZQ_sub_le` when
`targetM = deformedCellIntegral K uWeno` and `|uWeno - u| ≤ ε₀` on `K`. -/
theorem abs_elWenoRemapPoly_wenoZQ_integral_sub_le {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : 0 < γ 0)
    {u uWeno : ℝ × ℝ → ℝ} (huWeno : IntegrableOn uWeno K volume)
    (xi yj : ℝ) {dx dy M₁ M₂ M₃ ε₀ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hu : ContDiff ℝ 3 u)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    (hK_sub : K ⊆ eulerianCellCenterRect xi yj dx dy)
    (huWeno_err : ∀ y ∈ K, |uWeno y - u y| ≤ ε₀)
    {x : ℝ × ℝ} (hx : x ∈ K) :
    let h := dx + dy
    let Cτ₃ := 9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * h +
        39 * M₂ ^ 2 * h + 48 * M₂ * M₃ * h ^ 2 + 32 * M₃ ^ 2 * h ^ 3
    let Cω := 2 * (Cτ₃ ^ ((5 : ℝ) / 4) / ε)
    let ε₁ := 3 * M₃ * h ^ 3 +
        Cω * h ^ ((15 : ℝ) / 4) * ((3 * M₃ * h ^ 3 + 4 * M₂ * h ^ 2) / γ 0 + 32 * M₂ * h ^ 2)
    |elWenoRemapPoly K
        (wenoZQReconPoly xi yj dx dy ε γ (wenoZQStencilAvg xi yj dx dy u))
        (deformedCellIntegral K uWeno) x - u x| ≤
      2 * ε₁ + ε₀ := by
  have hrect_comp : IsCompact (eulerianCellCenterRect xi yj dx dy) :=
    isCompact_Icc.prod isCompact_Icc
  exact abs_elWenoRemapPoly_integral_sub_le hK_meas hK_fin hK_pos
    (integrableOn_wenoZQReconPoly hK_meas (hrect_comp.isBounded.subset hK_sub) xi yj dx dy ε γ _)
    (hu.continuous.continuousOn.integrableOn_of_subset_isCompact
      hrect_comp hK_meas hK_sub hK_fin)
    huWeno
    (fun y hy ↦ abs_wenoZQReconPoly_sub_le hε hγ hsum hγ0 xi yj hdx hdy hM₁ hM₂ hM₃ hu
      hder1 hder2 hder3 (hK_sub hy))
    huWeno_err hx

/-- **Proposition 2 (`\label{prop:accuracy_remapping}` — Shifted-Cell $O(h^3)$ Pointwise
Accuracy)**: when the deformed cell `K` lies inside the shifted box
`[xi - c * dx, xi + c * dx] × [yj - c * dy, yj + c * dy]` (`0 ≤ c`) around `(xi, yj)` and
`|targetM - ∫_K u| ≤ ε₀ * volume.real K`, the remapped WENO-ZQ polynomial retains full
$O((dx + dy)^3) + \varepsilon_0$ pointwise accuracy on `K`. -/
theorem abs_elWenoRemapPoly_wenoZQ_sub_le_shifted {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : 0 < γ 0)
    {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₁ M₂ M₃ c targetM ε₀ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hc : 0 ≤ c)
    (hu : ContDiff ℝ 3 u)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ max (3 / 2) c * dx → |q.2 - yj| ≤ max (3 / 2) c * dy →
        |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ max (3 / 2) c * dx → |q.2 - yj| ≤ max (3 / 2) c * dy →
        |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    (hK_sub : K ⊆ Set.Icc (xi - c * dx) (xi + c * dx) ×ˢ Set.Icc (yj - c * dy) (yj + c * dy))
    (hM_err : |targetM - ∫ y in K, u y| ≤ ε₀ * volume.real K)
    {x : ℝ × ℝ} (hx : x ∈ K) :
    |elWenoRemapPoly K
        (wenoZQReconPoly xi yj dx dy ε γ (wenoZQStencilAvg xi yj dx dy u)) targetM x - u x| ≤
      2 * wenoZQShiftedErrorBound dx dy M₁ M₂ M₃ ε (γ 0) c + ε₀ := by
  have hbox_comp : IsCompact
      (Set.Icc (xi - c * dx) (xi + c * dx) ×ˢ Set.Icc (yj - c * dy) (yj + c * dy)) :=
    isCompact_Icc.prod isCompact_Icc
  exact abs_elWenoRemapPoly_sub_le_of_poly_err hK_meas hK_fin hK_pos
    (integrableOn_wenoZQReconPoly hK_meas (hbox_comp.isBounded.subset hK_sub) xi yj dx dy ε γ _)
    (hu.continuous.continuousOn.integrableOn_of_subset_isCompact
      hbox_comp hK_meas hK_sub hK_fin)
    (fun y hy ↦ abs_wenoZQReconPoly_sub_le_of_mem_box hε hγ hsum hγ0 xi yj hdx hdy
      hM₁ hM₂ hM₃ hc hu hder1 hder2 hder3 (hK_sub hy))
    hM_err hx

/-- **Proposition 2 (`\label{prop:accuracy_remapping}` — Shifted-Cell $O(h^3)$ Accuracy with
`deformedCellIntegral K uWeno`)**: corollary of `abs_elWenoRemapPoly_wenoZQ_sub_le_shifted` when
`targetM = deformedCellIntegral K uWeno` and `|uWeno - u| ≤ ε₀` on `K`. -/
theorem abs_elWenoRemapPoly_wenoZQ_integral_sub_le_shifted {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : 0 < γ 0)
    {u uWeno : ℝ × ℝ → ℝ} (huWeno : IntegrableOn uWeno K volume)
    (xi yj : ℝ) {dx dy M₁ M₂ M₃ c ε₀ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hc : 0 ≤ c)
    (hu : ContDiff ℝ 3 u)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ max (3 / 2) c * dx → |q.2 - yj| ≤ max (3 / 2) c * dy →
        |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ max (3 / 2) c * dx → |q.2 - yj| ≤ max (3 / 2) c * dy →
        |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    (hK_sub : K ⊆ Set.Icc (xi - c * dx) (xi + c * dx) ×ˢ Set.Icc (yj - c * dy) (yj + c * dy))
    (huWeno_err : ∀ y ∈ K, |uWeno y - u y| ≤ ε₀)
    {x : ℝ × ℝ} (hx : x ∈ K) :
    |elWenoRemapPoly K
        (wenoZQReconPoly xi yj dx dy ε γ (wenoZQStencilAvg xi yj dx dy u))
        (deformedCellIntegral K uWeno) x - u x| ≤
      2 * wenoZQShiftedErrorBound dx dy M₁ M₂ M₃ ε (γ 0) c + ε₀ := by
  have hbox_comp : IsCompact
      (Set.Icc (xi - c * dx) (xi + c * dx) ×ˢ Set.Icc (yj - c * dy) (yj + c * dy)) :=
    isCompact_Icc.prod isCompact_Icc
  exact abs_elWenoRemapPoly_integral_sub_le hK_meas hK_fin hK_pos
    (integrableOn_wenoZQReconPoly hK_meas (hbox_comp.isBounded.subset hK_sub) xi yj dx dy ε γ _)
    (hu.continuous.continuousOn.integrableOn_of_subset_isCompact
      hbox_comp hK_meas hK_sub hK_fin)
    huWeno
    (fun y hy ↦ abs_wenoZQReconPoly_sub_le_of_mem_box hε hγ hsum hγ0 xi yj hdx hdy
      hM₁ hM₂ hM₃ hc hu hder1 hder2 hder3 (hK_sub hy))
    huWeno_err hx

/-- **$L^\infty(K)$ Minimum-Discrepancy Candidate Bound**: if any conservative function `q` on `K`
(`∫_K q = targetM`) satisfies `|q y - pCand y| ≤ δ` on `K`, then the constant shift applied by
`elWenoRemapPoly K pCand targetM` is bounded by `δ` everywhere. -/
theorem abs_elWenoRemapPoly_sub_cand_le {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {pCand q : ℝ × ℝ → ℝ} (hpCand : IntegrableOn pCand K volume) (hq : IntegrableOn q K volume)
    {targetM δ : ℝ} (hqM : ∫ y in K, q y = targetM) (hq_err : ∀ y ∈ K, |q y - pCand y| ≤ δ)
    (x : ℝ × ℝ) :
    |elWenoRemapPoly K pCand targetM x - pCand x| ≤ δ :=
  abs_cellMeanShiftRemap_sub_self_le_of_integral_eq hK_meas hK_fin hK_pos
    hpCand hq hqM hq_err x

/-- **$L^2(K)$ Minimum-Discrepancy Candidate Optimality**: `elWenoRemapPoly K pCand targetM`
minimizes $\int_K (q - p_{\mathrm{Cand}})^2$ among all integrable functions `q` with
$\int_K q = \mathrm{targetM}$. -/
theorem integral_sq_elWenoRemapPoly_sub_le {K : Set (ℝ × ℝ)}
    (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {pCand q : ℝ × ℝ → ℝ} (hpCand : IntegrableOn pCand K volume) (hq : IntegrableOn q K volume)
    (hsq : IntegrableOn (fun x ↦ (q x - pCand x) ^ 2) K volume)
    {targetM : ℝ} (hqM : ∫ x in K, q x = targetM) :
    (∫ x in K, (elWenoRemapPoly K pCand targetM x - pCand x) ^ 2) ≤
      ∫ x in K, (q x - pCand x) ^ 2 :=
  integral_sq_cellMeanShiftRemap_sub_le hK_fin hK_pos hpCand hq hsq hqM

end Proposition2Accuracy

end Papers.arxiv_2406_01479
