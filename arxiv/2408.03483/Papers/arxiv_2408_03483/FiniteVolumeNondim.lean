module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Engin Danis, Duc P. Truong, Derek
   DeSantis, Mark Petersen, Kim O. Rasmussen, Boian S. Alexandrov, "High-order Tensor-Train
   Finite Volume Method for Shallow Water Equations", arXiv:2408.03483 (v1),
   https://arxiv.org/abs/2408.03483v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03483.ShallowWater
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2D Finite Volume Conservation Laws and Nondimensionalization Equivalence

Formalization under standard Lean axioms of two-dimensional finite-volume cell averaging, the
exact Gauss–Green semi-discrete conservation identity, quadrature-integrated local Lax–Friedrichs
discrete telescoping and periodic conservation laws, and the dimensional-to-nondimensional
equivalence from Sections 2.2, 2.4, and the Appendix of `arXiv:2408.03483v1`.

## Main declarations

- **2D finite-volume cell averages & conservation**: `vecCellAverage2D`,
  `vecCellAverage2D_eq_double_integral`, `vecCellAverage2D_const`, `vecCellAverage2D_add`,
  `vecCellAverage2D_smul`, `vecCellAverage2D_swap`,
  `vecCellAverage2D_divergence_eq_boundary_integrals`, `semiDiscreteVecCellAverage_conservation`,
  `quadInterfaceFlux`, `quadInterfaceFlux_const`, `fvSemiDiscreteRhs2D`,
  `sum_rect_fvSemiDiscreteRhs2D`, `sum_rect_fvSemiDiscreteRhs2D_eq_zero_of_periodic`,
  `fvPeriodicFluxDiv2D`, `sum_periodic_fvPeriodicFluxDiv2D`.
- **Nondimensionalization (Appendix)**: `ReferenceScales`, `ReferenceScales.tRef`,
  `ReferenceScales.gRef`, `ReferenceScales.fRef`, `nondimLinearField`, `dimLinearField`,
  `nondimNonlinearField`, `dimNonlinearField`, `balanceLawResidual_linear_dim_eq`,
  `isClassicalLinearSWESolution_nondim_iff`, `balanceLawResidual_nonlinear_dim_eq`,
  `isClassicalNonlinearSWESolution_nondim_iff`, `coastalKelvinScales`, `inertiaGravityScales`,
  `barotropicTideScales`, `manufacturedScales`.

## Source correspondence

- `arXiv:2408.03483v1`:
  - Section 2.2, Eq. (9):
    `vecCellAverage2D`, `vecCellAverage2D_divergence_eq_boundary_integrals`,
    `semiDiscreteVecCellAverage_conservation`, `quadInterfaceFlux`, `quadInterfaceFlux_const`.
  - Section 2.4, Eq. (24): `fvSemiDiscreteRhs2D`,
    `sum_rect_fvSemiDiscreteRhs2D`, `sum_rect_fvSemiDiscreteRhs2D_eq_zero_of_periodic`,
    `fvPeriodicFluxDiv2D`, `sum_periodic_fvPeriodicFluxDiv2D`.
  - Appendix: `ReferenceScales`,
    `nondimLinearField`, `dimLinearField`, `nondimNonlinearField`, `dimNonlinearField`,
    `balanceLawResidual_linear_dim_eq`, `isClassicalLinearSWESolution_nondim_iff`,
    `balanceLawResidual_nonlinear_dim_eq`, `isClassicalNonlinearSWESolution_nondim_iff`,
    `coastalKelvinScales`, `inertiaGravityScales`, `barotropicTideScales`, `manufacturedScales`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_03483

open NumericalAnalysis.FiniteVolume

/-! ### 1. 2D Cell Averages, Exact Semi-Discrete FV Identity & LLF Quadrature Conservation -/

section FiniteVolume2D

section CellAverage2D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact 2D cell average $\widetilde{\overline{u}}_{i,j}$ defined as nested 1D `cellAverageInt`
averages for Banach-space-valued fields. -/
noncomputable def vecCellAverage2D (dx dy : ℝ) (u : ℝ → ℝ → E) (i j : ℤ) : E :=
  cellAverageInt dy (fun y ↦ cellAverageInt dx (fun x ↦ u x y) i) j

theorem vecCellAverage2D_def (dx dy : ℝ) (u : ℝ → ℝ → E) (i j : ℤ) :
    vecCellAverage2D dx dy u i j =
      cellAverageInt dy (fun y ↦ cellAverageInt dx (fun x ↦ u x y) i) j := by rfl

/-- Unfolding of `vecCellAverage2D` to a double `intervalIntegral` scaled by
$(\Delta x\,\Delta y)^{-1}$. -/
theorem vecCellAverage2D_eq_double_integral (dx dy : ℝ) (u : ℝ → ℝ → E) (i j : ℤ) :
    vecCellAverage2D dx dy u i j =
      (dx * dy)⁻¹ • ∫ y in cellLeftEdge dy j..cellRightEdge dy j,
        ∫ x in cellLeftEdge dx i..cellRightEdge dx i, u x y := by
  simp only [vecCellAverage2D_def, cellAverageInt_def]
  rw [intervalIntegral.integral_smul, smul_smul, mul_inv, mul_comm dy⁻¹ dx⁻¹]

@[simp, grind =]
theorem vecCellAverage2D_zero (dx dy : ℝ) (i j : ℤ) :
    vecCellAverage2D dx dy (fun _ _ ↦ (0 : E)) i j = 0 := by simp [vecCellAverage2D]

/-- Constant reproduction of `vecCellAverage2D` for $\Delta x \ne 0$, $\Delta y \ne 0$. -/
theorem vecCellAverage2D_const [CompleteSpace E] {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (c : E) (i j : ℤ) : vecCellAverage2D dx dy (fun _ _ ↦ c) i j = c := by
  simp_rw [vecCellAverage2D_def, cellAverageInt_const hdx c i, cellAverageInt_const hdy c j]

/-- Scalar-multiplication linearity of `vecCellAverage2D`. -/
theorem vecCellAverage2D_smul (dx dy c : ℝ) (u : ℝ → ℝ → E) (i j : ℤ) :
    vecCellAverage2D dx dy (fun x y ↦ c • u x y) i j = c • vecCellAverage2D dx dy u i j := by
  simp only [vecCellAverage2D_eq_double_integral, intervalIntegral.integral_smul]; rw [smul_comm]

/-- Additivity of `vecCellAverage2D` under cellwise interval integrability. -/
theorem vecCellAverage2D_add {dx dy : ℝ} {u v : ℝ → ℝ → E} {i j : ℤ}
    (hu_x : ∀ y ∈ Set.uIcc (cellLeftEdge dy j) (cellRightEdge dy j),
      IntervalIntegrable (fun x ↦ u x y) MeasureTheory.volume
        (cellLeftEdge dx i) (cellRightEdge dx i))
    (hv_x : ∀ y ∈ Set.uIcc (cellLeftEdge dy j) (cellRightEdge dy j),
      IntervalIntegrable (fun x ↦ v x y) MeasureTheory.volume
        (cellLeftEdge dx i) (cellRightEdge dx i))
    (hu_y : IntervalIntegrable
      (fun y ↦ ∫ x in cellLeftEdge dx i..cellRightEdge dx i, u x y)
      MeasureTheory.volume (cellLeftEdge dy j) (cellRightEdge dy j))
    (hv_y : IntervalIntegrable
      (fun y ↦ ∫ x in cellLeftEdge dx i..cellRightEdge dx i, v x y)
      MeasureTheory.volume (cellLeftEdge dy j) (cellRightEdge dy j)) :
    vecCellAverage2D dx dy (fun x y ↦ u x y + v x y) i j =
      vecCellAverage2D dx dy u i j + vecCellAverage2D dx dy v i j := by
  rw [vecCellAverage2D_eq_double_integral, vecCellAverage2D_eq_double_integral,
    vecCellAverage2D_eq_double_integral, ← smul_add]
  congr 1
  rw [intervalIntegral.integral_congr fun y hy ↦
    intervalIntegral.integral_add (hu_x y hy) (hv_x y hy),
    intervalIntegral.integral_add hu_y hv_y]

/-- Fubini swap for `vecCellAverage2D` on product-integrable functions. -/
theorem vecCellAverage2D_swap (dx dy : ℝ) {u : ℝ → ℝ → E} {i j : ℤ}
    (hint : MeasureTheory.IntegrableOn (Function.uncurry u)
      (Set.uIoc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.uIoc (cellLeftEdge dy j) (cellRightEdge dy j))) :
    vecCellAverage2D dx dy u i j =
      (dx * dy)⁻¹ • ∫ x in cellLeftEdge dx i..cellRightEdge dx i,
        ∫ y in cellLeftEdge dy j..cellRightEdge dy j, u x y := by
  rw [vecCellAverage2D_eq_double_integral]
  exact congrArg _ (MeasureTheory.intervalIntegral_intervalIntegral_swap hint).symm

/-- Exact 2D Gauss–Green cell-averaged divergence identity: on cell $(i, j)$, the cell average
of $\partial_x f_x + \partial_y f_y$ equals the sum of the two opposing interface flux integrals
scaled by $(\Delta x\,\Delta y)^{-1}$. -/
theorem vecCellAverage2D_divergence_eq_boundary_integrals [CompleteSpace E]
    (dx dy : ℝ) {fx fy : ℝ → ℝ → E} {i j : ℤ}
    (hfx_deriv : ∀ y ∈ Set.uIcc (cellLeftEdge dy j) (cellRightEdge dy j),
      ∀ x ∈ Set.uIcc (cellLeftEdge dx i) (cellRightEdge dx i),
        HasDerivAt (fun ξ ↦ fx ξ y) (deriv (fun ξ ↦ fx ξ y) x) x)
    (hfx_int_x : ∀ y ∈ Set.uIcc (cellLeftEdge dy j) (cellRightEdge dy j),
      IntervalIntegrable (fun x ↦ deriv (fun ξ ↦ fx ξ y) x) MeasureTheory.volume
        (cellLeftEdge dx i) (cellRightEdge dx i))
    (hfx_int_y : IntervalIntegrable
      (fun y ↦ fx (cellRightEdge dx i) y - fx (cellLeftEdge dx i) y) MeasureTheory.volume
      (cellLeftEdge dy j) (cellRightEdge dy j))
    (hfy_deriv : ∀ x ∈ Set.uIcc (cellLeftEdge dx i) (cellRightEdge dx i),
      ∀ y ∈ Set.uIcc (cellLeftEdge dy j) (cellRightEdge dy j),
        HasDerivAt (fun ζ ↦ fy x ζ) (deriv (fun ζ ↦ fy x ζ) y) y)
    (hfy_int_x : ∀ y ∈ Set.uIcc (cellLeftEdge dy j) (cellRightEdge dy j),
      IntervalIntegrable (fun x ↦ deriv (fun ζ ↦ fy x ζ) y) MeasureTheory.volume
        (cellLeftEdge dx i) (cellRightEdge dx i))
    (hfy_int_y : ∀ x ∈ Set.uIcc (cellLeftEdge dx i) (cellRightEdge dx i),
      IntervalIntegrable (fun y ↦ deriv (fun ζ ↦ fy x ζ) y) MeasureTheory.volume
        (cellLeftEdge dy j) (cellRightEdge dy j))
    (hfy_prod : MeasureTheory.IntegrableOn
      (Function.uncurry (fun x y ↦ deriv (fun ζ ↦ fy x ζ) y))
      (Set.uIoc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.uIoc (cellLeftEdge dy j) (cellRightEdge dy j))) :
    vecCellAverage2D dx dy
        (fun x y ↦ deriv (fun ξ ↦ fx ξ y) x + deriv (fun ζ ↦ fy x ζ) y) i j =
      (dx * dy)⁻¹ • (∫ y in cellLeftEdge dy j..cellRightEdge dy j,
        (fx (cellRightEdge dx i) y - fx (cellLeftEdge dx i) y)) +
      (dx * dy)⁻¹ • (∫ x in cellLeftEdge dx i..cellRightEdge dx i,
        (fy x (cellRightEdge dy j) - fy x (cellLeftEdge dy j))) := by
  have hfx_ftc : ∀ y ∈ Set.uIcc (cellLeftEdge dy j) (cellRightEdge dy j),
      (∫ x in cellLeftEdge dx i..cellRightEdge dx i, deriv (fun ξ ↦ fx ξ y) x) =
        fx (cellRightEdge dx i) y - fx (cellLeftEdge dx i) y := fun y hy ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hfx_deriv y hy) (hfx_int_x y hy)
  have hfx_y' : IntervalIntegrable
      (fun y ↦ ∫ x in cellLeftEdge dx i..cellRightEdge dx i, deriv (fun ξ ↦ fx ξ y) x)
      MeasureTheory.volume (cellLeftEdge dy j) (cellRightEdge dy j) :=
    hfx_int_y.congr fun y hy ↦ (hfx_ftc y (Set.uIoc_subset_uIcc hy)).symm
  have hfy_y' : IntervalIntegrable
      (fun y ↦ ∫ x in cellLeftEdge dx i..cellRightEdge dx i, deriv (fun ζ ↦ fy x ζ) y)
      MeasureTheory.volume (cellLeftEdge dy j) (cellRightEdge dy j) := by
    rw [intervalIntegrable_iff, MeasureTheory.IntegrableOn]
    simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    have hprod' : MeasureTheory.Integrable
        (Function.uncurry (fun x y ↦ deriv (fun ζ ↦ fy x ζ) y))
        ((MeasureTheory.volume.restrict (Set.uIoc (cellLeftEdge dx i) (cellRightEdge dx i))).prod
          (MeasureTheory.volume.restrict (Set.uIoc (cellLeftEdge dy j) (cellRightEdge dy j)))) := by
      rwa [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    exact (hprod'.swap.integral_prod_left).smul _
  rw [vecCellAverage2D_add hfx_int_x hfy_int_x hfx_y' hfy_y']
  congr 1
  · rw [vecCellAverage2D_eq_double_integral]
    exact congrArg _ (intervalIntegral.integral_congr hfx_ftc)
  · rw [vecCellAverage2D_swap dx dy hfy_prod]
    exact congrArg _ (intervalIntegral.integral_congr fun x hx ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (hfy_deriv x hx) (hfy_int_y x hx))

/-- Exact semi-discrete cell-averaged conservation identity for a smooth 2D conservation law
$\partial_t u + \partial_x f(u) + \partial_y g(u) = 0$ whose time derivative commutes with cell
averaging on cell $(i, j)$. -/
theorem semiDiscreteVecCellAverage_conservation [CompleteSpace E]
    (dx dy t : ℝ) {u : ℝ → ℝ → ℝ → E} {f g : E → E} {i j : ℤ}
    (hpde : ∀ x ∈ Set.uIcc (cellLeftEdge dx i) (cellRightEdge dx i),
      ∀ y ∈ Set.uIcc (cellLeftEdge dy j) (cellRightEdge dy j),
        deriv (fun τ ↦ u τ x y) t + deriv (fun ξ ↦ f (u t ξ y)) x +
          deriv (fun ζ ↦ g (u t x ζ)) y = 0)
    (hcomm : deriv (fun τ ↦ vecCellAverage2D dx dy (u τ) i j) t =
      vecCellAverage2D dx dy (fun x y ↦ deriv (fun τ ↦ u τ x y) t) i j)
    (hfx_deriv : ∀ y ∈ Set.uIcc (cellLeftEdge dy j) (cellRightEdge dy j),
      ∀ x ∈ Set.uIcc (cellLeftEdge dx i) (cellRightEdge dx i),
        HasDerivAt (fun ξ ↦ f (u t ξ y)) (deriv (fun ξ ↦ f (u t ξ y)) x) x)
    (hfx_int_x : ∀ y ∈ Set.uIcc (cellLeftEdge dy j) (cellRightEdge dy j),
      IntervalIntegrable (fun x ↦ deriv (fun ξ ↦ f (u t ξ y)) x) MeasureTheory.volume
        (cellLeftEdge dx i) (cellRightEdge dx i))
    (hfx_int_y : IntervalIntegrable
      (fun y ↦ f (u t (cellRightEdge dx i) y) - f (u t (cellLeftEdge dx i) y))
      MeasureTheory.volume (cellLeftEdge dy j) (cellRightEdge dy j))
    (hfy_deriv : ∀ x ∈ Set.uIcc (cellLeftEdge dx i) (cellRightEdge dx i),
      ∀ y ∈ Set.uIcc (cellLeftEdge dy j) (cellRightEdge dy j),
        HasDerivAt (fun ζ ↦ g (u t x ζ)) (deriv (fun ζ ↦ g (u t x ζ)) y) y)
    (hfy_int_x : ∀ y ∈ Set.uIcc (cellLeftEdge dy j) (cellRightEdge dy j),
      IntervalIntegrable (fun x ↦ deriv (fun ζ ↦ g (u t x ζ)) y) MeasureTheory.volume
        (cellLeftEdge dx i) (cellRightEdge dx i))
    (hfy_int_y : ∀ x ∈ Set.uIcc (cellLeftEdge dx i) (cellRightEdge dx i),
      IntervalIntegrable (fun y ↦ deriv (fun ζ ↦ g (u t x ζ)) y) MeasureTheory.volume
        (cellLeftEdge dy j) (cellRightEdge dy j))
    (hfy_prod : MeasureTheory.IntegrableOn
      (Function.uncurry (fun x y ↦ deriv (fun ζ ↦ g (u t x ζ)) y))
      (Set.uIoc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.uIoc (cellLeftEdge dy j) (cellRightEdge dy j))) :
    deriv (fun τ ↦ vecCellAverage2D dx dy (u τ) i j) t +
      (dx * dy)⁻¹ • (∫ y in cellLeftEdge dy j..cellRightEdge dy j,
        (f (u t (cellRightEdge dx i) y) - f (u t (cellLeftEdge dx i) y))) +
      (dx * dy)⁻¹ • (∫ x in cellLeftEdge dx i..cellRightEdge dx i,
        (g (u t x (cellRightEdge dy j)) - g (u t x (cellLeftEdge dy j)))) = 0 := by
  have hdiv := vecCellAverage2D_divergence_eq_boundary_integrals dx dy
    hfx_deriv hfx_int_x hfx_int_y hfy_deriv hfy_int_x hfy_int_y hfy_prod
  have hneg : vecCellAverage2D dx dy (fun x y ↦ deriv (fun τ ↦ u τ x y) t) i j =
      -vecCellAverage2D dx dy
        (fun x y ↦ deriv (fun ξ ↦ f (u t ξ y)) x + deriv (fun ζ ↦ g (u t x ζ)) y) i j := by
    rw [vecCellAverage2D_eq_double_integral, vecCellAverage2D_eq_double_integral, ← smul_neg,
      ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hpde x hx y hy)
  rw [hcomm, hneg, hdiv]; abel

end CellAverage2D

section QuadratureAndDiscreteFV

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Quadrature-integrated local Lax–Friedrichs interface flux
$\widehat{F} = \sum_{q} w_q\,\widehat{f}(u_q^-, u_q^+)$. -/
noncomputable def quadInterfaceFlux {m : ℕ} (w : Fin m → ℝ) (f : E → E) (lam : ℝ)
    (uMinus uPlus : Fin m → E) : E :=
  ∑ q : Fin m, w q • laxFriedrichsFlux f lam (uMinus q) (uPlus q)

theorem quadInterfaceFlux_def {m : ℕ} (w : Fin m → ℝ) (f : E → E) (lam : ℝ)
    (uMinus uPlus : Fin m → E) :
    quadInterfaceFlux w f lam uMinus uPlus =
      ∑ q : Fin m, w q • laxFriedrichsFlux f lam (uMinus q) (uPlus q) := by rfl

/-- Consistency of `quadInterfaceFlux` under unit-sum weights on constant traces. -/
theorem quadInterfaceFlux_const {m : ℕ} {w : Fin m → ℝ} (hw : ∑ q : Fin m, w q = 1)
    (f : E → E) (lam : ℝ) (u : E) :
    quadInterfaceFlux w f lam (fun _ ↦ u) (fun _ ↦ u) = f u := by
  simp_rw [quadInterfaceFlux_def, laxFriedrichsFlux_self, ← Finset.sum_smul, hw, one_smul]

/-- Semi-discrete 2D finite-volume right-hand side
$\widetilde{\overline{\mathbf{S}}}_{i,j} -
\frac{1}{\Delta x}(\widehat{\mathbf{F}}_{i+1/2,j} - \widehat{\mathbf{F}}_{i-1/2,j}) -
\frac{1}{\Delta y}(\widehat{\mathbf{G}}_{i,j+1/2} - \widehat{\mathbf{G}}_{i,j-1/2})$. -/
noncomputable def fvSemiDiscreteRhs2D (dx dy : ℝ) (Fhat Ghat Sbar : ℤ → ℤ → E)
    (i j : ℤ) : E :=
  Sbar i j - dx⁻¹ • (Fhat i j - Fhat (i - 1) j) - dy⁻¹ • (Ghat i j - Ghat i (j - 1))

theorem fvSemiDiscreteRhs2D_def (dx dy : ℝ) (Fhat Ghat Sbar : ℤ → ℤ → E) (i j : ℤ) :
    fvSemiDiscreteRhs2D dx dy Fhat Ghat Sbar i j =
      Sbar i j - dx⁻¹ • (Fhat i j - Fhat (i - 1) j) - dy⁻¹ • (Ghat i j - Ghat i (j - 1)) := by rfl

@[simp, grind =]
theorem fvSemiDiscreteRhs2D_apply (dx dy : ℝ) (Fhat Ghat Sbar : ℤ → ℤ → E) (i j : ℤ) :
    fvSemiDiscreteRhs2D dx dy Fhat Ghat Sbar i j =
      Sbar i j - dx⁻¹ • (Fhat i j - Fhat (i - 1) j) - dy⁻¹ • (Ghat i j - Ghat i (j - 1)) := by rfl

theorem fvSemiDiscreteRhs2D_const_flux (dx dy : ℝ) (f0 g0 : E) (Sbar : ℤ → ℤ → E) (i j : ℤ) :
    fvSemiDiscreteRhs2D dx dy (fun _ _ ↦ f0) (fun _ _ ↦ g0) Sbar i j = Sbar i j := by
  simp [fvSemiDiscreteRhs2D]

/-- Exact 2D discrete telescoping conservation over any finite rectangle
`Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax`. -/
theorem sum_rect_fvSemiDiscreteRhs2D (dx dy : ℝ) (Fhat Ghat Sbar : ℤ → ℤ → E)
    {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax) (hj : jMin ≤ jMax) :
    ∑ p ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax,
        fvSemiDiscreteRhs2D dx dy Fhat Ghat Sbar p.1 p.2 =
      (∑ p ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax, Sbar p.1 p.2) -
        dx⁻¹ • (∑ j ∈ Finset.Icc jMin jMax, (Fhat iMax j - Fhat (iMin - 1) j)) -
        dy⁻¹ • (∑ i ∈ Finset.Icc iMin iMax, (Ghat i jMax - Ghat i (jMin - 1))) := by
  simp_rw [fvSemiDiscreteRhs2D_def]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_product_right]
    simp_rw [← Finset.smul_sum, sum_Icc_sub_pred_int (fun i ↦ Fhat i _) hi]
  · rw [Finset.sum_product]
    simp_rw [← Finset.smul_sum, sum_Icc_sub_pred_int (fun j ↦ Ghat _ j) hj]

/-- Source-free discrete mass conservation on a rectangle with matching opposite boundary fluxes. -/
theorem sum_rect_fvSemiDiscreteRhs2D_eq_zero_of_periodic (dx dy : ℝ)
    (Fhat Ghat : ℤ → ℤ → E) {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax) (hj : jMin ≤ jMax)
    (hF : ∀ j ∈ Finset.Icc jMin jMax, Fhat iMax j = Fhat (iMin - 1) j)
    (hG : ∀ i ∈ Finset.Icc iMin iMax, Ghat i jMax = Ghat i (jMin - 1)) :
    ∑ p ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax,
        fvSemiDiscreteRhs2D dx dy Fhat Ghat (fun _ _ ↦ 0) p.1 p.2 = 0 := by
  rw [sum_rect_fvSemiDiscreteRhs2D dx dy Fhat Ghat (fun _ _ ↦ 0) hi hj]
  have hF0 : ∑ j ∈ Finset.Icc jMin jMax, (Fhat iMax j - Fhat (iMin - 1) j) = 0 :=
    Finset.sum_eq_zero fun j hj' ↦ sub_eq_zero.mpr (hF j hj')
  have hG0 : ∑ i ∈ Finset.Icc iMin iMax, (Ghat i jMax - Ghat i (jMin - 1)) = 0 :=
    Finset.sum_eq_zero fun i hi' ↦ sub_eq_zero.mpr (hG i hi')
  simp [hF0, hG0]

/-- Periodic discrete flux-divergence operator on a finite `Fin Nx × Fin Ny` torus mesh. -/
noncomputable def fvPeriodicFluxDiv2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy : ℝ) (Fhat Ghat : Fin Nx → Fin Ny → E) (i : Fin Nx) (j : Fin Ny) : E :=
  dx⁻¹ • (Fhat i j - Fhat (i - 1) j) + dy⁻¹ • (Ghat i j - Ghat i (j - 1))

theorem fvPeriodicFluxDiv2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy : ℝ) (Fhat Ghat : Fin Nx → Fin Ny → E) (i : Fin Nx) (j : Fin Ny) :
    fvPeriodicFluxDiv2D dx dy Fhat Ghat i j =
      dx⁻¹ • (Fhat i j - Fhat (i - 1) j) + dy⁻¹ • (Ghat i j - Ghat i (j - 1)) := by rfl

omit [Module ℝ E] in
private theorem sum_fin_sub_shift_one {N : ℕ} [NeZero N] (F : Fin N → E) :
    ∑ k : Fin N, (F k - F (k - 1)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.subRight (1 : Fin N)) F).symm

/-- Exact discrete conservation on a doubly periodic `Fin Nx × Fin Ny` mesh. -/
theorem sum_periodic_fvPeriodicFluxDiv2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy : ℝ) (Fhat Ghat : Fin Nx → Fin Ny → E) :
    (∑ i : Fin Nx, ∑ j : Fin Ny, fvPeriodicFluxDiv2D dx dy Fhat Ghat i j) = 0 := by
  simp_rw [fvPeriodicFluxDiv2D_def, Finset.sum_add_distrib]
  have hx : (∑ i : Fin Nx, ∑ j : Fin Ny, dx⁻¹ • (Fhat i j - Fhat (i - 1) j)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.smul_sum, sum_fin_sub_shift_one (fun i ↦ Fhat i j), smul_zero]
  have hy : (∑ i : Fin Nx, ∑ j : Fin Ny, dy⁻¹ • (Ghat i j - Ghat i (j - 1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.smul_sum, sum_fin_sub_shift_one (fun j ↦ Ghat i j), smul_zero]
  rw [hx, hy, add_zero]

end QuadratureAndDiscreteFV

end FiniteVolume2D

/-! ### 2. Appendix: Nondimensionalization Scale Invariance & Benchmark Reference Scales -/

/-- Characteristic length, velocity, and height scales $(L^*_{\mathrm{ref}}, U^*_{\mathrm{ref}},
H^*_{\mathrm{ref}})$ used to nondimensionalize the Shallow Water Equations in the Appendix. -/
structure ReferenceScales where
  /-- Characteristic horizontal length scale $L^*_{\mathrm{ref}}$. -/
  Lref : ℝ
  /-- Characteristic horizontal velocity scale $U^*_{\mathrm{ref}}$. -/
  Uref : ℝ
  /-- Characteristic vertical height/elevation scale $H^*_{\mathrm{ref}}$. -/
  Href : ℝ

namespace ReferenceScales

/-- Derived time scale $t^*_{\mathrm{ref}} = L^*_{\mathrm{ref}} / U^*_{\mathrm{ref}}$. -/
noncomputable def tRef (sc : ReferenceScales) : ℝ := sc.Lref / sc.Uref

/-- Derived gravity scale $g^*_{\mathrm{ref}} = (U^*_{\mathrm{ref}})^2 / H^*_{\mathrm{ref}}$. -/
noncomputable def gRef (sc : ReferenceScales) : ℝ := sc.Uref ^ 2 / sc.Href

/-- Derived Coriolis scale $f^*_{\mathrm{ref}} = U^*_{\mathrm{ref}} / L^*_{\mathrm{ref}}$. -/
noncomputable def fRef (sc : ReferenceScales) : ℝ := sc.Uref / sc.Lref

theorem tRef_def (sc : ReferenceScales) : sc.tRef = sc.Lref / sc.Uref := by rfl
theorem gRef_def (sc : ReferenceScales) : sc.gRef = sc.Uref ^ 2 / sc.Href := by rfl
theorem fRef_def (sc : ReferenceScales) : sc.fRef = sc.Uref / sc.Lref := by rfl

theorem tRef_pos {sc : ReferenceScales} (hL : 0 < sc.Lref) (hU : 0 < sc.Uref) : 0 < sc.tRef :=
  div_pos hL hU
theorem gRef_pos {sc : ReferenceScales} (hU : 0 < sc.Uref) (hH : 0 < sc.Href) : 0 < sc.gRef :=
  div_pos (sq_pos_of_pos hU) hH
theorem fRef_pos {sc : ReferenceScales} (hL : 0 < sc.Lref) (hU : 0 < sc.Uref) : 0 < sc.fRef :=
  div_pos hU hL

end ReferenceScales

/-- Nondimensionalization map for linear SWE fields $\mathbf{U}^* = (\eta^*, u^*, v^*)^\top$. -/
noncomputable def nondimLinearField (sc : ReferenceScales)
    (Ustar : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (t x y : ℝ) : Fin 3 → ℝ :=
  sweVec
    (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 0 / sc.Href)
    (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 1 / sc.Uref)
    (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 2 / sc.Uref)

/-- Dimensionalization map reconstructing $\mathbf{U}^*$ from a nondimensional linear field. -/
noncomputable def dimLinearField (sc : ReferenceScales)
    (U : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (tStar xStar yStar : ℝ) : Fin 3 → ℝ :=
  sweVec
    (sc.Href * U (tStar / sc.tRef) (xStar / sc.Lref) (yStar / sc.Lref) 0)
    (sc.Uref * U (tStar / sc.tRef) (xStar / sc.Lref) (yStar / sc.Lref) 1)
    (sc.Uref * U (tStar / sc.tRef) (xStar / sc.Lref) (yStar / sc.Lref) 2)

/-- Nondimensionalization map for nonlinear SWE conserved fields $(h^*, h^* u^*, h^* v^*)^\top$. -/
noncomputable def nondimNonlinearField (sc : ReferenceScales)
    (Ustar : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (t x y : ℝ) : Fin 3 → ℝ :=
  sweVec
    (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 0 / sc.Href)
    (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 1 / (sc.Href * sc.Uref))
    (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 2 / (sc.Href * sc.Uref))

/-- Dimensionalization map reconstructing $\mathbf{U}^*$ from a nondimensional nonlinear field. -/
noncomputable def dimNonlinearField (sc : ReferenceScales)
    (U : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (tStar xStar yStar : ℝ) : Fin 3 → ℝ :=
  sweVec
    (sc.Href * U (tStar / sc.tRef) (xStar / sc.Lref) (yStar / sc.Lref) 0)
    (sc.Href * sc.Uref * U (tStar / sc.tRef) (xStar / sc.Lref) (yStar / sc.Lref) 1)
    (sc.Href * sc.Uref * U (tStar / sc.tRef) (xStar / sc.Lref) (yStar / sc.Lref) 2)

theorem nondimLinearField_def (sc : ReferenceScales)
    (Ustar : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (t x y : ℝ) :
    nondimLinearField sc Ustar t x y =
      sweVec
        (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 0 / sc.Href)
        (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 1 / sc.Uref)
        (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 2 / sc.Uref) := by rfl

theorem dimLinearField_def (sc : ReferenceScales)
    (U : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (tStar xStar yStar : ℝ) :
    dimLinearField sc U tStar xStar yStar =
      sweVec
        (sc.Href * U (tStar / sc.tRef) (xStar / sc.Lref) (yStar / sc.Lref) 0)
        (sc.Uref * U (tStar / sc.tRef) (xStar / sc.Lref) (yStar / sc.Lref) 1)
        (sc.Uref * U (tStar / sc.tRef) (xStar / sc.Lref) (yStar / sc.Lref) 2) := by rfl

theorem nondimNonlinearField_def (sc : ReferenceScales)
    (Ustar : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (t x y : ℝ) :
    nondimNonlinearField sc Ustar t x y =
      sweVec
        (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 0 / sc.Href)
        (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 1 / (sc.Href * sc.Uref))
        (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 2 / (sc.Href * sc.Uref)) := by rfl

theorem dimNonlinearField_def (sc : ReferenceScales)
    (U : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (tStar xStar yStar : ℝ) :
    dimNonlinearField sc U tStar xStar yStar =
      sweVec
        (sc.Href * U (tStar / sc.tRef) (xStar / sc.Lref) (yStar / sc.Lref) 0)
        (sc.Href * sc.Uref * U (tStar / sc.tRef) (xStar / sc.Lref) (yStar / sc.Lref) 1)
        (sc.Href * sc.Uref * U (tStar / sc.tRef) (xStar / sc.Lref) (yStar / sc.Lref) 2) := by rfl

/-- Compatibility of `nondimNonlinearField` with primitive variables $(h^*, u^*, v^*)$. -/
theorem nondimNonlinearField_state {sc : ReferenceScales} (hH : sc.Href ≠ 0)
    (hStar uStar vStar : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    nondimNonlinearField sc
        (fun τ ξ ζ ↦ nonlinearSWEState (hStar τ ξ ζ) (uStar τ ξ ζ) (vStar τ ξ ζ)) t x y =
      nonlinearSWEState
        (hStar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) / sc.Href)
        (uStar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) / sc.Uref)
        (vStar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) / sc.Uref) := by
  simp only [nondimNonlinearField_def, nonlinearSWEState_def, sweVec_zero, sweVec_one, sweVec_two,
    sweVec_ext_iff]
  refine ⟨trivial, ?_, ?_⟩ <;> field_simp [hH]

theorem dimLinearField_nondimLinearField {sc : ReferenceScales}
    (hL : 0 < sc.Lref) (hU : 0 < sc.Uref) (hH : 0 < sc.Href)
    (Ustar : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    dimLinearField sc (nondimLinearField sc Ustar) = Ustar := by
  have ht : sc.tRef ≠ 0 := (sc.tRef_pos hL hU).ne'
  ext tStar xStar yStar i
  fin_cases i <;> simp [dimLinearField, nondimLinearField, mul_div_cancel₀ _ ht,
    mul_div_cancel₀ _ hL.ne', mul_div_cancel₀ _ hH.ne', mul_div_cancel₀ _ hU.ne']

theorem nondimLinearField_dimLinearField {sc : ReferenceScales}
    (hL : 0 < sc.Lref) (hU : 0 < sc.Uref) (hH : 0 < sc.Href)
    (U : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    nondimLinearField sc (dimLinearField sc U) = U := by
  have ht : sc.tRef ≠ 0 := (sc.tRef_pos hL hU).ne'
  ext t x y i
  fin_cases i <;> simp [nondimLinearField, dimLinearField, mul_div_cancel_left₀ _ ht,
    mul_div_cancel_left₀ _ hL.ne', mul_div_cancel_left₀ _ hH.ne', mul_div_cancel_left₀ _ hU.ne']

theorem dimNonlinearField_nondimNonlinearField {sc : ReferenceScales}
    (hL : 0 < sc.Lref) (hU : 0 < sc.Uref) (hH : 0 < sc.Href)
    (Ustar : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    dimNonlinearField sc (nondimNonlinearField sc Ustar) = Ustar := by
  have ht : sc.tRef ≠ 0 := (sc.tRef_pos hL hU).ne'
  have hHU : sc.Href * sc.Uref ≠ 0 := mul_ne_zero hH.ne' hU.ne'
  ext tStar xStar yStar i
  fin_cases i <;> simp [dimNonlinearField, nondimNonlinearField, mul_div_cancel₀ _ ht,
    mul_div_cancel₀ _ hL.ne', mul_div_cancel₀ _ hH.ne', mul_div_cancel₀ _ hHU]

theorem nondimNonlinearField_dimNonlinearField {sc : ReferenceScales}
    (hL : 0 < sc.Lref) (hU : 0 < sc.Uref) (hH : 0 < sc.Href)
    (U : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    nondimNonlinearField sc (dimNonlinearField sc U) = U := by
  have ht : sc.tRef ≠ 0 := (sc.tRef_pos hL hU).ne'
  have hHU : sc.Href * sc.Uref ≠ 0 := mul_ne_zero hH.ne' hU.ne'
  ext t x y i
  fin_cases i <;> simp [nondimNonlinearField, dimNonlinearField, mul_div_cancel_left₀ _ ht,
    mul_div_cancel_left₀ _ hL.ne', mul_div_cancel_left₀ _ hH.ne', mul_div_cancel_left₀ _ hHU]

private theorem deriv_comp_const_mul (φ : ℝ → ℝ) (a s : ℝ) :
    deriv (fun z ↦ φ (a * z)) s = a * deriv φ (a * s) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hd : DifferentiableAt ℝ φ (a * s)
    · have h1 : HasDerivAt (fun z : ℝ ↦ a * z) a s := by
        simpa using (hasDerivAt_id s).const_mul a
      exact ((hd.hasDerivAt.comp s h1).deriv).trans (mul_comm _ _)
    · have hd' : ¬ DifferentiableAt ℝ (fun z ↦ φ (a * z)) s := by
        intro hc
        have hcomp := (show DifferentiableAt ℝ (fun z ↦ φ (a * z)) (a⁻¹ * (a * s)) by
          rwa [inv_mul_cancel_left₀ ha]).comp (a * s) (differentiableAt_id.const_mul a⁻¹)
        have hfun : (fun z ↦ φ (a * z)) ∘ (fun w ↦ a⁻¹ * w) = φ := by
          ext w; simp [mul_inv_cancel_left₀ ha]
        rw [hfun] at hcomp; exact hd hcomp
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', mul_zero]

private theorem deriv_div_comp_const_mul (φ : ℝ → ℝ) (a c s : ℝ) :
    deriv (fun z ↦ φ (a * z) / c) s = (a / c) * deriv φ (a * s) := by
  have hfun : (fun z ↦ φ (a * z) / c) = (fun z ↦ c⁻¹ * φ (a * z)) := by
    ext z; rw [div_eq_inv_mul]
  rw [hfun, deriv_const_mul_field, deriv_comp_const_mul]
  ring

private theorem differentiableAt_comp_const_mul_iff {φ : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    DifferentiableAt ℝ (fun z ↦ φ (a * z)) s ↔ DifferentiableAt ℝ φ (a * s) := by
  refine ⟨fun hc ↦ ?_, fun hd ↦ hd.comp s (differentiableAt_id.const_mul a)⟩
  have hcomp := (show DifferentiableAt ℝ (fun z ↦ φ (a * z)) (a⁻¹ * (a * s)) by
    rwa [inv_mul_cancel_left₀ ha]).comp (a * s) (differentiableAt_id.const_mul a⁻¹)
  have hfun : (fun z ↦ φ (a * z)) ∘ (fun w ↦ a⁻¹ * w) = φ := by
    ext w; simp [mul_inv_cancel_left₀ ha]
  rwa [hfun] at hcomp

private theorem differentiableAt_scaled_div_iff {φ : ℝ → ℝ} {a c : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (xStar : ℝ) :
    DifferentiableAt ℝ (fun z ↦ φ (a * z) / c) (xStar / a) ↔ DifferentiableAt ℝ φ xStar := by
  have hrew : a * (xStar / a) = xStar := mul_div_cancel₀ xStar ha
  constructor
  · intro h
    have hmul : DifferentiableAt ℝ (fun z ↦ φ (a * z)) (xStar / a) := by
      simpa only [mul_div_cancel₀ _ hc] using h.const_mul c
    simpa only [hrew] using (differentiableAt_comp_const_mul_iff ha (xStar / a)).mp hmul
  · intro h
    exact ((differentiableAt_comp_const_mul_iff ha (xStar / a)).mpr (hrew.symm ▸ h)).div_const c

private theorem forall_diffAt_scaled_vec_iff {a : ℝ} (ha : a ≠ 0)
    (c : Fin 3 → ℝ) (hc : ∀ i, c i ≠ 0) (Φ : ℝ → Fin 3 → ℝ) :
    (∀ s i, DifferentiableAt ℝ (fun z ↦ Φ (a * z) i / c i) s) ↔
      (∀ sStar i, DifferentiableAt ℝ (fun z ↦ Φ z i) sStar) := by
  constructor
  · intro h sStar i
    exact (differentiableAt_scaled_div_iff ha (hc i) sStar).mp (h (sStar / a) i)
  · intro h s i
    exact ((differentiableAt_comp_const_mul_iff ha s).mpr (h (a * s) i)).div_const (c i)

/-- Exact algebraic residual scaling identity for the linear Shallow Water Equations. -/
theorem balanceLawResidual_linear_dim_eq {sc : ReferenceScales}
    (hL : 0 < sc.Lref) (hU : 0 < sc.Uref) (hH : 0 < sc.Href)
    (HStar gStar fStar : ℝ) (Ustar : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (t x y : ℝ) :
    let H := HStar / sc.Href
    let g := gStar / sc.gRef
    let f := fStar / sc.fRef
    balanceLawResidual (linearSWEFluxX HStar gStar) (linearSWEFluxY HStar gStar)
        (linearSWESource fStar) Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) =
      sweVec
        ((sc.Href / sc.tRef) *
          balanceLawResidual (linearSWEFluxX H g) (linearSWEFluxY H g) (linearSWESource f)
            (nondimLinearField sc Ustar) t x y 0)
        ((sc.Uref / sc.tRef) *
          balanceLawResidual (linearSWEFluxX H g) (linearSWEFluxY H g) (linearSWESource f)
            (nondimLinearField sc Ustar) t x y 1)
        ((sc.Uref / sc.tRef) *
          balanceLawResidual (linearSWEFluxX H g) (linearSWEFluxY H g) (linearSWESource f)
            (nondimLinearField sc Ustar) t x y 2) := by
  have ht : sc.tRef ≠ 0 := (sc.tRef_pos hL hU).ne'
  have hgR : sc.gRef ≠ 0 := (sc.gRef_pos hU hH).ne'
  have hfR : sc.fRef ≠ 0 := (sc.fRef_pos hL hU).ne'
  rw [← sweVec_eta (balanceLawResidual _ _ _ _ _ _ _), sweVec_ext_iff]
  simp only [balanceLawResidual_apply, nondimLinearField_def, sweVec_zero, sweVec_one, sweVec_two,
    linearSWEFluxX_zero_idx, linearSWEFluxX_one_idx, linearSWEFluxX_two_idx,
    linearSWEFluxY_zero_idx, linearSWEFluxY_one_idx, linearSWEFluxY_two_idx,
    linearSWESource_zero_idx, linearSWESource_one_idx, linearSWESource_two_idx, deriv_const]
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_div_comp_const_mul (fun τ ↦ Ustar τ (sc.Lref * x) (sc.Lref * y) 0) sc.tRef sc.Href t,
      show (fun ξ ↦ HStar / sc.Href * (Ustar (sc.tRef * t) (sc.Lref * ξ) (sc.Lref * y) 1 /
          sc.Uref)) =
        (fun ξ ↦ (HStar * Ustar (sc.tRef * t) (sc.Lref * ξ) (sc.Lref * y) 1) /
          (sc.Href * sc.Uref)) by ext ξ; ring,
      show (fun ζ ↦ HStar / sc.Href * (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * ζ) 2 /
          sc.Uref)) =
        (fun ζ ↦ (HStar * Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * ζ) 2) /
          (sc.Href * sc.Uref)) by ext ζ; ring,
      deriv_div_comp_const_mul (fun ξ ↦ HStar * Ustar (sc.tRef * t) ξ (sc.Lref * y) 1),
      deriv_div_comp_const_mul (fun ζ ↦ HStar * Ustar (sc.tRef * t) (sc.Lref * x) ζ 2)]
    simp only [ReferenceScales.tRef_def] at ht ⊢
    field_simp [hL.ne', hU.ne', hH.ne', ht]; ring
  · rw [deriv_div_comp_const_mul (fun τ ↦ Ustar τ (sc.Lref * x) (sc.Lref * y) 1) sc.tRef sc.Uref t,
      show (fun ξ ↦ gStar / sc.gRef * (Ustar (sc.tRef * t) (sc.Lref * ξ) (sc.Lref * y) 0 /
          sc.Href)) =
        (fun ξ ↦ (gStar * Ustar (sc.tRef * t) (sc.Lref * ξ) (sc.Lref * y) 0) /
          (sc.gRef * sc.Href)) by ext ξ; ring,
      deriv_div_comp_const_mul (fun ξ ↦ gStar * Ustar (sc.tRef * t) ξ (sc.Lref * y) 0)]
    simp only [ReferenceScales.tRef_def, ReferenceScales.gRef_def,
      ReferenceScales.fRef_def] at ht hgR hfR ⊢
    field_simp [hL.ne', hU.ne', hH.ne', ht, hgR, hfR]; ring
  · rw [deriv_div_comp_const_mul (fun τ ↦ Ustar τ (sc.Lref * x) (sc.Lref * y) 2) sc.tRef sc.Uref t,
      show (fun ζ ↦ gStar / sc.gRef * (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * ζ) 0 /
          sc.Href)) =
        (fun ζ ↦ (gStar * Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * ζ) 0) /
          (sc.gRef * sc.Href)) by ext ζ; ring,
      deriv_div_comp_const_mul (fun ζ ↦ gStar * Ustar (sc.tRef * t) (sc.Lref * x) ζ 0)]
    simp only [ReferenceScales.tRef_def, ReferenceScales.gRef_def,
      ReferenceScales.fRef_def] at ht hgR hfR ⊢
    field_simp [hL.ne', hU.ne', hH.ne', ht, hgR, hfR]; ring

/-- Exact nondimensionalization equivalence for the linear Shallow Water Equations. -/
theorem isClassicalLinearSWESolution_nondim_iff {sc : ReferenceScales}
    (hL : 0 < sc.Lref) (hU : 0 < sc.Uref) (hH : 0 < sc.Href)
    (HStar gStar fStar : ℝ) (Ustar : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    IsClassicalBalanceSolution
        (linearSWEFluxX (HStar / sc.Href) (gStar / sc.gRef))
        (linearSWEFluxY (HStar / sc.Href) (gStar / sc.gRef))
        (linearSWESource (fStar / sc.fRef))
        (nondimLinearField sc Ustar) ↔
      IsClassicalBalanceSolution
        (linearSWEFluxX HStar gStar) (linearSWEFluxY HStar gStar) (linearSWESource fStar)
        Ustar := by
  have ht : sc.tRef ≠ 0 := (sc.tRef_pos hL hU).ne'
  have hHref_ne : (sc.Href / sc.tRef) ≠ 0 := (div_pos hH (sc.tRef_pos hL hU)).ne'
  have hUref_ne : (sc.Uref / sc.tRef) ≠ 0 := (div_pos hU (sc.tRef_pos hL hU)).ne'
  let c : Fin 3 → ℝ := sweVec sc.Href sc.Uref sc.Uref
  have hc : ∀ i, c i ≠ 0 := fun i ↦ by
    fin_cases i <;> simp [c, hH.ne', hU.ne']
  have hnd : ∀ t x y i, nondimLinearField sc Ustar t x y i =
      Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) i / c i := fun t x y i ↦ by
    fin_cases i <;> simp [c, nondimLinearField_def]
  have hdt_iff : (∀ t x y i, DifferentiableAt ℝ (fun τ ↦ nondimLinearField sc Ustar τ x y i) t) ↔
      (∀ tS xS yS i, DifferentiableAt ℝ (fun τ ↦ Ustar τ xS yS i) tS) := by
    simp_rw [hnd]
    refine ⟨fun h tS xS yS i ↦ ?_, fun h t x y i ↦ ?_⟩
    · exact ((forall_diffAt_scaled_vec_iff ht c hc
        (fun τ ↦ Ustar τ xS yS)).mp fun t i ↦ by
          simpa [mul_div_cancel₀ _ hL.ne'] using h t (xS / sc.Lref) (yS / sc.Lref) i) tS i
    · exact ((forall_diffAt_scaled_vec_iff ht c hc
        (fun τ ↦ Ustar τ (sc.Lref * x) (sc.Lref * y))).mpr fun tS i ↦ h tS _ _ i) t i
  have hdx_iff : (∀ t x y i, DifferentiableAt ℝ (fun ξ ↦ nondimLinearField sc Ustar t ξ y i) x) ↔
      (∀ tS xS yS i, DifferentiableAt ℝ (fun ξ ↦ Ustar tS ξ yS i) xS) := by
    simp_rw [hnd]
    refine ⟨fun h tS xS yS i ↦ ?_, fun h t x y i ↦ ?_⟩
    · exact ((forall_diffAt_scaled_vec_iff hL.ne' c hc
        (fun ξ ↦ Ustar tS ξ yS)).mp fun x i ↦ by
          simpa [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ hL.ne'] using
            h (tS / sc.tRef) x (yS / sc.Lref) i) xS i
    · exact ((forall_diffAt_scaled_vec_iff hL.ne' c hc
        (fun ξ ↦ Ustar (sc.tRef * t) ξ (sc.Lref * y))).mpr fun xS i ↦ h _ xS _ i) x i
  have hdy_iff : (∀ t x y i, DifferentiableAt ℝ (fun ζ ↦ nondimLinearField sc Ustar t x ζ i) y) ↔
      (∀ tS xS yS i, DifferentiableAt ℝ (fun ζ ↦ Ustar tS xS ζ i) yS) := by
    simp_rw [hnd]
    refine ⟨fun h tS xS yS i ↦ ?_, fun h t x y i ↦ ?_⟩
    · exact ((forall_diffAt_scaled_vec_iff hL.ne' c hc
        (fun ζ ↦ Ustar tS xS ζ)).mp fun y i ↦ by
          simpa [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ hL.ne'] using
            h (tS / sc.tRef) (xS / sc.Lref) y i) yS i
    · exact ((forall_diffAt_scaled_vec_iff hL.ne' c hc
        (fun ζ ↦ Ustar (sc.tRef * t) (sc.Lref * x) ζ)).mpr fun yS i ↦ h _ _ yS i) y i
  have hlin_F : ∀ (H g : ℝ) (U : ℝ → ℝ → ℝ → Fin 3 → ℝ),
      (∀ t x y i, DifferentiableAt ℝ (fun ξ ↦ U t ξ y i) x) →
      ∀ t x y i, DifferentiableAt ℝ (fun ξ ↦ linearSWEFluxX H g (U t ξ y) i) x := by
    intro H g U hdx t x y i; fin_cases i
    · simpa [linearSWEFluxX_zero_idx] using (hdx t x y 1).const_mul H
    · simpa [linearSWEFluxX_one_idx] using (hdx t x y 0).const_mul g
    · simp [linearSWEFluxX_two_idx]
  have hlin_G : ∀ (H g : ℝ) (U : ℝ → ℝ → ℝ → Fin 3 → ℝ),
      (∀ t x y i, DifferentiableAt ℝ (fun ζ ↦ U t x ζ i) y) →
      ∀ t x y i, DifferentiableAt ℝ (fun ζ ↦ linearSWEFluxY H g (U t x ζ) i) y := by
    intro H g U hdy t x y i; fin_cases i
    · simpa [linearSWEFluxY_zero_idx] using (hdy t x y 2).const_mul H
    · simp [linearSWEFluxY_one_idx]
    · simpa [linearSWEFluxY_two_idx] using (hdy t x y 0).const_mul g
  rw [isClassicalBalanceSolution_def, isClassicalBalanceSolution_def]
  constructor
  · rintro ⟨hdt, hdx, hdy, _, _, hres⟩
    have hdx' := hdx_iff.mp hdx
    have hdy' := hdy_iff.mp hdy
    refine ⟨hdt_iff.mp hdt, hdx', hdy', hlin_F _ _ _ hdx', hlin_G _ _ _ hdy', fun tS xS yS ↦ ?_⟩
    have hscale := balanceLawResidual_linear_dim_eq hL hU hH HStar gStar fStar Ustar
      (tS / sc.tRef) (xS / sc.Lref) (yS / sc.Lref)
    simp only [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ hL.ne', hres, Pi.zero_apply, mul_zero,
      sweVec_zero_zero_zero] at hscale
    exact hscale
  · rintro ⟨hdt', hdx', hdy', _, _, hres'⟩
    have hdx := hdx_iff.mpr hdx'
    have hdy := hdy_iff.mpr hdy'
    refine ⟨hdt_iff.mpr hdt', hdx, hdy, hlin_F _ _ _ hdx, hlin_G _ _ _ hdy, fun t x y ↦ ?_⟩
    have hscale := balanceLawResidual_linear_dim_eq hL hU hH HStar gStar fStar Ustar t x y
    rw [hres'] at hscale
    rw [← sweVec_eta (balanceLawResidual _ _ _ _ t x y), sweVec_eq_zero_iff]
    have h0 := congr_fun hscale 0; have h1 := congr_fun hscale 1; have h2 := congr_fun hscale 2
    simp only [Pi.zero_apply, sweVec_zero, sweVec_one, sweVec_two] at h0 h1 h2
    exact ⟨(mul_eq_zero.mp h0.symm).resolve_left hHref_ne,
      (mul_eq_zero.mp h1.symm).resolve_left hUref_ne,
      (mul_eq_zero.mp h2.symm).resolve_left hUref_ne⟩

/-- Pointwise flux scaling identity for `nonlinearSWEFluxX` under `nondimNonlinearField`. -/
theorem nonlinearSWEFluxX_nondim_eq {sc : ReferenceScales}
    (hU : 0 < sc.Uref) (hH : 0 < sc.Href)
    (gStar : ℝ) (Ustar : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (t x y : ℝ) :
    nonlinearSWEFluxX (gStar / sc.gRef) (nondimNonlinearField sc Ustar t x y) =
      sweVec
        (nonlinearSWEFluxX gStar (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y)) 0 /
          (sc.Href * sc.Uref))
        (nonlinearSWEFluxX gStar (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y)) 1 /
          (sc.Href * sc.Uref ^ 2))
        (nonlinearSWEFluxX gStar (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y)) 2 /
          (sc.Href * sc.Uref ^ 2)) := by
  have hgR : sc.gRef ≠ 0 := (sc.gRef_pos hU hH).ne'
  rw [nonlinearSWEFluxX_def, sweVec_ext_iff]
  simp only [nondimNonlinearField_def, sweVec_zero, sweVec_one, sweVec_two,
    nonlinearSWEFluxX_zero_idx, nonlinearSWEFluxX_one_idx, nonlinearSWEFluxX_two_idx,
    ReferenceScales.gRef_def] at hgR ⊢
  refine ⟨trivial, ?_, ?_⟩
  · by_cases h0 : Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 0 = 0
    · simp [h0]
    · field_simp [hU.ne', hH.ne', hgR, h0]
  · by_cases h0 : Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 0 = 0
    · simp [h0]
    · field_simp [hU.ne', hH.ne', h0]

/-- Pointwise flux scaling identity for `nonlinearSWEFluxY` under `nondimNonlinearField`. -/
theorem nonlinearSWEFluxY_nondim_eq {sc : ReferenceScales}
    (hU : 0 < sc.Uref) (hH : 0 < sc.Href)
    (gStar : ℝ) (Ustar : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (t x y : ℝ) :
    nonlinearSWEFluxY (gStar / sc.gRef) (nondimNonlinearField sc Ustar t x y) =
      sweVec
        (nonlinearSWEFluxY gStar (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y)) 0 /
          (sc.Href * sc.Uref))
        (nonlinearSWEFluxY gStar (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y)) 1 /
          (sc.Href * sc.Uref ^ 2))
        (nonlinearSWEFluxY gStar (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y)) 2 /
          (sc.Href * sc.Uref ^ 2)) := by
  have hgR : sc.gRef ≠ 0 := (sc.gRef_pos hU hH).ne'
  rw [nonlinearSWEFluxY_def, sweVec_ext_iff]
  simp only [nondimNonlinearField_def, sweVec_zero, sweVec_one, sweVec_two,
    nonlinearSWEFluxY_zero_idx, nonlinearSWEFluxY_one_idx, nonlinearSWEFluxY_two_idx,
    ReferenceScales.gRef_def] at hgR ⊢
  refine ⟨trivial, ?_, ?_⟩
  · by_cases h0 : Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 0 = 0
    · simp [h0]
    · field_simp [hU.ne', hH.ne', h0]
  · by_cases h0 : Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) 0 = 0
    · simp [h0]
    · field_simp [hU.ne', hH.ne', hgR, h0]

/-- Exact algebraic residual scaling identity for the nonlinear Shallow Water Equations. -/
theorem balanceLawResidual_nonlinear_dim_eq {sc : ReferenceScales}
    (hL : 0 < sc.Lref) (hU : 0 < sc.Uref) (hH : 0 < sc.Href)
    (gStar fStar : ℝ) (Ustar : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (t x y : ℝ) :
    let g := gStar / sc.gRef
    let f := fStar / sc.fRef
    balanceLawResidual (nonlinearSWEFluxX gStar) (nonlinearSWEFluxY gStar)
        (nonlinearSWESource fStar) Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) =
      sweVec
        ((sc.Href / sc.tRef) *
          balanceLawResidual (nonlinearSWEFluxX g) (nonlinearSWEFluxY g) (nonlinearSWESource f)
            (nondimNonlinearField sc Ustar) t x y 0)
        ((sc.Href * sc.Uref / sc.tRef) *
          balanceLawResidual (nonlinearSWEFluxX g) (nonlinearSWEFluxY g) (nonlinearSWESource f)
            (nondimNonlinearField sc Ustar) t x y 1)
        ((sc.Href * sc.Uref / sc.tRef) *
          balanceLawResidual (nonlinearSWEFluxX g) (nonlinearSWEFluxY g) (nonlinearSWESource f)
            (nondimNonlinearField sc Ustar) t x y 2) := by
  have ht : sc.tRef ≠ 0 := (sc.tRef_pos hL hU).ne'
  have hfR : sc.fRef ≠ 0 := (sc.fRef_pos hL hU).ne'
  have hFx : ∀ i,
      (fun ξ ↦ nonlinearSWEFluxX (gStar / sc.gRef) (nondimNonlinearField sc Ustar t ξ y) i) =
      (fun ξ ↦
        nonlinearSWEFluxX gStar (Ustar (sc.tRef * t) (sc.Lref * ξ) (sc.Lref * y)) i /
          (sweVec (sc.Href * sc.Uref) (sc.Href * sc.Uref ^ 2) (sc.Href * sc.Uref ^ 2) i)) :=
    fun i ↦ funext fun ξ ↦ by
      rw [nonlinearSWEFluxX_nondim_eq hU hH gStar Ustar t ξ y]
      fin_cases i <;> simp
  have hGy : ∀ i,
      (fun ζ ↦ nonlinearSWEFluxY (gStar / sc.gRef) (nondimNonlinearField sc Ustar t x ζ) i) =
      (fun ζ ↦
        nonlinearSWEFluxY gStar (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * ζ)) i /
          (sweVec (sc.Href * sc.Uref) (sc.Href * sc.Uref ^ 2) (sc.Href * sc.Uref ^ 2) i)) :=
    fun i ↦ funext fun ζ ↦ by
      rw [nonlinearSWEFluxY_nondim_eq hU hH gStar Ustar t x ζ]
      fin_cases i <;> simp
  rw [← sweVec_eta (balanceLawResidual _ _ _ _ _ _ _), sweVec_ext_iff]
  simp only [balanceLawResidual_apply]
  rw [hFx 0, hFx 1, hFx 2, hGy 0, hGy 1, hGy 2]
  simp only [nondimNonlinearField_def, sweVec_zero, sweVec_one, sweVec_two,
    nonlinearSWESource_zero_idx, nonlinearSWESource_one_idx, nonlinearSWESource_two_idx]
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_div_comp_const_mul (fun τ ↦ Ustar τ (sc.Lref * x) (sc.Lref * y) 0) sc.tRef sc.Href t,
      deriv_div_comp_const_mul
        (fun ξ ↦ nonlinearSWEFluxX gStar (Ustar (sc.tRef * t) ξ (sc.Lref * y)) 0),
      deriv_div_comp_const_mul
        (fun ζ ↦ nonlinearSWEFluxY gStar (Ustar (sc.tRef * t) (sc.Lref * x) ζ) 0)]
    simp only [ReferenceScales.tRef_def] at ht ⊢
    field_simp [hL.ne', hU.ne', hH.ne', ht]; ring
  · rw [deriv_div_comp_const_mul (fun τ ↦ Ustar τ (sc.Lref * x) (sc.Lref * y) 1) sc.tRef
        (sc.Href * sc.Uref) t,
      deriv_div_comp_const_mul
        (fun ξ ↦ nonlinearSWEFluxX gStar (Ustar (sc.tRef * t) ξ (sc.Lref * y)) 1),
      deriv_div_comp_const_mul
        (fun ζ ↦ nonlinearSWEFluxY gStar (Ustar (sc.tRef * t) (sc.Lref * x) ζ) 1)]
    simp only [ReferenceScales.tRef_def, ReferenceScales.fRef_def] at ht hfR ⊢
    field_simp [hL.ne', hU.ne', hH.ne', ht, hfR]
  · rw [deriv_div_comp_const_mul (fun τ ↦ Ustar τ (sc.Lref * x) (sc.Lref * y) 2) sc.tRef
        (sc.Href * sc.Uref) t,
      deriv_div_comp_const_mul
        (fun ξ ↦ nonlinearSWEFluxX gStar (Ustar (sc.tRef * t) ξ (sc.Lref * y)) 2),
      deriv_div_comp_const_mul
        (fun ζ ↦ nonlinearSWEFluxY gStar (Ustar (sc.tRef * t) (sc.Lref * x) ζ) 2)]
    simp only [ReferenceScales.tRef_def, ReferenceScales.fRef_def] at ht hfR ⊢
    field_simp [hL.ne', hU.ne', hH.ne', ht, hfR]

/-- Exact nondimensionalization equivalence for the nonlinear Shallow Water Equations. -/
theorem isClassicalNonlinearSWESolution_nondim_iff {sc : ReferenceScales}
    (hL : 0 < sc.Lref) (hU : 0 < sc.Uref) (hH : 0 < sc.Href)
    (gStar fStar : ℝ) (Ustar : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    IsClassicalBalanceSolution
        (nonlinearSWEFluxX (gStar / sc.gRef))
        (nonlinearSWEFluxY (gStar / sc.gRef))
        (nonlinearSWESource (fStar / sc.fRef))
        (nondimNonlinearField sc Ustar) ↔
      IsClassicalBalanceSolution
        (nonlinearSWEFluxX gStar) (nonlinearSWEFluxY gStar) (nonlinearSWESource fStar)
        Ustar := by
  have ht : sc.tRef ≠ 0 := (sc.tRef_pos hL hU).ne'
  have hHU : sc.Href * sc.Uref ≠ 0 := mul_ne_zero hH.ne' hU.ne'
  have hHU2 : sc.Href * sc.Uref ^ 2 ≠ 0 := mul_ne_zero hH.ne' (pow_ne_zero 2 hU.ne')
  have hHref_ne : (sc.Href / sc.tRef) ≠ 0 := (div_pos hH (sc.tRef_pos hL hU)).ne'
  have hHUref_ne : (sc.Href * sc.Uref / sc.tRef) ≠ 0 :=
    (div_pos (mul_pos hH hU) (sc.tRef_pos hL hU)).ne'
  let cU : Fin 3 → ℝ := sweVec sc.Href (sc.Href * sc.Uref) (sc.Href * sc.Uref)
  let cF : Fin 3 → ℝ := sweVec (sc.Href * sc.Uref) (sc.Href * sc.Uref ^ 2) (sc.Href * sc.Uref ^ 2)
  have hcU : ∀ i, cU i ≠ 0 := fun i ↦ by fin_cases i <;> simp [cU, hH.ne', hHU]
  have hcF : ∀ i, cF i ≠ 0 := fun i ↦ by fin_cases i <;> simp [cF, hHU, hHU2]
  have hndU : ∀ t x y i, nondimNonlinearField sc Ustar t x y i =
      Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y) i / cU i := fun t x y i ↦ by
    fin_cases i <;> simp [cU, nondimNonlinearField_def]
  have hndF : ∀ t x y i,
      nonlinearSWEFluxX (gStar / sc.gRef) (nondimNonlinearField sc Ustar t x y) i =
      nonlinearSWEFluxX gStar (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y)) i / cF i := by
    intro t x y i; rw [nonlinearSWEFluxX_nondim_eq hU hH]; fin_cases i <;> simp [cF]
  have hndG : ∀ t x y i,
      nonlinearSWEFluxY (gStar / sc.gRef) (nondimNonlinearField sc Ustar t x y) i =
      nonlinearSWEFluxY gStar (Ustar (sc.tRef * t) (sc.Lref * x) (sc.Lref * y)) i / cF i := by
    intro t x y i; rw [nonlinearSWEFluxY_nondim_eq hU hH]; fin_cases i <;> simp [cF]
  have hdt_iff :
      (∀ t x y i, DifferentiableAt ℝ (fun τ ↦ nondimNonlinearField sc Ustar τ x y i) t) ↔
      (∀ tS xS yS i, DifferentiableAt ℝ (fun τ ↦ Ustar τ xS yS i) tS) := by
    simp_rw [hndU]
    refine ⟨fun h tS xS yS i ↦ ?_, fun h t x y i ↦ ?_⟩
    · exact ((forall_diffAt_scaled_vec_iff ht cU hcU
        (fun τ ↦ Ustar τ xS yS)).mp fun t i ↦ by
          simpa [mul_div_cancel₀ _ hL.ne'] using h t (xS / sc.Lref) (yS / sc.Lref) i) tS i
    · exact ((forall_diffAt_scaled_vec_iff ht cU hcU
        (fun τ ↦ Ustar τ (sc.Lref * x) (sc.Lref * y))).mpr fun tS i ↦ h tS _ _ i) t i
  have hdx_iff :
      (∀ t x y i, DifferentiableAt ℝ (fun ξ ↦ nondimNonlinearField sc Ustar t ξ y i) x) ↔
      (∀ tS xS yS i, DifferentiableAt ℝ (fun ξ ↦ Ustar tS ξ yS i) xS) := by
    simp_rw [hndU]
    refine ⟨fun h tS xS yS i ↦ ?_, fun h t x y i ↦ ?_⟩
    · exact ((forall_diffAt_scaled_vec_iff hL.ne' cU hcU
        (fun ξ ↦ Ustar tS ξ yS)).mp fun x i ↦ by
          simpa [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ hL.ne'] using
            h (tS / sc.tRef) x (yS / sc.Lref) i) xS i
    · exact ((forall_diffAt_scaled_vec_iff hL.ne' cU hcU
        (fun ξ ↦ Ustar (sc.tRef * t) ξ (sc.Lref * y))).mpr fun xS i ↦ h _ xS _ i) x i
  have hdy_iff :
      (∀ t x y i, DifferentiableAt ℝ (fun ζ ↦ nondimNonlinearField sc Ustar t x ζ i) y) ↔
      (∀ tS xS yS i, DifferentiableAt ℝ (fun ζ ↦ Ustar tS xS ζ i) yS) := by
    simp_rw [hndU]
    refine ⟨fun h tS xS yS i ↦ ?_, fun h t x y i ↦ ?_⟩
    · exact ((forall_diffAt_scaled_vec_iff hL.ne' cU hcU
        (fun ζ ↦ Ustar tS xS ζ)).mp fun y i ↦ by
          simpa [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ hL.ne'] using
            h (tS / sc.tRef) (xS / sc.Lref) y i) yS i
    · exact ((forall_diffAt_scaled_vec_iff hL.ne' cU hcU
        (fun ζ ↦ Ustar (sc.tRef * t) (sc.Lref * x) ζ)).mpr fun yS i ↦ h _ _ yS i) y i
  have hFx_iff :
      (∀ t x y i, DifferentiableAt ℝ
        (fun ξ ↦ nonlinearSWEFluxX (gStar / sc.gRef) (nondimNonlinearField sc Ustar t ξ y) i) x) ↔
      (∀ tS xS yS i,
        DifferentiableAt ℝ (fun ξ ↦ nonlinearSWEFluxX gStar (Ustar tS ξ yS) i) xS) := by
    simp_rw [hndF]
    refine ⟨fun h tS xS yS i ↦ ?_, fun h t x y i ↦ ?_⟩
    · exact ((forall_diffAt_scaled_vec_iff hL.ne' cF hcF
        (fun ξ ↦ nonlinearSWEFluxX gStar (Ustar tS ξ yS))).mp fun x i ↦ by
          simpa [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ hL.ne'] using
            h (tS / sc.tRef) x (yS / sc.Lref) i) xS i
    · exact ((forall_diffAt_scaled_vec_iff hL.ne' cF hcF
        (fun ξ ↦ nonlinearSWEFluxX gStar (Ustar (sc.tRef * t) ξ (sc.Lref * y)))).mpr
          fun xS i ↦ h _ xS _ i) x i
  have hGy_iff :
      (∀ t x y i, DifferentiableAt ℝ
        (fun ζ ↦ nonlinearSWEFluxY (gStar / sc.gRef) (nondimNonlinearField sc Ustar t x ζ) i) y) ↔
      (∀ tS xS yS i,
        DifferentiableAt ℝ (fun ζ ↦ nonlinearSWEFluxY gStar (Ustar tS xS ζ) i) yS) := by
    simp_rw [hndG]
    refine ⟨fun h tS xS yS i ↦ ?_, fun h t x y i ↦ ?_⟩
    · exact ((forall_diffAt_scaled_vec_iff hL.ne' cF hcF
        (fun ζ ↦ nonlinearSWEFluxY gStar (Ustar tS xS ζ))).mp fun y i ↦ by
          simpa [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ hL.ne'] using
            h (tS / sc.tRef) (xS / sc.Lref) y i) yS i
    · exact ((forall_diffAt_scaled_vec_iff hL.ne' cF hcF
        (fun ζ ↦ nonlinearSWEFluxY gStar (Ustar (sc.tRef * t) (sc.Lref * x) ζ))).mpr
          fun yS i ↦ h _ _ yS i) y i
  rw [isClassicalBalanceSolution_def, isClassicalBalanceSolution_def]
  constructor
  · rintro ⟨hdt, hdx, hdy, hFx, hGy, hres⟩
    refine ⟨hdt_iff.mp hdt, hdx_iff.mp hdx, hdy_iff.mp hdy, hFx_iff.mp hFx, hGy_iff.mp hGy,
      fun tS xS yS ↦ ?_⟩
    have hscale := balanceLawResidual_nonlinear_dim_eq hL hU hH gStar fStar Ustar
      (tS / sc.tRef) (xS / sc.Lref) (yS / sc.Lref)
    simp only [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ hL.ne', hres, Pi.zero_apply, mul_zero,
      sweVec_zero_zero_zero] at hscale
    exact hscale
  · rintro ⟨hdt', hdx', hdy', hFx', hGy', hres'⟩
    refine ⟨hdt_iff.mpr hdt', hdx_iff.mpr hdx', hdy_iff.mpr hdy', hFx_iff.mpr hFx',
      hGy_iff.mpr hGy', fun t x y ↦ ?_⟩
    have hscale := balanceLawResidual_nonlinear_dim_eq hL hU hH gStar fStar Ustar t x y
    rw [hres'] at hscale
    rw [← sweVec_eta (balanceLawResidual _ _ _ _ t x y), sweVec_eq_zero_iff]
    have h0 := congr_fun hscale 0; have h1 := congr_fun hscale 1; have h2 := congr_fun hscale 2
    simp only [Pi.zero_apply, sweVec_zero, sweVec_one, sweVec_two] at h0 h1 h2
    exact ⟨(mul_eq_zero.mp h0.symm).resolve_left hHref_ne,
      (mul_eq_zero.mp h1.symm).resolve_left hHUref_ne,
      (mul_eq_zero.mp h2.symm).resolve_left hHUref_ne⟩

/-- Characteristic scales for the Coastal Kelvin Wave test case. -/
noncomputable def coastalKelvinScales : ReferenceScales where
  Lref := 5 * 10 ^ 6
  Uref := 5 / 1000
  Href := 1 / 10

/-- Characteristic scales for the Inertia-Gravity Wave test case. -/
noncomputable def inertiaGravityScales : ReferenceScales where
  Lref := 10 ^ 7
  Uref := 1622 / 1000000
  Href := 2 / 10

/-- Characteristic scales for the Barotropic Tide test case. -/
noncomputable def barotropicTideScales : ReferenceScales where
  Lref := 25 * 10 ^ 4
  Uref := 3163 / 1000000
  Href := 2 / 10

/-- Characteristic scales for the Manufactured Solution test case. -/
noncomputable def manufacturedScales : ReferenceScales where
  Lref := 10 ^ 7
  Uref := 1 / 100
  Href := 500

theorem coastalKelvinScales_def :
    coastalKelvinScales = { Lref := 5 * 10 ^ 6, Uref := 5 / 1000, Href := 1 / 10 } := by rfl
theorem inertiaGravityScales_def :
    inertiaGravityScales = { Lref := 10 ^ 7, Uref := 1622 / 1000000, Href := 2 / 10 } := by rfl
theorem barotropicTideScales_def :
    barotropicTideScales =
      { Lref := 25 * 10 ^ 4, Uref := 3163 / 1000000, Href := 2 / 10 } := by rfl
theorem manufacturedScales_def :
    manufacturedScales = { Lref := 10 ^ 7, Uref := 1 / 100, Href := 500 } := by rfl

theorem coastalKelvinScales_pos :
    0 < coastalKelvinScales.Lref ∧ 0 < coastalKelvinScales.Uref ∧
      0 < coastalKelvinScales.Href := by
  dsimp [coastalKelvinScales]; norm_num

theorem inertiaGravityScales_pos :
    0 < inertiaGravityScales.Lref ∧ 0 < inertiaGravityScales.Uref ∧
      0 < inertiaGravityScales.Href := by
  dsimp [inertiaGravityScales]; norm_num

theorem barotropicTideScales_pos :
    0 < barotropicTideScales.Lref ∧ 0 < barotropicTideScales.Uref ∧
      0 < barotropicTideScales.Href := by
  dsimp [barotropicTideScales]; norm_num

theorem manufacturedScales_pos :
    0 < manufacturedScales.Lref ∧ 0 < manufacturedScales.Uref ∧
      0 < manufacturedScales.Href := by
  dsimp [manufacturedScales]; norm_num

end Papers.arxiv_2408_03483
