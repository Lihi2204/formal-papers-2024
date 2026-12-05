module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Vaziri and Huazhen Fang,
"Optimal Inferential Control of Convolutional Neural Networks", arXiv:2410.09663 (v1),
https://arxiv.org/abs/2410.09663. Original paper copyright (c) 2024 Ali Vaziri and Huazhen Fang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.Conv2D

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 2-D Burgers' PDE Benchmarks, Stencil Realization, and Memory Scaling

This module formalizes the mathematical PDE benchmarks, convolutional Laplacian stencil
discretization, reference-tracking metric, and Table I covariance storage scaling of Section V
of Ali Vaziri and Huazhen Fang, *Optimal Inferential Control of Convolutional Neural Networks*
(`arXiv:2410.09663v1`):

1. **Two-dimensional forced viscous Burgers' PDE (`burgersResidual2D`,
   `IsClassicalBurgersSolution2D`, `travelingShearBurgers2D`)**: models the continuous 2-D viscous
   Burgers' PDE via coordinate partial derivatives, proves constant-velocity equilibria
   `(φ ≡ c, f ≡ 0)`, interior spatial maximum/minimum dissipation around constant equilibria, and a
   global smooth periodic nonlinear traveling-shear solution converging exponentially to `(1, 1)`
   for `ν > 0`.
2. **Convolutional stencil realization (`sampleVelocity2D`, `viscousLaplacianConv2D_interior_fst`,
   `viscousLaplacianConv2D_interior_snd`, `viscousLaplacianConv2D_const_eq_zero`)**: realizes the
   discrete 5-point viscous diffusion operator `ν Δ_h φ` via `NeuralNetwork.laplacianConv2DLayer`.
3. **Reference-tracking metric and Table I covariance storage scaling (`trackingMeanSqFrobenius`,
   `vecCrossCovEntries`, `vecFullCrossCovEntries`, `vecObsCovEntries`, `matCrossCovEntries`,
   `matObsCovEntries`, `tableI_burgers_covEntries_scaling`)**: formalizes the displayed squared
   Frobenius grid-mean tracking error and proves the exact `m²` covariance entry-count reduction of
   matrix-normal `Kalman-MPC` across the grid sizes of Table I.

## Main declarations (`Papers.arxiv_2410_09663.*`)

- 2-D Burgers' PDE: `partialT`, `partialX`, `partialY`, `laplacian2D`, `burgersUnitSquare`,
  `burgersResidual2D`, `IsParabolicDiffAt2D`, `IsClassicalBurgersSolution2D`,
  `isClassicalBurgersSolution2D_const`, `isClassicalBurgersSolution2D_ones`,
  `isClassicalBurgersSolution2D_zero`, `partialT_sub_nonpos_of_isMaxOn_fst`,
  `partialT_sub_nonneg_of_isMinOn_fst`, `partialT_sub_nonpos_of_isMaxOn_snd`,
  `partialT_sub_nonneg_of_isMinOn_snd`, `travelingShearBurgers2D`,
  `isClassicalBurgersSolution2D_travelingShear`, `travelingShearBurgers2D_periodic`,
  `travelingShearBurgers2D_ne_const`, `norm_travelingShearBurgers2D_sub_ones_le`,
  `tendsto_travelingShearBurgers2D_ones`.
- Convolutional Laplacian stencil: `sampleVelocity2D`, `viscousLaplacianConv2D_interior_fst`,
  `viscousLaplacianConv2D_interior_snd`, `viscousLaplacianConv2D_const_eq_zero`.
- Reference-tracking metric and covariance scaling: `trackingMeanSqFrobenius`,
  `trackingMeanSqFrobenius_eq_sum_sq`, `trackingMeanSqFrobenius_self`,
  `trackingMeanSqFrobenius_nonneg`, `trackingMeanSqFrobenius_eq_zero_iff`,
  `trackingMeanSqFrobenius_pos_of_ne`, `vecCrossCovEntries`, `vecFullCrossCovEntries`,
  `vecObsCovEntries`, `matCrossCovEntries`, `matObsCovEntries`, `vecObsCovEntries_eq_sq_mul`,
  `vecCrossCovEntries_eq_mul`, `vecFullCrossCovEntries_eq_sq_mul`,
  `matCovEntries_lt_vecCovEntries`, `tableI_burgers_covEntries_scaling`.

## Source correspondence

From `ArXiv_OIC_CNN.tex` (`arXiv:2410.09663v1`):

- `\label{Burgers-PDE}` and `\label{table_Time_Comparsion}` (Section V Numerical Experiments):
  `burgersResidual2D`, `IsClassicalBurgersSolution2D`, `isClassicalBurgersSolution2D_const`,
  `isClassicalBurgersSolution2D_ones`, `isClassicalBurgersSolution2D_zero`,
  `partialT_sub_nonpos_of_isMaxOn_fst`, `travelingShearBurgers2D`,
  `isClassicalBurgersSolution2D_travelingShear`, `tendsto_travelingShearBurgers2D_ones`,
  `viscousLaplacianConv2D_interior_fst`, `trackingMeanSqFrobenius`,
  `trackingMeanSqFrobenius_eq_zero_iff`, `vecObsCovEntries_eq_sq_mul`,
  `vecCrossCovEntries_eq_mul`, `vecFullCrossCovEntries_eq_sq_mul`,
  `tableI_burgers_covEntries_scaling`.

## Formalization Notes

1. **Tracking metric display in Section V**:
   The prose introduces `\mathrm{RMSE}` as root mean squared error, whereas the displayed equation
   defines `‖φ - φ^{\mathrm{ref}}‖_F^2 / (\text{Total number of grid points})` without an outer
   square root (mean squared Frobenius error). We formalize the displayed ratio directly as
   `trackingMeanSqFrobenius` so its nonnegativity and zero-error characterization match the printed
   expression.
2. **Vectorized cross-covariance column dimension in Section V**:
   For an `n × m` state matrix and horizon `H`, Section V states that in vector-based `Kalman-MPC`
   the cross-covariance `Σ^{\mathcal{X}\bar{Y}}` has size up to `nmH × n` while `Σ^{\bar{Y}}` has
   size `nm × nm`. Because the vectorized virtual observation has dimension `nm`, the full
   vectorized cross-covariance has size `nmH × nm` (`m²` times the `nH × n` entry count of
   matrix-normal `Kalman-MPC`). Both `vecCrossCovEntries` (`nmH × n`) and `vecFullCrossCovEntries`
   (`nmH × nm`) are formalized and compared.
-/

public section

namespace Papers.arxiv_2410_09663

open Filter NeuralNetwork PaperLib.NeuralNetwork Set Real
open scoped Matrix Topology

/-! ### Two-Dimensional Viscous Burgers' PDE, Equilibria, and Maximum Dissipation -/

section BurgersPDE

/-- Time partial derivative `∂u/∂t(t, p)` of a scalar space-time field `u : ℝ → (ℝ × ℝ) → ℝ`. -/
noncomputable def partialT (u : ℝ → (ℝ × ℝ) → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun τ ↦ u τ p) t

lemma partialT_def (u : ℝ → (ℝ × ℝ) → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    partialT u t p = deriv (fun τ ↦ u τ p) t := by rfl

/-- First spatial partial derivative `∂u/∂x(t, (x, y))` of `u : ℝ → (ℝ × ℝ) → ℝ`. -/
noncomputable def partialX (u : ℝ → (ℝ × ℝ) → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun ξ ↦ u t (ξ, p.2)) p.1

lemma partialX_def (u : ℝ → (ℝ × ℝ) → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    partialX u t p = deriv (fun ξ ↦ u t (ξ, p.2)) p.1 := by rfl

/-- Second spatial partial derivative `∂u/∂y(t, (x, y))` of `u : ℝ → (ℝ × ℝ) → ℝ`. -/
noncomputable def partialY (u : ℝ → (ℝ × ℝ) → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun η ↦ u t (p.1, η)) p.2

lemma partialY_def (u : ℝ → (ℝ × ℝ) → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    partialY u t p = deriv (fun η ↦ u t (p.1, η)) p.2 := by rfl

/-- Two-dimensional spatial Laplacian `∂²u/∂x² + ∂²u/∂y²` of `u : ℝ → (ℝ × ℝ) → ℝ`. -/
noncomputable def laplacian2D (u : ℝ → (ℝ × ℝ) → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun ξ ↦ deriv (fun ξ' ↦ u t (ξ', p.2)) ξ) p.1 +
    deriv (fun η ↦ deriv (fun η' ↦ u t (p.1, η')) η) p.2

lemma laplacian2D_def (u : ℝ → (ℝ × ℝ) → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    laplacian2D u t p = deriv (fun ξ ↦ deriv (fun ξ' ↦ u t (ξ', p.2)) ξ) p.1 +
      deriv (fun η ↦ deriv (fun η' ↦ u t (p.1, η')) η) p.2 := by rfl

/-- Unit square spatial domain `Ω = [0, 1] × [0, 1]` of the 2-D Burgers' PDE experiments. -/
def burgersUnitSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

lemma burgersUnitSquare_def : burgersUnitSquare = Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by rfl

/-- Pointwise PDE residual `(∂φ/∂t + (φ · ∇)φ - ν ∇²φ - f)(t, p) ∈ ℝ × ℝ` of the forced
two-dimensional viscous Burgers' equation with kinematic viscosity `ν`. -/
noncomputable def burgersResidual2D (ν : ℝ) (φ f : ℝ → (ℝ × ℝ) → (ℝ × ℝ))
    (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (partialT (fun τ q ↦ (φ τ q).1) t p + (φ t p).1 * partialX (fun τ q ↦ (φ τ q).1) t p +
      (φ t p).2 * partialY (fun τ q ↦ (φ τ q).1) t p -
      ν * laplacian2D (fun τ q ↦ (φ τ q).1) t p - (f t p).1,
   partialT (fun τ q ↦ (φ τ q).2) t p + (φ t p).1 * partialX (fun τ q ↦ (φ τ q).2) t p +
      (φ t p).2 * partialY (fun τ q ↦ (φ τ q).2) t p -
      ν * laplacian2D (fun τ q ↦ (φ τ q).2) t p - (f t p).2)

lemma burgersResidual2D_def (ν : ℝ) (φ f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (t : ℝ) (p : ℝ × ℝ) :
    burgersResidual2D ν φ f t p =
      (partialT (fun τ q ↦ (φ τ q).1) t p + (φ t p).1 * partialX (fun τ q ↦ (φ τ q).1) t p +
          (φ t p).2 * partialY (fun τ q ↦ (φ τ q).1) t p -
          ν * laplacian2D (fun τ q ↦ (φ τ q).1) t p - (f t p).1,
       partialT (fun τ q ↦ (φ τ q).2) t p + (φ t p).1 * partialX (fun τ q ↦ (φ τ q).2) t p +
          (φ t p).2 * partialY (fun τ q ↦ (φ τ q).2) t p -
          ν * laplacian2D (fun τ q ↦ (φ τ q).2) t p - (f t p).2) := by rfl

/-- Coordinatewise `C^{1, 2}_{t, (x, y)}` pointwise differentiability of `u` at `(t, p)`. -/
def IsParabolicDiffAt2D (u : ℝ → (ℝ × ℝ) → ℝ) (t : ℝ) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ u τ p) t ∧ DifferentiableAt ℝ (fun ξ ↦ u t (ξ, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun η ↦ u t (p.1, η)) p.2 ∧
    DifferentiableAt ℝ (fun ξ ↦ deriv (fun ξ' ↦ u t (ξ', p.2)) ξ) p.1 ∧
    DifferentiableAt ℝ (fun η ↦ deriv (fun η' ↦ u t (p.1, η')) η) p.2

lemma isParabolicDiffAt2D_def (u : ℝ → (ℝ × ℝ) → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    IsParabolicDiffAt2D u t p =
      (DifferentiableAt ℝ (fun τ ↦ u τ p) t ∧ DifferentiableAt ℝ (fun ξ ↦ u t (ξ, p.2)) p.1 ∧
        DifferentiableAt ℝ (fun η ↦ u t (p.1, η)) p.2 ∧
        DifferentiableAt ℝ (fun ξ ↦ deriv (fun ξ' ↦ u t (ξ', p.2)) ξ) p.1 ∧
        DifferentiableAt ℝ (fun η ↦ deriv (fun η' ↦ u t (p.1, η')) η) p.2) := by rfl

/-- Classical solution predicate for the forced 2-D viscous Burgers' PDE on `ℝ × Ω_dom`. -/
def IsClassicalBurgersSolution2D (ν : ℝ) (Ω_dom : Set (ℝ × ℝ))
    (φ f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) : Prop :=
  ∀ t : ℝ, ∀ p ∈ Ω_dom, IsParabolicDiffAt2D (fun τ q ↦ (φ τ q).1) t p ∧
    IsParabolicDiffAt2D (fun τ q ↦ (φ τ q).2) t p ∧ burgersResidual2D ν φ f t p = (0, 0)

lemma isClassicalBurgersSolution2D_def (ν : ℝ) (Ω_dom : Set (ℝ × ℝ))
    (φ f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) :
    IsClassicalBurgersSolution2D ν Ω_dom φ f =
      (∀ t : ℝ, ∀ p ∈ Ω_dom, IsParabolicDiffAt2D (fun τ q ↦ (φ τ q).1) t p ∧
        IsParabolicDiffAt2D (fun τ q ↦ (φ τ q).2) t p ∧
        burgersResidual2D ν φ f t p = (0, 0)) := by rfl

@[grind =]
theorem isClassicalBurgersSolution2D_iff (ν : ℝ) (Ω_dom : Set (ℝ × ℝ))
    (φ f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) :
    IsClassicalBurgersSolution2D ν Ω_dom φ f ↔
      ∀ t : ℝ, ∀ p ∈ Ω_dom, IsParabolicDiffAt2D (fun τ q ↦ (φ τ q).1) t p ∧
        IsParabolicDiffAt2D (fun τ q ↦ (φ τ q).2) t p ∧
        burgersResidual2D ν φ f t p = (0, 0) := by exact Iff.rfl

/-- Every spatially uniform constant velocity field `φ ≡ c` with zero external forcing `f ≡ (0, 0)`
is an exact classical equilibrium solution of the 2-D Burgers' PDE on every spatial domain `Ω_dom`
and for every viscosity `ν : ℝ`. -/
theorem isClassicalBurgersSolution2D_const (ν : ℝ) (Ω_dom : Set (ℝ × ℝ)) (c : ℝ × ℝ) :
    IsClassicalBurgersSolution2D ν Ω_dom (fun _ _ ↦ c) (fun _ _ ↦ (0, 0)) := by
  intro t p _
  have hconst (v : ℝ) : IsParabolicDiffAt2D (fun _ _ ↦ v) t p := by
    rw [isParabolicDiffAt2D_def]
    simp only [deriv_const]
    exact ⟨differentiableAt_const v, differentiableAt_const v, differentiableAt_const v,
      differentiableAt_const 0, differentiableAt_const 0⟩
  exact ⟨hconst c.1, hconst c.2, by
    simp [burgersResidual2D_def, partialT_def, partialX_def, partialY_def, laplacian2D_def]⟩

/-- Boundary-control reference equilibrium `(φ ≡ (1, 1), f ≡ (0, 0))` on `Ω = [0, 1] × [0, 1]`. -/
theorem isClassicalBurgersSolution2D_ones (ν : ℝ) :
    IsClassicalBurgersSolution2D ν burgersUnitSquare (fun _ _ ↦ (1, 1)) (fun _ _ ↦ (0, 0)) :=
  isClassicalBurgersSolution2D_const ν burgersUnitSquare (1, 1)

/-- Pointwise-control reference equilibrium `(φ ≡ (0, 0), f ≡ (0, 0))` on `Ω = [0, 1] × [0, 1]`. -/
theorem isClassicalBurgersSolution2D_zero (ν : ℝ) :
    IsClassicalBurgersSolution2D ν burgersUnitSquare (fun _ _ ↦ (0, 0)) (fun _ _ ↦ (0, 0)) :=
  isClassicalBurgersSolution2D_const ν burgersUnitSquare (0, 0)

private lemma deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {x₀ : ℝ}
    (hc : ContinuousAt g x₀) (hmax : IsLocalMax g x₀) :
    deriv (deriv g) x₀ ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have hmin : IsLocalMin g x₀ := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hc
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hmax.deriv_eq_zero
  have hright := deriv_pos_right_of_sign_deriv (nhdsWithin_le_nhds hsign)
  obtain ⟨b, hb_gt, hb_pos⟩ := (nhdsGT_basis x₀).eventually_iff.mp hright
  obtain ⟨d, hd_gt, hd_eq⟩ := (nhdsGT_basis x₀).eventually_iff.mp
    (nhdsWithin_le_nhds (hmax.and hmin))
  have hm_gt : x₀ < min b d := lt_min hb_gt hd_gt
  let y := (x₀ + min b d) / 2
  have hy_lt : x₀ < y ∧ y < min b d := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hy_b : y ∈ Set.Ioo x₀ b := ⟨hy_lt.1, hy_lt.2.trans_le (min_le_left b d)⟩
  have hy_d : y ∈ Set.Ioo x₀ d := ⟨hy_lt.1, hy_lt.2.trans_le (min_le_right b d)⟩
  have hgy : g y = g x₀ := le_antisymm (hd_eq hy_d).1 (hd_eq hy_d).2
  have hdiff_Ioo : DifferentiableOn ℝ g (Set.Ioo x₀ y) := fun z hz ↦
    (differentiableAt_of_deriv_ne_zero
      (ne_of_gt (hb_pos ⟨hz.1, hz.2.trans hy_b.2⟩))).differentiableWithinAt
  have hcont_y : ContinuousAt g y :=
    (differentiableAt_of_deriv_ne_zero (ne_of_gt (hb_pos hy_b))).continuousAt
  have hcont_Icc : ContinuousOn g (Set.Icc x₀ y) := by
    rw [← Set.Ioo_union_both hy_lt.1.le]
    exact hdiff_Ioo.continuousOn.union_continuousAt isOpen_Ioo (by simp [hc, hcont_y])
  obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope g hy_lt.1 hcont_Icc hdiff_Ioo
  have hz_pos : 0 < deriv g z := hb_pos ⟨hz.1, hz.2.trans hy_b.2⟩
  rw [hslope, hgy, sub_self, zero_div] at hz_pos
  exact lt_irrefl 0 hz_pos

/-- **Interior spatial maximum dissipation (first velocity component)**: for any unforced classical
solution `φ` of the 2-D Burgers' PDE on `Ω_dom` with `0 ≤ ν` and constant reference velocity `c`,
at an interior spatial maximum `pStar ∈ interior Ω_dom` of `p ↦ (φ t p).1 - c.1`, nonlinear
advection vanishes, viscous diffusion is nonpositive, and
`partialT (fun τ q ↦ (φ τ q).1 - c.1) t pStar ≤ 0`. -/
theorem partialT_sub_nonpos_of_isMaxOn_fst {ν : ℝ} {Ω_dom : Set (ℝ × ℝ)}
    {φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hsol : IsClassicalBurgersSolution2D ν Ω_dom φ (fun _ _ ↦ (0, 0)))
    (hν : 0 ≤ ν) (c : ℝ × ℝ) (t : ℝ) {pStar : ℝ × ℝ}
    (hp : pStar ∈ interior Ω_dom)
    (hmax : IsMaxOn (fun p ↦ (φ t p).1 - c.1) Ω_dom pStar) :
    DifferentiableAt ℝ (fun τ ↦ (φ τ pStar).1 - c.1) t ∧
      partialT (fun τ q ↦ (φ τ q).1 - c.1) t pStar ≤ 0 := by
  obtain ⟨⟨ht1, hx1, hy1, _, _⟩, _, hres⟩ := hsol t pStar (interior_subset hp)
  have hloc := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hp)
  let gx : ℝ → ℝ := fun ξ ↦ (φ t (ξ, pStar.2)).1
  let gy : ℝ → ℝ := fun η ↦ (φ t (pStar.1, η)).1
  have hmax_x : IsLocalMax gx pStar.1 := by
    filter_upwards [(continuous_id'.prodMk continuous_const).continuousAt.eventually hloc]
      with ξ hξ
    dsimp only [gx] at *; rw [Prod.mk.eta]; linarith
  have hmax_y : IsLocalMax gy pStar.2 := by
    filter_upwards [(continuous_const.prodMk continuous_id').continuousAt.eventually hloc]
      with η hη
    dsimp only [gy] at *; rw [Prod.mk.eta]; linarith
  have hdx : partialX (fun τ q ↦ (φ τ q).1) t pStar = 0 := hmax_x.deriv_eq_zero
  have hdy : partialY (fun τ q ↦ (φ τ q).1) t pStar = 0 := hmax_y.deriv_eq_zero
  have hdxx : deriv (deriv gx) pStar.1 ≤ 0 :=
    deriv_deriv_nonpos_of_isLocalMax hx1.continuousAt hmax_x
  have hdyy : deriv (deriv gy) pStar.2 ≤ 0 :=
    deriv_deriv_nonpos_of_isLocalMax hy1.continuousAt hmax_y
  have hres1 := congrArg Prod.fst hres
  rw [burgersResidual2D_def] at hres1
  dsimp only at hres1
  rw [hdx, hdy, laplacian2D_def, partialT_def] at hres1
  refine ⟨ht1.sub_const c.1, ?_⟩
  rw [partialT_def, deriv_sub_const]
  change _ - ν * (deriv (deriv gx) pStar.1 + deriv (deriv gy) pStar.2) - 0 = 0 at hres1
  nlinarith

/-- **Interior spatial minimum dissipation (first velocity component)**: at an interior spatial
minimum `pStar ∈ interior Ω_dom` of `p ↦ (φ t p).1 - c.1` for an unforced classical Burgers'
solution with `0 ≤ ν`, `0 ≤ partialT (fun τ q ↦ (φ τ q).1 - c.1) t pStar`. -/
theorem partialT_sub_nonneg_of_isMinOn_fst {ν : ℝ} {Ω_dom : Set (ℝ × ℝ)}
    {φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hsol : IsClassicalBurgersSolution2D ν Ω_dom φ (fun _ _ ↦ (0, 0)))
    (hν : 0 ≤ ν) (c : ℝ × ℝ) (t : ℝ) {pStar : ℝ × ℝ}
    (hp : pStar ∈ interior Ω_dom)
    (hmin : IsMinOn (fun p ↦ (φ t p).1 - c.1) Ω_dom pStar) :
    DifferentiableAt ℝ (fun τ ↦ (φ τ pStar).1 - c.1) t ∧
      0 ≤ partialT (fun τ q ↦ (φ τ q).1 - c.1) t pStar := by
  obtain ⟨⟨ht1, hx1, hy1, _, _⟩, _, hres⟩ := hsol t pStar (interior_subset hp)
  have hloc := hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hp)
  let gx : ℝ → ℝ := fun ξ ↦ (φ t (ξ, pStar.2)).1
  let gy : ℝ → ℝ := fun η ↦ (φ t (pStar.1, η)).1
  have hmax_x : IsLocalMax (-gx) pStar.1 := by
    filter_upwards [(continuous_id'.prodMk continuous_const).continuousAt.eventually hloc]
      with ξ hξ
    dsimp only [Pi.neg_apply, gx] at *; rw [Prod.mk.eta]; linarith
  have hmax_y : IsLocalMax (-gy) pStar.2 := by
    filter_upwards [(continuous_const.prodMk continuous_id').continuousAt.eventually hloc]
      with η hη
    dsimp only [Pi.neg_apply, gy] at *; rw [Prod.mk.eta]; linarith
  have hdx : partialX (fun τ q ↦ (φ τ q).1) t pStar = 0 := by
    have h0 := hmax_x.deriv_eq_zero; rwa [deriv.neg, neg_eq_zero] at h0
  have hdy : partialY (fun τ q ↦ (φ τ q).1) t pStar = 0 := by
    have h0 := hmax_y.deriv_eq_zero; rwa [deriv.neg, neg_eq_zero] at h0
  have hdxx : 0 ≤ deriv (deriv gx) pStar.1 := by
    have hle : deriv (deriv (-gx)) pStar.1 ≤ 0 :=
      deriv_deriv_nonpos_of_isLocalMax hx1.continuousAt.neg hmax_x
    have hdneg : deriv (-gx) = -deriv gx := funext fun _ ↦ deriv.neg
    rwa [hdneg, deriv.neg, neg_nonpos] at hle
  have hdyy : 0 ≤ deriv (deriv gy) pStar.2 := by
    have hle : deriv (deriv (-gy)) pStar.2 ≤ 0 :=
      deriv_deriv_nonpos_of_isLocalMax hy1.continuousAt.neg hmax_y
    have hdneg : deriv (-gy) = -deriv gy := funext fun _ ↦ deriv.neg
    rwa [hdneg, deriv.neg, neg_nonpos] at hle
  have hres1 := congrArg Prod.fst hres
  rw [burgersResidual2D_def] at hres1
  dsimp only at hres1
  rw [hdx, hdy, laplacian2D_def, partialT_def] at hres1
  refine ⟨ht1.sub_const c.1, ?_⟩
  rw [partialT_def, deriv_sub_const]
  change _ - ν * (deriv (deriv gx) pStar.1 + deriv (deriv gy) pStar.2) - 0 = 0 at hres1
  nlinarith

private lemma swap_isClassicalBurgersSolution2D {ν : ℝ} {Ω_dom : Set (ℝ × ℝ)}
    {φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hsol : IsClassicalBurgersSolution2D ν Ω_dom φ (fun _ _ ↦ (0, 0))) :
    IsClassicalBurgersSolution2D ν (Prod.swap ⁻¹' Ω_dom)
      (fun t q ↦ ((φ t q.swap).2, (φ t q.swap).1)) (fun _ _ ↦ (0, 0)) := by
  intro t q hq
  obtain ⟨⟨ht1, hx1, hy1, hxx1, hyy1⟩, ⟨ht2, hx2, hy2, hxx2, hyy2⟩, hres⟩ := hsol t q.swap hq
  refine ⟨⟨ht2, hy2, hx2, hyy2, hxx2⟩, ⟨ht1, hy1, hx1, hyy1, hxx1⟩, ?_⟩
  have h1 := congrArg Prod.fst hres
  have h2 := congrArg Prod.snd hres
  ext <;> dsimp only [burgersResidual2D, partialT, partialX, partialY, laplacian2D, Prod.swap] at *
  · linarith
  · linarith

/-- **Interior spatial maximum dissipation (second velocity component)**: at an interior spatial
maximum `pStar ∈ interior Ω_dom` of `p ↦ (φ t p).2 - c.2` for an unforced classical Burgers'
solution with `0 ≤ ν`, `partialT (fun τ q ↦ (φ τ q).2 - c.2) t pStar ≤ 0`. -/
theorem partialT_sub_nonpos_of_isMaxOn_snd {ν : ℝ} {Ω_dom : Set (ℝ × ℝ)}
    {φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hsol : IsClassicalBurgersSolution2D ν Ω_dom φ (fun _ _ ↦ (0, 0)))
    (hν : 0 ≤ ν) (c : ℝ × ℝ) (t : ℝ) {pStar : ℝ × ℝ}
    (hp : pStar ∈ interior Ω_dom)
    (hmax : IsMaxOn (fun p ↦ (φ t p).2 - c.2) Ω_dom pStar) :
    DifferentiableAt ℝ (fun τ ↦ (φ τ pStar).2 - c.2) t ∧
      partialT (fun τ q ↦ (φ τ q).2 - c.2) t pStar ≤ 0 := by
  have hp_swap : pStar.swap ∈ interior (Prod.swap ⁻¹' Ω_dom) :=
    interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage continuous_swap) hp
  have hmax_swap : IsMaxOn (fun q : ℝ × ℝ ↦ (φ t q.swap).2 - c.2)
      (Prod.swap ⁻¹' Ω_dom) pStar.swap := fun _ hq ↦ hmax hq
  exact partialT_sub_nonpos_of_isMaxOn_fst (swap_isClassicalBurgersSolution2D hsol) hν
    c.swap t hp_swap hmax_swap

/-- **Interior spatial minimum dissipation (second velocity component)**: at an interior spatial
minimum `pStar ∈ interior Ω_dom` of `p ↦ (φ t p).2 - c.2` for an unforced classical Burgers'
solution with `0 ≤ ν`, `0 ≤ partialT (fun τ q ↦ (φ τ q).2 - c.2) t pStar`. -/
theorem partialT_sub_nonneg_of_isMinOn_snd {ν : ℝ} {Ω_dom : Set (ℝ × ℝ)}
    {φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hsol : IsClassicalBurgersSolution2D ν Ω_dom φ (fun _ _ ↦ (0, 0)))
    (hν : 0 ≤ ν) (c : ℝ × ℝ) (t : ℝ) {pStar : ℝ × ℝ}
    (hp : pStar ∈ interior Ω_dom)
    (hmin : IsMinOn (fun p ↦ (φ t p).2 - c.2) Ω_dom pStar) :
    DifferentiableAt ℝ (fun τ ↦ (φ τ pStar).2 - c.2) t ∧
      0 ≤ partialT (fun τ q ↦ (φ τ q).2 - c.2) t pStar := by
  have hp_swap : pStar.swap ∈ interior (Prod.swap ⁻¹' Ω_dom) :=
    interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage continuous_swap) hp
  have hmin_swap : IsMinOn (fun q : ℝ × ℝ ↦ (φ t q.swap).2 - c.2)
      (Prod.swap ⁻¹' Ω_dom) pStar.swap := fun _ hq ↦ hmin hq
  exact partialT_sub_nonneg_of_isMinOn_fst (swap_isClassicalBurgersSolution2D hsol) hν
    c.swap t hp_swap hmin_swap

/-- Exact non-constant smooth periodic traveling-shear velocity field
`φ(t, (x, y)) = (1, 1 + A exp(-4 π² ν t) sin(2 π (x - t)))` around `(1, 1)`. -/
noncomputable def travelingShearBurgers2D (ν A : ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1, 1 + A * Real.exp (-4 * Real.pi ^ 2 * ν * t) * Real.sin (2 * Real.pi * (p.1 - t)))

lemma travelingShearBurgers2D_def (ν A : ℝ) (t : ℝ) (p : ℝ × ℝ) :
    travelingShearBurgers2D ν A t p =
      (1, 1 + A * Real.exp (-4 * Real.pi ^ 2 * ν * t) *
        Real.sin (2 * Real.pi * (p.1 - t))) := by rfl

/-- **Exact global nonlinear traveling-shear classical solution of the 2-D Burgers' PDE**: for all
`ν, A : ℝ`, `(travelingShearBurgers2D ν A, 0)` is a classical solution of the unforced nonlinear
2-D Burgers' PDE on every spatial domain `Ω_dom ⊆ ℝ × ℝ` (in particular on `[0, 1] × [0, 1]`). -/
theorem isClassicalBurgersSolution2D_travelingShear (ν A : ℝ) (Ω_dom : Set (ℝ × ℝ)) :
    IsClassicalBurgersSolution2D ν Ω_dom (travelingShearBurgers2D ν A) (fun _ _ ↦ (0, 0)) := by
  intro t p _
  have hconst1 : IsParabolicDiffAt2D (fun _ _ ↦ (1 : ℝ)) t p :=
    (isClassicalBurgersSolution2D_const ν Set.univ (1, 1) t p trivial).1
  have h_tau : HasDerivAt (fun τ : ℝ ↦ (travelingShearBurgers2D ν A τ p).2)
      (A * ((Real.exp (-4 * Real.pi ^ 2 * ν * t) * (-4 * Real.pi ^ 2 * ν)) *
          Real.sin (2 * Real.pi * (p.1 - t)) +
        Real.exp (-4 * Real.pi ^ 2 * ν * t) *
          (Real.cos (2 * Real.pi * (p.1 - t)) * (-2 * Real.pi)))) t := by
    have hl1 : HasDerivAt (fun τ : ℝ ↦ (-4 * Real.pi ^ 2 * ν) * τ)
        ((-4 * Real.pi ^ 2 * ν) * 1) t := (hasDerivAt_id' t).const_mul (-4 * Real.pi ^ 2 * ν)
    rw [mul_one] at hl1
    have hl2 : HasDerivAt (fun τ : ℝ ↦ 2 * Real.pi * (p.1 - τ)) (2 * Real.pi * (0 - 1)) t :=
      ((hasDerivAt_const t p.1).sub (hasDerivAt_id' t)).const_mul (2 * Real.pi)
    rw [show 2 * Real.pi * (0 - 1) = -2 * Real.pi by ring] at hl2
    have hprod := ((hl1.exp.mul hl2.sin).const_mul A).const_add 1
    exact hprod.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      simp only [travelingShearBurgers2D_def, Pi.mul_apply]; ring)
  have h_xi_all (ξ : ℝ) : HasDerivAt (fun ξ' : ℝ ↦ (travelingShearBurgers2D ν A t (ξ', p.2)).2)
      ((A * Real.exp (-4 * Real.pi ^ 2 * ν * t)) *
        (Real.cos (2 * Real.pi * (ξ - t)) * (2 * Real.pi))) ξ := by
    have hl : HasDerivAt (fun ξ' : ℝ ↦ 2 * Real.pi * (ξ' - t)) (2 * Real.pi * 1) ξ :=
      ((hasDerivAt_id' ξ).sub_const t).const_mul (2 * Real.pi)
    rw [mul_one] at hl
    have hsin := (hl.sin.const_mul (A * Real.exp (-4 * Real.pi ^ 2 * ν * t))).const_add 1
    exact hsin.congr_of_eventuallyEq (Eventually.of_forall fun ξ' ↦ by
      simp only [travelingShearBurgers2D_def])
  have h_xi_deriv_eq : (fun ξ : ℝ ↦ deriv (fun ξ' : ℝ ↦
      (travelingShearBurgers2D ν A t (ξ', p.2)).2) ξ) =
      fun ξ ↦ (A * Real.exp (-4 * Real.pi ^ 2 * ν * t)) *
        (Real.cos (2 * Real.pi * (ξ - t)) * (2 * Real.pi)) :=
    funext fun ξ ↦ (h_xi_all ξ).deriv
  have h_xixi : HasDerivAt (fun ξ : ℝ ↦ deriv (fun ξ' : ℝ ↦
      (travelingShearBurgers2D ν A t (ξ', p.2)).2) ξ)
      ((A * Real.exp (-4 * Real.pi ^ 2 * ν * t)) *
        ((-Real.sin (2 * Real.pi * (p.1 - t)) * (2 * Real.pi)) * (2 * Real.pi))) p.1 := by
    rw [h_xi_deriv_eq]
    have hl : HasDerivAt (fun ξ : ℝ ↦ 2 * Real.pi * (ξ - t)) (2 * Real.pi * 1) p.1 :=
      ((hasDerivAt_id' p.1).sub_const t).const_mul (2 * Real.pi)
    rw [mul_one] at hl
    exact (hl.cos.mul_const (2 * Real.pi)).const_mul (A * Real.exp (-4 * Real.pi ^ 2 * ν * t))
  have h_eta_const : (fun η : ℝ ↦ (travelingShearBurgers2D ν A t (p.1, η)).2) =
      fun _ ↦ 1 + A * Real.exp (-4 * Real.pi ^ 2 * ν * t) *
        Real.sin (2 * Real.pi * (p.1 - t)) := by
    funext η; simp only [travelingShearBurgers2D_def]
  have h_eta_diff : DifferentiableAt ℝ (fun η : ℝ ↦
      deriv (fun η' : ℝ ↦ (travelingShearBurgers2D ν A t (p.1, η')).2) η) p.2 := by
    have hd0 : (fun η : ℝ ↦ deriv (fun η' : ℝ ↦ (travelingShearBurgers2D ν A t (p.1, η')).2) η) =
        fun _ ↦ 0 := funext fun _ ↦ by rw [h_eta_const, deriv_const]
    rw [hd0]; exact differentiableAt_const 0
  have hcomp1 : (fun τ q ↦ (travelingShearBurgers2D ν A τ q).1) = fun _ _ ↦ (1 : ℝ) := by
    funext τ q; simp only [travelingShearBurgers2D_def]
  refine ⟨by rw [hcomp1]; exact hconst1,
    ⟨h_tau.differentiableAt, (h_xi_all p.1).differentiableAt,
      by rw [h_eta_const]; exact differentiableAt_const _, h_xixi.differentiableAt, h_eta_diff⟩, ?_⟩
  ext
  · simp [burgersResidual2D_def, partialT_def, partialX_def, partialY_def, laplacian2D_def,
      travelingShearBurgers2D_def]
  · simp only [burgersResidual2D_def, partialT_def, partialX_def, partialY_def, laplacian2D_def]
    rw [h_tau.deriv, (h_xi_all p.1).deriv, h_xixi.deriv, h_eta_const]
    simp only [deriv_const, travelingShearBurgers2D_def]
    ring

/-- Spatial `1`-periodicity of `travelingShearBurgers2D ν A` in both `x` and `y`. -/
theorem travelingShearBurgers2D_periodic (ν A t : ℝ) (p : ℝ × ℝ) :
    travelingShearBurgers2D ν A t (p.1 + 1, p.2) = travelingShearBurgers2D ν A t p ∧
      travelingShearBurgers2D ν A t (p.1, p.2 + 1) = travelingShearBurgers2D ν A t p := by
  refine ⟨?_, by simp only [travelingShearBurgers2D_def]⟩
  simp only [travelingShearBurgers2D_def]
  rw [show 2 * Real.pi * (p.1 + 1 - t) = 2 * Real.pi * (p.1 - t) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- For every nonzero amplitude `A ≠ 0`, `travelingShearBurgers2D ν A 0` is genuinely spatially
non-constant on `[0, 1] × [0, 1]`. -/
theorem travelingShearBurgers2D_ne_const (ν : ℝ) {A : ℝ} (hA : A ≠ 0) :
    (0, 0) ∈ burgersUnitSquare ∧ ((1 : ℝ) / 4, 0) ∈ burgersUnitSquare ∧
      travelingShearBurgers2D ν A 0 ((1 : ℝ) / 4, 0) ≠ travelingShearBurgers2D ν A 0 (0, 0) := by
  refine ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩,
    ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
  intro heq
  have h2 := congrArg Prod.snd heq
  simp only [travelingShearBurgers2D_def, mul_zero, Real.exp_zero, mul_one, sub_zero] at h2
  rw [show 2 * Real.pi * ((1 : ℝ) / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    Real.sin_zero] at h2
  exact hA (by linarith)

/-- Uniform spatial norm bound `‖travelingShearBurgers2D ν A t p - (1, 1)‖ ≤ |A| exp(-4 π² ν t)`
holding across all `(t, p) ∈ ℝ × (ℝ × ℝ)`. -/
theorem norm_travelingShearBurgers2D_sub_ones_le (ν A t : ℝ) (p : ℝ × ℝ) :
    ‖travelingShearBurgers2D ν A t p - (1, 1)‖ ≤
      |A| * Real.exp (-4 * Real.pi ^ 2 * ν * t) := by
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, travelingShearBurgers2D_def, sub_self, norm_zero,
    add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine max_le (by positivity) ?_
  calc
    |A| * Real.exp (-4 * Real.pi ^ 2 * ν * t) * |Real.sin (2 * Real.pi * (p.1 - t))|
      ≤ |A| * Real.exp (-4 * Real.pi ^ 2 * ν * t) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    _ = |A| * Real.exp (-4 * Real.pi ^ 2 * ν * t) := mul_one _

/-- **Exponential stability convergence to `(1, 1)`**: for every positive viscosity `0 < ν` (such
as `ν = 0.005`), `travelingShearBurgers2D ν A t p → (1, 1)` as `t → +∞` at every `p`. -/
theorem tendsto_travelingShearBurgers2D_ones {ν : ℝ} (hν : 0 < ν) (A : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun t ↦ travelingShearBurgers2D ν A t p) atTop (𝓝 (1, 1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrate : -4 * Real.pi ^ 2 * ν < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hν
  have hid : Tendsto (fun t : ℝ ↦ t) atTop atTop := fun _ h ↦ h
  have hmul : Tendsto (fun t : ℝ ↦ -4 * Real.pi ^ 2 * ν * t) atTop atBot :=
    (hid.atTop_mul_const_of_neg hrate).congr fun t ↦ mul_comm t _
  have hexp : Tendsto (fun t : ℝ ↦ |A| * Real.exp (-4 * Real.pi ^ 2 * ν * t))
      atTop (𝓝 (|A| * 0)) := (Real.tendsto_exp_atBot.comp hmul).const_mul |A|
  rw [mul_zero] at hexp
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ norm_travelingShearBurgers2D_sub_ones_le ν A t p) hexp

/-! ### Convolutional Stencil Realization of 2-D Burgers' Viscous Diffusion -/

/-- Discretize a two-component spatial velocity field `ψ : (ℝ × ℝ) → (ℝ × ℝ)` on an `H_g × W_g`
Cartesian grid of spacing `h` into a `2`-channel tensor `Fin 2 → Matrix (Fin H_g) (Fin W_g) ℝ`. -/
def sampleVelocity2D (H_g W_g : ℕ) (h : ℝ) (ψ : (ℝ × ℝ) → (ℝ × ℝ)) :
    Fin 2 → Matrix (Fin H_g) (Fin W_g) ℝ :=
  fun c ↦ Matrix.of fun i j ↦
    if c = 0 then (ψ ((i.1 : ℝ) * h, (j.1 : ℝ) * h)).1
    else (ψ ((i.1 : ℝ) * h, (j.1 : ℝ) * h)).2

lemma sampleVelocity2D_def (H_g W_g : ℕ) (h : ℝ) (ψ : (ℝ × ℝ) → (ℝ × ℝ)) :
    sampleVelocity2D H_g W_g h ψ =
      fun c ↦ Matrix.of fun i j ↦
        if c = 0 then (ψ ((i.1 : ℝ) * h, (j.1 : ℝ) * h)).1
        else (ψ ((i.1 : ℝ) * h, (j.1 : ℝ) * h)).2 := by rfl

@[simp, grind =]
theorem sampleVelocity2D_apply_zero (H_g W_g : ℕ) (h : ℝ) (ψ : (ℝ × ℝ) → (ℝ × ℝ))
    (i : Fin H_g) (j : Fin W_g) :
    sampleVelocity2D H_g W_g h ψ 0 i j = (ψ ((i.1 : ℝ) * h, (j.1 : ℝ) * h)).1 := by rfl

@[simp, grind =]
theorem sampleVelocity2D_apply_one (H_g W_g : ℕ) (h : ℝ) (ψ : (ℝ × ℝ) → (ℝ × ℝ))
    (i : Fin H_g) (j : Fin W_g) :
    sampleVelocity2D H_g W_g h ψ 1 i j = (ψ ((i.1 : ℝ) * h, (j.1 : ℝ) * h)).2 := by rfl

/-- Evaluating `ν • (laplacianConv2DLayer 2 H_g W_g h).eval` on `sampleVelocity2D H_g W_g h ψ` at
channel `0` reproduces the exact interior five-point viscous diffusion `ν Δ_h ψ_x` of the 2-D
Burgers' PDE. -/
theorem viscousLaplacianConv2D_interior_fst {H_g W_g : ℕ} (ν h : ℝ)
    (ψ : (ℝ × ℝ) → (ℝ × ℝ)) {i : Fin H_g} {j : Fin W_g}
    (hi₁ : 1 ≤ i.1) (hi₂ : i.1 + 1 < H_g) (hj₁ : 1 ≤ j.1) (hj₂ : j.1 + 1 < W_g) :
    (ν • (laplacianConv2DLayer 2 H_g W_g h).eval (sampleVelocity2D H_g W_g h ψ)) 0 i j =
      ν * (((ψ (((i.1 - 1 : ℕ) : ℝ) * h, (j.1 : ℝ) * h)).1 +
          (ψ (((i.1 + 1 : ℕ) : ℝ) * h, (j.1 : ℝ) * h)).1 +
          (ψ ((i.1 : ℝ) * h, ((j.1 - 1 : ℕ) : ℝ) * h)).1 +
          (ψ ((i.1 : ℝ) * h, ((j.1 + 1 : ℕ) : ℝ) * h)).1 -
          4 * (ψ ((i.1 : ℝ) * h, (j.1 : ℝ) * h)).1) / h ^ 2) := by
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [eval_laplacianConv2DLayer_interior h _ 0 hi₁ hi₂ hj₁ hj₂]
  simp only [sampleVelocity2D_apply_zero]

/-- Evaluating `ν • (laplacianConv2DLayer 2 H_g W_g h).eval` on `sampleVelocity2D H_g W_g h ψ` at
channel `1` reproduces the exact interior five-point viscous diffusion `ν Δ_h ψ_y` of the 2-D
Burgers' PDE. -/
theorem viscousLaplacianConv2D_interior_snd {H_g W_g : ℕ} (ν h : ℝ)
    (ψ : (ℝ × ℝ) → (ℝ × ℝ)) {i : Fin H_g} {j : Fin W_g}
    (hi₁ : 1 ≤ i.1) (hi₂ : i.1 + 1 < H_g) (hj₁ : 1 ≤ j.1) (hj₂ : j.1 + 1 < W_g) :
    (ν • (laplacianConv2DLayer 2 H_g W_g h).eval (sampleVelocity2D H_g W_g h ψ)) 1 i j =
      ν * (((ψ (((i.1 - 1 : ℕ) : ℝ) * h, (j.1 : ℝ) * h)).2 +
          (ψ (((i.1 + 1 : ℕ) : ℝ) * h, (j.1 : ℝ) * h)).2 +
          (ψ ((i.1 : ℝ) * h, ((j.1 - 1 : ℕ) : ℝ) * h)).2 +
          (ψ ((i.1 : ℝ) * h, ((j.1 + 1 : ℕ) : ℝ) * h)).2 -
          4 * (ψ ((i.1 : ℝ) * h, (j.1 : ℝ) * h)).2) / h ^ 2) := by
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [eval_laplacianConv2DLayer_interior h _ 1 hi₁ hi₂ hj₁ hj₂]
  simp only [sampleVelocity2D_apply_one]

/-- On every spatially uniform velocity equilibrium `ψ ≡ c`, the discrete CNN viscous diffusion
operator `ν • (laplacianConv2DLayer 2 H_g W_g h).eval` vanishes at every interior grid node. -/
theorem viscousLaplacianConv2D_const_eq_zero {H_g W_g : ℕ} (ν h : ℝ) (c : ℝ × ℝ)
    (ch : Fin 2) {i : Fin H_g} {j : Fin W_g}
    (hi₁ : 1 ≤ i.1) (hi₂ : i.1 + 1 < H_g) (hj₁ : 1 ≤ j.1) (hj₂ : j.1 + 1 < W_g) :
    (ν • (laplacianConv2DLayer 2 H_g W_g h).eval (sampleVelocity2D H_g W_g h (fun _ ↦ c)))
      ch i j = 0 := by
  have hconst : sampleVelocity2D H_g W_g h (fun _ ↦ c) =
      constFeature2D H_g W_g (fun k : Fin 2 ↦ if k = 0 then c.1 else c.2) := by
    ext k r s; simp [sampleVelocity2D_def, constFeature2D_apply]
  rw [hconst, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    eval_laplacianConv2DLayer_constFeature2D h _ ch hi₁ hi₂ hj₁ hj₂, mul_zero]

end BurgersPDE

/-! ### Reference-Tracking Error Metric and Covariance Storage Scaling -/

section TrackingAndMemoryScaling

/-- Mean squared Frobenius reference-tracking error
`tr((X - Xref)ᵀ (X - Xref)) / (n * m) = ‖X - Xref‖_F² / (n * m)` over an `n × m` grid. -/
noncomputable def trackingMeanSqFrobenius {n m : ℕ}
    (X Xref : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ((X - Xref)ᵀ * (X - Xref)).trace / ((n : ℝ) * m)

lemma trackingMeanSqFrobenius_def {n m : ℕ} (X Xref : Matrix (Fin n) (Fin m) ℝ) :
    trackingMeanSqFrobenius X Xref = ((X - Xref)ᵀ * (X - Xref)).trace / ((n : ℝ) * m) := by rfl

/-- Entrywise sum-of-squares representation of `trackingMeanSqFrobenius`. -/
theorem trackingMeanSqFrobenius_eq_sum_sq {n m : ℕ} (X Xref : Matrix (Fin n) (Fin m) ℝ) :
    trackingMeanSqFrobenius X Xref =
      (∑ i : Fin n, ∑ j : Fin m, (X i j - Xref i j) ^ 2) / ((n : ℝ) * m) := by
  rw [trackingMeanSqFrobenius_def, Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]

@[simp, grind =]
theorem trackingMeanSqFrobenius_self {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    trackingMeanSqFrobenius X X = 0 := by
  simp [trackingMeanSqFrobenius_def]

/-- `trackingMeanSqFrobenius X Xref` is nonnegative for all `X, Xref : Matrix (Fin n) (Fin m) ℝ`. -/
theorem trackingMeanSqFrobenius_nonneg {n m : ℕ} (X Xref : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ trackingMeanSqFrobenius X Xref := by
  rw [trackingMeanSqFrobenius_eq_sum_sq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by positivity)

/-- For nonempty grid dimensions `[NeZero n]` and `[NeZero m]`, `trackingMeanSqFrobenius X Xref`
vanishes if and only if `X = Xref`. -/
@[simp, grind =]
theorem trackingMeanSqFrobenius_eq_zero_iff {n m : ℕ} [NeZero n] [NeZero m]
    (X Xref : Matrix (Fin n) (Fin m) ℝ) :
    trackingMeanSqFrobenius X Xref = 0 ↔ X = Xref := by
  have hnm : (n : ℝ) * m ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)) (Nat.cast_ne_zero.mpr (NeZero.ne m))
  rw [trackingMeanSqFrobenius_eq_sum_sq, div_eq_zero_iff, or_iff_left hnm,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun hi ↦ ?_, fun h0 ↦ by subst h0; simp⟩
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
    sq_nonneg (X i j' - Xref i j')).mp (hi i (Finset.mem_univ i))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hj j (Finset.mem_univ j)))

/-- For `[NeZero n]`, `[NeZero m]`, and `X ≠ Xref`, `trackingMeanSqFrobenius X Xref` is strictly
positive. -/
theorem trackingMeanSqFrobenius_pos_of_ne {n m : ℕ} [NeZero n] [NeZero m]
    {X Xref : Matrix (Fin n) (Fin m) ℝ} (hne : X ≠ Xref) :
    0 < trackingMeanSqFrobenius X Xref :=
  lt_of_le_of_ne (trackingMeanSqFrobenius_nonneg X Xref)
    (Ne.symm ((trackingMeanSqFrobenius_eq_zero_iff X Xref).not.mpr hne))

/-- Literal cross-covariance entry count `(n * m * H) * n` printed in Section V (`nmH × n`) for
vector-based `Kalman-MPC` over an `n × m` state matrix and horizon `H`. -/
def vecCrossCovEntries (n m H : ℕ) : ℕ := (n * m * H) * n

lemma vecCrossCovEntries_def (n m H : ℕ) : vecCrossCovEntries n m H = (n * m * H) * n := by rfl

/-- Full vectorized cross-covariance entry count `(n * m * H) * (n * m)` (`nmH × nm`) pairing a
vectorized `H`-step state sequence with an `nm`-dimensional vectorized virtual observation. -/
def vecFullCrossCovEntries (n m H : ℕ) : ℕ := (n * m * H) * (n * m)

lemma vecFullCrossCovEntries_def (n m H : ℕ) :
    vecFullCrossCovEntries n m H = (n * m * H) * (n * m) := by rfl

/-- Vector-based observation covariance entry count `(n * m) * (n * m)` (`nm × nm` for
`Σ^{\bar{Y}}`). -/
def vecObsCovEntries (n m : ℕ) : ℕ := (n * m) * (n * m)

lemma vecObsCovEntries_def (n m : ℕ) : vecObsCovEntries n m = (n * m) * (n * m) := by rfl

/-- Matrix-normal GPU-compatible cross-covariance entry count `(n * H) * n` (`nH × n` for
`Σ^{\mathcal{X}\bar{Y}}`). -/
def matCrossCovEntries (n H : ℕ) : ℕ := (n * H) * n

lemma matCrossCovEntries_def (n H : ℕ) : matCrossCovEntries n H = (n * H) * n := by rfl

/-- Matrix-normal GPU-compatible observation covariance entry count `n * n` (`n × n` for
`Σ^{\bar{Y}}`). -/
def matObsCovEntries (n : ℕ) : ℕ := n * n

lemma matObsCovEntries_def (n : ℕ) : matObsCovEntries n = n * n := by rfl

/-- Exact `m²` observation-covariance entry scaling:
`vecObsCovEntries n m = m ^ 2 * matObsCovEntries n`. -/
@[simp, grind =]
theorem vecObsCovEntries_eq_sq_mul (n m : ℕ) :
    vecObsCovEntries n m = m ^ 2 * matObsCovEntries n := by
  simp only [vecObsCovEntries_def, matObsCovEntries_def]; ring

/-- Exact `m`-factor scaling for the literal `nmH × n` cross-covariance count:
`vecCrossCovEntries n m H = m * matCrossCovEntries n H`. -/
@[simp, grind =]
theorem vecCrossCovEntries_eq_mul (n m H : ℕ) :
    vecCrossCovEntries n m H = m * matCrossCovEntries n H := by
  simp only [vecCrossCovEntries_def, matCrossCovEntries_def]; ring

/-- Exact `m²`-factor scaling for the full `nmH × nm` vectorized cross-covariance count:
`vecFullCrossCovEntries n m H = m ^ 2 * matCrossCovEntries n H`. -/
@[simp, grind =]
theorem vecFullCrossCovEntries_eq_sq_mul (n m H : ℕ) :
    vecFullCrossCovEntries n m H = m ^ 2 * matCrossCovEntries n H := by
  simp only [vecFullCrossCovEntries_def, matCrossCovEntries_def]; ring

/-- Strict covariance entry reduction whenever `0 < n`, `1 < m`, and `0 < H`. -/
theorem matCovEntries_lt_vecCovEntries {n m H : ℕ} (hn : 0 < n) (hm : 1 < m) (hH : 0 < H) :
    matObsCovEntries n < vecObsCovEntries n m ∧
      matCrossCovEntries n H < vecCrossCovEntries n m H ∧
      matCrossCovEntries n H < vecFullCrossCovEntries n m H := by
  have hm2 : 1 < m ^ 2 := one_lt_pow₀ hm (by norm_num)
  have hobs_pos : 0 < matObsCovEntries n := Nat.mul_pos hn hn
  have hcross_pos : 0 < matCrossCovEntries n H := Nat.mul_pos (Nat.mul_pos hn hH) hn
  refine ⟨?_, ?_, ?_⟩
  · rw [vecObsCovEntries_eq_sq_mul]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hm2 hobs_pos
  · rw [vecCrossCovEntries_eq_mul]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hm hcross_pos
  · rw [vecFullCrossCovEntries_eq_sq_mul]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hm2 hcross_pos

/-- Concrete covariance entry counts on the four `2`-channel Burgers' PDE grids of Table I
(`2 × 64 × 64`, `2 × 80 × 80`, `2 × 128 × 128`, and `2 × 200 × 200`, where stacked row count is
`n = 2 * G`, column count is `m = G`, and horizon is `H = 5`), exhibiting the `40,000×`
(`200² = 40000`) covariance storage reduction at `200 × 200`. -/
theorem tableI_burgers_covEntries_scaling :
    vecObsCovEntries 128 64 = 4096 * matObsCovEntries 128 ∧
      vecObsCovEntries 160 80 = 6400 * matObsCovEntries 160 ∧
      vecObsCovEntries 256 128 = 16384 * matObsCovEntries 256 ∧
      vecObsCovEntries 400 200 = 40000 * matObsCovEntries 400 ∧
      matObsCovEntries 400 = 160000 ∧
      vecObsCovEntries 400 200 = 6400000000 ∧
      matCrossCovEntries 400 5 = 800000 ∧
      vecFullCrossCovEntries 400 200 5 = 32000000000 := by
  norm_num [vecObsCovEntries_def, matObsCovEntries_def, matCrossCovEntries_def,
    vecFullCrossCovEntries_def]

end TrackingAndMemoryScaling

end Papers.arxiv_2410_09663
