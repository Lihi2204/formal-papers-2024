module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models",
   arXiv:2409.08793, https://arxiv.org/abs/2409.08793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_08793.FOM
public import Papers.arxiv_2409_08793.LOPODKernel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2D Advection-Diffusion Equation and 2D Smooth Bump Kernel

Formalization of Section 5.5 ("2D advection-diffusion equation", `main.tex:737–755`) and
Appendix A ("2D Bump kernel", `main.tex:957–990`) of Toby van Gastelen, Wouter Edeling, and
Benjamin Sanderse, *Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models*
(`arXiv:2409.08793`), under standard Lean axioms:

1. **Continuous 2D advection-diffusion energy dissipation**: `continuousEnergy2D`, `IsDivFree2D`
   (verified on `testVelocity2D`), `hasDerivAt_continuousEnergy2D`, periodic integration by parts
   (`integral_advection2D_eq_zero`, `integral_diffusion2D_eq_neg_grad_sq`),
   `IsPeriodicAdvectionDiffusion2DSol`, `hasDerivAt_continuousEnergy2D_advectionDiffusion`,
   monotonic dissipation for `0 ≤ ν` (conservation for `ν = 0`), and `streamlineDecaySol`.
2. **Semi-discrete 2D skew-symmetric advection and PSD diffusion**: `discreteEnergy2D`,
   `IsAdvectionDiffusionFOMSol`, `advectionDiffusionFOMExpSol`,
   `isAdvectionDiffusionFOMSol_advectionDiffusionFOMExpSol`,
   `isAdvectionDiffusionFOMSol_eq_advectionDiffusionFOMExpSol`,
   `existsUnique_isAdvectionDiffusionFOMSol`, `hasDerivAt_discreteEnergy2D_advectionDiffusion`,
   monotonic dissipation (`antitone_discreteEnergy2D_advectionDiffusion`,
   `antitone_discreteEnergy2D_advectionDiffusionFOMExpSol`), zero-viscosity conservation
   (`discreteEnergy2D_advectionDiffusion_conserved_zero_visc`,
   `discreteEnergy2D_advectionDiffusionFOMExpSol_conserved_zero_visc`), and the `ZMod 4` witness
   (`witnessLaplacianFour`, `witnessInitStateFour`, `isAdvectionDiffusionFOMSol_witnessFour`,
   `antitone_discreteEnergy2D_witnessFour`, `deriv_discreteEnergy2D_witnessFour_neg`).
3. **2D smooth bump kernel and partition of unity**: `rawBump`, `normalizedBump` (with
   `normalizedBump_eq_smoothTransition` and `normalizedBump_add_sub_one`), `lopodBumpKernel1D`,
   and `lopodKernel2D` with nonnegativity, periodicity, and exact 2D partition of unity.

## Main declarations

* `Papers.arxiv_2409_08793.continuousEnergy2D`, `Papers.arxiv_2409_08793.IsDivFree2D`,
  `Papers.arxiv_2409_08793.testVelocity2D`,
  `Papers.arxiv_2409_08793.isDivFree2D_testVelocity2D`,
  `Papers.arxiv_2409_08793.IsPeriodicAdvectionDiffusion2DSol`,
  `Papers.arxiv_2409_08793.hasDerivAt_continuousEnergy2D_advectionDiffusion`,
  `Papers.arxiv_2409_08793.antitone_continuousEnergy2D_advectionDiffusion`,
  `Papers.arxiv_2409_08793.streamlineDecaySol`.
* `Papers.arxiv_2409_08793.discreteEnergy2D`,
  `Papers.arxiv_2409_08793.IsAdvectionDiffusionFOMSol`,
  `Papers.arxiv_2409_08793.advectionDiffusionFOMExpSol`,
  `Papers.arxiv_2409_08793.isAdvectionDiffusionFOMSol_advectionDiffusionFOMExpSol`,
  `Papers.arxiv_2409_08793.isAdvectionDiffusionFOMSol_eq_advectionDiffusionFOMExpSol`,
  `Papers.arxiv_2409_08793.existsUnique_isAdvectionDiffusionFOMSol`,
  `Papers.arxiv_2409_08793.hasDerivAt_discreteEnergy2D_advectionDiffusion`,
  `Papers.arxiv_2409_08793.antitone_discreteEnergy2D_advectionDiffusion`,
  `Papers.arxiv_2409_08793.antitone_discreteEnergy2D_advectionDiffusionFOMExpSol`,
  `Papers.arxiv_2409_08793.discreteEnergy2D_advectionDiffusionFOMExpSol_conserved_zero_visc`,
  `Papers.arxiv_2409_08793.witnessLaplacianFour`,
  `Papers.arxiv_2409_08793.witnessInitStateFour`,
  `Papers.arxiv_2409_08793.isAdvectionDiffusionFOMSol_witnessFour`,
  `Papers.arxiv_2409_08793.antitone_discreteEnergy2D_witnessFour`,
  `Papers.arxiv_2409_08793.deriv_discreteEnergy2D_witnessFour_neg`.
* `Papers.arxiv_2409_08793.rawBump`, `Papers.arxiv_2409_08793.normalizedBump`,
  `Papers.arxiv_2409_08793.normalizedBump_add_sub_one`,
  `Papers.arxiv_2409_08793.lopodBumpKernel1D`, `Papers.arxiv_2409_08793.lopodKernel2D`,
  `Papers.arxiv_2409_08793.sum_lopodKernel2D_eq_one`.

## Source correspondence

* `main.tex`, Section 5.5 (lines 737–755):
  * Continuous 2D advection-diffusion PDE and divergence-free velocity `V`:
    `continuousEnergy2D`, `IsDivFree2D`, `testVelocity2D`, `isDivFree2D_testVelocity2D`,
    `IsPeriodicAdvectionDiffusion2DSol`, `hasDerivAt_continuousEnergy2D_advectionDiffusion`,
    `antitone_continuousEnergy2D_advectionDiffusion`.
  * Semi-discrete skew-symmetric advection + PSD diffusion: `discreteEnergy2D`,
    `IsAdvectionDiffusionFOMSol`, `advectionDiffusionFOMExpSol`,
    `existsUnique_isAdvectionDiffusionFOMSol`, `hasDerivAt_discreteEnergy2D_advectionDiffusion`,
    `antitone_discreteEnergy2D_advectionDiffusion`,
    `antitone_discreteEnergy2D_advectionDiffusionFOMExpSol`,
    `discreteEnergy2D_advectionDiffusionFOMExpSol_conserved_zero_visc`,
    `isAdvectionDiffusionFOMSol_witnessFour`.
* `main.tex`, Appendix  (lines 957–990):
  * Unnormalized bump `\tilde{ψ}`, normalized bump `ψ`, and 2D product kernel `k_i`: `rawBump`,
    `normalizedBump`, `normalizedBump_add_sub_one`, `lopodBumpKernel1D`, `lopodKernel2D`,
    `sum_lopodKernel2D_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_08793

open Matrix MeasureTheory Finset Filter
open scoped Topology Matrix BigOperators

/-! ### 1. Continuous 2D Advection-Diffusion Equation and Energy Dissipation -/

section Continuous2D

/-- Continuous 2D $L^2$ energy `(1 / 2) * ∫_a^b ∫_c^d u(x, y)^2 dy dx` on `[a, b] × [c, d]`. -/
noncomputable def continuousEnergy2D (a b c d : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in a..b, ∫ y in c..d, u (x, y) ^ 2

theorem continuousEnergy2D_def (a b c d : ℝ) (u : ℝ × ℝ → ℝ) :
    continuousEnergy2D a b c d u = (1 / 2 : ℝ) * ∫ x in a..b, ∫ y in c..d, u (x, y) ^ 2 := rfl

@[simp] theorem continuousEnergy2D_zero (a b c d : ℝ) :
    continuousEnergy2D a b c d (fun _ ↦ 0) = 0 := by simp [continuousEnergy2D]

/-- Nonnegativity of `continuousEnergy2D` when `a ≤ b` and `c ≤ d`. -/
theorem continuousEnergy2D_nonneg {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (u : ℝ × ℝ → ℝ) :
    0 ≤ continuousEnergy2D a b c d u :=
  mul_nonneg (by positivity) <| intervalIntegral.integral_nonneg hab fun x _ ↦
    intervalIntegral.integral_nonneg hcd fun y _ ↦ sq_nonneg (u (x, y))

/-- First spatial partial derivative `∂_x f(x, y)` of `f : ℝ × ℝ → ℝ` at `p = (x, y)`. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ f (x, p.2)) p.1

theorem partialX_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX f p = deriv (fun x ↦ f (x, p.2)) p.1 := rfl

/-- Second spatial partial derivative `∂_y f(x, y)` of `f : ℝ × ℝ → ℝ` at `p = (x, y)`. -/
noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun y ↦ f (p.1, y)) p.2

theorem partialY_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY f p = deriv (fun y ↦ f (p.1, y)) p.2 := rfl

/-- Spatial divergence `∇ · V = ∂_x V₁ + ∂_y V₂` of `V : ℝ × ℝ → ℝ × ℝ`. -/
noncomputable def divergence2D (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (fun q ↦ (V q).1) p + partialY (fun q ↦ (V q).2) p

theorem divergence2D_def (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    divergence2D V p = partialX (fun q ↦ (V q).1) p + partialY (fun q ↦ (V q).2) p := rfl

/-- Spatial Laplacian `∇² f = ∂_{xx} f + ∂_{yy} f` of `f : ℝ × ℝ → ℝ`. -/
noncomputable def laplacian2D (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (partialX f) p + partialY (partialY f) p

theorem laplacian2D_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2D f p = partialX (partialX f) p + partialY (partialY f) p := rfl

/-- Predicate stating that `V : ℝ × ℝ → ℝ × ℝ` is divergence-free (`∂_x V₁ + ∂_y V₂ = 0`). -/
def IsDivFree2D (V : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ p : ℝ × ℝ, partialX (fun q ↦ (V q).1) p + partialY (fun q ↦ (V q).2) p = 0

theorem isDivFree2D_def (V : ℝ × ℝ → ℝ × ℝ) : IsDivFree2D V =
    (∀ p : ℝ × ℝ, partialX (fun q ↦ (V q).1) p + partialY (fun q ↦ (V q).2) p = 0) := rfl

@[simp, grind =] theorem isDivFree2D_iff (V : ℝ × ℝ → ℝ × ℝ) : IsDivFree2D V ↔
    ∀ p : ℝ × ℝ, partialX (fun q ↦ (V q).1) p + partialY (fun q ↦ (V q).2) p = 0 := Iff.rfl

/-- Stationary 2D velocity field `V(x, y) = (cos(x - y), cos(x - y))` on `[-π, π]²`. -/
noncomputable def testVelocity2D (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (p.1 - p.2), Real.cos (p.1 - p.2))

theorem testVelocity2D_def (p : ℝ × ℝ) :
    testVelocity2D p = (Real.cos (p.1 - p.2), Real.cos (p.1 - p.2)) := rfl

/-- Smoothness (`ContDiff ℝ n`) of `testVelocity2D`. -/
theorem contDiff_testVelocity2D {n : ℕ∞} : ContDiff ℝ n testVelocity2D :=
  (Real.contDiff_cos.comp (contDiff_fst.sub contDiff_snd)).prodMk
    (Real.contDiff_cos.comp (contDiff_fst.sub contDiff_snd))

/-- Horizontal `2π`-periodicity of `testVelocity2D`. -/
theorem testVelocity2D_periodic_x (x y : ℝ) :
    testVelocity2D (x + 2 * Real.pi, y) = testVelocity2D (x, y) := by
  simp only [testVelocity2D_def, show x + 2 * Real.pi - y = (x - y) + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- Vertical `2π`-periodicity of `testVelocity2D`. -/
theorem testVelocity2D_periodic_y (x y : ℝ) :
    testVelocity2D (x, y + 2 * Real.pi) = testVelocity2D (x, y) := by
  simp only [testVelocity2D_def, show x - (y + 2 * Real.pi) = (x - y) - 2 * Real.pi by ring,
    Real.cos_sub_two_pi]

/-- Verification that `(cos(x - y), cos(x - y))` is divergence-free on `ℝ²`. -/
theorem isDivFree2D_testVelocity2D : IsDivFree2D testVelocity2D := fun p ↦ by
  have hx : HasDerivAt (fun x ↦ (testVelocity2D (x, p.2)).1) (-Real.sin (p.1 - p.2)) p.1 := by
    simpa [Function.comp_def, testVelocity2D_def] using
      (Real.hasDerivAt_cos (p.1 - p.2)).comp p.1 ((hasDerivAt_id p.1).sub_const p.2)
  have hsub : HasDerivAt (fun y ↦ p.1 - y) (-1) p.2 := by
    simpa using (hasDerivAt_id p.2).const_sub p.1
  have hy : HasDerivAt (fun y ↦ (testVelocity2D (p.1, y)).2) (Real.sin (p.1 - p.2)) p.2 := by
    simpa [Function.comp_def, testVelocity2D_def] using
      (Real.hasDerivAt_cos (p.1 - p.2)).comp p.2 hsub
  rw [partialX_def, partialY_def, hx.deriv, hy.deriv, neg_add_cancel]

private lemma hasDerivAt_partialX_fderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun x' ↦ f (x', y)) ((fderiv ℝ f (x, y)) (1, 0)) x := by
  simpa only [Function.comp_def, id_eq] using
    (hf.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private lemma hasDerivAt_partialY_fderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun y' ↦ f (x, y')) ((fderiv ℝ f (x, y)) (0, 1)) y := by
  simpa only [Function.comp_def, id_eq] using
    (hf.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

private lemma partialX_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    partialX f p = (fderiv ℝ f p) (1, 0) := (hasDerivAt_partialX_fderiv hf p.1 p.2).deriv

private lemma partialY_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    partialY f p = (fderiv ℝ f p) (0, 1) := (hasDerivAt_partialY_fderiv hf p.1 p.2).deriv

private lemma hasDerivAt_sliceX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun x' ↦ f (x', y)) (partialX f (x, y)) x := by
  rw [partialX_eq_fderiv hf (x, y)]; exact hasDerivAt_partialX_fderiv hf x y

private lemma hasDerivAt_sliceY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun y' ↦ f (x, y')) (partialY f (x, y)) y := by
  rw [partialY_eq_fderiv hf (x, y)]; exact hasDerivAt_partialY_fderiv hf x y

private lemma continuous_partialX_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialX f) := by
  rw [funext (partialX_eq_fderiv hf)]
  exact (hf.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)

private lemma continuous_partialY_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialY f) := by
  rw [funext (partialY_eq_fderiv hf)]
  exact (hf.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)

private lemma contDiff_one_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialX f) := by
  rw [show partialX f = (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ f from
    funext (partialX_eq_fderiv (hf.of_le (by norm_num)))]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

private lemma contDiff_one_partialY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialY f) := by
  rw [show partialY f = (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ f from
    funext (partialY_eq_fderiv (hf.of_le (by norm_num)))]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

private lemma hasDerivAt_intervalIntegral_of_contDiff_one (α β : ℝ) {G : ℝ × ℝ → ℝ}
    (hG : ContDiff ℝ (1 : ℕ∞) G) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ z in α..β, G (s, z)) (∫ z in α..β, deriv (fun s ↦ G (s, z)) t) t := by
  have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s z ↦ G (s, z)) (x₀ := t) (u := Set.univ) (a := α) (b := β)
    Filter.univ_mem hG.contDiffOn
  have hG1 : ContDiff ℝ 1 G := hG
  have hcont : Continuous (fun z : ℝ ↦ fderiv ℝ (fun s ↦ G (s, z)) t) := by
    rw [show (fun z : ℝ ↦ fderiv ℝ (fun s ↦ G (s, z)) t) =
      fun z ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (partialX G (t, z)) from
        funext fun z ↦ (hasDerivAt_sliceX hG1 t z).hasFDerivAt.fderiv]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      ((continuous_partialX_of_contDiff hG1).comp (continuous_const.prodMk continuous_id))
  have happ := ContinuousLinearMap.intervalIntegral_apply
    (hcont.continuousOn.intervalIntegrable (μ := volume) (a := α) (b := β)) (1 : ℝ)
  have hval : ((∫ z in α..β, fderiv ℝ (fun s ↦ G (s, z)) t) 1) =
      ∫ z in α..β, deriv (fun s ↦ G (s, z)) t := by rw [happ]; rfl
  simpa only [hval] using hfderiv.hasDerivAt

/-- Differentiation under the double interval integral for `continuousEnergy2D`. -/
theorem hasDerivAt_continuousEnergy2D (a b c d : ℝ) {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (1 : ℕ∞) (Function.uncurry u)) (t : ℝ) :
    HasDerivAt (fun s ↦ continuousEnergy2D a b c d (u s))
      (∫ x in a..b, ∫ y in c..d, u t (x, y) * deriv (fun s ↦ u s (x, y)) t) t := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ u q.1.1 (q.1.2, q.2) ^ 2
  have hF : ContDiff ℝ (1 : ℕ∞) F := (hu.comp <| (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).pow 2
  let H : ℝ × ℝ → ℝ := fun p ↦ ∫ y in c..d, F (p, y)
  have houter := (hasDerivAt_intervalIntegral_of_contDiff_one a b
    (hF.parametric_intervalIntegral (μ := volume) (a := c) (b := d)) t).const_mul (1 / 2 : ℝ)
  have hinner : ∀ x : ℝ, deriv (fun s ↦ H (s, x)) t =
      ∫ y in c..d, 2 * u t (x, y) * deriv (fun s ↦ u s (x, y)) t := fun x ↦ by
    have hGx : ContDiff ℝ (1 : ℕ∞) (fun q : ℝ × ℝ ↦ F ((q.1, x), q.2)) :=
      hF.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    rw [(hasDerivAt_intervalIntegral_of_contDiff_one c d hGx t).deriv]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hu_d : HasDerivAt (fun s ↦ u s (x, y)) (deriv (fun s ↦ u s (x, y)) t) t :=
      ((hu.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t).hasDerivAt
    exact (show HasDerivAt (fun s ↦ u s (x, y) ^ 2)
      (2 * u t (x, y) * deriv (fun s ↦ u s (x, y)) t) t by
        simpa only [sq] using (hu_d.fun_mul hu_d).congr_deriv (by ring)).deriv
  have hval : (1 / 2 : ℝ) * ∫ x in a..b, deriv (fun s ↦ H (s, x)) t =
      ∫ x in a..b, ∫ y in c..d, u t (x, y) * deriv (fun s ↦ u s (x, y)) t := by
    simp_rw [hinner, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦
      intervalIntegral.integral_congr fun _ _ ↦ by ring
  simpa only [continuousEnergy2D_def, H, F, hval] using houter

private lemma swap_double_integral {a b c d : ℝ} {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    (∫ x in a..b, ∫ y in c..d, G (x, y)) = ∫ y in c..d, ∫ x in a..b, G (x, y) :=
  intervalIntegral_intervalIntegral_swap (F := fun x y ↦ G (x, y))
    ((hG.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

private lemma integral2D_add {a b c d : ℝ} {F G : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hG : Continuous G) : (∫ x in a..b, ∫ y in c..d, (F (x, y) + G (x, y))) =
      (∫ x in a..b, ∫ y in c..d, F (x, y)) + ∫ x in a..b, ∫ y in c..d, G (x, y) := by
  have h1 : ∀ x : ℝ, (∫ y in c..d, (F (x, y) + G (x, y))) =
      (∫ y in c..d, F (x, y)) + ∫ y in c..d, G (x, y) := fun x ↦
    intervalIntegral.integral_add (f := fun y ↦ F (x, y)) (g := fun y ↦ G (x, y))
      (hF.comp (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable
      (hG.comp (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable
  simp_rw [h1]
  have hIF : Continuous (fun x ↦ ∫ y in c..d, F (x, y)) :=
    contDiff_zero.mp (contDiff_zero.mpr hF).parametric_intervalIntegral
  have hIG : Continuous (fun x ↦ ∫ y in c..d, G (x, y)) :=
    contDiff_zero.mp (contDiff_zero.mpr hG).parametric_intervalIntegral
  exact intervalIntegral.integral_add hIF.continuousOn.intervalIntegrable
    hIG.continuousOn.intervalIntegrable

private lemma integral_advection1D_ibp {α β : ℝ} {v v' g g' : ℝ → ℝ}
    (hv : ∀ z ∈ Set.uIcc α β, HasDerivAt v (v' z) z)
    (hg : ∀ z ∈ Set.uIcc α β, HasDerivAt g (g' z) z)
    (hv' : Continuous v') (hg' : Continuous g') (hv_c : Continuous v) (hg_c : Continuous g)
    (hbc : v β * g β ^ 2 = v α * g α ^ 2) :
    ∫ z in α..β, g z * deriv (fun w ↦ v w * g w) z = (1 / 2 : ℝ) * ∫ z in α..β, v' z * g z ^ 2 := by
  have hp : ∀ z ∈ Set.uIcc α β, HasDerivAt (fun w ↦ v w * g w) (v' z * g z + v z * g' z) z :=
    fun z hz ↦ (hv z hz).fun_mul (hg z hz)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg hp
    hg'.continuousOn.intervalIntegrable
    ((hv'.mul hg_c).add (hv_c.mul hg')).continuousOn.intervalIntegrable
  rw [show g β * (v β * g β) - g α * (v α * g α) = v β * g β ^ 2 - v α * g α ^ 2 by ring,
    hbc, sub_self, zero_sub] at hibp
  have hexp : ∫ z in α..β, g z * (v' z * g z + v z * g' z) =
      (∫ z in α..β, v' z * g z ^ 2) + ∫ z in α..β, g' z * (v z * g z) := by
    rw [← intervalIntegral.integral_add (f := fun z ↦ v' z * g z ^ 2)
      (g := fun z ↦ g' z * (v z * g z)) (hv'.mul (hg_c.pow 2)).continuousOn.intervalIntegrable
      (hg'.mul (hv_c.mul hg_c)).continuousOn.intervalIntegrable]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [intervalIntegral.integral_congr fun z hz ↦ by rw [(hp z hz).deriv]]
  linarith [hibp, hexp]

private lemma integral_diffusion1D_ibp {α β : ℝ} {g g' g'' : ℝ → ℝ}
    (hg : ∀ z ∈ Set.uIcc α β, HasDerivAt g (g' z) z)
    (hg' : ∀ z ∈ Set.uIcc α β, HasDerivAt g' (g'' z) z)
    (hg'_c : Continuous g') (hg''_c : Continuous g'') (hbc : g β * g' β = g α * g' α) :
    ∫ z in α..β, g z * g'' z = -∫ z in α..β, g' z ^ 2 := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg hg'
    hg'_c.continuousOn.intervalIntegrable hg''_c.continuousOn.intervalIntegrable
  rw [hbc, sub_self, zero_sub] at hibp; simpa only [sq] using hibp

private lemma deriv_periodic_eq {α β : ℝ} {g : ℝ → ℝ} {ga gb : ℝ}
    (hper : ∀ z : ℝ, g (z + (β - α)) = g z)
    (ha : HasDerivAt g ga α) (hb : HasDerivAt g gb β) : gb = ga := by
  have hb' : HasDerivAt g gb (α + (β - α)) := by simpa only [add_sub_cancel] using hb
  have hsh : HasDerivAt (fun z ↦ g (z + (β - α))) gb α := by
    simpa [Function.comp_def] using hb'.comp α ((hasDerivAt_id α).add_const (β - α))
  rw [funext hper] at hsh; exact hsh.unique ha

/-- Periodic integration by parts for 2D advection: when `V` is divergence-free and `V`, `f` are
spatially periodic on `[a, b] × [c, d]`, the advective flux is orthogonal to `f`. -/
theorem integral_advection2D_eq_zero (a b c d : ℝ) {V : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hf : ContDiff ℝ 1 f)
    (hVx : ∀ x y : ℝ, V (x + (b - a), y) = V (x, y))
    (hVy : ∀ x y : ℝ, V (x, y + (d - c)) = V (x, y))
    (hfx : ∀ x y : ℝ, f (x + (b - a), y) = f (x, y))
    (hfy : ∀ x y : ℝ, f (x, y + (d - c)) = f (x, y)) (hdiv : IsDivFree2D V) :
    ∫ x in a..b, ∫ y in c..d,
      f (x, y) * divergence2D (fun q ↦ ((V q).1 * f q, (V q).2 * f q)) (x, y) = 0 := by
  have hV1 : ContDiff ℝ 1 (fun q ↦ (V q).1) := contDiff_fst.comp hV
  have hV2 : ContDiff ℝ 1 (fun q ↦ (V q).2) := contDiff_snd.comp hV
  have hcontX := hf.continuous.mul (continuous_partialX_of_contDiff (hV1.mul hf))
  have hcontY := hf.continuous.mul (continuous_partialY_of_contDiff (hV2.mul hf))
  have hcontDX := (continuous_partialX_of_contDiff hV1).mul (hf.continuous.pow 2)
  have hcontDY := (continuous_partialY_of_contDiff hV2).mul (hf.continuous.pow 2)
  simp_rw [divergence2D_def, mul_add]
  rw [integral2D_add (F := fun p ↦ f p * partialX (fun q ↦ (V q).1 * f q) p)
    (G := fun p ↦ f p * partialY (fun q ↦ (V q).2 * f q) p) hcontX hcontY]
  have htermX : (∫ x in a..b, ∫ y in c..d, f (x, y) * partialX (fun q ↦ (V q).1 * f q) (x, y)) =
      (1 / 2 : ℝ) * ∫ x in a..b, ∫ y in c..d, partialX (fun q ↦ (V q).1) (x, y) * f (x, y) ^ 2 := by
    rw [swap_double_integral (G := fun p ↦ f p * partialX (fun q ↦ (V q).1 * f q) p) hcontX]
    have hy : ∀ y : ℝ, (∫ x in a..b, f (x, y) * partialX (fun q ↦ (V q).1 * f q) (x, y)) =
        (1 / 2 : ℝ) * ∫ x in a..b, partialX (fun q ↦ (V q).1) (x, y) * f (x, y) ^ 2 := fun y ↦ by
      have h1 := congrArg Prod.fst (hVx a y); have h2 := hfx a y
      simp only [add_sub_cancel] at h1 h2
      exact integral_advection1D_ibp (fun x _ ↦ hasDerivAt_sliceX hV1 x y)
        (fun x _ ↦ hasDerivAt_sliceX hf x y)
        ((continuous_partialX_of_contDiff hV1).comp (continuous_id.prodMk continuous_const))
        ((continuous_partialX_of_contDiff hf).comp (continuous_id.prodMk continuous_const))
        (hV1.continuous.comp (continuous_id.prodMk continuous_const))
        (hf.continuous.comp (continuous_id.prodMk continuous_const)) (by rw [h1, h2])
    simp_rw [hy, intervalIntegral.integral_const_mul]
    rw [swap_double_integral (G := fun p ↦ partialX (fun q ↦ (V q).1) p * f p ^ 2) hcontDX]
  have htermY : (∫ x in a..b, ∫ y in c..d, f (x, y) * partialY (fun q ↦ (V q).2 * f q) (x, y)) =
      (1 / 2 : ℝ) * ∫ x in a..b, ∫ y in c..d, partialY (fun q ↦ (V q).2) (x, y) * f (x, y) ^ 2 := by
    have hx : ∀ x : ℝ, (∫ y in c..d, f (x, y) * partialY (fun q ↦ (V q).2 * f q) (x, y)) =
        (1 / 2 : ℝ) * ∫ y in c..d, partialY (fun q ↦ (V q).2) (x, y) * f (x, y) ^ 2 := fun x ↦ by
      have h1 := congrArg Prod.snd (hVy x c); have h2 := hfy x c
      simp only [add_sub_cancel] at h1 h2
      exact integral_advection1D_ibp (fun y _ ↦ hasDerivAt_sliceY hV2 x y)
        (fun y _ ↦ hasDerivAt_sliceY hf x y)
        ((continuous_partialY_of_contDiff hV2).comp (continuous_const.prodMk continuous_id))
        ((continuous_partialY_of_contDiff hf).comp (continuous_const.prodMk continuous_id))
        (hV2.continuous.comp (continuous_const.prodMk continuous_id))
        (hf.continuous.comp (continuous_const.prodMk continuous_id)) (by rw [h1, h2])
    simp_rw [hx, intervalIntegral.integral_const_mul]
  rw [htermX, htermY, ← mul_add, ← integral2D_add
    (F := fun p ↦ partialX (fun q ↦ (V q).1) p * f p ^ 2)
    (G := fun p ↦ partialY (fun q ↦ (V q).2) p * f p ^ 2) hcontDX hcontDY]
  have hzero : (∫ x in a..b, ∫ y in c..d,
      (partialX (fun q ↦ (V q).1) (x, y) * f (x, y) ^ 2 +
       partialY (fun q ↦ (V q).2) (x, y) * f (x, y) ^ 2)) = 0 := by
    refine (intervalIntegral.integral_congr fun x _ ↦ ?_).trans intervalIntegral.integral_zero
    refine (intervalIntegral.integral_congr fun y _ ↦ ?_).trans intervalIntegral.integral_zero
    rw [← add_mul, hdiv (x, y), zero_mul]
  rw [hzero, mul_zero]

/-- Periodic integration by parts for 2D diffusion: for a spatially periodic `C²` field `f` on
`[a, b] × [c, d]`, `∫_a^b ∫_c^d f (∇² f) dy dx = -∫_a^b ∫_c^d ((∂_x f)^2 + (∂_y f)^2) dy dx`. -/
theorem integral_diffusion2D_eq_neg_grad_sq (a b c d : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfx : ∀ x y : ℝ, f (x + (b - a), y) = f (x, y))
    (hfy : ∀ x y : ℝ, f (x, y + (d - c)) = f (x, y)) :
    ∫ x in a..b, ∫ y in c..d, f (x, y) * laplacian2D f (x, y) =
      -∫ x in a..b, ∫ y in c..d, (partialX f (x, y) ^ 2 + partialY f (x, y) ^ 2) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfx1 := contDiff_one_partialX hf; have hfy1 := contDiff_one_partialY hf
  have hcontXX := hf1.continuous.mul (continuous_partialX_of_contDiff hfx1)
  have hcontYY := hf1.continuous.mul (continuous_partialY_of_contDiff hfy1)
  simp_rw [laplacian2D_def, mul_add]
  rw [integral2D_add (F := fun p ↦ f p * partialX (partialX f) p)
    (G := fun p ↦ f p * partialY (partialY f) p) hcontXX hcontYY]
  have htermX : (∫ x in a..b, ∫ y in c..d, f (x, y) * partialX (partialX f) (x, y)) =
      -∫ x in a..b, ∫ y in c..d, partialX f (x, y) ^ 2 := by
    rw [swap_double_integral (G := fun p ↦ f p * partialX (partialX f) p) hcontXX]
    have hy : ∀ y : ℝ, (∫ x in a..b, f (x, y) * partialX (partialX f) (x, y)) =
        -∫ x in a..b, partialX f (x, y) ^ 2 := fun y ↦ by
      have hfb : f (b, y) = f (a, y) := by simpa only [add_sub_cancel] using hfx a y
      have hfxb := deriv_periodic_eq (fun x ↦ hfx x y) (hasDerivAt_sliceX hf1 a y)
        (hasDerivAt_sliceX hf1 b y)
      exact integral_diffusion1D_ibp (fun x _ ↦ hasDerivAt_sliceX hf1 x y)
        (fun x _ ↦ hasDerivAt_sliceX hfx1 x y)
        (hfx1.continuous.comp (continuous_id.prodMk continuous_const))
        ((continuous_partialX_of_contDiff hfx1).comp (continuous_id.prodMk continuous_const))
        (by rw [hfb, hfxb])
    simp_rw [hy, intervalIntegral.integral_neg]
    rw [swap_double_integral (G := fun p ↦ partialX f p ^ 2) (hfx1.continuous.pow 2)]
  have htermY : (∫ x in a..b, ∫ y in c..d, f (x, y) * partialY (partialY f) (x, y)) =
      -∫ x in a..b, ∫ y in c..d, partialY f (x, y) ^ 2 := by
    have hx : ∀ x : ℝ, (∫ y in c..d, f (x, y) * partialY (partialY f) (x, y)) =
        -∫ y in c..d, partialY f (x, y) ^ 2 := fun x ↦ by
      have hfd : f (x, d) = f (x, c) := by simpa only [add_sub_cancel] using hfy x c
      have hfyd := deriv_periodic_eq (fun y ↦ hfy x y) (hasDerivAt_sliceY hf1 x c)
        (hasDerivAt_sliceY hf1 x d)
      exact integral_diffusion1D_ibp (fun y _ ↦ hasDerivAt_sliceY hf1 x y)
        (fun y _ ↦ hasDerivAt_sliceY hfy1 x y)
        (hfy1.continuous.comp (continuous_const.prodMk continuous_id))
        ((continuous_partialY_of_contDiff hfy1).comp (continuous_const.prodMk continuous_id))
        (by rw [hfd, hfyd])
    simp_rw [hx, intervalIntegral.integral_neg]
  rw [htermX, htermY, ← neg_add, ← integral2D_add (F := fun p ↦ partialX f p ^ 2)
    (G := fun p ↦ partialY f p ^ 2) (hfx1.continuous.pow 2) (hfy1.continuous.pow 2)]

/-- Classical `C²` spatially periodic solution `u : ℝ → ℝ × ℝ → ℝ` to `∂_t u = -∇·(V u) + ν ∇² u`
on `[a, b] × [c, d]`. -/
structure IsPeriodicAdvectionDiffusion2DSol (a b c d : ℝ) (V : ℝ × ℝ → ℝ × ℝ) (ν : ℝ)
    (u : ℝ → ℝ × ℝ → ℝ) : Prop where
  hab : a < b
  hcd : c < d
  contDiff_vel : ContDiff ℝ 1 V
  periodic_vel_x : ∀ x y : ℝ, V (x + (b - a), y) = V (x, y)
  periodic_vel_y : ∀ x y : ℝ, V (x, y + (d - c)) = V (x, y)
  contDiff_sol : ContDiff ℝ 2 (Function.uncurry u)
  periodic_x : ∀ t x y : ℝ, u t (x + (b - a), y) = u t (x, y)
  periodic_y : ∀ t x y : ℝ, u t (x, y + (d - c)) = u t (x, y)
  pde : ∀ t : ℝ, ∀ p : ℝ × ℝ, deriv (fun s ↦ u s p) t =
    -divergence2D (fun q ↦ ((V q).1 * u t q, (V q).2 * u t q)) p + ν * laplacian2D (u t) p

@[simp, grind =] theorem isPeriodicAdvectionDiffusion2DSol_iff (a b c d : ℝ)
    (V : ℝ × ℝ → ℝ × ℝ) (ν : ℝ) (u : ℝ → ℝ × ℝ → ℝ) :
    IsPeriodicAdvectionDiffusion2DSol a b c d V ν u ↔
      a < b ∧ c < d ∧ ContDiff ℝ 1 V ∧ (∀ x y : ℝ, V (x + (b - a), y) = V (x, y)) ∧
      (∀ x y : ℝ, V (x, y + (d - c)) = V (x, y)) ∧ ContDiff ℝ 2 (Function.uncurry u) ∧
      (∀ t x y : ℝ, u t (x + (b - a), y) = u t (x, y)) ∧
      (∀ t x y : ℝ, u t (x, y + (d - c)) = u t (x, y)) ∧
      (∀ t : ℝ, ∀ p : ℝ × ℝ, deriv (fun s ↦ u s p) t =
        -divergence2D (fun q ↦ ((V q).1 * u t q, (V q).2 * u t q)) p + ν * laplacian2D (u t) p) :=
  ⟨fun h ↦ ⟨h.hab, h.hcd, h.contDiff_vel, h.periodic_vel_x, h.periodic_vel_y, h.contDiff_sol,
    h.periodic_x, h.periodic_y, h.pde⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- Exact continuous 2D energy dissipation rate: for divergence-free `V`,
`dE/dt = -ν ∫_a^b ∫_c^d ((∂_x u)^2 + (∂_y u)^2) dy dx`. -/
theorem hasDerivAt_continuousEnergy2D_advectionDiffusion {a b c d ν : ℝ}
    {V : ℝ × ℝ → ℝ × ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsPeriodicAdvectionDiffusion2DSol a b c d V ν u) (hdiv : IsDivFree2D V) (t : ℝ) :
    HasDerivAt (fun s ↦ continuousEnergy2D a b c d (u s))
      (-ν * ∫ x in a..b, ∫ y in c..d,
        (partialX (u t) (x, y) ^ 2 + partialY (u t) (x, y) ^ 2)) t := by
  have hE := hasDerivAt_continuousEnergy2D a b c d (hsol.contDiff_sol.of_le (by norm_num)) t
  have hut2 : ContDiff ℝ 2 (u t) := hsol.contDiff_sol.comp (contDiff_const.prodMk contDiff_id)
  have hut1 : ContDiff ℝ 1 (u t) := hut2.of_le (by norm_num)
  have hcontAdv : Continuous (fun p : ℝ × ℝ ↦
      -(u t p * divergence2D (fun q ↦ ((V q).1 * u t q, (V q).2 * u t q)) p)) :=
    (hut1.continuous.mul ((continuous_partialX_of_contDiff
      ((contDiff_fst.comp hsol.contDiff_vel).mul hut1)).add (continuous_partialY_of_contDiff
        ((contDiff_snd.comp hsol.contDiff_vel).mul hut1)))).neg
  have hcontDiff : Continuous (fun p : ℝ × ℝ ↦ ν * (u t p * laplacian2D (u t) p)) :=
    continuous_const.mul (hut1.continuous.mul
      ((continuous_partialX_of_contDiff (contDiff_one_partialX hut2)).add
        (continuous_partialY_of_contDiff (contDiff_one_partialY hut2))))
  have hrhs : (∫ x in a..b, ∫ y in c..d, u t (x, y) * deriv (fun s ↦ u s (x, y)) t) =
      -ν * ∫ x in a..b, ∫ y in c..d, (partialX (u t) (x, y) ^ 2 + partialY (u t) (x, y) ^ 2) := by
    simp_rw [hsol.pde t, show ∀ x y : ℝ,
      u t (x, y) * (-divergence2D (fun q ↦ ((V q).1 * u t q, (V q).2 * u t q)) (x, y) +
        ν * laplacian2D (u t) (x, y)) =
      -(u t (x, y) * divergence2D (fun q ↦ ((V q).1 * u t q, (V q).2 * u t q)) (x, y)) +
      ν * (u t (x, y) * laplacian2D (u t) (x, y)) from fun _ _ ↦ by ring]
    rw [integral2D_add (F := fun p ↦
        -(u t p * divergence2D (fun q ↦ ((V q).1 * u t q, (V q).2 * u t q)) p))
      (G := fun p ↦ ν * (u t p * laplacian2D (u t) p)) hcontAdv hcontDiff]
    simp_rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    rw [integral_advection2D_eq_zero a b c d hsol.contDiff_vel hut1 hsol.periodic_vel_x
      hsol.periodic_vel_y (hsol.periodic_x t) (hsol.periodic_y t) hdiv,
      integral_diffusion2D_eq_neg_grad_sq a b c d hut2 (hsol.periodic_x t) (hsol.periodic_y t)]
    ring
  rwa [hrhs] at hE

/-- Monotonic energy dissipation `dE/dt ≤ 0` for `0 ≤ ν`. -/
theorem deriv_continuousEnergy2D_advectionDiffusion_nonpos {a b c d ν : ℝ}
    {V : ℝ × ℝ → ℝ × ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsPeriodicAdvectionDiffusion2DSol a b c d V ν u) (hdiv : IsDivFree2D V)
    (hν : 0 ≤ ν) (t : ℝ) : deriv (fun s ↦ continuousEnergy2D a b c d (u s)) t ≤ 0 := by
  rw [(hasDerivAt_continuousEnergy2D_advectionDiffusion hsol hdiv t).deriv]
  have hint : 0 ≤ ∫ x in a..b, ∫ y in c..d,
      (partialX (u t) (x, y) ^ 2 + partialY (u t) (x, y) ^ 2) :=
    intervalIntegral.integral_nonneg hsol.hab.le fun x _ ↦
      intervalIntegral.integral_nonneg hsol.hcd.le fun y _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith

/-- Global monotonicity (`Antitone`) of `continuousEnergy2D` in time for `0 ≤ ν`. -/
theorem antitone_continuousEnergy2D_advectionDiffusion {a b c d ν : ℝ}
    {V : ℝ × ℝ → ℝ × ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsPeriodicAdvectionDiffusion2DSol a b c d V ν u) (hdiv : IsDivFree2D V) (hν : 0 ≤ ν) :
    Antitone (fun t ↦ continuousEnergy2D a b c d (u t)) :=
  antitone_of_deriv_nonpos
    (fun t ↦ (hasDerivAt_continuousEnergy2D_advectionDiffusion hsol hdiv t).differentiableAt)
    (deriv_continuousEnergy2D_advectionDiffusion_nonpos hsol hdiv hν)

/-- Exact zero derivative of `continuousEnergy2D` when `ν = 0`. -/
theorem deriv_continuousEnergy2D_advectionDiffusion_zero_visc {a b c d : ℝ}
    {V : ℝ × ℝ → ℝ × ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsPeriodicAdvectionDiffusion2DSol a b c d V 0 u) (hdiv : IsDivFree2D V) (t : ℝ) :
    deriv (fun s ↦ continuousEnergy2D a b c d (u s)) t = 0 := by
  rw [(hasDerivAt_continuousEnergy2D_advectionDiffusion hsol hdiv t).deriv]; ring

/-- Exact continuous energy conservation `E(t) = E(0)` when `ν = 0`. -/
theorem continuousEnergy2D_advectionDiffusion_conserved_zero_visc {a b c d : ℝ}
    {V : ℝ × ℝ → ℝ × ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsPeriodicAdvectionDiffusion2DSol a b c d V 0 u) (hdiv : IsDivFree2D V) (t : ℝ) :
    continuousEnergy2D a b c d (u t) = continuousEnergy2D a b c d (u 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_continuousEnergy2D_advectionDiffusion hsol hdiv s).differentiableAt)
    (deriv_continuousEnergy2D_advectionDiffusion_zero_visc hsol hdiv) t 0

/-- Exact analytical streamline solution `u(t, (x, y)) = exp(-2 ν t) * sin(x - y)` on `[-π, π]²`. -/
noncomputable def streamlineDecaySol (ν t : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-2 * ν * t) * Real.sin (p.1 - p.2)

theorem streamlineDecaySol_def (ν t : ℝ) (p : ℝ × ℝ) :
    streamlineDecaySol ν t p = Real.exp (-2 * ν * t) * Real.sin (p.1 - p.2) := rfl

/-- `streamlineDecaySol ν` solves the periodic 2D advection-diffusion PDE on `[-π, π]²` with
`testVelocity2D`. -/
theorem isPeriodicAdvectionDiffusion2DSol_streamlineDecaySol (ν : ℝ) :
    IsPeriodicAdvectionDiffusion2DSol (-Real.pi) Real.pi (-Real.pi) Real.pi
      testVelocity2D ν (streamlineDecaySol ν) where
  hab := by linarith [Real.pi_pos]
  hcd := by linarith [Real.pi_pos]
  contDiff_vel := contDiff_testVelocity2D (n := 1)
  periodic_vel_x x y := by
    simpa [show Real.pi - -Real.pi = 2 * Real.pi by ring] using testVelocity2D_periodic_x x y
  periodic_vel_y x y := by
    simpa [show Real.pi - -Real.pi = 2 * Real.pi by ring] using testVelocity2D_periodic_y x y
  contDiff_sol := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
    (Real.contDiff_sin.comp ((contDiff_fst.comp contDiff_snd).sub
      (contDiff_snd.comp contDiff_snd)))
  periodic_x t x y := by
    simp only [streamlineDecaySol_def,
      show x + (Real.pi - -Real.pi) - y = (x - y) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  periodic_y t x y := by
    simp only [streamlineDecaySol_def,
      show x - (y + (Real.pi - -Real.pi)) = (x - y) - 2 * Real.pi by ring, Real.sin_sub_two_pi]
  pde t p := by
    set E : ℝ := Real.exp (-2 * ν * t)
    have hdx_s : ∀ q : ℝ × ℝ, HasDerivAt (fun x ↦ Real.sin (x - q.2)) (Real.cos (q.1 - q.2))
        q.1 := fun q ↦ by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (q.1 - q.2)).comp q.1 ((hasDerivAt_id q.1).sub_const q.2)
    have hdx_c : ∀ q : ℝ × ℝ, HasDerivAt (fun x ↦ Real.cos (x - q.2)) (-Real.sin (q.1 - q.2))
        q.1 := fun q ↦ by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (q.1 - q.2)).comp q.1 ((hasDerivAt_id q.1).sub_const q.2)
    have hsub_y : ∀ q : ℝ × ℝ, HasDerivAt (fun y ↦ q.1 - y) (-1) q.2 := fun q ↦ by
      simpa using (hasDerivAt_id q.2).const_sub q.1
    have hdy_s : ∀ q : ℝ × ℝ, HasDerivAt (fun y ↦ Real.sin (q.1 - y)) (-Real.cos (q.1 - q.2))
        q.2 := fun q ↦ by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (q.1 - q.2)).comp q.2 (hsub_y q)
    have hdy_c : ∀ q : ℝ × ℝ, HasDerivAt (fun y ↦ Real.cos (q.1 - y)) (Real.sin (q.1 - q.2))
        q.2 := fun q ↦ by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (q.1 - q.2)).comp q.2 (hsub_y q)
    have harg : HasDerivAt (fun s ↦ -2 * ν * s) (-2 * ν) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * ν)
    have ht : HasDerivAt (fun s ↦ streamlineDecaySol ν s p)
        (-2 * ν * E * Real.sin (p.1 - p.2)) t := by
      simpa [Function.comp_def, streamlineDecaySol_def, E, mul_assoc, mul_comm, mul_left_comm]
        using ((Real.hasDerivAt_exp (-2 * ν * t)).comp t harg).mul_const (Real.sin (p.1 - p.2))
    have hfluxX : HasDerivAt
        (fun x ↦ (testVelocity2D (x, p.2)).1 * streamlineDecaySol ν t (x, p.2)) _ p.1 :=
      (((hdx_c p).fun_mul (hdx_s p)).const_mul E).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [testVelocity2D_def, streamlineDecaySol_def, E]; ring)
    have hfluxY : HasDerivAt
        (fun y ↦ (testVelocity2D (p.1, y)).2 * streamlineDecaySol ν t (p.1, y)) _ p.2 :=
      (((hdy_c p).fun_mul (hdy_s p)).const_mul E).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [testVelocity2D_def, streamlineDecaySol_def, E]; ring)
    have hpxx : partialX (partialX (streamlineDecaySol ν t)) p = -E * Real.sin (p.1 - p.2) := by
      rw [partialX_def]; simp_rw [show ∀ q : ℝ × ℝ, partialX (streamlineDecaySol ν t) q =
        E * Real.cos (q.1 - q.2) from fun q ↦ ((hdx_s q).const_mul E).deriv]
      exact (((hdx_c p).const_mul E).congr_deriv (by ring)).deriv
    have hpyy : partialY (partialY (streamlineDecaySol ν t)) p = -E * Real.sin (p.1 - p.2) := by
      rw [partialY_def]; simp_rw [show ∀ q : ℝ × ℝ, partialY (streamlineDecaySol ν t) q =
        -E * Real.cos (q.1 - q.2) from
          fun q ↦ (((hdy_s q).const_mul E).congr_deriv (by ring)).deriv]
      exact (((hdy_c p).const_mul (-E)).congr_deriv (by ring)).deriv
    rw [ht.deriv, divergence2D_def, partialX_def, partialY_def, hfluxX.deriv, hfluxY.deriv,
      laplacian2D_def, hpxx, hpyy]; ring

end Continuous2D

/-! ### 2. Semi-Discrete 2D Skew-Symmetric Advection and PSD Diffusion -/

section SemiDiscrete2D

/-- Cell-weighted 2D discrete energy `((hx * hy) / 2) * (u ⬝ᵥ u)` with cell area `hx * hy`. -/
noncomputable def discreteEnergy2D {ι : Type*} [Fintype ι] (hx hy : ℝ) (u : ι → ℝ) : ℝ :=
  (hx * hy / 2) * (u ⬝ᵥ u)

theorem discreteEnergy2D_def {ι : Type*} [Fintype ι] (hx hy : ℝ) (u : ι → ℝ) :
    discreteEnergy2D hx hy u = (hx * hy / 2) * (u ⬝ᵥ u) := rfl

/-- Identification of `discreteEnergy2D hx hy` with `discreteEnergy (hx * hy)`. -/
theorem discreteEnergy2D_eq_discreteEnergy {ι : Type*} [Fintype ι] (hx hy : ℝ) (u : ι → ℝ) :
    discreteEnergy2D hx hy u = discreteEnergy (hx * hy) u := rfl

/-- Nonnegativity of `discreteEnergy2D` when `0 ≤ hx * hy`. -/
theorem discreteEnergy2D_nonneg {ι : Type*} [Fintype ι] {hx hy : ℝ} (hxy : 0 ≤ hx * hy)
    (u : ι → ℝ) : 0 ≤ discreteEnergy2D hx hy u := discreteEnergy_nonneg hxy u

/-- Predicate stating that `u : ℝ → ι → ℝ` solves `du/dt = -((D_adv + ν • L_diff) *ᵥ u t)`. -/
def IsAdvectionDiffusionFOMSol {ι : Type*} [Fintype ι] (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ)
    (u : ℝ → ι → ℝ) : Prop := ∀ t : ℝ, HasDerivAt u (-((D_adv + ν • L_diff) *ᵥ u t)) t

theorem isAdvectionDiffusionFOMSol_def {ι : Type*} [Fintype ι] (D_adv L_diff : Matrix ι ι ℝ)
    (ν : ℝ) (u : ℝ → ι → ℝ) : IsAdvectionDiffusionFOMSol D_adv L_diff ν u =
      (∀ t : ℝ, HasDerivAt u (-((D_adv + ν • L_diff) *ᵥ u t)) t) := rfl

@[simp, grind =] theorem isAdvectionDiffusionFOMSol_iff {ι : Type*} [Fintype ι]
    (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (u : ℝ → ι → ℝ) :
    IsAdvectionDiffusionFOMSol D_adv L_diff ν u ↔
      ∀ t : ℝ, HasDerivAt u (-((D_adv + ν • L_diff) *ᵥ u t)) t := Iff.rfl

/-- Closed-form matrix-exponential solution `t ↦ exp(t • -(D_adv + ν • L_diff)) *ᵥ u₀` for the
semi-discrete 2D advection-diffusion FOM `du/dt = -((D_adv + ν • L_diff) *ᵥ u t)`. -/
noncomputable def advectionDiffusionFOMExpSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (u₀ : ι → ℝ) : ℝ → ι → ℝ :=
  matrixExpSol (-(D_adv + ν • L_diff)) u₀

/-- Definitional expansion of `advectionDiffusionFOMExpSol`. -/
theorem advectionDiffusionFOMExpSol_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (u₀ : ι → ℝ) :
    advectionDiffusionFOMExpSol D_adv L_diff ν u₀ =
      matrixExpSol (-(D_adv + ν • L_diff)) u₀ := rfl

/-- Initial value of `advectionDiffusionFOMExpSol` at `t = 0`. -/
@[simp] theorem advectionDiffusionFOMExpSol_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (u₀ : ι → ℝ) :
    advectionDiffusionFOMExpSol D_adv L_diff ν u₀ 0 = u₀ :=
  matrixExpSol_zero (-(D_adv + ν • L_diff)) u₀

/-- Global existence: `advectionDiffusionFOMExpSol D_adv L_diff ν u₀` solves
`IsAdvectionDiffusionFOMSol D_adv L_diff ν` for all `D_adv`, `L_diff`, `ν`, and `u₀`. -/
theorem isAdvectionDiffusionFOMSol_advectionDiffusionFOMExpSol {ι : Type*} [Fintype ι]
    [DecidableEq ι] (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (u₀ : ι → ℝ) :
    IsAdvectionDiffusionFOMSol D_adv L_diff ν
      (advectionDiffusionFOMExpSol D_adv L_diff ν u₀) := by
  intro t
  simpa only [advectionDiffusionFOMExpSol_def, Matrix.neg_mulVec] using
    hasDerivAt_matrixExpSol (-(D_adv + ν • L_diff)) u₀ t

/-- Global uniqueness: every solution `u` of `IsAdvectionDiffusionFOMSol D_adv L_diff ν u` agrees
with `advectionDiffusionFOMExpSol D_adv L_diff ν (u 0)` at all times `t : ℝ`. -/
theorem isAdvectionDiffusionFOMSol_eq_advectionDiffusionFOMExpSol {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D_adv L_diff : Matrix ι ι ℝ} {ν : ℝ} {u : ℝ → ι → ℝ}
    (hsol : IsAdvectionDiffusionFOMSol D_adv L_diff ν u) (t : ℝ) :
    u t = advectionDiffusionFOMExpSol D_adv L_diff ν (u 0) t := by
  have hu : ∀ s : ℝ, HasDerivAt u ((-(D_adv + ν • L_diff)) *ᵥ u s) s := fun s ↦ by
    simpa only [Matrix.neg_mulVec] using hsol s
  exact eq_matrixExpSol_of_hasDerivAt hu t

/-- Global IVP existence and uniqueness for the semi-discrete 2D advection-diffusion FOM. -/
theorem existsUnique_isAdvectionDiffusionFOMSol {ι : Type*} [Fintype ι]
    (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (u₀ : ι → ℝ) :
    ∃! u : ℝ → ι → ℝ, IsAdvectionDiffusionFOMSol D_adv L_diff ν u ∧ u 0 = u₀ := by
  classical
  refine ⟨advectionDiffusionFOMExpSol D_adv L_diff ν u₀,
    ⟨isAdvectionDiffusionFOMSol_advectionDiffusionFOMExpSol D_adv L_diff ν u₀,
      advectionDiffusionFOMExpSol_zero D_adv L_diff ν u₀⟩, ?_⟩
  rintro u ⟨hsol, hu0⟩
  ext t
  rw [isAdvectionDiffusionFOMSol_eq_advectionDiffusionFOMExpSol hsol t, hu0]

/-- Semi-discrete 2D energy dissipation rate: for `D_advᵀ = -D_adv`,
`d/dt ((hx * hy / 2) * (u ⬝ᵥ u)) = -(hx * hy) * ν * (u t ⬝ᵥ (L_diff *ᵥ u t))`. -/
theorem hasDerivAt_discreteEnergy2D_advectionDiffusion {ι : Type*} [Fintype ι]
    {D_adv L_diff : Matrix ι ι ℝ} (hD : D_advᵀ = -D_adv) {hx hy ν t : ℝ} {u : ℝ → ι → ℝ}
    (hu : HasDerivAt u (-((D_adv + ν • L_diff) *ᵥ u t)) t) :
    HasDerivAt (fun s ↦ discreteEnergy2D hx hy (u s))
      (-(hx * hy) * ν * (u t ⬝ᵥ (L_diff *ᵥ u t))) t := by
  have hE := hasDerivAt_discreteEnergy (h := hx * hy) hu
  have hquad : (hx * hy) * (u t ⬝ᵥ (-((D_adv + ν • L_diff) *ᵥ u t))) =
      -(hx * hy) * ν * (u t ⬝ᵥ (L_diff *ᵥ u t)) := by
    rw [dotProduct_neg, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, skewSymm_dotProduct_mulVec_self hD (u t), zero_add]; ring
  simpa only [discreteEnergy2D_eq_discreteEnergy, hquad] using hE

/-- Monotonic semi-discrete energy dissipation `dE_{hx, hy}/dt ≤ 0` when `D_advᵀ = -D_adv`,
`L_diff.PosSemidef`, `0 ≤ ν`, and `0 ≤ hx * hy`. -/
theorem deriv_discreteEnergy2D_advectionDiffusion_nonpos {ι : Type*} [Fintype ι]
    {D_adv L_diff : Matrix ι ι ℝ} (hD : D_advᵀ = -D_adv) (hL : L_diff.PosSemidef)
    {hx hy ν t : ℝ} (hν : 0 ≤ ν) (hxy : 0 ≤ hx * hy) {u : ℝ → ι → ℝ}
    (hu : HasDerivAt u (-((D_adv + ν • L_diff) *ᵥ u t)) t) :
    deriv (fun s ↦ discreteEnergy2D hx hy (u s)) t ≤ 0 := by
  rw [(hasDerivAt_discreteEnergy2D_advectionDiffusion hD hu).deriv]
  have hpsd : 0 ≤ u t ⬝ᵥ (L_diff *ᵥ u t) := by
    simpa only [star_trivial] using hL.dotProduct_mulVec_nonneg (u t)
  linarith [mul_nonneg (mul_nonneg hxy hν) hpsd]

/-- Global `Antitone` discrete energy dissipation along any `IsAdvectionDiffusionFOMSol`. -/
theorem antitone_discreteEnergy2D_advectionDiffusion {ι : Type*} [Fintype ι]
    {D_adv L_diff : Matrix ι ι ℝ} (hD : D_advᵀ = -D_adv) (hL : L_diff.PosSemidef)
    {hx hy ν : ℝ} (hν : 0 ≤ ν) (hxy : 0 ≤ hx * hy) {u : ℝ → ι → ℝ}
    (hsol : IsAdvectionDiffusionFOMSol D_adv L_diff ν u) :
    Antitone (fun t ↦ discreteEnergy2D hx hy (u t)) :=
  antitone_of_deriv_nonpos
    (fun t ↦ (hasDerivAt_discreteEnergy2D_advectionDiffusion hD (hsol t)).differentiableAt)
    (fun t ↦ deriv_discreteEnergy2D_advectionDiffusion_nonpos hD hL hν hxy (hsol t))

/-- Exact semi-discrete energy conservation when `ν = 0`. -/
theorem discreteEnergy2D_advectionDiffusion_conserved_zero_visc {ι : Type*} [Fintype ι]
    {D_adv L_diff : Matrix ι ι ℝ} (hD : D_advᵀ = -D_adv) {hx hy : ℝ} {u : ℝ → ι → ℝ}
    (hsol : IsAdvectionDiffusionFOMSol D_adv L_diff 0 u) (t : ℝ) :
    discreteEnergy2D hx hy (u t) = discreteEnergy2D hx hy (u 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_discreteEnergy2D_advectionDiffusion hD (hsol s)).differentiableAt)
    (fun s ↦ by rw [(hasDerivAt_discreteEnergy2D_advectionDiffusion hD (hsol s)).deriv]; ring) t 0

/-- Discharged monotonic discrete energy dissipation along `advectionDiffusionFOMExpSol`. -/
theorem antitone_discreteEnergy2D_advectionDiffusionFOMExpSol {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D_adv L_diff : Matrix ι ι ℝ} (hD : D_advᵀ = -D_adv) (hL : L_diff.PosSemidef)
    {hx hy ν : ℝ} (hν : 0 ≤ ν) (hxy : 0 ≤ hx * hy) (u₀ : ι → ℝ) :
    Antitone (fun t ↦ discreteEnergy2D hx hy (advectionDiffusionFOMExpSol D_adv L_diff ν u₀ t)) :=
  antitone_discreteEnergy2D_advectionDiffusion hD hL hν hxy
    (isAdvectionDiffusionFOMSol_advectionDiffusionFOMExpSol D_adv L_diff ν u₀)

/-- Discharged zero-viscosity discrete energy conservation along `advectionDiffusionFOMExpSol`. -/
theorem discreteEnergy2D_advectionDiffusionFOMExpSol_conserved_zero_visc {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D_adv L_diff : Matrix ι ι ℝ} (hD : D_advᵀ = -D_adv) (hx hy : ℝ)
    (u₀ : ι → ℝ) (t : ℝ) :
    discreteEnergy2D hx hy (advectionDiffusionFOMExpSol D_adv L_diff 0 u₀ t) =
      discreteEnergy2D hx hy u₀ := by
  have hcons := discreteEnergy2D_advectionDiffusion_conserved_zero_visc hD (hx := hx) (hy := hy)
    (isAdvectionDiffusionFOMSol_advectionDiffusionFOMExpSol D_adv L_diff 0 u₀) t
  rwa [advectionDiffusionFOMExpSol_zero] at hcons

/-- Positive semidefinite discrete diffusion operator `Dᵀ * D` on `ZMod 4` formed from
`centralDiffMatrix 4 1`. -/
noncomputable def witnessLaplacianFour : Matrix (ZMod 4) (ZMod 4) ℝ :=
  (centralDiffMatrix 4 1)ᵀ * centralDiffMatrix 4 1

/-- Definitional expansion of `witnessLaplacianFour`. -/
theorem witnessLaplacianFour_def :
    witnessLaplacianFour = (centralDiffMatrix 4 1)ᵀ * centralDiffMatrix 4 1 := rfl

/-- Unit impulse initial state `e₀` on `ZMod 4` (`1` at index `0`, `0` elsewhere). -/
def witnessInitStateFour (i : ZMod 4) : ℝ := if i = 0 then 1 else 0

/-- Definitional expansion of `witnessInitStateFour`. -/
theorem witnessInitStateFour_def (i : ZMod 4) :
    witnessInitStateFour i = if i = 0 then 1 else 0 := rfl

/-- Positive semidefiniteness of `witnessLaplacianFour = Dᵀ * D`. -/
theorem witnessLaplacianFour_posSemidef : witnessLaplacianFour.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [witnessLaplacianFour_def, Matrix.mul_apply, mul_comm]
  · simp only [star_trivial, witnessLaplacianFour_def]
    have hnorm : x ⬝ᵥ (((centralDiffMatrix 4 1)ᵀ * centralDiffMatrix 4 1) *ᵥ x) =
        (centralDiffMatrix 4 1 *ᵥ x) ⬝ᵥ (centralDiffMatrix 4 1 *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hnorm]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Non-vacuity witness: the matrix-exponential trajectory on `ZMod 4` solves
`IsAdvectionDiffusionFOMSol (centralDiffMatrix 4 1) witnessLaplacianFour ν`. -/
theorem isAdvectionDiffusionFOMSol_witnessFour (ν : ℝ) :
    IsAdvectionDiffusionFOMSol (centralDiffMatrix 4 1) witnessLaplacianFour ν
      (advectionDiffusionFOMExpSol (centralDiffMatrix 4 1) witnessLaplacianFour ν
        witnessInitStateFour) :=
  isAdvectionDiffusionFOMSol_advectionDiffusionFOMExpSol
    (centralDiffMatrix 4 1) witnessLaplacianFour ν witnessInitStateFour

/-- Monotonic discrete energy dissipation for the `ZMod 4` witness trajectory when `0 ≤ ν`. -/
theorem antitone_discreteEnergy2D_witnessFour {ν : ℝ} (hν : 0 ≤ ν) :
    Antitone (fun t ↦ discreteEnergy2D 1 1
      (advectionDiffusionFOMExpSol (centralDiffMatrix 4 1) witnessLaplacianFour ν
        witnessInitStateFour t)) :=
  antitone_discreteEnergy2D_advectionDiffusionFOMExpSol (centralDiffMatrix_transpose 4 1)
    witnessLaplacianFour_posSemidef hν (by norm_num) witnessInitStateFour

/-- Strict initial energy dissipation `dE/dt|_{t=0} = -ν / 2 < 0` on the `ZMod 4` witness for
`0 < ν`. -/
theorem deriv_discreteEnergy2D_witnessFour_neg {ν : ℝ} (hν : 0 < ν) :
    deriv (fun t ↦ discreteEnergy2D 1 1
      (advectionDiffusionFOMExpSol (centralDiffMatrix 4 1) witnessLaplacianFour ν
        witnessInitStateFour t)) 0 < 0 := by
  have hderiv := (hasDerivAt_discreteEnergy2D_advectionDiffusion (hx := 1) (hy := 1)
    (centralDiffMatrix_transpose 4 1) (isAdvectionDiffusionFOMSol_witnessFour ν 0)).deriv
  rw [hderiv, advectionDiffusionFOMExpSol_zero]
  set D := centralDiffMatrix 4 1
  set u₀ := witnessInitStateFour
  have hquad : u₀ ⬝ᵥ (witnessLaplacianFour *ᵥ u₀) = 1 / 2 := by
    have hnorm : u₀ ⬝ᵥ ((Dᵀ * D) *ᵥ u₀) = (D *ᵥ u₀) ⬝ᵥ (D *ᵥ u₀) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [witnessLaplacianFour_def, hnorm]
    have h0 : (D *ᵥ u₀) (0 : ZMod 4) = 0 := by
      rw [centralDiffMatrix_mulVec]
      have h10 : ((0 : ZMod 4) + 1) ≠ 0 := by decide
      have h30 : ((0 : ZMod 4) - 1) ≠ 0 := by decide
      simp only [u₀, witnessInitStateFour_def, h10, h30, ↓reduceIte]; norm_num
    have h1 : (D *ᵥ u₀) (1 : ZMod 4) = -1 / 2 := by
      rw [centralDiffMatrix_mulVec]
      have h20 : ((1 : ZMod 4) + 1) ≠ 0 := by decide
      have h00 : ((1 : ZMod 4) - 1) = 0 := by decide
      simp only [u₀, witnessInitStateFour_def, h20, h00, ↓reduceIte]; norm_num
    have h2 : (D *ᵥ u₀) (2 : ZMod 4) = 0 := by
      rw [centralDiffMatrix_mulVec]
      have h30 : ((2 : ZMod 4) + 1) ≠ 0 := by decide
      have h10 : ((2 : ZMod 4) - 1) ≠ 0 := by decide
      simp only [u₀, witnessInitStateFour_def, h30, h10, ↓reduceIte]; norm_num
    have h3 : (D *ᵥ u₀) (3 : ZMod 4) = 1 / 2 := by
      rw [centralDiffMatrix_mulVec]
      have h40 : ((3 : ZMod 4) + 1) = 0 := by decide
      have h20 : ((3 : ZMod 4) - 1) ≠ 0 := by decide
      simp only [u₀, witnessInitStateFour_def, h40, h20, ↓reduceIte]; norm_num
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    have hm0 : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4)) := by decide
    have hm1 : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4)) := by decide
    have hm2 : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4)) := by decide
    calc (D *ᵥ u₀) ⬝ᵥ (D *ᵥ u₀)
        = ∑ i ∈ ({0, 1, 2, 3} : Finset (ZMod 4)), (D *ᵥ u₀) i * (D *ᵥ u₀) i := by
            rw [← huniv]; rfl
      _ = (D *ᵥ u₀) 0 * (D *ᵥ u₀) 0 + ((D *ᵥ u₀) 1 * (D *ᵥ u₀) 1 +
            ((D *ᵥ u₀) 2 * (D *ᵥ u₀) 2 + (D *ᵥ u₀) 3 * (D *ᵥ u₀) 3)) := by
            rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
              Finset.sum_singleton]
      _ = 1 / 2 := by rw [h0, h1, h2, h3]; norm_num
  rw [hquad]
  linarith

end SemiDiscrete2D

/-! ### 3. 2D Smooth Bump Kernel and Tensor-Product Partition of Unity -/

section BumpKernel2D

/-- Unnormalized smooth bump function `ψ̃(x) := expNegInvGlue (1 - |x|)` supported on `(-1, 1)`. -/
noncomputable def rawBump (x : ℝ) : ℝ := expNegInvGlue (1 - |x|)

theorem rawBump_def (x : ℝ) : rawBump x = expNegInvGlue (1 - |x|) := rfl

/-- Piecewise exponential formula `ψ̃(x) = exp(-1 / (1 - |x|))` for `|x| < 1` and `0` otherwise. -/
theorem rawBump_eq_ite (x : ℝ) :
    rawBump x = if |x| < 1 then Real.exp (-1 / (1 - |x|)) else 0 := by
  rw [rawBump_def, expNegInvGlue]
  by_cases hx : |x| < 1
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (sub_pos.mpr hx))),
      ite_eq_left_iff.mpr (fun h ↦ absurd hx h), neg_div, one_div]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (sub_nonpos.mpr (not_lt.mp hx)) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]

/-- Nonnegativity of `rawBump`. -/
theorem rawBump_nonneg (x : ℝ) : 0 ≤ rawBump x := expNegInvGlue.nonneg _

/-- Strict positivity of `rawBump x` for `|x| < 1`. -/
theorem rawBump_pos_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : 0 < rawBump x :=
  expNegInvGlue.pos_of_pos (sub_pos.mpr hx)

/-- Vanishing of `rawBump x` for `1 ≤ |x|`. -/
theorem rawBump_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : rawBump x = 0 :=
  expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx)

/-- Even symmetry `rawBump (-x) = rawBump x`. -/
theorem rawBump_neg (x : ℝ) : rawBump (-x) = rawBump x := by simp only [rawBump_def, abs_neg]

/-- Smoothness (`C^∞`) of `rawBump` on `(0, ∞)` (including across `x = 1`). -/
theorem contDiffOn_rawBump_Ioi : ContDiffOn ℝ (⊤ : ℕ∞) rawBump (Set.Ioi 0) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ expNegInvGlue (1 - x)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  exact hs.contDiffOn.congr fun _ hx ↦ by rw [rawBump_def, abs_of_pos hx]

/-- Normalized bump `ψ(x) := ψ̃(x) / (ψ̃(x) + ψ̃(1 - |x|))` for `|x| < 1`, and `0` elsewhere. -/
noncomputable def normalizedBump (x : ℝ) : ℝ :=
  if |x| < 1 then rawBump x / (rawBump x + rawBump (1 - |x|)) else 0

theorem normalizedBump_def (x : ℝ) :
    normalizedBump x = if |x| < 1 then rawBump x / (rawBump x + rawBump (1 - |x|)) else 0 := rfl

/-- Exact identity `normalizedBump x = Real.smoothTransition (1 - |x|)` for all `x : ℝ`. -/
theorem normalizedBump_eq_smoothTransition (x : ℝ) :
    normalizedBump x = Real.smoothTransition (1 - |x|) := by
  rw [normalizedBump_def]
  by_cases hx : |x| < 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), Real.smoothTransition, rawBump_def, rawBump_def,
      abs_of_pos (sub_pos.mpr hx)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (not_lt.mp hx))]

/-- Nonnegativity of `normalizedBump`. -/
theorem normalizedBump_nonneg (x : ℝ) : 0 ≤ normalizedBump x := by
  rw [normalizedBump_eq_smoothTransition]; exact Real.smoothTransition.nonneg _

/-- Upper bound `normalizedBump x ≤ 1`. -/
theorem normalizedBump_le_one (x : ℝ) : normalizedBump x ≤ 1 := by
  rw [normalizedBump_eq_smoothTransition]; exact Real.smoothTransition.le_one _

/-- Even symmetry `normalizedBump (-x) = normalizedBump x`. -/
theorem normalizedBump_neg (x : ℝ) : normalizedBump (-x) = normalizedBump x := by
  simp only [normalizedBump_eq_smoothTransition, abs_neg]

/-- Vanishing of `normalizedBump x` outside `(-1, 1)`. -/
theorem normalizedBump_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : normalizedBump x = 0 := by
  rw [normalizedBump_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx))]

/-- Peak value `normalizedBump 0 = 1`. -/
@[simp] theorem normalizedBump_zero : normalizedBump 0 = 1 := by
  simp [normalizedBump_eq_smoothTransition]

/-- Boundary value `normalizedBump 1 = 0`. -/
@[simp] theorem normalizedBump_one : normalizedBump 1 = 0 :=
  normalizedBump_eq_zero_of_one_le_abs (by simp)

/-- Overlapping 1D partition of unity:
`normalizedBump x + normalizedBump (1 - x) = 1` on `[0, 1]`. -/
theorem normalizedBump_add_sub_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    normalizedBump x + normalizedBump (1 - x) = 1 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp
    · have habs1 : |x| = x := abs_of_pos hx0
      have habs2 : |1 - x| = 1 - x := abs_of_pos (sub_pos.mpr hx1)
      have hlt1 : |x| < 1 := by rwa [habs1]
      have hlt2 : |1 - x| < 1 := by rw [habs2]; linarith
      rw [normalizedBump_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h),
        normalizedBump_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt2 h), habs1, habs2, sub_sub_self]
      have hden := add_pos (rawBump_pos_of_abs_lt_one hlt1) (rawBump_pos_of_abs_lt_one hlt2)
      rw [add_comm (rawBump (1 - x)) (rawBump x), ← add_div, div_self hden.ne']

/-- Periodic 1D overlapping bump kernel on `[0, L)` divided into `I` subdomains of step `L / I`. -/
noncomputable def lopodBumpKernel1D (I : ℕ) (L : ℝ) (i : ZMod I) (x : ℝ) : ℝ :=
  let Δ := L / (I : ℝ)
  normalizedBump (Int.fract ((x / Δ - (i.val : ℝ)) / (I : ℝ)) * (I : ℝ) - 1)

theorem lopodBumpKernel1D_def (I : ℕ) (L : ℝ) (i : ZMod I) (x : ℝ) :
    lopodBumpKernel1D I L i x =
      let Δ := L / (I : ℝ)
      normalizedBump (Int.fract ((x / Δ - (i.val : ℝ)) / (I : ℝ)) * (I : ℝ) - 1) := rfl

/-- Nonnegativity of `lopodBumpKernel1D`. -/
theorem lopodBumpKernel1D_nonneg (I : ℕ) (L : ℝ) (i : ZMod I) (x : ℝ) :
    0 ≤ lopodBumpKernel1D I L i x := normalizedBump_nonneg _

/-- Upper bound `lopodBumpKernel1D I L i x ≤ 1`. -/
theorem lopodBumpKernel1D_le_one (I : ℕ) (L : ℝ) (i : ZMod I) (x : ℝ) :
    lopodBumpKernel1D I L i x ≤ 1 := normalizedBump_le_one _

/-- Periodicity of `lopodBumpKernel1D` with period `L`. -/
theorem lopodBumpKernel1D_add_period {I : ℕ} (hI : 0 < I) {L : ℝ} (hL : L ≠ 0)
    (i : ZMod I) (x : ℝ) : lopodBumpKernel1D I L i (x + L) = lopodBumpKernel1D I L i x := by
  have hI0 : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.ne'
  simp only [lopodBumpKernel1D_def]
  rw [show ((x + L) / (L / (I : ℝ)) - (i.val : ℝ)) / (I : ℝ) =
    (x / (L / (I : ℝ)) - (i.val : ℝ)) / (I : ℝ) + (1 : ℤ) by field_simp [hI0, hL]; ring,
    Int.fract_add_intCast]

/-- Exact 1D partition of unity for the periodic bump kernel (`2 ≤ I`, `0 < L`). -/
theorem sum_lopodBumpKernel1D_eq_one {I : ℕ} [NeZero I] (hI : 2 ≤ I) {L : ℝ} (hL : 0 < L)
    (x : ℝ) : ∑ i : ZMod I, lopodBumpKernel1D I L i x = 1 := by
  have hIpos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr (NeZero.pos I)
  set Δ : ℝ := L / (I : ℝ); have hΔ : 0 < Δ := div_pos hL hIpos
  set m_per : ℤ := ⌊x / L⌋; set x₀ : ℝ := Int.fract (x / L) * L
  have hx_decomp : x = x₀ + (m_per : ℝ) * L := by
    calc x = (x / L) * L := (div_mul_cancel₀ x hL.ne').symm
      _ = ((m_per : ℝ) + Int.fract (x / L)) * L := by rw [Int.floor_add_fract (x / L)]
      _ = x₀ + (m_per : ℝ) * L := by ring
  set z : ℝ := x₀ / Δ
  have hz0 : 0 ≤ z := div_nonneg (mul_nonneg (Int.fract_nonneg _) hL.le) hΔ.le
  have hzI : z < (I : ℝ) := by
    rw [div_lt_iff₀ hΔ]
    linarith [(mul_lt_iff_lt_one_left hL).mpr (Int.fract_lt_one (x / L)),
      mul_div_cancel₀ L hIpos.ne']
  set k : ℤ := ⌊z⌋; set s₀ : ℝ := Int.fract z
  have hs0 : 0 ≤ s₀ := Int.fract_nonneg z; have hs1 : s₀ < 1 := Int.fract_lt_one z
  have hz_eq : z = (k : ℝ) + s₀ := (Int.floor_add_fract z).symm
  rw [← Equiv.sum_comp (Equiv.subLeft (k : ZMod I))]
  have hterm : ∀ d : ZMod I, lopodBumpKernel1D I L ((k : ZMod I) - d) x =
      normalizedBump ((d.val : ℝ) + s₀ - 1) := fun d ↦ by
    set i : ZMod I := (k : ZMod I) - d
    obtain ⟨m, hm⟩ : (I : ℤ) ∣ (k - (i.val : ℤ) - (d.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; dsimp only [i]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    have hmR : (k : ℝ) - (i.val : ℝ) = (d.val : ℝ) + (I : ℝ) * (m : ℝ) := by
      exact_mod_cast (show k - (i.val : ℤ) = (d.val : ℤ) + (I : ℤ) * m by linarith)
    have hds_lt : (d.val : ℝ) + s₀ < (I : ℝ) := by
      linarith [show (d.val : ℝ) + 1 ≤ (I : ℝ) by exact_mod_cast Nat.succ_le_of_lt d.val_lt]
    have hxΔ : x / Δ = (k : ℝ) + s₀ + (m_per : ℝ) * (I : ℝ) := by
      rw [hx_decomp, add_div, ← hz_eq]; congr 1; simp only [Δ]; field_simp [hL.ne', hIpos.ne']
    rw [lopodBumpKernel1D_def]; dsimp only
    rw [show (x / Δ - (i.val : ℝ)) / (I : ℝ) = ((d.val : ℝ) + s₀) / (I : ℝ) +
      ((m + m_per : ℤ) : ℝ) by
        rw [hxΔ, Int.cast_add]; field_simp [hIpos.ne']; linarith [hmR],
      Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hIpos).mpr hds_lt⟩,
      div_mul_cancel₀ _ hIpos.ne']
  simp_rw [Equiv.subLeft_apply, hterm]
  have h1val : (1 : ZMod I).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (n := I) (a := 1) (by omega)
  have h01 : (0 : ZMod I) ≠ (1 : ZMod I) := fun h ↦ by
    have hv := congrArg ZMod.val h; rw [ZMod.val_zero, h1val] at hv; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod I)),
    ← Finset.add_sum_erase (Finset.univ.erase 0) _ (Finset.mem_erase.mpr ⟨h01.symm, mem_univ 1⟩)]
  have hrest : ∑ d ∈ (Finset.univ.erase (0 : ZMod I)).erase 1,
      normalizedBump ((d.val : ℝ) + s₀ - 1) = 0 := Finset.sum_eq_zero fun d hd ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hd
    have hd0 : d.val ≠ 0 := fun h ↦ hd.2.1 ((ZMod.val_eq_zero d).mp h)
    have hd1 : d.val ≠ 1 := fun h ↦ hd.1 (ZMod.val_injective I (h.trans h1val.symm))
    have hd2 : (2 : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast (show 2 ≤ d.val by omega)
    exact normalizedBump_eq_zero_of_one_le_abs
      (le_trans (by linarith : (1 : ℝ) ≤ (d.val : ℝ) + s₀ - 1) (le_abs_self _))
  rw [hrest, add_zero, ZMod.val_zero, h1val, Nat.cast_zero, Nat.cast_one, zero_add,
    add_sub_cancel_left, show s₀ - 1 = -(1 - s₀) by ring, normalizedBump_neg, add_comm]
  exact normalizedBump_add_sub_one ⟨hs0, hs1.le⟩

/-- Post-processing coefficient recovery (`lopodPostProcessCoeff`) for `lopodBumpKernel1D`. -/
theorem sum_lopodPostProcessCoeff_bump_eq {I : ℕ} [NeZero I] (hI : 2 ≤ I) {L : ℝ} (hL : 0 < L)
    (χ u : ℝ → ℝ) (hint : ∀ i : ZMod I,
      IntervalIntegrable (fun x ↦ χ x * (lopodBumpKernel1D I L i x * u x)) volume 0 L) :
    ∑ i : ZMod I, lopodPostProcessCoeff L χ (lopodBumpKernel1D I L i) u =
      (∫ x in (0 : ℝ)..L, χ x * u x) / ∫ x in (0 : ℝ)..L, χ x * χ x := by
  simp only [lopodPostProcessCoeff_def, ← Finset.sum_div]
  rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hint i)]; congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_lopodBumpKernel1D_eq_one hI hL x, one_mul]

/-- Two-dimensional tensor-product LO-POD bump kernel on `[0, L_x) × [0, L_y)`. -/
noncomputable def lopodKernel2D (I_x I_y : ℕ) (L_x L_y : ℝ) (i : ZMod I_x × ZMod I_y)
    (p : ℝ × ℝ) : ℝ := lopodBumpKernel1D I_x L_x i.1 p.1 * lopodBumpKernel1D I_y L_y i.2 p.2

theorem lopodKernel2D_def (I_x I_y : ℕ) (L_x L_y : ℝ) (i : ZMod I_x × ZMod I_y) (p : ℝ × ℝ) :
    lopodKernel2D I_x I_y L_x L_y i p =
      lopodBumpKernel1D I_x L_x i.1 p.1 * lopodBumpKernel1D I_y L_y i.2 p.2 := rfl

/-- Nonnegativity of `lopodKernel2D`. -/
theorem lopodKernel2D_nonneg (I_x I_y : ℕ) (L_x L_y : ℝ) (i : ZMod I_x × ZMod I_y)
    (p : ℝ × ℝ) : 0 ≤ lopodKernel2D I_x I_y L_x L_y i p :=
  mul_nonneg (lopodBumpKernel1D_nonneg _ _ _ _) (lopodBumpKernel1D_nonneg _ _ _ _)

/-- Upper bound `lopodKernel2D I_x I_y L_x L_y i p ≤ 1`. -/
theorem lopodKernel2D_le_one (I_x I_y : ℕ) (L_x L_y : ℝ) (i : ZMod I_x × ZMod I_y)
    (p : ℝ × ℝ) : lopodKernel2D I_x I_y L_x L_y i p ≤ 1 := by
  rw [lopodKernel2D_def]
  nlinarith [lopodBumpKernel1D_nonneg I_x L_x i.1 p.1, lopodBumpKernel1D_le_one I_x L_x i.1 p.1,
    lopodBumpKernel1D_nonneg I_y L_y i.2 p.2, lopodBumpKernel1D_le_one I_y L_y i.2 p.2]

/-- Horizontal periodicity of `lopodKernel2D` with period `L_x`. -/
theorem lopodKernel2D_add_period_x {I_x : ℕ} (hIx : 0 < I_x) (I_y : ℕ) {L_x : ℝ} (hLx : L_x ≠ 0)
    (L_y : ℝ) (i : ZMod I_x × ZMod I_y) (p : ℝ × ℝ) :
    lopodKernel2D I_x I_y L_x L_y i (p.1 + L_x, p.2) = lopodKernel2D I_x I_y L_x L_y i p := by
  simp only [lopodKernel2D_def, lopodBumpKernel1D_add_period hIx hLx]

/-- Vertical periodicity of `lopodKernel2D` with period `L_y`. -/
theorem lopodKernel2D_add_period_y (I_x : ℕ) {I_y : ℕ} (hIy : 0 < I_y) (L_x : ℝ)
    {L_y : ℝ} (hLy : L_y ≠ 0) (i : ZMod I_x × ZMod I_y) (p : ℝ × ℝ) :
    lopodKernel2D I_x I_y L_x L_y i (p.1, p.2 + L_y) = lopodKernel2D I_x I_y L_x L_y i p := by
  simp only [lopodKernel2D_def, lopodBumpKernel1D_add_period hIy hLy]

/-- Exact 2D tensor-product partition of unity over `ZMod I_x × ZMod I_y`
(`2 ≤ I_x`, `2 ≤ I_y`, `0 < L_x`, `0 < L_y`). -/
theorem sum_lopodKernel2D_eq_one {I_x I_y : ℕ} [NeZero I_x] [NeZero I_y]
    (hIx : 2 ≤ I_x) (hIy : 2 ≤ I_y) {L_x L_y : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y)
    (p : ℝ × ℝ) : ∑ i : ZMod I_x × ZMod I_y, lopodKernel2D I_x I_y L_x L_y i p = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [lopodKernel2D_def, ← Finset.mul_sum, sum_lopodBumpKernel1D_eq_one hIy hLy p.2,
    mul_one, sum_lopodBumpKernel1D_eq_one hIx hLx p.1]

end BumpKernel2D

end Papers.arxiv_2409_08793
