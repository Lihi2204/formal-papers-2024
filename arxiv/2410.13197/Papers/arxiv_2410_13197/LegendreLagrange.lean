module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Kaptsov, "Representation of Linear
   Waves in Inhomogeneous Media", arXiv:2410.13197 (v1), https://arxiv.org/abs/2410.13197v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13197/README.md.
-/

public import Papers.arxiv_2410_13197.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Legendre Transformation and the Lagrange Gas Dynamics Equation

Formalization of the first half of Section 4 of O. V. Kaptsov, *Representation of Linear Waves
in Inhomogeneous Media* (`arXiv:2410.13197v1`, lines 298–328): the classical two-dimensional
Legendre transformation, Hessian determinant inversion via the inverse function theorem,
automatic $C^2$ regularity and involutivity, bidirectional equivalence between quasilinear
second-order PDEs and their Legendre-dual linear equations, and the equivalence between the
nonlinear Lagrange equation of one-dimensional isentropic gas dynamics and the
linear inhomogeneous wave equation.

## Main declarations

* `Papers.arxiv_2410_13197.legendreGradMap`,
  `Papers.arxiv_2410_13197.hessianDet2D`,
  `Papers.arxiv_2410_13197.legendreTransform`: gradient map $(x, y) \mapsto (u_x, u_y)$,
  two-dimensional Hessian determinant $u_{xx} u_{yy} - u_{xy}^2$, and Legendre transform
  $v(\xi, \eta) = \xi x + \eta y - u(x, y)$.
* `Papers.arxiv_2410_13197.IsQuasilinearSecondOrderSolOn`,
  `Papers.arxiv_2410_13197.IsLegendreDualLinearSolOn`,
  `Papers.arxiv_2410_13197.IsLagrangeGasSolutionOn`: local $C^2$ solution predicates for the
  quasilinear PDE, its Legendre-dual linear PDE, and the Lagrange gas equation.
* `Papers.arxiv_2410_13197.exists_localInverse_legendreGradMap`,
  `Papers.arxiv_2410_13197.contDiffOn_inverse_of_legendreGradMap`: inverse function theorem
  for `legendreGradMap` when `hessianDet2D ≠ 0`.
* `Papers.arxiv_2410_13197.timeDeriv_legendreTransform`,
  `Papers.arxiv_2410_13197.spaceDeriv_legendreTransform`,
  `Papers.arxiv_2410_13197.contDiffOn_legendreTransform`,
  `Papers.arxiv_2410_13197.timeDeriv2_legendreTransform`,
  `Papers.arxiv_2410_13197.mixedDerivTX_legendreTransform`,
  `Papers.arxiv_2410_13197.spaceDeriv2_legendreTransform`,
  `Papers.arxiv_2410_13197.legendreTransform_involutive`: first derivatives, automatic $C^2$
  regularity, second-derivative inversion formulas, and involutivity of the Legendre transform.
* `Papers.arxiv_2410_13197.legendreTransform_pde_iff`,
  `Papers.arxiv_2410_13197.not_legendre_printed_u_coords`: bidirectional PDE equivalence and
  counterexample to the printed mixed-variable formula on line 307.
* `Papers.arxiv_2410_13197.lagrangeGas_legendre_iff_oneDimWave`,
  `Papers.arxiv_2410_13197.lagrangeGas_euler_nonvacuous`: equivalence between `\label{Lag}` and
  `\label{LinLag}` with $K = 1/N$, and a local non-vacuous nonlinear Lagrange solution obtained
  via the dual Euler wave solution $u_{tt} = \xi^4 u_{\xi\xi}$.

## Source correspondence

* `main.tex`, Section 4, lines 298–328 (`arXiv:2410.13197v1`).

## Formalization Notes

* Line 307 prints $a(\xi, \eta) v_{\eta\eta} - b(\xi, \eta) u_{\xi\eta} +
  c(\xi, \eta) u_{\xi\xi} = 0$, substituting $u$ for $v$ in the last two terms
  (`not_legendre_printed_u_coords`; repaired in `IsLegendreDualLinearSolOn` and
  `legendreTransform_pde_iff`).
-/

public section

namespace Papers.arxiv_2410_13197

open Set

/-! ### 1. Core Legendre Transformation Definitions and Solution Predicates -/

section CoreDefs

/-- Two-dimensional gradient map $(x, y) \mapsto (u_x(x, y), u_y(x, y))$ associated with a
scalar function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def legendreGradMap (u : ℝ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (timeDeriv u q.1 q.2, spaceDeriv u q.1 q.2)

lemma legendreGradMap_def (u : ℝ → ℝ → ℝ) :
    legendreGradMap u = fun q ↦ (timeDeriv u q.1 q.2, spaceDeriv u q.1 q.2) := by
  rfl

@[simp]
theorem legendreGradMap_apply (u : ℝ → ℝ → ℝ) (q : ℝ × ℝ) :
    legendreGradMap u q = (timeDeriv u q.1 q.2, spaceDeriv u q.1 q.2) := by
  rfl

/-- Two-dimensional Hessian determinant $u_{xx}(x, y) u_{yy}(x, y) - u_{xy}(x, y)^2$. -/
noncomputable def hessianDet2D (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  timeDeriv2 u x y * spaceDeriv2 u x y - mixedDerivTX u x y ^ 2

lemma hessianDet2D_def (u : ℝ → ℝ → ℝ) :
    hessianDet2D u = fun x y ↦ timeDeriv2 u x y * spaceDeriv2 u x y - mixedDerivTX u x y ^ 2 := by
  rfl

@[simp]
theorem hessianDet2D_apply (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    hessianDet2D u x y = timeDeriv2 u x y * spaceDeriv2 u x y - mixedDerivTX u x y ^ 2 := by
  rfl

/-- Classical 2D Legendre transform $v(\xi, \eta) = \xi x(\xi, \eta) + \eta y(\xi, \eta) -
u(x(\xi, \eta), y(\xi, \eta))$ with respect to an inverse map $\Psi(\xi, \eta) = (x, y)$. -/
def legendreTransform (u : ℝ → ℝ → ℝ) (Ψ : ℝ × ℝ → ℝ × ℝ) (ξ η : ℝ) : ℝ :=
  ξ * (Ψ (ξ, η)).1 + η * (Ψ (ξ, η)).2 - u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2

lemma legendreTransform_def (u : ℝ → ℝ → ℝ) (Ψ : ℝ × ℝ → ℝ × ℝ) :
    legendreTransform u Ψ =
      fun ξ η ↦ ξ * (Ψ (ξ, η)).1 + η * (Ψ (ξ, η)).2 - u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 := by
  rfl

@[simp]
theorem legendreTransform_apply (u : ℝ → ℝ → ℝ) (Ψ : ℝ × ℝ → ℝ × ℝ) (ξ η : ℝ) :
    legendreTransform u Ψ ξ η =
      ξ * (Ψ (ξ, η)).1 + η * (Ψ (ξ, η)).2 - u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 := by
  rfl

/-- Local $C^2$ solution predicate for the quasilinear second-order PDE
$a(u_x, u_y) u_{xx} + b(u_x, u_y) u_{xy} + c(u_x, u_y) u_{yy} = 0$ on $\Omega$. -/
def IsQuasilinearSecondOrderSolOn (a b c u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) Ω ∧
    ∀ q ∈ Ω,
      a (timeDeriv u q.1 q.2) (spaceDeriv u q.1 q.2) * timeDeriv2 u q.1 q.2 +
        b (timeDeriv u q.1 q.2) (spaceDeriv u q.1 q.2) * mixedDerivTX u q.1 q.2 +
        c (timeDeriv u q.1 q.2) (spaceDeriv u q.1 q.2) * spaceDeriv2 u q.1 q.2 = 0

lemma isQuasilinearSecondOrderSolOn_def (a b c u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsQuasilinearSecondOrderSolOn a b c u Ω =
      (ContDiffOn ℝ 2 (Function.uncurry u) Ω ∧
        ∀ q ∈ Ω,
          a (timeDeriv u q.1 q.2) (spaceDeriv u q.1 q.2) * timeDeriv2 u q.1 q.2 +
            b (timeDeriv u q.1 q.2) (spaceDeriv u q.1 q.2) * mixedDerivTX u q.1 q.2 +
            c (timeDeriv u q.1 q.2) (spaceDeriv u q.1 q.2) * spaceDeriv2 u q.1 q.2 = 0) := by
  rfl

@[simp]
theorem isQuasilinearSecondOrderSolOn_iff {a b c u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsQuasilinearSecondOrderSolOn a b c u Ω ↔
      ContDiffOn ℝ 2 (Function.uncurry u) Ω ∧
        ∀ q ∈ Ω,
          a (timeDeriv u q.1 q.2) (spaceDeriv u q.1 q.2) * timeDeriv2 u q.1 q.2 +
            b (timeDeriv u q.1 q.2) (spaceDeriv u q.1 q.2) * mixedDerivTX u q.1 q.2 +
            c (timeDeriv u q.1 q.2) (spaceDeriv u q.1 q.2) * spaceDeriv2 u q.1 q.2 = 0 := by
  rfl

/-- Local $C^2$ solution predicate for the Legendre-dual linear PDE
$a(\xi, \eta) v_{\eta\eta} - b(\xi, \eta) v_{\xi\eta} + c(\xi, \eta) v_{\xi\xi} = 0$ on
$\Omega'$. -/
def IsLegendreDualLinearSolOn (a b c v : ℝ → ℝ → ℝ) (Ω' : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry v) Ω' ∧
    ∀ p ∈ Ω',
      a p.1 p.2 * spaceDeriv2 v p.1 p.2 - b p.1 p.2 * mixedDerivTX v p.1 p.2 +
        c p.1 p.2 * timeDeriv2 v p.1 p.2 = 0

lemma isLegendreDualLinearSolOn_def (a b c v : ℝ → ℝ → ℝ) (Ω' : Set (ℝ × ℝ)) :
    IsLegendreDualLinearSolOn a b c v Ω' =
      (ContDiffOn ℝ 2 (Function.uncurry v) Ω' ∧
        ∀ p ∈ Ω',
          a p.1 p.2 * spaceDeriv2 v p.1 p.2 - b p.1 p.2 * mixedDerivTX v p.1 p.2 +
            c p.1 p.2 * timeDeriv2 v p.1 p.2 = 0) := by
  rfl

@[simp]
theorem isLegendreDualLinearSolOn_iff {a b c v : ℝ → ℝ → ℝ} {Ω' : Set (ℝ × ℝ)} :
    IsLegendreDualLinearSolOn a b c v Ω' ↔
      ContDiffOn ℝ 2 (Function.uncurry v) Ω' ∧
        ∀ p ∈ Ω',
          a p.1 p.2 * spaceDeriv2 v p.1 p.2 - b p.1 p.2 * mixedDerivTX v p.1 p.2 +
            c p.1 p.2 * timeDeriv2 v p.1 p.2 = 0 := by
  rfl

/-- Local $C^2$ solution predicate for the nonlinear Lagrange equation of one-dimensional
isentropic gas dynamics $x_{tt} = N(x_h)^2 x_{hh}$. -/
def IsLagrangeGasSolutionOn (N : ℝ → ℝ) (xFn : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry xFn) Ω ∧
    ∀ q ∈ Ω, timeDeriv2 xFn q.1 q.2 = N (spaceDeriv xFn q.1 q.2) ^ 2 * spaceDeriv2 xFn q.1 q.2

lemma isLagrangeGasSolutionOn_def (N : ℝ → ℝ) (xFn : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsLagrangeGasSolutionOn N xFn Ω =
      (ContDiffOn ℝ 2 (Function.uncurry xFn) Ω ∧
        ∀ q ∈ Ω,
          timeDeriv2 xFn q.1 q.2 = N (spaceDeriv xFn q.1 q.2) ^ 2 * spaceDeriv2 xFn q.1 q.2) := by
  rfl

@[simp]
theorem isLagrangeGasSolutionOn_iff {N : ℝ → ℝ} {xFn : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsLagrangeGasSolutionOn N xFn Ω ↔
      ContDiffOn ℝ 2 (Function.uncurry xFn) Ω ∧
        ∀ q ∈ Ω,
          timeDeriv2 xFn q.1 q.2 = N (spaceDeriv xFn q.1 q.2) ^ 2 * spaceDeriv2 xFn q.1 q.2 := by
  rfl

end CoreDefs

/-! ### 2. Derivative of the Gradient Map and IFT Local Inverse -/

section GradientIFT

private lemma eventually_contDiffAt2 {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q) :
    ∀ᶠ r in nhds q, ContDiffAt ℝ 2 f r :=
  hf.eventually (by simp)

private lemma eventually_diffAt_of_contDiffAt2 {u : ℝ → ℝ → ℝ} {q : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) q) :
    ∀ᶠ r in nhds q, DifferentiableAt ℝ (Function.uncurry u) r :=
  (eventually_contDiffAt2 hu).mono fun _ hr ↦ hr.differentiableAt (by norm_num)

private lemma legendreGradMap_eventuallyEq_fderiv {u : ℝ → ℝ → ℝ} {q : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) q) :
    legendreGradMap u =ᶠ[nhds q]
      fun r ↦ (fderiv ℝ (Function.uncurry u) r (1, 0),
        fderiv ℝ (Function.uncurry u) r (0, 1)) := by
  filter_upwards [eventually_diffAt_of_contDiffAt2 hu] with r hr
  rw [legendreGradMap_apply, timeDeriv_eq_fderiv_uncurry hr, spaceDeriv_eq_fderiv_uncurry hr]

/-- If `Function.uncurry u` is $C^2$ at $q$, then `legendreGradMap u` is $C^1$ at $q$. -/
theorem contDiffAt_legendreGradMap {u : ℝ → ℝ → ℝ} {q : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) q) :
    ContDiffAt ℝ 1 (legendreGradMap u) q := by
  have hf : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry u)) q := hu.fderiv_right (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fun r ↦ fderiv ℝ (Function.uncurry u) r (1, 0)) q :=
    hf.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ 1 (fun r ↦ fderiv ℝ (Function.uncurry u) r (0, 1)) q :=
    hf.clm_apply contDiffAt_const
  exact (h1.prodMk h2).congr_of_eventuallyEq (legendreGradMap_eventuallyEq_fderiv hu)

private lemma snd_fderiv_basis {u : ℝ → ℝ → ℝ} {x y : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, y)) :
    fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, y) (1, 0) (1, 0) = timeDeriv2 u x y ∧
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, y) (0, 1) (1, 0) = mixedDerivTX u x y ∧
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, y) (1, 0) (0, 1) = mixedDerivTX u x y ∧
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, y) (0, 1) (0, 1) = spaceDeriv2 u x y := by
  set U := Function.uncurry u
  have hf : ContDiffAt ℝ 1 (fderiv ℝ U) (x, y) := hu.fderiv_right (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ U) (x, y) := hf.differentiableAt (by norm_num)
  have hnhd := eventually_diffAt_of_contDiffAt2 hu
  let ev10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  let ev01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
  have hslice1 : HasDerivAt (fun τ : ℝ ↦ (τ, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hslice2 : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hd11 : HasDerivAt (fun τ ↦ fderiv ℝ U (τ, y) (1, 0))
      (fderiv ℝ (fderiv ℝ U) (x, y) (1, 0) (1, 0)) x :=
    ev10.hasFDerivAt.comp_hasDerivAt x (hdf.hasFDerivAt.comp_hasDerivAt x hslice1)
  have heq11 : (fun τ ↦ timeDeriv u τ y) =ᶠ[nhds x] fun τ ↦ fderiv ℝ U (τ, y) (1, 0) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (τ, y)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually hnhd] with τ hτ
    exact timeDeriv_eq_fderiv_uncurry hτ
  have h11 : fderiv ℝ (fderiv ℝ U) (x, y) (1, 0) (1, 0) = timeDeriv2 u x y := by
    have hd11' := hd11.congr_of_eventuallyEq heq11
    rw [← hd11'.deriv, timeDeriv2_apply]
    simp [timeDeriv_apply]
  have hd22 : HasDerivAt (fun s ↦ fderiv ℝ U (x, s) (0, 1))
      (fderiv ℝ (fderiv ℝ U) (x, y) (0, 1) (0, 1)) y :=
    ev01.hasFDerivAt.comp_hasDerivAt y (hdf.hasFDerivAt.comp_hasDerivAt y hslice2)
  have heq22 : (fun s ↦ spaceDeriv u x s) =ᶠ[nhds y] fun s ↦ fderiv ℝ U (x, s) (0, 1) := by
    have hc : ContinuousAt (fun s : ℝ ↦ (x, s)) y := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually hnhd] with s hs
    exact spaceDeriv_eq_fderiv_uncurry hs
  have h22 : fderiv ℝ (fderiv ℝ U) (x, y) (0, 1) (0, 1) = spaceDeriv2 u x y := by
    have hd22' := hd22.congr_of_eventuallyEq heq22
    rw [← hd22'.deriv, spaceDeriv2_apply]
    simp [spaceDeriv_apply]
  have hd21 : HasDerivAt (fun s ↦ fderiv ℝ U (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ U) (x, y) (0, 1) (1, 0)) y :=
    ev10.hasFDerivAt.comp_hasDerivAt y (hdf.hasFDerivAt.comp_hasDerivAt y hslice2)
  have heq21 : (fun s ↦ timeDeriv u x s) =ᶠ[nhds y] fun s ↦ fderiv ℝ U (x, s) (1, 0) := by
    have hc : ContinuousAt (fun s : ℝ ↦ (x, s)) y := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually hnhd] with s hs
    exact timeDeriv_eq_fderiv_uncurry hs
  have h21 : fderiv ℝ (fderiv ℝ U) (x, y) (0, 1) (1, 0) = mixedDerivTX u x y := by
    have hd21' := hd21.congr_of_eventuallyEq heq21
    rw [← hd21'.deriv]
    exact (deriv_timeDeriv_eq_mixedDerivTX hu).2.2
  have hsymm : fderiv ℝ (fderiv ℝ U) (x, y) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ U) (x, y) (0, 1) (1, 0) :=
    (hu.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  exact ⟨h11, h21, hsymm.trans h21, h22⟩

/-- Explicit action of the Fréchet derivative of `legendreGradMap u` at $q = (x, y)$ in terms of
the Hessian matrix entries $(u_{xx}, u_{xy}, u_{yy})$. -/
theorem fderiv_legendreGradMap_apply {u : ℝ → ℝ → ℝ} {q : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) q) (dx dy : ℝ) :
    fderiv ℝ (legendreGradMap u) q (dx, dy) =
      (timeDeriv2 u q.1 q.2 * dx + mixedDerivTX u q.1 q.2 * dy,
        mixedDerivTX u q.1 q.2 * dx + spaceDeriv2 u q.1 q.2 * dy) := by
  rcases q with ⟨x, y⟩
  have hf : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry u)) (x, y) := hu.fderiv_right (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (x, y) :=
    hf.differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun r ↦ fderiv ℝ (Function.uncurry u) r (1, 0))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, y))) (x, y) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, y) hdf.hasFDerivAt
  have h2 : HasFDerivAt (fun r ↦ fderiv ℝ (Function.uncurry u) r (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, y))) (x, y) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, y) hdf.hasFDerivAt
  have hgrad := (h1.prodMk h2).congr_of_eventuallyEq (legendreGradMap_eventuallyEq_fderiv hu)
  rw [hgrad.fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  have hdecomp : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  obtain ⟨h11, h21, h12, h22⟩ := snd_fderiv_basis hu
  ext
  · dsimp only
    rw [hdecomp, map_add, map_smul, map_smul]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h11, h21]
    ring
  · dsimp only
    rw [hdecomp, map_add, map_smul, map_smul]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h12, h22]
    ring

private noncomputable def linearEquiv2x2 {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun v := (a * v.1 + b * v.2, c * v.1 + d * v.2)
  invFun w := ((d * w.1 - b * w.2) / (a * d - b * c), (-c * w.1 + a * w.2) / (a * d - b * c))
  map_add' v w := by ext <;> simp <;> ring
  map_smul' r v := by ext <;> simp <;> ring
  left_inv v := by
    ext
    · dsimp; rw [div_eq_iff hdet]; ring
    · dsimp; rw [div_eq_iff hdet]; ring
  right_inv w := by
    ext
    · dsimp
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]
      ring
    · dsimp
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- When `hessianDet2D u q₀.1 q₀.2 ≠ 0`, `fderiv ℝ (legendreGradMap u) q₀` equals the continuous
linear map underlying a continuous linear equivalence `(ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)`. -/
theorem exists_equiv_fderiv_legendreGradMap {u : ℝ → ℝ → ℝ} {q₀ : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) q₀) (hdet : hessianDet2D u q₀.1 q₀.2 ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasFDerivAt (legendreGradMap u) (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) q₀ := by
  have hdet' : timeDeriv2 u q₀.1 q₀.2 * spaceDeriv2 u q₀.1 q₀.2 -
      mixedDerivTX u q₀.1 q₀.2 * mixedDerivTX u q₀.1 q₀.2 ≠ 0 := by
    simpa [hessianDet2D_apply, sq] using hdet
  refine ⟨linearEquiv2x2 hdet', ?_⟩
  have hdiff : DifferentiableAt ℝ (legendreGradMap u) q₀ :=
    (contDiffAt_legendreGradMap hu).differentiableAt (by norm_num)
  have heq : (linearEquiv2x2 hdet' : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ (legendreGradMap u) q₀ := by
    apply ContinuousLinearMap.ext
    rintro ⟨dx, dy⟩
    rw [fderiv_legendreGradMap_apply hu dx dy]
    rfl
  rw [heq]
  exact hdiff.hasFDerivAt

/-- Inverse function theorem for `legendreGradMap u`: if `Function.uncurry u` is $C^2$ at $q₀$ and
`hessianDet2D u q₀.1 q₀.2 ≠ 0`, then `ContDiffAt.to_localInverse` furnishes a local $C^1$ inverse
$\Psi$ around `legendreGradMap u q₀`. -/
theorem exists_localInverse_legendreGradMap {u : ℝ → ℝ → ℝ} {q₀ : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) q₀) (hdet : hessianDet2D u q₀.1 q₀.2 ≠ 0) :
    ∃ Ψ : ℝ × ℝ → ℝ × ℝ,
      ContDiffAt ℝ 1 Ψ (legendreGradMap u q₀) ∧
        Ψ (legendreGradMap u q₀) = q₀ ∧
        (∀ᶠ q in nhds q₀, Ψ (legendreGradMap u q) = q) ∧
        (∀ᶠ p in nhds (legendreGradMap u q₀), legendreGradMap u (Ψ p) = p) := by
  obtain ⟨e, he⟩ := exists_equiv_fderiv_legendreGradMap hu hdet
  have hcd : ContDiffAt ℝ 1 (legendreGradMap u) q₀ := contDiffAt_legendreGradMap hu
  refine ⟨hcd.localInverse he (by norm_num), hcd.to_localInverse he (by norm_num),
    hcd.localInverse_apply_image he (by norm_num),
    (hcd.hasStrictFDerivAt he (by norm_num)).eventually_left_inverse,
    (hcd.hasStrictFDerivAt he (by norm_num)).eventually_right_inverse⟩

/-- Automatic $C^1$ regularity of a mutual inverse $\Psi : \Omega' \to \Omega$ to
`legendreGradMap u` on open sets $\Omega, \Omega'$ when `hessianDet2D u ≠ 0` on $\Omega$. -/
theorem contDiffOn_inverse_of_legendreGradMap {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω)
    (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hleft : ∀ q ∈ Ω, Ψ (legendreGradMap u q) = q)
    (hright : ∀ p ∈ Ω', legendreGradMap u (Ψ p) = p)
    (hdet : ∀ q ∈ Ω, hessianDet2D u q.1 q.2 ≠ 0) :
    ContDiffOn ℝ 1 Ψ Ω' := by
  rw [hΩ'.contDiffOn_iff]
  intro p hp
  have hq : Ψ p ∈ Ω := hΨ_maps hp
  have huq : ContDiffAt ℝ 2 (Function.uncurry u) (Ψ p) := hu.contDiffAt (hΩ.mem_nhds hq)
  obtain ⟨e, he⟩ := exists_equiv_fderiv_legendreGradMap huq (hdet (Ψ p) hq)
  have hcd : ContDiffAt ℝ 1 (legendreGradMap u) (Ψ p) := contDiffAt_legendreGradMap huq
  let locInv : ℝ × ℝ → ℝ × ℝ := hcd.localInverse he (by norm_num)
  have hloc : ContDiffAt ℝ 1 locInv p := by
    have h := hcd.to_localInverse he (by norm_num)
    rwa [hright p hp] at h
  have hcont : ContinuousAt locInv p := hloc.continuousAt
  have hinv : ∀ᶠ r in nhds p, legendreGradMap u (locInv r) = r := by
    have h : ∀ᶠ r in nhds (legendreGradMap u (Ψ p)), legendreGradMap u (locInv r) = r :=
      (hcd.hasStrictFDerivAt he (by norm_num)).eventually_right_inverse
    rwa [hright p hp] at h
  have hloc_p : locInv p = Ψ p := by
    have h := hcd.localInverse_apply_image he (by norm_num)
    rwa [hright p hp] at h
  have hΩ_nhd : ∀ᶠ r in nhds p, locInv r ∈ Ω := by
    have hnhd : Ω ∈ nhds (locInv p) := by rw [hloc_p]; exact hΩ.mem_nhds hq
    exact hcont.eventually hnhd
  have heq : Ψ =ᶠ[nhds p] locInv := by
    filter_upwards [hinv, hΩ_nhd] with r hr_inv hr_mem
    rw [← hr_inv, hleft _ hr_mem, hr_inv]
  exact hloc.congr_of_eventuallyEq heq

end GradientIFT

/-! ### 3. First Derivatives, Automatic $C^2$ Regularity, Second Derivatives, and Involution -/

section TransformDerivatives

private lemma hasFDerivAt_legendreTransform_at {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hright : ∀ r ∈ Ω', legendreGradMap u (Ψ r) = r)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ Ω') (hp : p ∈ Ω') :
    HasFDerivAt (Function.uncurry (legendreTransform u Ψ))
      ((Ψ p).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Ψ p).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hΨ_at : ContDiffAt ℝ 1 Ψ p := hΨ_cd.contDiffAt (hΩ'.mem_nhds hp)
  have hΨ_diff : DifferentiableAt ℝ Ψ p := hΨ_at.differentiableAt (by norm_num)
  have hΨ₁ : HasFDerivAt (fun r ↦ (Ψ r).1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ |>.comp (fderiv ℝ Ψ p)) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hΨ_diff.hasFDerivAt
  have hΨ₂ : HasFDerivAt (fun r ↦ (Ψ r).2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ |>.comp (fderiv ℝ Ψ p)) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hΨ_diff.hasFDerivAt
  have hu_at : ContDiffAt ℝ 2 (Function.uncurry u) (Ψ p) :=
    hu.contDiffAt (hΩ.mem_nhds (hΨ_maps hp))
  have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (Ψ p) :=
    hu_at.differentiableAt (by norm_num)
  have hgrad := hright p hp
  have hgx : timeDeriv u (Ψ p).1 (Ψ p).2 = p.1 := congr_arg Prod.fst hgrad
  have hgy : spaceDeriv u (Ψ p).1 (Ψ p).2 = p.2 := congr_arg Prod.snd hgrad
  have hu_lin : fderiv ℝ (Function.uncurry u) (Ψ p) =
      p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    rintro ⟨dx, dy⟩
    have hde : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hde, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← timeDeriv_eq_fderiv_uncurry hu_diff, ← spaceDeriv_eq_fderiv_uncurry hu_diff, hgx, hgy]
    simp
    ring
  have hu_comp : HasFDerivAt (fun r ↦ Function.uncurry u (Ψ r))
      ((p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (fderiv ℝ Ψ p)) p := by
    rw [← hu_lin]
    exact hu_diff.hasFDerivAt.comp p hΨ_diff.hasFDerivAt
  have hp1 : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hp2 : HasFDerivAt (fun r : ℝ × ℝ ↦ r.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hsub := ((hp1.mul hΨ₁).add (hp2.mul hΨ₂)).sub hu_comp
  have heq : Function.uncurry (legendreTransform u Ψ) =
      (((fun r : ℝ × ℝ ↦ r.1) * fun r ↦ (Ψ r).1) +
        (fun r : ℝ × ℝ ↦ r.2) * fun r ↦ (Ψ r).2) - fun r ↦ Function.uncurry u (Ψ r) := by
    ext ⟨ξ, η⟩
    rfl
  rw [heq]
  refine hsub.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dξ, dη⟩
  simp
  ring

/-- First partial derivative $\partial_\xi v(\xi, \eta) = x(\xi, \eta)$ of the Legendre transform
$v = \mathrm{legendreTransform}\ u\ \Psi$. -/
theorem timeDeriv_legendreTransform {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {ξ η : ℝ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hright : ∀ p ∈ Ω', legendreGradMap u (Ψ p) = p)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ Ω') (hp : (ξ, η) ∈ Ω') :
    timeDeriv (legendreTransform u Ψ) ξ η = (Ψ (ξ, η)).1 := by
  have hd := hasFDerivAt_legendreTransform_at hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
  rw [timeDeriv_eq_fderiv_uncurry hd.differentiableAt, hd.fderiv]
  simp

/-- First partial derivative $\partial_\eta v(\xi, \eta) = y(\xi, \eta)$ of the Legendre transform
$v = \mathrm{legendreTransform}\ u\ \Psi$. -/
theorem spaceDeriv_legendreTransform {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {ξ η : ℝ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hright : ∀ p ∈ Ω', legendreGradMap u (Ψ p) = p)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ Ω') (hp : (ξ, η) ∈ Ω') :
    spaceDeriv (legendreTransform u Ψ) ξ η = (Ψ (ξ, η)).2 := by
  have hd := hasFDerivAt_legendreTransform_at hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
  rw [spaceDeriv_eq_fderiv_uncurry hd.differentiableAt, hd.fderiv]
  simp

/-- The gradient map of $v = \mathrm{legendreTransform}\ u\ \Psi$ equals $\Psi$ on $\Omega'$. -/
theorem legendreGradMap_legendreTransform {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hright : ∀ r ∈ Ω', legendreGradMap u (Ψ r) = r)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ Ω') (hp : p ∈ Ω') :
    legendreGradMap (legendreTransform u Ψ) p = Ψ p := by
  rcases p with ⟨ξ, η⟩
  ext
  · exact timeDeriv_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
  · exact spaceDeriv_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd hp

/-- Automatic $C^2$ regularity of the Legendre transform $v = \mathrm{legendreTransform}\ u\ \Psi$
from $C^2$ regularity of $u$ and $C^1$ regularity of $\Psi$. -/
theorem contDiffOn_legendreTransform {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hright : ∀ p ∈ Ω', legendreGradMap u (Ψ p) = p)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ Ω') :
    ContDiffOn ℝ 2 (Function.uncurry (legendreTransform u Ψ)) Ω' := by
  rw [hΩ'.contDiffOn_iff]
  intro p hp
  have h2eq : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := by norm_num
  rw [h2eq, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun r ↦ (Ψ r).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Ψ r).2 • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_, ?_⟩
  · refine ⟨Ω', hΩ'.mem_nhds hp, fun r hr ↦ ?_⟩
    exact hasFDerivAt_legendreTransform_at hΩ hΩ' hu hΨ_maps hright hΨ_cd hr
  · have hΨp : ContDiffAt ℝ 1 Ψ p := hΨ_cd.contDiffAt (hΩ'.mem_nhds hp)
    exact (hΨp.fst.smul contDiffAt_const).add (hΨp.snd.smul contDiffAt_const)

private lemma legendre_cramer_equations {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {ξ η : ℝ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hright : ∀ p ∈ Ω', legendreGradMap u (Ψ p) = p)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ Ω') (hp : (ξ, η) ∈ Ω') :
    let q := Ψ (ξ, η)
    let v := legendreTransform u Ψ
    timeDeriv2 u q.1 q.2 * timeDeriv2 v ξ η + mixedDerivTX u q.1 q.2 * mixedDerivTX v ξ η = 1 ∧
    mixedDerivTX u q.1 q.2 * timeDeriv2 v ξ η + spaceDeriv2 u q.1 q.2 * mixedDerivTX v ξ η = 0 ∧
    timeDeriv2 u q.1 q.2 * mixedDerivTX v ξ η + mixedDerivTX u q.1 q.2 * spaceDeriv2 v ξ η = 0 ∧
    mixedDerivTX u q.1 q.2 * mixedDerivTX v ξ η + spaceDeriv2 u q.1 q.2 * spaceDeriv2 v ξ η =
      1 := by
  dsimp only
  set v := legendreTransform u Ψ
  set q := Ψ (ξ, η)
  have hΨ_at : ContDiffAt ℝ 1 Ψ (ξ, η) := hΨ_cd.contDiffAt (hΩ'.mem_nhds hp)
  have hΨ_diff : DifferentiableAt ℝ Ψ (ξ, η) := hΨ_at.differentiableAt (by norm_num)
  have hu_at : ContDiffAt ℝ 2 (Function.uncurry u) q := hu.contDiffAt (hΩ.mem_nhds (hΨ_maps hp))
  have hg_at : ContDiffAt ℝ 1 (legendreGradMap u) q := contDiffAt_legendreGradMap hu_at
  have hg_diff : DifferentiableAt ℝ (legendreGradMap u) q := hg_at.differentiableAt (by norm_num)
  have hcomp_eq : (legendreGradMap u ∘ Ψ) =ᶠ[nhds (ξ, η)] id := by
    filter_upwards [hΩ'.mem_nhds hp] with r hr
    exact hright r hr
  have hcomp_deriv : fderiv ℝ (legendreGradMap u ∘ Ψ) (ξ, η) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [hcomp_eq.fderiv_eq]
    exact fderiv_id
  have hchain := fderiv_comp (ξ, η) hg_diff hΨ_diff
  rw [hchain] at hcomp_deriv
  have hv_cd : ContDiffAt ℝ 2 (Function.uncurry v) (ξ, η) :=
    (contDiffOn_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd).contDiffAt (hΩ'.mem_nhds hp)
  have heq_t : (fun τ ↦ timeDeriv v τ η) =ᶠ[nhds ξ] fun τ ↦ (Ψ (τ, η)).1 := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (τ, η)) ξ := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually (hΩ'.mem_nhds hp)] with τ hτ
    exact timeDeriv_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd hτ
  have heq_s1 : (fun τ ↦ spaceDeriv v τ η) =ᶠ[nhds ξ] fun τ ↦ (Ψ (τ, η)).2 := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (τ, η)) ξ := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually (hΩ'.mem_nhds hp)] with τ hτ
    exact spaceDeriv_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd hτ
  have heq_s2 : (fun s ↦ spaceDeriv v ξ s) =ᶠ[nhds η] fun s ↦ (Ψ (ξ, s)).2 := by
    have hc : ContinuousAt (fun s : ℝ ↦ (ξ, s)) η := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually (hΩ'.mem_nhds hp)] with s hs
    exact spaceDeriv_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd hs
  have heq_t2 : (fun s ↦ timeDeriv v ξ s) =ᶠ[nhds η] fun s ↦ (Ψ (ξ, s)).1 := by
    have hc : ContinuousAt (fun s : ℝ ↦ (ξ, s)) η := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually (hΩ'.mem_nhds hp)] with s hs
    exact timeDeriv_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd hs
  have hslice1 : HasDerivAt (fun τ : ℝ ↦ (τ, η)) (1, 0) ξ :=
    (hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ η)
  have hslice2 : HasDerivAt (fun s : ℝ ↦ (ξ, s)) (0, 1) η :=
    (hasDerivAt_const η ξ).prodMk (hasDerivAt_id η)
  have hdΨ1 : HasDerivAt (fun τ ↦ Ψ (τ, η)) (fderiv ℝ Ψ (ξ, η) (1, 0)) ξ :=
    hΨ_diff.hasFDerivAt.comp_hasDerivAt ξ hslice1
  have hdΨ2 : HasDerivAt (fun s ↦ Ψ (ξ, s)) (fderiv ℝ Ψ (ξ, η) (0, 1)) η :=
    hΨ_diff.hasFDerivAt.comp_hasDerivAt η hslice2
  have hv11 : (fderiv ℝ Ψ (ξ, η) (1, 0)).1 = timeDeriv2 v ξ η := by
    have hfst : HasDerivAt (fun τ ↦ (Ψ (τ, η)).1) ((fderiv ℝ Ψ (ξ, η) (1, 0)).1) ξ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ hdΨ1
    rw [← hfst.deriv, ← heq_t.deriv_eq, timeDeriv2_apply]
    simp [timeDeriv_apply]
  have hv12 : (fderiv ℝ Ψ (ξ, η) (1, 0)).2 = mixedDerivTX v ξ η := by
    have hsnd : HasDerivAt (fun τ ↦ (Ψ (τ, η)).2) ((fderiv ℝ Ψ (ξ, η) (1, 0)).2) ξ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ hdΨ1
    rw [← hsnd.deriv, ← heq_s1.deriv_eq, mixedDerivTX_apply]
    simp [spaceDeriv_apply]
  have hv22 : (fderiv ℝ Ψ (ξ, η) (0, 1)).2 = spaceDeriv2 v ξ η := by
    have hsnd : HasDerivAt (fun s ↦ (Ψ (ξ, s)).2) ((fderiv ℝ Ψ (ξ, η) (0, 1)).2) η :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt η hdΨ2
    rw [← hsnd.deriv, ← heq_s2.deriv_eq, spaceDeriv2_apply]
    simp [spaceDeriv_apply]
  have hv21 : (fderiv ℝ Ψ (ξ, η) (0, 1)).1 = mixedDerivTX v ξ η := by
    have hfst : HasDerivAt (fun s ↦ (Ψ (ξ, s)).1) ((fderiv ℝ Ψ (ξ, η) (0, 1)).1) η :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt η hdΨ2
    rw [← hfst.deriv, ← heq_t2.deriv_eq]
    exact (deriv_timeDeriv_eq_mixedDerivTX hv_cd).2.2
  have h10 := congr_arg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L (1, 0)) hcomp_deriv
  have h01 := congr_arg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L (0, 1)) hcomp_deriv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h10 h01
  have hΨ10_eq : fderiv ℝ Ψ (ξ, η) (1, 0) = (timeDeriv2 v ξ η, mixedDerivTX v ξ η) := by
    ext <;> simp [hv11, hv12]
  have hΨ01_eq : fderiv ℝ Ψ (ξ, η) (0, 1) = (mixedDerivTX v ξ η, spaceDeriv2 v ξ η) := by
    ext <;> simp [hv21, hv22]
  rw [hΨ10_eq, fderiv_legendreGradMap_apply hu_at] at h10
  rw [hΨ01_eq, fderiv_legendreGradMap_apply hu_at] at h01
  exact ⟨congr_arg Prod.fst h10, congr_arg Prod.snd h10,
    congr_arg Prod.fst h01, congr_arg Prod.snd h01⟩

/-- Product of the Hessian determinants of $v = \mathrm{legendreTransform}\ u\ \Psi$ and $u$:
$\det D^2 v(\xi, \eta) \cdot \det D^2 u(x(\xi, \eta), y(\xi, \eta)) = 1$. -/
theorem hessianDet2D_mul_hessianDet2D_eq_one {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {ξ η : ℝ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hright : ∀ p ∈ Ω', legendreGradMap u (Ψ p) = p)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ Ω') (hp : (ξ, η) ∈ Ω') :
    hessianDet2D (legendreTransform u Ψ) ξ η * hessianDet2D u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 = 1 := by
  obtain ⟨e1, e2, e3, e4⟩ := legendre_cramer_equations hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
  set uxx := timeDeriv2 u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2
  set uxy := mixedDerivTX u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2
  set uyy := spaceDeriv2 u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2
  set vxx := timeDeriv2 (legendreTransform u Ψ) ξ η
  set vxy := mixedDerivTX (legendreTransform u Ψ) ξ η
  set vyy := spaceDeriv2 (legendreTransform u Ψ) ξ η
  rw [hessianDet2D_apply, hessianDet2D_apply]
  calc (vxx * vyy - vxy ^ 2) * (uxx * uyy - uxy ^ 2)
      = (uxx * vxx + uxy * vxy) * (uxy * vxy + uyy * vyy) -
          (uxy * vxx + uyy * vxy) * (uxx * vxy + uxy * vyy) := by ring
    _ = 1 * 1 - 0 * 0 := by rw [e1, e4, e2, e3]
    _ = 1 := by norm_num

/-- Nonvanishing of `hessianDet2D u` and `hessianDet2D v` at corresponding points under a
$C^1$ right inverse $\Psi$ of `legendreGradMap u`. -/
theorem hessianDet2D_ne_zero_of_rightInverse {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {ξ η : ℝ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hright : ∀ p ∈ Ω', legendreGradMap u (Ψ p) = p)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ Ω') (hp : (ξ, η) ∈ Ω') :
    hessianDet2D u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 ≠ 0 ∧
      hessianDet2D (legendreTransform u Ψ) ξ η ≠ 0 := by
  have hprod := hessianDet2D_mul_hessianDet2D_eq_one hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
  exact ⟨right_ne_zero_of_mul_eq_one hprod, left_ne_zero_of_mul_eq_one hprod⟩

/-- Second derivative $v_{\xi\xi}(\xi, \eta) = u_{yy}(x, y) / (u_{xx} u_{yy} - u_{xy}^2)$. -/
theorem timeDeriv2_legendreTransform {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {ξ η : ℝ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hright : ∀ p ∈ Ω', legendreGradMap u (Ψ p) = p)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ Ω') (hp : (ξ, η) ∈ Ω') :
    timeDeriv2 (legendreTransform u Ψ) ξ η =
      spaceDeriv2 u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 /
        hessianDet2D u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 := by
  obtain ⟨e1, e2, _, _⟩ := legendre_cramer_equations hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
  have hne := (hessianDet2D_ne_zero_of_rightInverse hΩ hΩ' hu hΨ_maps hright hΨ_cd hp).1
  rw [eq_div_iff hne, hessianDet2D_apply]
  linear_combination spaceDeriv2 u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 * e1 -
    mixedDerivTX u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 * e2

/-- Mixed second derivative $v_{\xi\eta}(\xi, \eta) = -u_{xy}(x, y) / (u_{xx} u_{yy} -
u_{xy}^2)$. -/
theorem mixedDerivTX_legendreTransform {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {ξ η : ℝ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hright : ∀ p ∈ Ω', legendreGradMap u (Ψ p) = p)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ Ω') (hp : (ξ, η) ∈ Ω') :
    mixedDerivTX (legendreTransform u Ψ) ξ η =
      -mixedDerivTX u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 /
        hessianDet2D u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 := by
  obtain ⟨e1, e2, _, _⟩ := legendre_cramer_equations hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
  have hne := (hessianDet2D_ne_zero_of_rightInverse hΩ hΩ' hu hΨ_maps hright hΨ_cd hp).1
  rw [eq_div_iff hne, hessianDet2D_apply]
  linear_combination timeDeriv2 u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 * e2 -
    mixedDerivTX u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 * e1

/-- Second derivative $v_{\eta\eta}(\xi, \eta) = u_{xx}(x, y) / (u_{xx} u_{yy} - u_{xy}^2)$. -/
theorem spaceDeriv2_legendreTransform {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {ξ η : ℝ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hright : ∀ p ∈ Ω', legendreGradMap u (Ψ p) = p)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ Ω') (hp : (ξ, η) ∈ Ω') :
    spaceDeriv2 (legendreTransform u Ψ) ξ η =
      timeDeriv2 u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 /
        hessianDet2D u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 := by
  obtain ⟨_, _, e3, e4⟩ := legendre_cramer_equations hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
  have hne := (hessianDet2D_ne_zero_of_rightInverse hΩ hΩ' hu hΨ_maps hright hΨ_cd hp).1
  rw [eq_div_iff hne, hessianDet2D_apply]
  linear_combination timeDeriv2 u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 * e4 -
    mixedDerivTX u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 * e3

/-- Involutivity of the Legendre transformation: applying the Legendre transform to
$v = \mathrm{legendreTransform}\ u\ \Psi$ via `legendreGradMap u` recovers $u(x, y)$ whenever
$\Psi(u_x(x, y), u_y(x, y)) = (x, y)$. -/
theorem legendreTransform_involutive {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ} {x y : ℝ}
    (hinv : Ψ (legendreGradMap u (x, y)) = (x, y)) :
    legendreTransform (legendreTransform u Ψ) (legendreGradMap u) x y = u x y := by
  simp only [legendreTransform_apply, hinv]
  ring

/-- Involutivity on a domain $\Omega$ where $\Psi$ is a left inverse to `legendreGradMap u`. -/
theorem legendreTransform_involutive_on {u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω : Set (ℝ × ℝ)} (hleft : ∀ q ∈ Ω, Ψ (legendreGradMap u q) = q) :
    ∀ q ∈ Ω,
      legendreTransform (legendreTransform u Ψ) (legendreGradMap u) q.1 q.2 = u q.1 q.2 :=
  fun q hq ↦ legendreTransform_involutive (hleft q hq)

end TransformDerivatives

/-! ### 4. Bidirectional PDE Equivalence and Line 307 Erratum -/

section PDEEquivalence

/-- Bidirectional Legendre equivalence between the quasilinear second-order PDE
$a(u_x, u_y) u_{xx} + b(u_x, u_y) u_{xy} + c(u_x, u_y) u_{yy} = 0$ on $\Omega$ and the linear PDE
$a(\xi, \eta) v_{\eta\eta} - b(\xi, \eta) v_{\xi\eta} + c(\xi, \eta) v_{\xi\xi} = 0$ on
$\Omega'$, where $v = \mathrm{legendreTransform}\ u\ \Psi$ (`main.tex`, lines 302–309). -/
theorem legendreTransform_pde_iff {a b c u : ℝ → ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω)
    (hmap : MapsTo (legendreGradMap u) Ω Ω') (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hleft : ∀ q ∈ Ω, Ψ (legendreGradMap u q) = q)
    (hright : ∀ p ∈ Ω', legendreGradMap u (Ψ p) = p)
    (hdet : ∀ q ∈ Ω, hessianDet2D u q.1 q.2 ≠ 0) :
    IsQuasilinearSecondOrderSolOn a b c u Ω ↔
      IsLegendreDualLinearSolOn a b c (legendreTransform u Ψ) Ω' := by
  have hΨ_cd : ContDiffOn ℝ 1 Ψ Ω' :=
    contDiffOn_inverse_of_legendreGradMap hΩ hΩ' hu hΨ_maps hleft hright hdet
  have hv_cd : ContDiffOn ℝ 2 (Function.uncurry (legendreTransform u Ψ)) Ω' :=
    contDiffOn_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd
  constructor
  · rintro ⟨_, hpde⟩
    refine isLegendreDualLinearSolOn_iff.mpr ⟨hv_cd, fun p hp ↦ ?_⟩
    rcases p with ⟨ξ, η⟩
    have hq : Ψ (ξ, η) ∈ Ω := hΨ_maps hp
    have hgrad : legendreGradMap u (Ψ (ξ, η)) = (ξ, η) := hright (ξ, η) hp
    have hgx : timeDeriv u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 = ξ := congr_arg Prod.fst hgrad
    have hgy : spaceDeriv u (Ψ (ξ, η)).1 (Ψ (ξ, η)).2 = η := congr_arg Prod.snd hgrad
    have hvxx := timeDeriv2_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
    have hvxy := mixedDerivTX_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
    have hvyy := spaceDeriv2_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
    have hu_eq := hpde (Ψ (ξ, η)) hq
    rw [hgx, hgy] at hu_eq
    rw [hvxx, hvxy, hvyy]
    have hne := hdet (Ψ (ξ, η)) hq
    field_simp
    linear_combination hu_eq
  · rintro ⟨_, hpde⟩
    refine isQuasilinearSecondOrderSolOn_iff.mpr ⟨hu, fun q hq ↦ ?_⟩
    set ξ := timeDeriv u q.1 q.2
    set η := spaceDeriv u q.1 q.2
    have hp : (ξ, η) ∈ Ω' := hmap hq
    have hq_inv : Ψ (ξ, η) = q := hleft q hq
    have hvxx := timeDeriv2_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
    have hvxy := mixedDerivTX_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
    have hvyy := spaceDeriv2_legendreTransform hΩ hΩ' hu hΨ_maps hright hΨ_cd hp
    rw [hq_inv] at hvxx hvxy hvyy
    have hv_eq := hpde (ξ, η) hp
    dsimp only at hv_eq
    rw [hvxx, hvxy, hvyy] at hv_eq
    have hne := hdet q hq
    have hv_eq' :
        (a ξ η * timeDeriv2 u q.1 q.2 +
          b ξ η * mixedDerivTX u q.1 q.2 +
          c ξ η * spaceDeriv2 u q.1 q.2) /
          hessianDet2D u q.1 q.2 = 0 := by
      linear_combination hv_eq
    exact (div_eq_zero_iff.mp hv_eq').resolve_right hne

/-- Counterexample refuting the printed line 307 formula
$a(\xi, \eta) v_{\eta\eta} - b(\xi, \eta) u_{\xi\eta} + c(\xi, \eta) u_{\xi\xi} = 0$
where $u$ erroneously replaces $v$ in the second and third terms: for $u(x, y) = x^2 + y^2/2$
solving $u_{xx} - 2 u_{yy} = 0$, the Legendre transform $v(\xi, \eta) = \xi^2/4 + \eta^2/2$ solves
$v_{\eta\eta} - 2 v_{\xi\xi} = 0$, whereas $v_{\eta\eta} - 2 u_{\xi\xi} = -3 \neq 0$. -/
theorem not_legendre_printed_u_coords :
    let u : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 + y ^ 2 / 2
    let Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / 2, p.2)
    let a : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let b : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let c : ℝ → ℝ → ℝ := fun _ _ ↦ -2
    let v := legendreTransform u Ψ
    IsQuasilinearSecondOrderSolOn a b c u univ ∧
      (∀ q : ℝ × ℝ, hessianDet2D u q.1 q.2 ≠ 0) ∧
      IsLegendreDualLinearSolOn a b c v univ ∧
      ∀ p : ℝ × ℝ,
        a p.1 p.2 * spaceDeriv2 v p.1 p.2 - b p.1 p.2 * mixedDerivTX u p.1 p.2 +
          c p.1 p.2 * timeDeriv2 u p.1 p.2 = -3 := by
  dsimp only
  set u : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 + y ^ 2 / 2
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / 2, p.2)
  set a : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  set b : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  set c : ℝ → ℝ → ℝ := fun _ _ ↦ -2
  set v := legendreTransform u Ψ
  have hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) univ := by
    have heq : Function.uncurry u = fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 / 2 := by
      ext ⟨x, y⟩; rfl
    rw [heq]
    fun_prop
  have hu_x : ∀ x y : ℝ, timeDeriv u x y = 2 * x := fun x y ↦ by
    have hd : HasDerivAt (fun τ ↦ u τ y) (2 * x) x :=
      (((hasDerivAt_pow 2 x).add_const (y ^ 2 / 2)).congr_deriv (by ring))
    rw [timeDeriv_apply, hd.deriv]
  have hu_xx : ∀ x y : ℝ, timeDeriv2 u x y = 2 := fun x y ↦ by
    have heq : (fun s ↦ deriv (fun τ ↦ u τ y) s) = fun s ↦ 2 * s := funext fun s ↦ by
      have := hu_x s y; rwa [timeDeriv_apply] at this
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 x :=
      (((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (by ring))
    rw [timeDeriv2_apply, heq, hd.deriv]
  have hu_y : ∀ x y : ℝ, spaceDeriv u x y = y := fun x y ↦ by
    have hd : HasDerivAt (u x) y y :=
      ((((hasDerivAt_pow 2 y).div_const 2).const_add (x ^ 2)).congr_deriv (by ring))
    rw [spaceDeriv_apply, hd.deriv]
  have hu_yy : ∀ x y : ℝ, spaceDeriv2 u x y = 1 := fun x y ↦ by
    have heq : deriv (u x) = fun s : ℝ ↦ s := funext fun s ↦ by
      have := hu_y x s; rwa [spaceDeriv_apply] at this
    rw [spaceDeriv2_apply, heq, deriv_id'']
  have hu_xy : ∀ x y : ℝ, mixedDerivTX u x y = 0 := fun x y ↦ by
    have heq : (fun τ ↦ deriv (u τ) y) = fun _ ↦ y := funext fun τ ↦ by
      have := hu_y τ y; rwa [spaceDeriv_apply] at this
    rw [mixedDerivTX_apply, heq, deriv_const]
  have hdet : ∀ q : ℝ × ℝ, hessianDet2D u q.1 q.2 ≠ 0 := fun ⟨x, y⟩ ↦ by
    rw [hessianDet2D_apply, hu_xx, hu_yy, hu_xy]
    norm_num
  have hu_sol : IsQuasilinearSecondOrderSolOn a b c u univ := by
    refine isQuasilinearSecondOrderSolOn_iff.mpr ⟨hu_cd, fun ⟨x, y⟩ _ ↦ ?_⟩
    rw [hu_xx, hu_xy, hu_yy]
    dsimp [a, b, c]
    norm_num
  have hv_sol : IsLegendreDualLinearSolOn a b c v univ := by
    refine (legendreTransform_pde_iff isOpen_univ isOpen_univ hu_cd (mapsTo_univ _ _)
      (mapsTo_univ _ _) ?_ ?_ (fun q _ ↦ hdet q)).mp hu_sol
    · intro ⟨x, y⟩ _
      rw [legendreGradMap_apply, hu_x, hu_y]
      ext
      · dsimp [Ψ]; ring
      · dsimp [Ψ]
    · intro ⟨ξ, η⟩ _
      dsimp [Ψ]
      rw [legendreGradMap_apply, hu_x, hu_y]
      ext
      · dsimp; ring
      · rfl
  refine ⟨hu_sol, hdet, hv_sol, fun ⟨ξ, η⟩ ↦ ?_⟩
  have hv_eq : v = fun p₁ p₂ ↦ p₁ ^ 2 / 4 + p₂ ^ 2 / 2 := by
    ext p₁ p₂
    simp only [v, legendreTransform_apply, Ψ, u]
    ring
  have hv_yy : spaceDeriv2 v ξ η = 1 := by
    rw [hv_eq]
    have hy : ∀ s : ℝ, deriv (fun t : ℝ ↦ ξ ^ 2 / 4 + t ^ 2 / 2) s = s := fun s ↦
      ((((hasDerivAt_pow 2 s).div_const 2).const_add (ξ ^ 2 / 4)).congr_deriv (by ring)).deriv
    have heq : deriv (fun t : ℝ ↦ ξ ^ 2 / 4 + t ^ 2 / 2) = fun s : ℝ ↦ s := funext hy
    rw [spaceDeriv2_apply, heq, deriv_id'']
  rw [hv_yy, hu_xy, hu_xx]
  change (1 : ℝ) * 1 - 0 * 0 + (-2) * 2 = -3
  norm_num

end PDEEquivalence

/-! ### 5. Lagrange Gas Dynamics Equation and Non-Vacuity Witness -/

section LagrangeGas

private lemma isOneDimWaveSolutionOn_congr {cSq : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (heq : ∀ p ∈ Ω, u₁ p.1 p.2 = u₂ p.1 p.2) :
    IsOneDimWaveSolutionOn cSq u₁ Ω ↔ IsOneDimWaveSolutionOn cSq u₂ Ω := by
  have heq' : ∀ p ∈ Ω, Function.uncurry u₁ p = Function.uncurry u₂ p := fun p hp ↦ heq p hp
  have hcd : ContDiffOn ℝ 2 (Function.uncurry u₁) Ω ↔ ContDiffOn ℝ 2 (Function.uncurry u₂) Ω :=
    ⟨fun h ↦ h.congr (fun p hp ↦ (heq' p hp).symm), fun h ↦ h.congr heq'⟩
  have ht2 : ∀ p ∈ Ω, timeDeriv2 u₁ p.1 p.2 = timeDeriv2 u₂ p.1 p.2 := by
    intro ⟨t, x⟩ hp
    have hnhd : (fun s : ℝ ↦ (s, x)) ⁻¹' Ω ∈ nhds t :=
      (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (hΩ.mem_nhds hp)
    have hderiv : (fun s ↦ deriv (fun τ ↦ u₁ τ x) s) =ᶠ[nhds t]
        fun s ↦ deriv (fun τ ↦ u₂ τ x) s := by
      rcases mem_nhds_iff.mp hnhd with ⟨V, hVΩ, hVopen, htV⟩
      filter_upwards [hVopen.mem_nhds htV] with s hs
      have hτ_nhd : (fun τ ↦ u₁ τ x) =ᶠ[nhds s] fun τ ↦ u₂ τ x := by
        filter_upwards [((continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
          (hΩ.mem_nhds (hVΩ hs)))] with τ hτ
        exact heq (τ, x) hτ
      exact hτ_nhd.deriv_eq
    rw [timeDeriv2_apply, timeDeriv2_apply, hderiv.deriv_eq]
  have hs2 : ∀ p ∈ Ω, spaceDeriv2 u₁ p.1 p.2 = spaceDeriv2 u₂ p.1 p.2 := by
    intro ⟨t, x⟩ hp
    have hnhd : (fun s : ℝ ↦ (t, s)) ⁻¹' Ω ∈ nhds x :=
      (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (hΩ.mem_nhds hp)
    have hderiv : deriv (u₁ t) =ᶠ[nhds x] deriv (u₂ t) := by
      rcases mem_nhds_iff.mp hnhd with ⟨V, hVΩ, hVopen, hxV⟩
      filter_upwards [hVopen.mem_nhds hxV] with s hs
      have hσ_nhd : u₁ t =ᶠ[nhds s] u₂ t := by
        filter_upwards [((continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
          (hΩ.mem_nhds (hVΩ hs)))] with σ hσ
        exact heq (t, σ) hσ
      exact hσ_nhd.deriv_eq
    rw [spaceDeriv2_apply, spaceDeriv2_apply, hderiv.deriv_eq]
  rw [isOneDimWaveSolutionOn_iff, isOneDimWaveSolutionOn_iff, hcd]
  refine and_congr Iff.rfl ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [← ht2 p hp, ← hs2 p hp]; exact h p hp
  · rw [ht2 p hp, hs2 p hp]; exact h p hp

/-- Bidirectional Legendre equivalence between the nonlinear Lagrange equation
$x_{tt} = N(x_h)^2 x_{hh}$ on $\Omega$ and the linear one-dimensional wave
equation $v_{\tau\tau} = (1 / N(\xi))^2 v_{\xi\xi}$ (`\label{LinLag}`, with $K = 1 / N$) on
$\Omega'$ (`main.tex`, lines 313–324). -/
theorem lagrangeGas_legendre_iff_oneDimWave {N : ℝ → ℝ} {xFn : ℝ → ℝ → ℝ}
    {Ψ : ℝ × ℝ → ℝ × ℝ} {Ω Ω' : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hx : ContDiffOn ℝ 2 (Function.uncurry xFn) Ω)
    (hmap : MapsTo (legendreGradMap xFn) Ω Ω') (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hleft : ∀ q ∈ Ω, Ψ (legendreGradMap xFn q) = q)
    (hright : ∀ p ∈ Ω', legendreGradMap xFn (Ψ p) = p)
    (hdet : ∀ q ∈ Ω, hessianDet2D xFn q.1 q.2 ≠ 0)
    (hN : ∀ p ∈ Ω', N p.2 ≠ 0) :
    IsLagrangeGasSolutionOn N xFn Ω ↔
      IsOneDimWaveSolutionOn (fun ξ ↦ (1 / N ξ) ^ 2) (legendreTransform xFn Ψ) Ω' := by
  let a : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let b : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let c : ℝ → ℝ → ℝ := fun _ ξ ↦ -(N ξ) ^ 2
  have h1 : IsLagrangeGasSolutionOn N xFn Ω ↔ IsQuasilinearSecondOrderSolOn a b c xFn Ω := by
    rw [isLagrangeGasSolutionOn_iff, isQuasilinearSecondOrderSolOn_iff]
    refine and_congr Iff.rfl ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
    · dsimp [a, b, c]; linarith [h q hq]
    · have := h q hq; dsimp [a, b, c] at this; linarith
  have h2 := legendreTransform_pde_iff (a := a) (b := b) (c := c) hΩ hΩ' hx hmap hΨ_maps
    hleft hright hdet
  have h3 : IsLegendreDualLinearSolOn a b c (legendreTransform xFn Ψ) Ω' ↔
      IsOneDimWaveSolutionOn (fun ξ ↦ (1 / N ξ) ^ 2) (legendreTransform xFn Ψ) Ω' := by
    rw [isLegendreDualLinearSolOn_iff, isOneDimWaveSolutionOn_iff]
    refine and_congr Iff.rfl ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
    · have hpde := h p hp
      have hNp := hN p hp
      dsimp [a, b, c] at hpde
      field_simp
      linear_combination -hpde
    · have hpde := h p hp
      have hNp := hN p hp
      dsimp [a, b, c]
      rw [hpde]
      field_simp
      ring
  exact h1.trans (h2.trans h3)

/-- Explicit polynomial-rational dual solution $v(\tau, \xi) = 2 \xi \tau^3 + 6 \tau / \xi$ of
Euler's inhomogeneous wave equation $v_{\tau\tau} = \xi^4 v_{\xi\xi}$ ($\xi \neq 0$). -/
noncomputable def eulerDualWave (τ ξ : ℝ) : ℝ :=
  2 * ξ * τ ^ 3 + 6 * τ / ξ

lemma eulerDualWave_def :
    eulerDualWave = fun τ ξ ↦ 2 * ξ * τ ^ 3 + 6 * τ / ξ := by
  rfl

@[simp]
theorem eulerDualWave_apply (τ ξ : ℝ) :
    eulerDualWave τ ξ = 2 * ξ * τ ^ 3 + 6 * τ / ξ := by
  rfl

private lemma contDiffOn_eulerDualWave :
    ContDiffOn ℝ 2 (Function.uncurry eulerDualWave) {p : ℝ × ℝ | p.2 ≠ 0} := by
  have heq : Function.uncurry eulerDualWave =
      fun p : ℝ × ℝ ↦ 2 * p.2 * p.1 ^ 3 + 6 * p.1 / p.2 := by
    ext ⟨τ, ξ⟩; rfl
  rw [heq]
  exact ((contDiffOn_const.mul contDiffOn_snd).mul (contDiffOn_fst.pow 3)).add
    ((contDiffOn_const.mul contDiffOn_fst).div contDiffOn_snd fun _ hp ↦ hp)

private lemma timeDeriv_eulerDualWave (τ ξ : ℝ) :
    timeDeriv eulerDualWave τ ξ = 6 * ξ * τ ^ 2 + 6 / ξ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * ξ * s ^ 3) (6 * ξ * τ ^ 2) τ :=
    ((hasDerivAt_pow 3 τ).const_mul (2 * ξ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 6 * s / ξ) (6 / ξ) τ :=
    (((hasDerivAt_id τ).const_mul (6 : ℝ)).div_const ξ).congr_deriv (by ring)
  have hd : HasDerivAt (fun s ↦ eulerDualWave s ξ) (6 * ξ * τ ^ 2 + 6 / ξ) τ :=
    h1.add h2
  rw [timeDeriv_apply, hd.deriv]

private lemma timeDeriv2_eulerDualWave (τ ξ : ℝ) :
    timeDeriv2 eulerDualWave τ ξ = 12 * ξ * τ := by
  have heq : (fun s ↦ deriv (fun t ↦ eulerDualWave t ξ) s) =
      fun s ↦ 6 * ξ * s ^ 2 + 6 / ξ := funext fun s ↦ by
    have := timeDeriv_eulerDualWave s ξ
    rwa [timeDeriv_apply] at this
  have hd : HasDerivAt (fun s ↦ 6 * ξ * s ^ 2 + 6 / ξ) (12 * ξ * τ) τ :=
    (((hasDerivAt_pow 2 τ).const_mul (6 * ξ)).add_const (6 / ξ)).congr_deriv (by ring)
  rw [timeDeriv2_apply, heq, hd.deriv]

private lemma spaceDeriv_eulerDualWave {τ ξ : ℝ} (hξ : ξ ≠ 0) :
    spaceDeriv eulerDualWave τ ξ = 2 * τ ^ 3 - 6 * τ / ξ ^ 2 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * τ ^ 3) (2 * τ ^ 3) ξ :=
    (((hasDerivAt_id ξ).const_mul (2 : ℝ)).mul_const (τ ^ 3)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 6 * τ * s⁻¹) (-(6 * τ / ξ ^ 2)) ξ :=
    ((hasDerivAt_inv hξ).const_mul (6 * τ)).congr_deriv (by ring)
  have h12 : HasDerivAt (fun s : ℝ ↦ 2 * s * τ ^ 3 + 6 * τ * s⁻¹)
      (2 * τ ^ 3 - 6 * τ / ξ ^ 2) ξ :=
    (h1.add h2).congr_deriv (by ring)
  have heq : eulerDualWave τ = fun s : ℝ ↦ 2 * s * τ ^ 3 + 6 * τ * s⁻¹ := by
    ext s; simp [eulerDualWave_apply, div_eq_mul_inv]
  rw [spaceDeriv_apply, heq, h12.deriv]

private lemma spaceDeriv2_eulerDualWave {τ ξ : ℝ} (hξ : ξ ≠ 0) :
    spaceDeriv2 eulerDualWave τ ξ = 12 * τ / ξ ^ 3 := by
  have heq : deriv (eulerDualWave τ) =ᶠ[nhds ξ] fun s ↦ 2 * τ ^ 3 - 6 * τ * (s ^ 2)⁻¹ := by
    filter_upwards [(isOpen_ne.mem_nhds hξ)] with s hs
    have := spaceDeriv_eulerDualWave (τ := τ) hs
    rw [spaceDeriv_apply] at this
    rw [this, div_eq_mul_inv]
  have hinv : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * ξ) / (ξ ^ 2) ^ 2) ξ :=
    ((hasDerivAt_pow 2 ξ).inv (pow_ne_zero 2 hξ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 6 * τ * (s ^ 2)⁻¹) (6 * τ * (-(2 * ξ) / (ξ ^ 2) ^ 2)) ξ :=
    hinv.const_mul (6 * τ)
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * τ ^ 3 - 6 * τ * (s ^ 2)⁻¹) (12 * τ / ξ ^ 3) ξ := by
    refine ((hasDerivAt_const ξ (2 * τ ^ 3)).sub h2).congr_deriv ?_
    field_simp
    ring
  rw [spaceDeriv2_apply, heq.deriv_eq, hd.deriv]

private lemma mixedDerivTX_eulerDualWave {τ ξ : ℝ} (hξ : ξ ≠ 0) :
    mixedDerivTX eulerDualWave τ ξ = 6 * τ ^ 2 - 6 / ξ ^ 2 := by
  have heq : (fun s ↦ deriv (eulerDualWave s) ξ) = fun s ↦ 2 * s ^ 3 - 6 * s / ξ ^ 2 :=
    funext fun s ↦ by
      have := spaceDeriv_eulerDualWave (τ := s) hξ
      rwa [spaceDeriv_apply] at this
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3) (6 * τ ^ 2) τ :=
    ((hasDerivAt_pow 3 τ).const_mul (2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 6 * s / ξ ^ 2) (6 / ξ ^ 2) τ :=
    (((hasDerivAt_id τ).const_mul (6 : ℝ)).div_const (ξ ^ 2)).congr_deriv (by ring)
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3 - 6 * s / ξ ^ 2) (6 * τ ^ 2 - 6 / ξ ^ 2) τ :=
    h1.sub h2
  rw [mixedDerivTX_apply, heq, hd.deriv]

/-- `eulerDualWave` satisfies Euler's inhomogeneous wave equation
$v_{\tau\tau} = \xi^4 v_{\xi\xi}$ on $\{\xi \neq 0\}$. -/
theorem eulerDualWave_isOneDimWaveSolutionOn :
    IsOneDimWaveSolutionOn (fun ξ ↦ ξ ^ 4) eulerDualWave {p : ℝ × ℝ | p.2 ≠ 0} := by
  refine isOneDimWaveSolutionOn_iff.mpr ⟨contDiffOn_eulerDualWave, fun ⟨τ, ξ⟩ hξ ↦ ?_⟩
  rw [timeDeriv2_eulerDualWave, spaceDeriv2_eulerDualWave hξ]
  field_simp

/-- Nondegeneracy of `eulerDualWave` at $(0, 1)$: `hessianDet2D eulerDualWave 0 1 = -36 ≠ 0`
and `legendreGradMap eulerDualWave (0, 1) = (6, 0)`. -/
theorem hessianDet2D_eulerDualWave_zero_one :
    hessianDet2D eulerDualWave 0 1 = -36 ∧
      legendreGradMap eulerDualWave (0, 1) = (6, 0) := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  constructor
  · rw [hessianDet2D_apply, timeDeriv2_eulerDualWave, spaceDeriv2_eulerDualWave h1,
      mixedDerivTX_eulerDualWave h1]
    norm_num
  · rw [legendreGradMap_apply, timeDeriv_eulerDualWave, spaceDeriv_eulerDualWave h1]
    ext <;> norm_num

/-- Non-vacuity of the Legendre-Lagrange correspondence: inverting `legendreGradMap eulerDualWave`
near $(0, 1)$ via the inverse function theorem produces a genuine local $C^2$ solution `xFn` to
the nonlinear Lagrange equation $x_{tt} = (x_h^{-2})^2 x_{hh}$ on an open neighborhood of $(6, 0)$
with everywhere nonvanishing Hessian determinant. -/
theorem lagrangeGas_euler_nonvacuous :
    ∃ (Ω Ω' : Set (ℝ × ℝ)) (xFn : ℝ → ℝ → ℝ),
      IsOpen Ω ∧ IsOpen Ω' ∧ (6, 0) ∈ Ω ∧ (0, 1) ∈ Ω' ∧
      Ω' ⊆ {p : ℝ × ℝ | 0 < p.2} ∧
      IsLagrangeGasSolutionOn (fun ξ ↦ ξ ^ (-2 : ℝ)) xFn Ω ∧
      (∀ q ∈ Ω, hessianDet2D xFn q.1 q.2 ≠ 0) ∧
      MapsTo (legendreGradMap xFn) Ω Ω' ∧
      MapsTo (legendreGradMap eulerDualWave) Ω' Ω ∧
      (∀ q ∈ Ω, legendreGradMap eulerDualWave (legendreGradMap xFn q) = q) ∧
      (∀ p ∈ Ω', legendreGradMap xFn (legendreGradMap eulerDualWave p) = p) ∧
      (∀ p ∈ Ω', legendreTransform xFn (legendreGradMap eulerDualWave) p.1 p.2 =
        eulerDualWave p.1 p.2) := by
  have hv0 : ContDiffAt ℝ 2 (Function.uncurry eulerDualWave) (0, 1) :=
    contDiffOn_eulerDualWave.contDiffAt
      (isOpen_ne.preimage continuous_snd |>.mem_nhds one_ne_zero)
  have hdet0 : hessianDet2D eulerDualWave 0 1 ≠ 0 := by
    rw [hessianDet2D_eulerDualWave_zero_one.1]; norm_num
  have hgrad01 : legendreGradMap eulerDualWave (0, 1) = (6, 0) :=
    hessianDet2D_eulerDualWave_zero_one.2
  obtain ⟨e, he⟩ := exists_equiv_fderiv_legendreGradMap hv0 hdet0
  have hgv0 : ContDiffAt ℝ 1 (legendreGradMap eulerDualWave) (0, 1) :=
    contDiffAt_legendreGradMap hv0
  let φ := hgv0.toOpenPartialHomeomorph (legendreGradMap eulerDualWave) he (by norm_num)
  have hcd_symm : ContDiffAt ℝ 1 φ.symm (6, 0) := by
    have h : ContDiffAt ℝ 1 φ.symm (legendreGradMap eulerDualWave (0, 1)) :=
      hgv0.to_localInverse he (by norm_num)
    rwa [hgrad01] at h
  obtain ⟨W, hW_nhds, hW_cd⟩ := hcd_symm.contDiffOn (m := 1) le_rfl (by simp)
  rcases mem_nhds_iff.mp hW_nhds with ⟨W₀, hW₀W, hW₀_open, h60W₀⟩
  have h60_target : (6, 0) ∈ φ.target := by
    rw [← hgrad01]
    exact hgv0.image_mem_toOpenPartialHomeomorph_target he (by norm_num)
  have hpos_open : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  let Ω : Set (ℝ × ℝ) := W₀ ∩ (φ.target ∩ φ.symm ⁻¹' {p : ℝ × ℝ | 0 < p.2})
  let Ω' : Set (ℝ × ℝ) := φ.source ∩ φ ⁻¹' Ω
  have hΩ_open : IsOpen Ω := hW₀_open.inter (φ.isOpen_inter_preimage_symm hpos_open)
  have hΩ'_open : IsOpen Ω' := φ.isOpen_inter_preimage hΩ_open
  have h60_mem : (6, 0) ∈ Ω := by
    refine ⟨h60W₀, h60_target, ?_⟩
    have hsymm60 : φ.symm (6, 0) = (0, 1) := by
      have h : φ.symm (legendreGradMap eulerDualWave (0, 1)) = (0, 1) :=
        hgv0.localInverse_apply_image he (by norm_num)
      rwa [hgrad01] at h
    change 0 < (φ.symm (6, 0)).2
    rw [hsymm60]
    norm_num
  have h01_mem : (0, 1) ∈ Ω' := by
    refine ⟨hgv0.mem_toOpenPartialHomeomorph_source he (by norm_num), ?_⟩
    change legendreGradMap eulerDualWave (0, 1) ∈ Ω
    rwa [hgrad01]
  have hΩ'_pos : Ω' ⊆ {p : ℝ × ℝ | 0 < p.2} := by
    intro p hp
    have hφp : φ p ∈ Ω := hp.2
    have hsymm : φ.symm (φ p) = p := φ.left_inv hp.1
    have hmem : 0 < (φ.symm (φ p)).2 := hφp.2.2
    rwa [hsymm] at hmem
  have hφ_cd : ContDiffOn ℝ 1 φ.symm Ω := hW_cd.mono (inter_subset_left.trans hW₀W)
  have hmaps_symm : MapsTo φ.symm Ω Ω' := fun q hq ↦
    ⟨φ.map_target hq.2.1, by simp only [mem_preimage, φ.right_inv hq.2.1]; exact hq⟩
  have hmaps_fwd : MapsTo (legendreGradMap eulerDualWave) Ω' Ω := fun p hp ↦ hp.2
  have hright_φ : ∀ q ∈ Ω, legendreGradMap eulerDualWave (φ.symm q) = q := fun q hq ↦
    φ.right_inv hq.2.1
  have hleft_φ : ∀ p ∈ Ω', φ.symm (legendreGradMap eulerDualWave p) = p := fun p hp ↦
    φ.left_inv hp.1
  have hv_cd' : ContDiffOn ℝ 2 (Function.uncurry eulerDualWave) Ω' :=
    contDiffOn_eulerDualWave.mono fun p hp ↦ (hΩ'_pos hp).ne'
  set xFn : ℝ → ℝ → ℝ := legendreTransform eulerDualWave φ.symm
  have hx_cd : ContDiffOn ℝ 2 (Function.uncurry xFn) Ω :=
    contDiffOn_legendreTransform hΩ'_open hΩ_open hv_cd' hmaps_symm hright_φ hφ_cd
  have hgrad_x : ∀ q ∈ Ω, legendreGradMap xFn q = φ.symm q := fun q hq ↦
    legendreGradMap_legendreTransform hΩ'_open hΩ_open hv_cd' hmaps_symm hright_φ hφ_cd hq
  have hx_det : ∀ q ∈ Ω, hessianDet2D xFn q.1 q.2 ≠ 0 := fun ⟨t, h⟩ hq ↦
    (hessianDet2D_ne_zero_of_rightInverse hΩ'_open hΩ_open hv_cd' hmaps_symm hright_φ hφ_cd hq).2
  have hmaps_x : MapsTo (legendreGradMap xFn) Ω Ω' := fun q hq ↦ by
    rw [hgrad_x q hq]; exact hmaps_symm hq
  have hx_left : ∀ p ∈ Ω', legendreGradMap xFn (legendreGradMap eulerDualWave p) = p :=
    fun p hp ↦ by rw [hgrad_x _ (hmaps_fwd hp)]; exact hleft_φ p hp
  have hx_right : ∀ q ∈ Ω, legendreGradMap eulerDualWave (legendreGradMap xFn q) = q :=
    fun q hq ↦ by rw [hgrad_x q hq]; exact hright_φ q hq
  have hx_inv : ∀ p ∈ Ω',
      legendreTransform xFn (legendreGradMap eulerDualWave) p.1 p.2 = eulerDualWave p.1 p.2 :=
    fun ⟨τ, ξ⟩ hp ↦ legendreTransform_involutive (hleft_φ (τ, ξ) hp)
  have hwave_v_pde := (isOneDimWaveSolutionOn_iff.mp eulerDualWave_isOneDimWaveSolutionOn).2
  have hwave_x : IsOneDimWaveSolutionOn (fun ξ ↦ (1 / ξ ^ (-2 : ℝ)) ^ 2)
      (legendreTransform xFn (legendreGradMap eulerDualWave)) Ω' := by
    rw [isOneDimWaveSolutionOn_congr hΩ'_open hx_inv]
    refine isOneDimWaveSolutionOn_iff.mpr ⟨hv_cd', fun ⟨τ, ξ⟩ hp ↦ ?_⟩
    have hξpos : 0 < ξ := hΩ'_pos hp
    have hN4 : (1 / ξ ^ (-2 : ℝ)) ^ 2 = ξ ^ 4 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hξpos.le,
        Real.rpow_natCast, one_div, inv_inv, ← pow_mul]
    rw [hN4]
    exact hwave_v_pde (τ, ξ) (hΩ'_pos hp).ne'
  have hN_ne : ∀ p ∈ Ω', p.2 ^ (-2 : ℝ) ≠ 0 := fun p hp ↦
    (Real.rpow_pos_of_pos (hΩ'_pos hp) (-2 : ℝ)).ne'
  have hx_sol : IsLagrangeGasSolutionOn (fun ξ ↦ ξ ^ (-2 : ℝ)) xFn Ω :=
    (lagrangeGas_legendre_iff_oneDimWave hΩ_open hΩ'_open hx_cd hmaps_x hmaps_fwd
      hx_right hx_left hx_det hN_ne).mpr hwave_x
  exact ⟨Ω, Ω', xFn, hΩ_open, hΩ'_open, h60_mem, h01_mem, hΩ'_pos, hx_sol, hx_det,
    hmaps_x, hmaps_fwd, hx_right, hx_left, hx_inv⟩

end LagrangeGas

end Papers.arxiv_2410_13197
