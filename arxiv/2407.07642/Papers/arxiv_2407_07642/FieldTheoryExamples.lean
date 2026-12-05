module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Offen, "Machine learning of
   discrete field theories with guaranteed convergence and uncertainty quantification",
   arXiv:2407.07642, https://arxiv.org/abs/2407.07642. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, "Machine learning of discrete field theories with guaranteed convergence and
uncertainty quantification", arXiv:2407.07642, https://arxiv.org/abs/2407.07642.
Original paper copyright (c) 2024 Christian Offen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2407_07642/README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2407_07642.DiscreteLagrangian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Wave and Discrete Schrödinger Field Theory Models

This module formalizes the two physical field-theory benchmark models and their exact variational
derivations from Section 4 (`Experiment_DiscreteWave.tex` and `Experiment_SE.tex`) and the
five-point stencil degeneracy remark from Section 5 (`ConvergenceAnalysis.tex`) of Christian Offen,
*Machine learning of discrete field theories with guaranteed convergence and uncertainty
quantification* (`arXiv:2407.07642v1`):

1. **Discrete nonlinear wave equation (`Experiment_DiscreteWave.tex`)**:
   * Three-point discrete Lagrangian `discreteWaveLagrangian` (and its 1D scalar specialization
     `scalarWaveLagrangian`), exact partial gradients, and exact `DEL` formula
     `del3Pt_discreteWaveLagrangian` matching Eq. `eq:DiscreteWave` up to an overall sign
     (`del3Pt_discreteWaveLagrangian_eq_zero_iff`).
   * Temporal reduction `temporalLagrangian3Pt` and the temporal Euler–Lagrange identity
     Eq. `eq:DELLdx` for both three-point (`gradient_temporalLagrangian3Pt_sum_eq_del3Pt`) and
     four-point (`gradient_temporalLagrangian4Pt_sum_eq_del4Pt`) discrete Lagrangians.
   * Five-point stencil degeneracy (`discreteWave_fivePt_degeneracy`) for the linear wave
     Lagrangian (`V = 0`), showing independence from diagonal corner entries `u⁻₊` and `u⁺₋`.
   * Travelling wave solutions `travellingWave` of the continuous-interpolation functional
     equation `discreteWaveStencilResidual`, the exact dispersion relation
     `discreteWaveStencilResidual_travellingWave_iff`, and an explicit IVT counterexample
     `travellingWave_line83_counterexample` to the `cos (k * Δx)` typo in
     `Experiment_DiscreteWave.tex` line 83.

2. **Discrete nonlinear Schrödinger equation (`Experiment_SE.tex`)**:
   * Symplectic structure `symplecticJ2` on `FieldVec 2`, four-point cell averages/differences
     `seCellCenter`, `seCellDt`, `seCellDx`, nine-point stencil shift-average `seStencilShiftAvg`,
     and central operators `seStencilDtCntr`, `seStencilDx2`.
   * Four-point discrete Schrödinger Lagrangian `discreteSchrodingerLagrangian`, exact partial
     gradients, and exact nine-point `DEL` derivation `del4Pt_discreteSchrodingerLagrangian`
     matching Eq. `eq:DELSE` (`del4Pt_discreteSchrodingerLagrangian_eq_zero_iff`), together with
     compiling counterexamples `experiment_SE_line34_counterexample` and
     `experiment_SE_line29_counterexample` for the index-swap and sign typos in `Experiment_SE.tex`.
   * Real-complex isometric identification `complexToFieldVec2 : ℂ ≃ₗᵢ[ℝ] FieldVec 2` and the
     exact equivalence between the complex Schrödinger equation Eq. `eq:SEComplex` and its real
     two-component form Eq. `eq:SEReal` (`complex_schrodinger_pointwise_iff_real`,
     `complex_schrodinger_pde_iff_real`).

## Main declarations

* Discrete wave equation: `discreteWaveLagrangian`, `scalarWaveLagrangian`,
  `del3Pt_discreteWaveLagrangian`, `del3Pt_discreteWaveLagrangian_eq_zero_iff`,
  `del3Pt_scalarWaveLagrangian_quadratic`, `temporalLagrangian3Pt`,
  `gradient_temporalLagrangian3Pt_sum_eq_del3Pt`,
  `gradient_temporalLagrangian4Pt_sum_eq_del4Pt`, `discreteWave_fivePt_degeneracy`,
  `travellingWave`, `discreteWaveStencilResidual`,
  `discreteWaveStencilResidual_travellingWave_eq`,
  `discreteWaveStencilResidual_travellingWave_iff`, `travellingWave_line83_counterexample`.
* Discrete Schrödinger equation: `symplecticJ2`, `seCellCenter`, `seCellDt`, `seCellDx`,
  `seStencilShiftAvg`, `seStencilDtCntr`, `seStencilDtCntrPrinted34`, `seStencilDx2`,
  `discreteSchrodingerLagrangian`, `del4Pt_discreteSchrodingerLagrangian`,
  `del4Pt_discreteSchrodingerLagrangian_eq_zero_iff`, `experiment_SE_line34_counterexample`,
  `experiment_SE_line29_counterexample`, `complexToFieldVec2`,
  `complex_schrodinger_pointwise_iff_real`, `complex_schrodinger_pde_iff_real`.

## Source correspondence

* `Experiment_DiscreteWave.tex`, lines 6–13: `discreteWaveLagrangian`,
  `scalarWaveLagrangian`, `del3Pt_discreteWaveLagrangian`,
  `del3Pt_discreteWaveLagrangian_eq_zero_iff`.
* `Experiment_DiscreteWave.tex`, lines 15–24: `temporalLagrangian3Pt`,
  `gradient_temporalLagrangian3Pt_sum_eq_del3Pt`, `gradient_temporalLagrangian4Pt_sum_eq_del4Pt`.
* `ConvergenceAnalysis.tex`, lines 94–104:
  `discreteWave_fivePt_degeneracy`.
* `Experiment_DiscreteWave.tex`, lines 69–85: `travellingWave`, `discreteWaveStencilResidual`,
  `discreteWaveStencilResidual_travellingWave_iff`, `travellingWave_line83_counterexample`.
* `Experiment_SE.tex`, lines 7–44: `symplecticJ2`, `seCellCenter`,
  `seCellDt`, `seCellDx`, `seStencilShiftAvg`, `seStencilDtCntr`, `seStencilDtCntrPrinted34`,
  `seStencilDx2`, `discreteSchrodingerLagrangian`, `del4Pt_discreteSchrodingerLagrangian`,
  `del4Pt_discreteSchrodingerLagrangian_eq_zero_iff`, `experiment_SE_line34_counterexample`,
  `experiment_SE_line29_counterexample`.
* `Experiment_SE.tex`, lines 46–52:
  `complexToFieldVec2`, `complex_schrodinger_pointwise_iff_real`,
  `complex_schrodinger_pde_iff_real`.

## Formalization Notes

* **`Experiment_DiscreteWave.tex`, line 83**: The displayed dispersion relation for travelling
  wave solutions $u_{\mathrm{TW}}(t, x) = a_1 \sin(\kappa (x - c t)) + a_2 \cos(\kappa (x - c t))$
  with $\kappa = 2\pi k$ writes $\cos(k \Delta x)$ on the right-hand side instead of
  $\cos(\kappa \Delta x)$. For $\Delta t = 1/40$, $\Delta x = 1/20$, and $k = 1$ ($\kappa = 2\pi$),
  `travellingWave_line83_counterexample` constructs a real wave speed $c$ solving the printed
  dispersion relation whose travelling wave fails the discrete wave equation at $(0, 0)$.
* **Sign note in `Experiment_DiscreteWave.tex`, line 11**: With the
  paper's definition of `DEL` (`\eqref{eq:7PtDEL}`), $\mathrm{DEL}(L_d^\rf)(\mathfrak{u})$ equals
  $-\left(\frac{u^- - 2u + u^+}{\Delta t^2} - \frac{u_- - 2u + u_+}{\Delta x^2}
  + \nabla V(u)\right)$, so $0 = \mathrm{DEL}(L_d^\rf)(\mathfrak{u})$ is equivalent to
  `\eqref{eq:DiscreteWave}`.
* **`Experiment_SE.tex`, line 34**: Writes
  $u_{\Delta t,\mathrm{cntr}} = \frac{1}{8\Delta t}((u^+_+ - u^+_-) + 2(u_+ - u_-) +
  (u^-_+ - u^-_-))$
  (spatial differences scaled by $\Delta t^{-1}$ instead of temporal differences
  $((u^+_+ - u^-_+) + 2(u^+ - u^-) + (u^+_- - u^-_-))$). Only the latter equals
  $(u_{\Delta t})_{\mathrm{cntr}}$ (`seStencilShiftAvg_seCellDt`) and satisfies `\eqref{eq:DELSE}`;
  the printed expression fails `\eqref{eq:DELSE}` (`experiment_SE_line34_counterexample`).
* **`Experiment_SE.tex`, line 29**: Line 28 states $0 = \mathrm{DEL}(L_d^\rf)
  = 2 J u_{\Delta t,\mathrm{cntr}} + 2 u_{\Delta x^2} - 2(V'(\|u_\mathrm{cntr}\|^2)
  u_\mathrm{cntr})_\mathrm{cntr}$, which is equivalent to $J u_{\Delta t,\mathrm{cntr}} =
  -u_{\Delta x^2} + (V'(\|u_\mathrm{cntr}\|^2) u_\mathrm{cntr})_\mathrm{cntr}$ (matching
  `\eqref{eq:SEReal}`). Line 29 omits the minus sign on $u_{\Delta x^2}$ and reverses the sign of
  the potential term, failing when $J u_{\Delta t,\mathrm{cntr}} \neq 0$
  (`experiment_SE_line29_counterexample`).
* **Argument typo in `Experiment_SE.tex`, line 40**: Writes
  $(g(u, u^+, -u_+, u^+_+))_{\mathrm{cntr}}$ on the left-hand side instead of
  $(g(u, u^+, u_+, u^+_+))_{\mathrm{cntr}}$ (as written on line 41).
-/

@[expose] public section

open Filter InnerProductSpace Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2407_07642

/-! ### 1. Discrete Wave Equation (`Experiment_DiscreteWave.tex`) -/

section DiscreteWave

variable {d : ℕ}

/-- Three-point discrete Lagrangian density for the nonlinear wave equation on a mesh with
spacings `(dt, dx)` and potential `V : FieldVec d → ℝ`:
`L_d(u, u⁺, u₊) = (1 / (2 dt²)) ‖u⁺ - u‖² - (1 / (2 dx²)) ‖u₊ - u‖² - V(u)`. -/
noncomputable def discreteWaveLagrangian (dt dx : ℝ) (V : FieldVec d → ℝ)
    (p : ThreePtDomain d) : ℝ :=
  (1 / 2 : ℝ) * (1 / dt ^ 2) * ‖p.2.1 - p.1‖ ^ 2 -
    (1 / 2 : ℝ) * (1 / dx ^ 2) * ‖p.2.2 - p.1‖ ^ 2 - V p.1

theorem discreteWaveLagrangian_def (dt dx : ℝ) (V : FieldVec d → ℝ) (p : ThreePtDomain d) :
    discreteWaveLagrangian dt dx V p =
      (1 / 2 : ℝ) * (1 / dt ^ 2) * ‖p.2.1 - p.1‖ ^ 2 -
        (1 / 2 : ℝ) * (1 / dx ^ 2) * ‖p.2.2 - p.1‖ ^ 2 - V p.1 := rfl

/-- One-dimensional scalar specialization of `discreteWaveLagrangian` matching the displayed formula
in `Experiment_DiscreteWave.tex` line 7. -/
noncomputable def scalarWaveLagrangian (dt dx : ℝ) (V : ℝ → ℝ) (p : ThreePtDomain 1) : ℝ :=
  (1 / 2 : ℝ) * ((p.2.1 0 - p.1 0) / dt) ^ 2 -
    (1 / 2 : ℝ) * ((p.2.2 0 - p.1 0) / dx) ^ 2 - V (p.1 0)

theorem scalarWaveLagrangian_eq_discreteWaveLagrangian (dt dx : ℝ) (V : ℝ → ℝ)
    (p : ThreePtDomain 1) :
    scalarWaveLagrangian dt dx V p =
      discreteWaveLagrangian dt dx (fun u : FieldVec 1 ↦ V (u 0)) p := by
  simp only [scalarWaveLagrangian, discreteWaveLagrangian, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- Differentiability of `discreteWaveLagrangian dt dx V` when `V` is differentiable. -/
theorem differentiable_discreteWaveLagrangian (dt dx : ℝ) {V : FieldVec d → ℝ}
    (hV : Differentiable ℝ V) : Differentiable ℝ (discreteWaveLagrangian dt dx V) := by
  unfold discreteWaveLagrangian
  have h1 : Differentiable ℝ (fun p : ThreePtDomain d ↦ p.2.1 - p.1) :=
    (differentiable_fst.comp differentiable_snd).sub differentiable_fst
  have h2 : Differentiable ℝ (fun p : ThreePtDomain d ↦ p.2.2 - p.1) :=
    (differentiable_snd.comp differentiable_snd).sub differentiable_fst
  exact (((differentiable_const _).mul (h1.norm_sq ℝ)).sub
    ((differentiable_const _).mul (h2.norm_sq ℝ))).sub (hV.comp differentiable_fst)

private lemma hasFDerivAt_norm_sq_sub_left (a b : FieldVec d) :
    HasFDerivAt (fun x : FieldVec d ↦ ‖b - x‖ ^ 2)
      ((-2 : ℝ) • (innerSL ℝ (b - a))) a := by
  have hsub : HasFDerivAt (fun x : FieldVec d ↦ b - x)
      (-ContinuousLinearMap.id ℝ (FieldVec d)) a := by
    simpa using (hasFDerivAt_const b a).fun_sub (hasFDerivAt_id a)
  refine hsub.norm_sq.congr_fderiv ?_
  ext v
  simp
  ring

private lemma hasFDerivAt_norm_sq_sub_right (a b : FieldVec d) :
    HasFDerivAt (fun x : FieldVec d ↦ ‖x - a‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ (b - a))) b := by
  have hsub : HasFDerivAt (fun x : FieldVec d ↦ x - a)
      (ContinuousLinearMap.id ℝ (FieldVec d)) b := by
    simpa using (hasFDerivAt_id b).fun_sub (hasFDerivAt_const a b)
  refine hsub.norm_sq.congr_fderiv ?_
  ext v
  simp

/-- First partial gradient `∇₁ L` of `discreteWaveLagrangian`. -/
theorem grad3Pt1_discreteWaveLagrangian (dt dx : ℝ) {V : FieldVec d → ℝ}
    (p : ThreePtDomain d) (hV : DifferentiableAt ℝ V p.1) :
    grad3Pt1 (discreteWaveLagrangian dt dx V) p =
      -(1 / dt ^ 2) • (p.2.1 - p.1) + (1 / dx ^ 2) • (p.2.2 - p.1) - gradient V p.1 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hd1 := ((hasFDerivAt_norm_sq_sub_left p.1 p.2.1).const_mul ((1 / 2 : ℝ) * (1 / dt ^ 2)))
  have hd2 := ((hasFDerivAt_norm_sq_sub_left p.1 p.2.2).const_mul ((1 / 2 : ℝ) * (1 / dx ^ 2)))
  have htot : HasFDerivAt (fun x ↦ discreteWaveLagrangian dt dx V (x, p.2.1, p.2.2))
      ((((1 / 2 : ℝ) * (1 / dt ^ 2)) • ((-2 : ℝ) • innerSL ℝ (p.2.1 - p.1)) -
        ((1 / 2 : ℝ) * (1 / dx ^ 2)) • ((-2 : ℝ) • innerSL ℝ (p.2.2 - p.1))) -
        fderiv ℝ V p.1) p.1 :=
    (hd1.fun_sub hd2).fun_sub hV.hasFDerivAt
  rw [grad3Pt1_def, gradient, gradient, htot.fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, toDual_symm_apply,
    inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Second partial gradient `∇₂ L` of `discreteWaveLagrangian`. -/
theorem grad3Pt2_discreteWaveLagrangian (dt dx : ℝ) (V : FieldVec d → ℝ) (p : ThreePtDomain d) :
    grad3Pt2 (discreteWaveLagrangian dt dx V) p = (1 / dt ^ 2) • (p.2.1 - p.1) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hd1 := ((hasFDerivAt_norm_sq_sub_right p.1 p.2.1).const_mul ((1 / 2 : ℝ) * (1 / dt ^ 2)))
  have hc : HasFDerivAt (fun _ : FieldVec d ↦
      (1 / 2 : ℝ) * (1 / dx ^ 2) * ‖p.2.2 - p.1‖ ^ 2 + V p.1) 0 p.2.1 :=
    hasFDerivAt_const (𝕜 := ℝ) _ p.2.1
  have htot : HasFDerivAt (fun x ↦ discreteWaveLagrangian dt dx V (p.1, x, p.2.2))
      (((1 / 2 : ℝ) * (1 / dt ^ 2)) • ((2 : ℝ) • innerSL ℝ (p.2.1 - p.1)) - 0) p.2.1 := by
    convert hd1.fun_sub hc using 2 with x
    simp [discreteWaveLagrangian]; ring
  rw [grad3Pt2_def, gradient, htot.fderiv]
  simp only [sub_apply, smul_apply, zero_apply, smul_eq_mul, innerSL_apply_apply,
    toDual_symm_apply, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Third partial gradient `∇₃ L` of `discreteWaveLagrangian`. -/
theorem grad3Pt3_discreteWaveLagrangian (dt dx : ℝ) (V : FieldVec d → ℝ) (p : ThreePtDomain d) :
    grad3Pt3 (discreteWaveLagrangian dt dx V) p = -(1 / dx ^ 2) • (p.2.2 - p.1) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hd2 := ((hasFDerivAt_norm_sq_sub_right p.1 p.2.2).const_mul ((1 / 2 : ℝ) * (1 / dx ^ 2)))
  have hc : HasFDerivAt (fun _ : FieldVec d ↦
      (1 / 2 : ℝ) * (1 / dt ^ 2) * ‖p.2.1 - p.1‖ ^ 2 - V p.1) 0 p.2.2 :=
    hasFDerivAt_const (𝕜 := ℝ) _ p.2.2
  have htot : HasFDerivAt (fun x ↦ discreteWaveLagrangian dt dx V (p.1, p.2.1, x))
      (0 - ((1 / 2 : ℝ) * (1 / dx ^ 2)) • ((2 : ℝ) • innerSL ℝ (p.2.2 - p.1))) p.2.2 := by
    convert hc.fun_sub hd2 using 2 with x
    simp [discreteWaveLagrangian]; ring
  rw [grad3Pt3_def, gradient, htot.fderiv]
  simp only [sub_apply, smul_apply, zero_apply, smul_eq_mul, innerSL_apply_apply,
    toDual_symm_apply, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Exact discrete Euler–Lagrange operator `DEL(L_d^ref)(u)` for the discrete wave Lagrangian
(Eq. `eq:DiscreteWave`). -/
theorem del3Pt_discreteWaveLagrangian (dt dx : ℝ) {V : FieldVec d → ℝ}
    (s : SevenPtStencil d) (hV : DifferentiableAt ℝ V (s 0)) :
    del3Pt (discreteWaveLagrangian dt dx V) s =
      -((1 / dt ^ 2) • (s 3 - (2 : ℝ) • s 0 + s 1) -
        (1 / dx ^ 2) • (s 5 - (2 : ℝ) • s 0 + s 2) + gradient V (s 0)) := by
  rw [del3Pt_def, grad3Pt1_discreteWaveLagrangian dt dx (pr7Pt1 s) hV,
    grad3Pt2_discreteWaveLagrangian dt dx V (pr7Pt2 s),
    grad3Pt3_discreteWaveLagrangian dt dx V (pr7Pt3 s)]
  simp only [pr7Pt1_def, pr7Pt2_def, pr7Pt3_def]
  module

/-- Equivalence between `DEL(L_d^ref)(u) = 0` and the discrete wave equation Eq. `eq:DiscreteWave`.
-/
theorem del3Pt_discreteWaveLagrangian_eq_zero_iff (dt dx : ℝ) {V : FieldVec d → ℝ}
    (s : SevenPtStencil d) (hV : DifferentiableAt ℝ V (s 0)) :
    del3Pt (discreteWaveLagrangian dt dx V) s = 0 ↔
      (1 / dt ^ 2) • (s 3 - (2 : ℝ) • s 0 + s 1) -
        (1 / dx ^ 2) • (s 5 - (2 : ℝ) • s 0 + s 2) + gradient V (s 0) = 0 := by
  rw [del3Pt_discreteWaveLagrangian dt dx s hV, neg_eq_zero]

/-- One-dimensional scalar specialization of `del3Pt_discreteWaveLagrangian` for `V(u) = (1/2) u^2`
(`Experiment_DiscreteWave.tex` lines 7 and 11). -/
theorem del3Pt_scalarWaveLagrangian_quadratic (dt dx : ℝ) (s : SevenPtStencil 1) :
    del3Pt (scalarWaveLagrangian dt dx (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2)) s 0 =
      -((s 3 0 - 2 * s 0 0 + s 1 0) / dt ^ 2 -
        (s 5 0 - 2 * s 0 0 + s 2 0) / dx ^ 2 + s 0 0) := by
  have heq : scalarWaveLagrangian dt dx (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) =
      discreteWaveLagrangian dt dx (fun u : FieldVec 1 ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) := by
    ext p
    rw [scalarWaveLagrangian_eq_discreteWaveLagrangian]
    simp [EuclideanSpace.norm_sq_eq]
  have hV : DifferentiableAt ℝ (fun u : FieldVec 1 ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (s 0) :=
    ((differentiable_id.norm_sq ℝ).const_mul (1 / 2 : ℝ)).differentiableAt
  have hgrad : gradient (fun u : FieldVec 1 ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (s 0) = s 0 := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hd : HasFDerivAt (fun u : FieldVec 1 ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) _ (s 0) :=
      ((hasFDerivAt_id (s 0)).norm_sq).const_mul (1 / 2 : ℝ)
    rw [gradient, hd.fderiv, toDual_symm_apply]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply, id_eq]
    ring
  rw [heq, del3Pt_discreteWaveLagrangian dt dx s hV, hgrad]
  simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Temporally reduced Lagrangian `L_{d,Δx}(U, V) = ∑_j L_d(U_j, V_j, U_{j+1})` for a three-point
discrete Lagrangian density on a periodic spatial mesh `ZMod Nx → FieldVec d` (Eq. `eq:DELLdx`). -/
def temporalLagrangian3Pt {Nx : ℕ} [NeZero Nx]
    (L : ThreePtDomain d → ℝ) (U V : ZMod Nx → FieldVec d) : ℝ :=
  ∑ j : ZMod Nx, L (U j, V j, U (j + 1))

theorem temporalLagrangian3Pt_def {Nx : ℕ} [NeZero Nx]
    (L : ThreePtDomain d → ℝ) (U V : ZMod Nx → FieldVec d) :
    temporalLagrangian3Pt L U V = ∑ j : ZMod Nx, L (U j, V j, U (j + 1)) := rfl

private lemma gradient_add_at_ex {f g : FieldVec d → ℝ} {x : FieldVec d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y + g y) x = gradient f x + gradient g x := by
  simp only [gradient, fderiv_fun_add hf hg, map_add]

private lemma zmod_one_ne_zero_ex {N : ℕ} (hN : 3 ≤ N) : (1 : ZMod N) ≠ 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  intro h; have hval := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one] at hval; exact one_ne_zero hval

private lemma add_one_ne_self_ex {N : ℕ} (hN : 3 ≤ N) (a : ZMod N) : a + 1 ≠ a :=
  fun h ↦ zmod_one_ne_zero_ex hN (by simpa using congrArg (· - a) h)

private lemma sub_one_ne_self_ex {N : ℕ} (hN : 3 ≤ N) (a : ZMod N) : a - 1 ≠ a :=
  fun h ↦ add_one_ne_self_ex hN a (eq_add_of_sub_eq h).symm

private lemma gradient_finset_sum_ex {ι : Type*} (s : Finset ι) (f : ι → FieldVec d → ℝ)
    (x : FieldVec d) (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    gradient (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, gradient (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradient_fun_const]
  | insert a s ha ih =>
    have hs_diff : ∀ k ∈ s, DifferentiableAt ℝ (f k) x :=
      fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert ha]
    rw [gradient_add_at_ex (hf a (Finset.mem_insert_self a s))
        (DifferentiableAt.fun_sum hs_diff),
      ih hs_diff]

private lemma differentiable_update_apply_ex {ι : Type*} [DecidableEq ι]
    (W : ι → FieldVec d) (j k : ι) :
    Differentiable ℝ (fun x : FieldVec d ↦ Function.update W j x k) := by
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

/-- Temporal Euler–Lagrange identity Eq. `eq:DELLdx` for three-point discrete Lagrangians: the
partial gradient of `L_{d,Δx}(U^{i-1}, U^i) + L_{d,Δx}(U^i, U^{i+1})` with respect to `U^i_j`
equals `del3Pt L (meshStencil7 u i j)`. -/
theorem gradient_temporalLagrangian3Pt_sum_eq_del3Pt {Nt Nx : ℕ} [NeZero Nx]
    (hNx : 3 ≤ Nx) {L : ThreePtDomain d → ℝ} (hL : Differentiable ℝ L)
    (u : ZMod Nt × ZMod Nx → FieldVec d) (i : ZMod Nt) (j : ZMod Nx) :
    gradient (fun x ↦
      temporalLagrangian3Pt L (fun k ↦ u (i - 1, k)) (Function.update (fun k ↦ u (i, k)) j x) +
      temporalLagrangian3Pt L (Function.update (fun k ↦ u (i, k)) j x) (fun k ↦ u (i + 1, k)))
      (u (i, j)) = del3Pt L (meshStencil7 u i j) := by
  classical
  let Uprev : ZMod Nx → FieldVec d := fun k ↦ u (i - 1, k)
  let Ucurr : ZMod Nx → FieldVec d := fun k ↦ u (i, k)
  let Unext : ZMod Nx → FieldVec d := fun k ↦ u (i + 1, k)
  let f : ZMod Nx → FieldVec d → ℝ := fun k x ↦
    L (Uprev k, Function.update Ucurr j x k, Uprev (k + 1)) +
    L (Function.update Ucurr j x k, Unext k, Function.update Ucurr j x (k + 1))
  have hf_diff : ∀ k ∈ (Finset.univ : Finset (ZMod Nx)), DifferentiableAt ℝ (f k) (u (i, j)) := by
    intro k _
    have hupd0 := differentiable_update_apply_ex Ucurr j k
    have hupd1 := differentiable_update_apply_ex Ucurr j (k + 1)
    exact ((hL.comp ((differentiable_const _).prodMk (hupd0.prodMk (differentiable_const _)))).add
      (hL.comp (hupd0.prodMk ((differentiable_const _).prodMk hupd1)))).differentiableAt
  have hsum_eq : (fun x ↦ temporalLagrangian3Pt L Uprev (Function.update Ucurr j x) +
      temporalLagrangian3Pt L (Function.update Ucurr j x) Unext) =
      fun x ↦ ∑ k : ZMod Nx, f k x := by
    ext x; simp [temporalLagrangian3Pt, f, Finset.sum_add_distrib]
  rw [hsum_eq, gradient_finset_sum_ex Finset.univ f (u (i, j)) hf_diff]
  have hjne : j ≠ j - 1 := (sub_one_ne_self_ex hNx j).symm
  have hsupp : ∀ k ∈ (Finset.univ : Finset (ZMod Nx)), k ∉ ({j, j - 1} : Finset (ZMod Nx)) →
      gradient (f k) (u (i, j)) = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk1 : k + 1 ≠ j := fun h ↦ hk.2 (eq_sub_of_add_eq h)
    have hconst : f k = fun _ ↦ f k (u (i, j)) := funext fun x ↦ by
      simp [f, Ucurr, Function.update_of_ne hk.1, Function.update_of_ne hk1]
    rw [hconst, gradient_fun_const]
  rw [← Finset.sum_subset (Finset.subset_univ {j, j - 1}) hsupp,
    Finset.sum_insert (by simp [hjne]), Finset.sum_singleton]
  have hjp1_ne : j + 1 ≠ j := add_one_ne_self_ex hNx j
  have hjm1_ne : j - 1 ≠ j := sub_one_ne_self_ex hNx j
  have hfj : f j = fun x ↦
      L (u (i - 1, j), x, u (i - 1, j + 1)) + L (x, u (i + 1, j), u (i, j + 1)) := by
    ext x
    simp [f, Uprev, Ucurr, Unext, Function.update_self, Function.update_of_ne hjp1_ne]
  have hfjm1 : f (j - 1) = fun x ↦
      L (u (i - 1, j - 1), u (i, j - 1), u (i - 1, j - 1 + 1)) +
      L (u (i, j - 1), u (i + 1, j - 1), x) := by
    ext x
    simp [f, Uprev, Ucurr, Unext, sub_add_cancel, Function.update_self,
      Function.update_of_ne hjm1_ne]
  have hg1 : gradient (fun x ↦ L (u (i - 1, j), x, u (i - 1, j + 1))) (u (i, j)) =
      grad3Pt2 L (pr7Pt2 (meshStencil7 u i j)) := rfl
  have hg2 : gradient (fun x ↦ L (x, u (i + 1, j), u (i, j + 1))) (u (i, j)) =
      grad3Pt1 L (pr7Pt1 (meshStencil7 u i j)) := rfl
  have hg3 : gradient (fun x ↦ L (u (i, j - 1), u (i + 1, j - 1), x)) (u (i, j)) =
      grad3Pt3 L (pr7Pt3 (meshStencil7 u i j)) := rfl
  have hd1 : DifferentiableAt ℝ (fun x ↦ L (u (i - 1, j), x, u (i - 1, j + 1))) (u (i, j)) :=
    (hL.comp ((differentiable_const _).prodMk
      (differentiable_id.prodMk (differentiable_const _)))).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun x ↦ L (x, u (i + 1, j), u (i, j + 1))) (u (i, j)) :=
    (hL.comp (differentiable_id.prodMk (differentiable_const _))).differentiableAt
  have hd3 : DifferentiableAt ℝ
      (fun x ↦ L (u (i, j - 1), u (i + 1, j - 1), x)) (u (i, j)) :=
    (hL.comp ((differentiable_const _).prodMk
      ((differentiable_const _).prodMk differentiable_id))).differentiableAt
  rw [hfj, hfjm1, gradient_add_at_ex hd1 hd2,
    gradient_add_at_ex (differentiable_const _).differentiableAt hd3,
    gradient_fun_const, zero_add, hg1, hg2, hg3, del3Pt_def]
  abel

/-- Temporal Euler–Lagrange identity Eq. `eq:DELLdx` for four-point discrete Lagrangians,
obtained by combining `gradient_temporalLagrangian4Pt_second` and
`neg_gradient_temporalLagrangian4Pt_first`. -/
theorem gradient_temporalLagrangian4Pt_sum_eq_del4Pt {Nt Nx : ℕ} [NeZero Nx]
    (hNx : 3 ≤ Nx) {L : FourPtDomain d → ℝ} (hL : Differentiable ℝ L)
    (u : ZMod Nt × ZMod Nx → FieldVec d) (i : ZMod Nt) (j : ZMod Nx) :
    gradient (fun x ↦
      temporalLagrangian4Pt L (fun k ↦ u (i - 1, k)) (Function.update (fun k ↦ u (i, k)) j x) +
      temporalLagrangian4Pt L (Function.update (fun k ↦ u (i, k)) j x) (fun k ↦ u (i + 1, k)))
      (u (i, j)) = del4Pt L (meshStencil9 u i j) := by
  have hd1 : DifferentiableAt ℝ (fun x ↦
      temporalLagrangian4Pt L (fun k ↦ u (i - 1, k)) (Function.update (fun k ↦ u (i, k)) j x))
      (u (i, j)) := by
    refine (Differentiable.fun_sum fun k _ ↦ ?_).differentiableAt
    exact hL.comp ((differentiable_const _).prodMk ((differentiable_update_apply_ex _ j k).prodMk
      ((differentiable_const _).prodMk (differentiable_update_apply_ex _ j (k + 1)))))
  have hd2 : DifferentiableAt ℝ (fun x ↦
      temporalLagrangian4Pt L (Function.update (fun k ↦ u (i, k)) j x) (fun k ↦ u (i + 1, k)))
      (u (i, j)) := by
    refine (Differentiable.fun_sum fun k _ ↦ ?_).differentiableAt
    exact hL.comp ((differentiable_update_apply_ex _ j k).prodMk ((differentiable_const _).prodMk
      ((differentiable_update_apply_ex _ j (k + 1)).prodMk (differentiable_const _))))
  rw [gradient_add_at_ex hd1 hd2, gradient_temporalLagrangian4Pt_second hNx hL u i j,
    ← neg_neg (gradient _ (u (i, j))), neg_gradient_temporalLagrangian4Pt_first hNx hL u i j,
    del4Pt_eq_mmPlus4Pt_sub_mmMinus4Pt]
  abel

/-- **Five-point stencil degeneracy (`ConvergenceAnalysis.tex`, Remark `rem:OmegaPre`)**: for the
linear wave Lagrangian (`V = 0`), `DEL(L_d^ref)(s)` is independent of the diagonal corner stencil
entries `s 4` (`u⁻₊`) and `s 6` (`u⁺₋`). -/
theorem discreteWave_fivePt_degeneracy (dt dx : ℝ) (s : SevenPtStencil d) (r₁ r₂ : FieldVec d) :
    del3Pt (discreteWaveLagrangian dt dx (fun _ ↦ 0)) ![s 0, s 1, s 2, s 3, r₁, s 5, r₂] =
      del3Pt (discreteWaveLagrangian dt dx (fun _ ↦ 0)) s := by
  have h0 : DifferentiableAt ℝ (fun _ : FieldVec d ↦ (0 : ℝ)) (s 0) := differentiableAt_const 0
  rw [del3Pt_discreteWaveLagrangian dt dx ![s 0, s 1, s 2, s 3, r₁, s 5, r₂] h0,
    del3Pt_discreteWaveLagrangian dt dx s h0]
  simp

/-- Continuous travelling wave ansatz `u_TW(t, x) = a₁ sin(κ (x - c t)) + a₂ cos(κ (x - c t))`
(`Experiment_DiscreteWave.tex` line 81). -/
noncomputable def travellingWave (a₁ a₂ κ c : ℝ) (t x : ℝ) : ℝ :=
  a₁ * Real.sin (κ * (x - c * t)) + a₂ * Real.cos (κ * (x - c * t))

/-- Residual of the continuous-interpolation discrete wave equation
`(u(t - Δt, x) - 2 u(t, x) + u(t + Δt, x)) / Δt² -`
`(u(t, x - Δx) - 2 u(t, x) + u(t, x + Δx)) / Δx² + u(t, x)`
(`Experiment_DiscreteWave.tex` lines 73–78). -/
noncomputable def discreteWaveStencilResidual (dt dx : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (u (t - dt) x - 2 * u t x + u (t + dt) x) / dt ^ 2 -
    (u t (x - dx) - 2 * u t x + u t (x + dx)) / dx ^ 2 + u t x

private lemma trig_second_diff (a₁ a₂ θ δ : ℝ) :
    (a₁ * Real.sin (θ - δ) + a₂ * Real.cos (θ - δ)) -
      2 * (a₁ * Real.sin θ + a₂ * Real.cos θ) +
      (a₁ * Real.sin (θ + δ) + a₂ * Real.cos (θ + δ)) =
      2 * (Real.cos δ - 1) * (a₁ * Real.sin θ + a₂ * Real.cos θ) := by
  rw [Real.sin_sub, Real.sin_add, Real.cos_sub, Real.cos_add]
  ring

/-- Exact evaluation of `discreteWaveStencilResidual` on `travellingWave a₁ a₂ κ c`. -/
theorem discreteWaveStencilResidual_travellingWave_eq (dt dx a₁ a₂ κ c t x : ℝ) :
    discreteWaveStencilResidual dt dx (travellingWave a₁ a₂ κ c) t x =
      (2 * (Real.cos (κ * c * dt) - 1) / dt ^ 2 -
        2 * (Real.cos (κ * dx) - 1) / dx ^ 2 + 1) * travellingWave a₁ a₂ κ c t x := by
  unfold discreteWaveStencilResidual travellingWave
  have ht : κ * (x - c * (t - dt)) = κ * (x - c * t) + κ * c * dt := by ring
  have ht' : κ * (x - c * (t + dt)) = κ * (x - c * t) - κ * c * dt := by ring
  have hx : κ * (x - dx - c * t) = κ * (x - c * t) - κ * dx := by ring
  have hx' : κ * (x + dx - c * t) = κ * (x - c * t) + κ * dx := by ring
  rw [ht, ht', hx, hx']
  have h1 := trig_second_diff a₁ a₂ (κ * (x - c * t)) (κ * c * dt)
  have h2 := trig_second_diff a₁ a₂ (κ * (x - c * t)) (κ * dx)
  have h1' : (a₁ * Real.sin (κ * (x - c * t) + κ * c * dt) +
      a₂ * Real.cos (κ * (x - c * t) + κ * c * dt)) -
      2 * (a₁ * Real.sin (κ * (x - c * t)) + a₂ * Real.cos (κ * (x - c * t))) +
      (a₁ * Real.sin (κ * (x - c * t) - κ * c * dt) +
      a₂ * Real.cos (κ * (x - c * t) - κ * c * dt)) =
      2 * (Real.cos (κ * c * dt) - 1) *
        (a₁ * Real.sin (κ * (x - c * t)) + a₂ * Real.cos (κ * (x - c * t))) := by
    linarith [h1]
  rw [h1', h2]
  ring

/-- **Exact travelling-wave dispersion relation (`Experiment_DiscreteWave.tex`, line 83)**:
for `dt ≠ 0`, `dx ≠ 0`, `κ ≠ 0`, and nontrivial amplitude `(a₁ ≠ 0 ∨ a₂ ≠ 0)`, `travellingWave`
solves the discrete wave functional equation for all `(t, x)` if and only if
`cos(κ c Δt) = 1 - Δt² / 2 + (Δt² / Δx²)(cos(κ Δx) - 1)`. -/
theorem discreteWaveStencilResidual_travellingWave_iff {dt dx a₁ a₂ κ c : ℝ}
    (hdt : dt ≠ 0) (hdx : dx ≠ 0) (hκ : κ ≠ 0) (hamp : a₁ ≠ 0 ∨ a₂ ≠ 0) :
    (∀ t x : ℝ, discreteWaveStencilResidual dt dx (travellingWave a₁ a₂ κ c) t x = 0) ↔
      Real.cos (κ * c * dt) = 1 - dt ^ 2 / 2 + (dt ^ 2 / dx ^ 2) * (Real.cos (κ * dx) - 1) := by
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  have hfactor : 2 * (Real.cos (κ * c * dt) - 1) / dt ^ 2 -
      2 * (Real.cos (κ * dx) - 1) / dx ^ 2 + 1 = 0 ↔
      Real.cos (κ * c * dt) = 1 - dt ^ 2 / 2 + (dt ^ 2 / dx ^ 2) * (Real.cos (κ * dx) - 1) := by
    constructor
    · intro h
      have h' : dt ^ 2 * (2 * (Real.cos (κ * c * dt) - 1) / dt ^ 2 -
          2 * (Real.cos (κ * dx) - 1) / dx ^ 2 + 1) = 0 := by rw [h, mul_zero]
      field_simp [hdt2, hdx2] at h' ⊢
      linarith
    · intro h
      rw [h]
      field_simp [hdt2, hdx2]
      ring
  constructor
  · intro hall
    have hnonzero : ∃ t x : ℝ, travellingWave a₁ a₂ κ c t x ≠ 0 := by
      rcases eq_or_ne a₂ 0 with rfl | ha2
      · have ha1 : a₁ ≠ 0 := hamp.resolve_right (not_not.mpr rfl)
        refine ⟨0, Real.pi / (2 * κ), ?_⟩
        have harg : κ * (Real.pi / (2 * κ) - c * 0) = Real.pi / 2 := by
          rw [mul_zero, sub_zero]
          field_simp [hκ]
        rw [travellingWave, harg, Real.sin_pi_div_two]
        simp [ha1]
      · refine ⟨0, 0, ?_⟩
        simp [travellingWave, ha2]
    rcases hnonzero with ⟨t, x, htw⟩
    have heq := hall t x
    rw [discreteWaveStencilResidual_travellingWave_eq] at heq
    exact hfactor.mp ((mul_eq_zero.mp heq).resolve_right htw)
  · intro hdisp t x
    rw [discreteWaveStencilResidual_travellingWave_eq, hfactor.mpr hdisp, zero_mul]

/-- **Counterexample to `Experiment_DiscreteWave.tex` line 83**: with the paper's mesh spacings
`Δt = 1/40`, `Δx = 1/20` and wave number `k = 1` (`κ = 2π`), there exists a real wave speed `c`
solving the printed dispersion equation with `cos(k Δx)` on the right-hand side whose
travelling wave `u_TW(t, x) = cos(2π (x - c t))` fails `discreteWaveStencilResidual = 0` at
`(0, 0)`. -/
theorem travellingWave_line83_counterexample :
    let dt : ℝ := 1 / 40
    let dx : ℝ := 1 / 20
    let k : ℤ := 1
    let κ : ℝ := 2 * Real.pi * (k : ℝ)
    ∃ c : ℝ,
      Real.cos (κ * c * dt) =
        1 - dt ^ 2 / 2 + (dt ^ 2 / dx ^ 2) * (Real.cos ((k : ℝ) * dx) - 1) ∧
      discreteWaveStencilResidual dt dx (travellingWave 0 1 κ c) 0 0 ≠ 0 := by
  dsimp only
  set rhs : ℝ := 1 - (1 / 40 : ℝ) ^ 2 / 2 +
    ((1 / 40 : ℝ) ^ 2 / (1 / 20 : ℝ) ^ 2) * (Real.cos ((1 : ℤ) * (1 / 20 : ℝ)) - 1)
  have hcos_le : Real.cos (1 / 20 : ℝ) ≤ 1 := Real.cos_le_one _
  have hcos_gt : 0 < Real.cos (1 / 20 : ℝ) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_gt_three]
  have hrhs_le : rhs ≤ 1 := by
    dsimp [rhs]; nlinarith
  have hrhs_ge : 0 ≤ rhs := by
    dsimp [rhs]; nlinarith
  have hcont : ContinuousOn (fun c : ℝ ↦ Real.cos (2 * Real.pi * (1 : ℤ) * c * (1 / 40 : ℝ)))
      (Icc 0 10) :=
    (Real.continuous_cos.comp (by fun_prop)).continuousOn
  have h0 : Real.cos (2 * Real.pi * (1 : ℤ) * 0 * (1 / 40 : ℝ)) = 1 := by simp
  have h10 : Real.cos (2 * Real.pi * (1 : ℤ) * 10 * (1 / 40 : ℝ)) = 0 := by
    have : 2 * Real.pi * (1 : ℤ) * 10 * (1 / 40 : ℝ) = Real.pi / 2 := by push_cast; ring
    rw [this, Real.cos_pi_div_two]
  have hmem : rhs ∈ Icc (Real.cos (2 * Real.pi * (1 : ℤ) * 10 * (1 / 40 : ℝ)))
      (Real.cos (2 * Real.pi * (1 : ℤ) * 0 * (1 / 40 : ℝ))) := by
    rw [h0, h10]; exact ⟨hrhs_ge, hrhs_le⟩
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 10) hcont hmem
  dsimp only at hc
  refine ⟨c, hc, ?_⟩
  rw [discreteWaveStencilResidual_travellingWave_eq, hc]
  have htw0 : travellingWave 0 1 (2 * Real.pi * (1 : ℤ)) c 0 0 = 1 := by
    simp [travellingWave]
  rw [htw0, mul_one]
  have harg1 : (1 : ℤ) * (1 / 20 : ℝ) = (1 / 20 : ℝ) := by norm_num
  have harg2 : 2 * Real.pi * (1 : ℤ) * (1 / 20 : ℝ) = Real.pi / 10 := by push_cast; ring
  dsimp only [rhs]
  rw [harg1, harg2]
  have hanti : Real.cos (Real.pi / 10) < Real.cos (1 / 20 : ℝ) := by
    refine Real.strictAntiOn_cos ?_ ?_ ?_
    · exact ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
    · exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    · linarith [Real.pi_gt_three]
  intro heq
  have hdiff : ((1 / 40 : ℝ) ^ 2 / (1 / 20 : ℝ) ^ 2) *
      (Real.cos (1 / 20 : ℝ) - Real.cos (Real.pi / 10)) = 0 := by
    field_simp at heq ⊢
    linarith
  have hpos : (0 : ℝ) < (1 / 40 : ℝ) ^ 2 / (1 / 20 : ℝ) ^ 2 := by norm_num
  linarith [mul_pos hpos (sub_pos.mpr hanti)]

end DiscreteWave

/-! ### 2. Discrete Schrödinger Equation (`Experiment_SE.tex`) -/

section DiscreteSchrodinger

/-- Standard `2 × 2` symplectic matrix `J = [[0, -1], [1, 0]]` on `FieldVec 2`
(`Experiment_SE.tex` line 15). -/
noncomputable def symplecticJ2 : FieldVec 2 →L[ℝ] FieldVec 2 :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      else EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))

@[simp, grind =] theorem symplecticJ2_apply_0 (v : FieldVec 2) : symplecticJ2 v 0 = -v 1 := by
  simp [symplecticJ2]

@[simp, grind =] theorem symplecticJ2_apply_1 (v : FieldVec 2) : symplecticJ2 v 1 = v 0 := by
  simp [symplecticJ2]

theorem symplecticJ2_sq (v : FieldVec 2) : symplecticJ2 (symplecticJ2 v) = -v := by
  ext i; fin_cases i <;> simp

theorem inner_symplecticJ2_left (u v : FieldVec 2) :
    inner ℝ (symplecticJ2 u) v = -inner ℝ u (symplecticJ2 v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    symplecticJ2_apply_0, symplecticJ2_apply_1]
  ring

theorem inner_symplecticJ2_self (u : FieldVec 2) : inner ℝ u (symplecticJ2 u) = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    symplecticJ2_apply_0, symplecticJ2_apply_1]
  ring

/-- Four-point cell average `u_cntr = (1 / 4)(u + u⁺ + u₊ + u⁺₊)` (`Experiment_SE.tex` line 16). -/
noncomputable def seCellCenter {d : ℕ} (p : FourPtDomain d) : FieldVec d :=
  (1 / 4 : ℝ) • (p.1 + p.2.1 + p.2.2.1 + p.2.2.2)

/-- Four-point cell temporal finite difference
`u_{Δt} = (1 / (2 Δt))((u⁺₊ - u₊) + (u⁺ - u))` (`Experiment_SE.tex` line 20). -/
noncomputable def seCellDt {d : ℕ} (dt : ℝ) (p : FourPtDomain d) : FieldVec d :=
  (1 / (2 * dt)) • ((p.2.2.2 - p.2.2.1) + (p.2.1 - p.1))

/-- Four-point cell spatial finite difference
`u_{Δx} = (1 / (2 Δx))((u⁺₊ - u⁺) + (u₊ - u))` (`Experiment_SE.tex` line 21). -/
noncomputable def seCellDx {d : ℕ} (dx : ℝ) (p : FourPtDomain d) : FieldVec d :=
  (1 / (2 * dx)) • ((p.2.2.2 - p.2.1) + (p.2.2.1 - p.1))

/-- Nine-point stencil shift-average
`(g(u, u⁺, u₊, u⁺₊))_cntr = (1 / 4)(evaluate + shift⁻ + shift₋ + shift⁻₋)(g)`
(`Experiment_SE.tex` lines 40–42). -/
noncomputable def seStencilShiftAvg {d : ℕ} (g : FourPtDomain d → FieldVec d)
    (s : NinePtStencil d) : FieldVec d :=
  (1 / 4 : ℝ) • (g (pr9Pt1 s) + g (pr9Pt2 s) + g (pr9Pt3 s) + g (pr9Pt4 s))

/-- Corrected nine-point central temporal difference
`u_{Δt,cntr} = (1 / (8 Δt))((u⁺₊ - u⁻₊) + 2(u⁺ - u⁻) + (u⁺₋ - u⁻₋)) = (u_{Δt})_cntr`
(matching `Experiment_SE.tex` lines 28 and 44; line 34 reverses the difference indices). -/
noncomputable def seStencilDtCntr {d : ℕ} (dt : ℝ) (s : NinePtStencil d) : FieldVec d :=
  (1 / (8 * dt)) • ((s 3 - s 5) + (2 : ℝ) • (s 1 - s 4) + (s 7 - s 8))

/-- Literally printed expression on `Experiment_SE.tex` line 34:
`(1 / (8 Δt))((u⁺₊ - u⁺₋) + 2(u₊ - u₋) + (u⁻₊ - u⁻₋))`. -/
noncomputable def seStencilDtCntrPrinted34 {d : ℕ} (dt : ℝ) (s : NinePtStencil d) : FieldVec d :=
  (1 / (8 * dt)) • ((s 3 - s 7) + (2 : ℝ) • (s 2 - s 6) + (s 5 - s 8))

/-- Nine-point central spatial second difference
`u_{Δx²} = (1 / (4 Δx²))((u⁺₊ - 2 u⁺ + u⁺₋) + 2(u₊ - 2 u + u₋) + (u⁻₊ - 2 u⁻ + u⁻₋))`
(`Experiment_SE.tex` lines 35–39). -/
noncomputable def seStencilDx2 {d : ℕ} (dx : ℝ) (s : NinePtStencil d) : FieldVec d :=
  (1 / (4 * dx ^ 2)) •
    ((s 3 - (2 : ℝ) • s 1 + s 7) + (2 : ℝ) • (s 2 - (2 : ℝ) • s 0 + s 6) +
      (s 5 - (2 : ℝ) • s 4 + s 8))

/-- Identity `(u_{Δt})_cntr = u_{Δt,cntr}` (`Experiment_SE.tex` line 44). -/
theorem seStencilShiftAvg_seCellDt {d : ℕ} (dt : ℝ) (s : NinePtStencil d) :
    seStencilShiftAvg (seCellDt dt) s = seStencilDtCntr dt s := by
  simp only [seStencilShiftAvg, seCellDt, seStencilDtCntr, pr9Pt1_def, pr9Pt2_def,
    pr9Pt3_def, pr9Pt4_def]
  module

/-- Discrete four-point Lagrangian density for the nonlinear Schrödinger equation
`L_d^ref(u, u⁺, u₊, u⁺₊) = u_cntr^T J u_{Δt} - ‖u_{Δx}‖² - V(‖u_cntr‖²)`
(`Experiment_SE.tex` lines 7–11). -/
noncomputable def discreteSchrodingerLagrangian (dt dx : ℝ) (V : ℝ → ℝ)
    (p : FourPtDomain 2) : ℝ :=
  inner ℝ (seCellCenter p) (symplecticJ2 (seCellDt dt p)) -
    ‖seCellDx dx p‖ ^ 2 - V (‖seCellCenter p‖ ^ 2)

theorem discreteSchrodingerLagrangian_def (dt dx : ℝ) (V : ℝ → ℝ) (p : FourPtDomain 2) :
    discreteSchrodingerLagrangian dt dx V p =
      inner ℝ (seCellCenter p) (symplecticJ2 (seCellDt dt p)) -
        ‖seCellDx dx p‖ ^ 2 - V (‖seCellCenter p‖ ^ 2) := rfl

private lemma hasFDerivAt_seCellCenter (p : FourPtDomain 2) :
    HasFDerivAt seCellCenter ((1 / 4 : ℝ) •
      (ContinuousLinearMap.fst ℝ (FieldVec 2) (ThreePtDomain 2) +
       (ContinuousLinearMap.fst ℝ (FieldVec 2) (TwoPtDomain 2)).comp
         (ContinuousLinearMap.snd ℝ (FieldVec 2) (ThreePtDomain 2)) +
       (ContinuousLinearMap.fst ℝ (FieldVec 2) (FieldVec 2)).comp
         ((ContinuousLinearMap.snd ℝ (FieldVec 2) (TwoPtDomain 2)).comp
           (ContinuousLinearMap.snd ℝ (FieldVec 2) (ThreePtDomain 2))) +
       (ContinuousLinearMap.snd ℝ (FieldVec 2) (FieldVec 2)).comp
         ((ContinuousLinearMap.snd ℝ (FieldVec 2) (TwoPtDomain 2)).comp
           (ContinuousLinearMap.snd ℝ (FieldVec 2) (ThreePtDomain 2))))) p := by
  unfold seCellCenter
  exact (((hasFDerivAt_fst.add (hasFDerivAt_fst.comp p hasFDerivAt_snd)).add
    (hasFDerivAt_fst.comp p (hasFDerivAt_snd.comp p hasFDerivAt_snd))).add
    (hasFDerivAt_snd.comp p (hasFDerivAt_snd.comp p hasFDerivAt_snd))).const_smul (1 / 4 : ℝ)

private lemma hasFDerivAt_seCellDt (dt : ℝ) (p : FourPtDomain 2) :
    HasFDerivAt (seCellDt dt) ((1 / (2 * dt)) •
      (((ContinuousLinearMap.snd ℝ (FieldVec 2) (FieldVec 2)).comp
          ((ContinuousLinearMap.snd ℝ (FieldVec 2) (TwoPtDomain 2)).comp
            (ContinuousLinearMap.snd ℝ (FieldVec 2) (ThreePtDomain 2))) -
        (ContinuousLinearMap.fst ℝ (FieldVec 2) (FieldVec 2)).comp
          ((ContinuousLinearMap.snd ℝ (FieldVec 2) (TwoPtDomain 2)).comp
            (ContinuousLinearMap.snd ℝ (FieldVec 2) (ThreePtDomain 2)))) +
       ((ContinuousLinearMap.fst ℝ (FieldVec 2) (TwoPtDomain 2)).comp
          (ContinuousLinearMap.snd ℝ (FieldVec 2) (ThreePtDomain 2)) -
        ContinuousLinearMap.fst ℝ (FieldVec 2) (ThreePtDomain 2)))) p := by
  unfold seCellDt
  exact (((hasFDerivAt_snd.comp p (hasFDerivAt_snd.comp p hasFDerivAt_snd)).sub
    (hasFDerivAt_fst.comp p (hasFDerivAt_snd.comp p hasFDerivAt_snd))).add
    ((hasFDerivAt_fst.comp p hasFDerivAt_snd).sub hasFDerivAt_fst)).const_smul (1 / (2 * dt))

private lemma hasFDerivAt_seCellDx (dx : ℝ) (p : FourPtDomain 2) :
    HasFDerivAt (seCellDx dx) ((1 / (2 * dx)) •
      (((ContinuousLinearMap.snd ℝ (FieldVec 2) (FieldVec 2)).comp
          ((ContinuousLinearMap.snd ℝ (FieldVec 2) (TwoPtDomain 2)).comp
            (ContinuousLinearMap.snd ℝ (FieldVec 2) (ThreePtDomain 2))) -
        (ContinuousLinearMap.fst ℝ (FieldVec 2) (TwoPtDomain 2)).comp
          (ContinuousLinearMap.snd ℝ (FieldVec 2) (ThreePtDomain 2))) +
       ((ContinuousLinearMap.fst ℝ (FieldVec 2) (FieldVec 2)).comp
          ((ContinuousLinearMap.snd ℝ (FieldVec 2) (TwoPtDomain 2)).comp
            (ContinuousLinearMap.snd ℝ (FieldVec 2) (ThreePtDomain 2))) -
        ContinuousLinearMap.fst ℝ (FieldVec 2) (ThreePtDomain 2)))) p := by
  unfold seCellDx
  exact (((hasFDerivAt_snd.comp p (hasFDerivAt_snd.comp p hasFDerivAt_snd)).sub
    (hasFDerivAt_fst.comp p hasFDerivAt_snd)).add
    ((hasFDerivAt_fst.comp p (hasFDerivAt_snd.comp p hasFDerivAt_snd)).sub
      hasFDerivAt_fst)).const_smul (1 / (2 * dx))

private lemma fderiv_seCellCenter_eq (p w : FourPtDomain 2) :
    fderiv ℝ seCellCenter p w = seCellCenter w := by
  rw [(hasFDerivAt_seCellCenter p).fderiv]
  simp only [seCellCenter, FunLike.coe_smul, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.smul_apply]

private lemma fderiv_seCellDt_eq (dt : ℝ) (p w : FourPtDomain 2) :
    fderiv ℝ (seCellDt dt) p w = seCellDt dt w := by
  rw [(hasFDerivAt_seCellDt dt p).fderiv]
  simp only [seCellDt, FunLike.coe_smul, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.smul_apply]

private lemma fderiv_seCellDx_eq (dx : ℝ) (p w : FourPtDomain 2) :
    fderiv ℝ (seCellDx dx) p w = seCellDx dx w := by
  rw [(hasFDerivAt_seCellDx dx p).fderiv]
  simp only [seCellDx, FunLike.coe_smul, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.smul_apply]

private lemma differentiableAt_discreteSchrodingerLagrangian (dt dx : ℝ) {V : ℝ → ℝ}
    (p : FourPtDomain 2) (hV : DifferentiableAt ℝ V (‖seCellCenter p‖ ^ 2)) :
    DifferentiableAt ℝ (discreteSchrodingerLagrangian dt dx V) p :=
  (((hasFDerivAt_seCellCenter p).differentiableAt.inner ℝ
    (symplecticJ2.differentiableAt.comp p (hasFDerivAt_seCellDt dt p).differentiableAt)).sub
    ((hasFDerivAt_seCellDx dx p).differentiableAt.norm_sq ℝ)).sub
    (hV.comp p ((hasFDerivAt_seCellCenter p).differentiableAt.norm_sq ℝ))

/-- Differentiability of `discreteSchrodingerLagrangian dt dx V` when `V` is differentiable. -/
theorem differentiable_discreteSchrodingerLagrangian (dt dx : ℝ) {V : ℝ → ℝ}
    (hV : Differentiable ℝ V) : Differentiable ℝ (discreteSchrodingerLagrangian dt dx V) :=
  fun p ↦ differentiableAt_discreteSchrodingerLagrangian dt dx p (hV _)

private lemma fderiv_discreteSchrodingerLagrangian_linear (dt dx : ℝ) {V : ℝ → ℝ}
    (p : FourPtDomain 2) (hV : DifferentiableAt ℝ V (‖seCellCenter p‖ ^ 2))
    (w : FourPtDomain 2) :
    fderiv ℝ (discreteSchrodingerLagrangian dt dx V) p w =
      inner ℝ (-symplecticJ2 (seCellCenter p)) (seCellDt dt w) +
      inner ℝ (symplecticJ2 (seCellDt dt p)) (seCellCenter w) -
      2 * inner ℝ (seCellDx dx p) (seCellDx dx w) -
      2 * deriv V (‖seCellCenter p‖ ^ 2) * inner ℝ (seCellCenter p) (seCellCenter w) := by
  have hc : DifferentiableAt ℝ seCellCenter p := (hasFDerivAt_seCellCenter p).differentiableAt
  have ht : DifferentiableAt ℝ (seCellDt dt) p := (hasFDerivAt_seCellDt dt p).differentiableAt
  have hx : DifferentiableAt ℝ (seCellDx dx) p := (hasFDerivAt_seCellDx dx p).differentiableAt
  have hJt := symplecticJ2.hasFDerivAt.comp p ht.hasFDerivAt
  have h1 := hc.hasFDerivAt.inner ℝ hJt
  have hxnorm := hx.hasFDerivAt.norm_sq
  have hcnorm := hc.hasFDerivAt.norm_sq
  have h3 := hV.hasDerivAt.comp_hasFDerivAt p hcnorm
  have htot : HasFDerivAt (discreteSchrodingerLagrangian dt dx V) _ p :=
    (h1.fun_sub hxnorm).fun_sub h3
  rw [htot.fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, innerSL_apply_apply, Function.comp_apply, fderiv_seCellCenter_eq,
    fderiv_seCellDt_eq, fderiv_seCellDx_eq, inner_neg_left]
  rw [inner_symplecticJ2_left (seCellCenter p) (seCellDt dt w),
    real_inner_comm (seCellCenter w) (symplecticJ2 (seCellDt dt p))]
  ring

private lemma inner_fderiv_discreteSchrodingerLagrangian_slice (dt dx : ℝ) {V : ℝ → ℝ}
    (p : FourPtDomain 2) (hV : DifferentiableAt ℝ V (‖seCellCenter p‖ ^ 2))
    (w : FourPtDomain 2) (σt σx : ℝ) (v : FieldVec 2)
    (hcw : seCellCenter w = (1 / 4 : ℝ) • v) (htw : seCellDt dt w = σt • v)
    (hxw : seCellDx dx w = σx • v) :
    fderiv ℝ (discreteSchrodingerLagrangian dt dx V) p w =
      inner ℝ ((1 / 4 : ℝ) • symplecticJ2 (seCellDt dt p) -
        σt • symplecticJ2 (seCellCenter p) -
        ((2 : ℝ) * σx) • seCellDx dx p -
        ((1 / 2 : ℝ) * deriv V (‖seCellCenter p‖ ^ 2)) • seCellCenter p) v := by
  rw [fderiv_discreteSchrodingerLagrangian_linear dt dx p hV w, hcw, htw, hxw]
  simp only [inner_sub_left, inner_smul_left, inner_smul_right, inner_neg_left,
    RCLike.conj_to_real]
  ring

/-- First partial gradient `∇₁ L` of `discreteSchrodingerLagrangian`. -/
theorem grad4Pt1_discreteSchrodingerLagrangian (dt dx : ℝ) {V : ℝ → ℝ}
    (p : FourPtDomain 2) (hV : DifferentiableAt ℝ V (‖seCellCenter p‖ ^ 2)) :
    grad4Pt1 (discreteSchrodingerLagrangian dt dx V) p =
      (1 / 4 : ℝ) • symplecticJ2 (seCellDt dt p) + (1 / (2 * dt)) • symplecticJ2 (seCellCenter p) +
        (1 / dx) • seCellDx dx p -
        ((1 / 2 : ℝ) * deriv V (‖seCellCenter p‖ ^ 2)) • seCellCenter p := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_grad4Pt1 (differentiableAt_discreteSchrodingerLagrangian dt dx p hV) v,
    inner_fderiv_discreteSchrodingerLagrangian_slice dt dx p hV (v, 0, 0, 0)
      (-(1 / (2 * dt))) (-(1 / (2 * dx))) v
      (by simp [seCellCenter]) (by simp [seCellDt]) (by simp [seCellDx])]
  congr 1
  ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    <;> ring

/-- Second partial gradient `∇₂ L` of `discreteSchrodingerLagrangian`. -/
theorem grad4Pt2_discreteSchrodingerLagrangian (dt dx : ℝ) {V : ℝ → ℝ}
    (p : FourPtDomain 2) (hV : DifferentiableAt ℝ V (‖seCellCenter p‖ ^ 2)) :
    grad4Pt2 (discreteSchrodingerLagrangian dt dx V) p =
      (1 / 4 : ℝ) • symplecticJ2 (seCellDt dt p) - (1 / (2 * dt)) • symplecticJ2 (seCellCenter p) +
        (1 / dx) • seCellDx dx p -
        ((1 / 2 : ℝ) * deriv V (‖seCellCenter p‖ ^ 2)) • seCellCenter p := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_grad4Pt2 (differentiableAt_discreteSchrodingerLagrangian dt dx p hV) v,
    inner_fderiv_discreteSchrodingerLagrangian_slice dt dx p hV (0, v, 0, 0)
      (1 / (2 * dt)) (-(1 / (2 * dx))) v
      (by simp [seCellCenter]) (by simp [seCellDt]) (by simp [seCellDx])]
  congr 1
  ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    <;> ring

/-- Third partial gradient `∇₃ L` of `discreteSchrodingerLagrangian`. -/
theorem grad4Pt3_discreteSchrodingerLagrangian (dt dx : ℝ) {V : ℝ → ℝ}
    (p : FourPtDomain 2) (hV : DifferentiableAt ℝ V (‖seCellCenter p‖ ^ 2)) :
    grad4Pt3 (discreteSchrodingerLagrangian dt dx V) p =
      (1 / 4 : ℝ) • symplecticJ2 (seCellDt dt p) + (1 / (2 * dt)) • symplecticJ2 (seCellCenter p) -
        (1 / dx) • seCellDx dx p -
        ((1 / 2 : ℝ) * deriv V (‖seCellCenter p‖ ^ 2)) • seCellCenter p := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_grad4Pt3 (differentiableAt_discreteSchrodingerLagrangian dt dx p hV) v,
    inner_fderiv_discreteSchrodingerLagrangian_slice dt dx p hV (0, 0, v, 0)
      (-(1 / (2 * dt))) (1 / (2 * dx)) v
      (by simp [seCellCenter]) (by simp [seCellDt]) (by simp [seCellDx])]
  congr 1
  ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    <;> ring

/-- Fourth partial gradient `∇₄ L` of `discreteSchrodingerLagrangian`. -/
theorem grad4Pt4_discreteSchrodingerLagrangian (dt dx : ℝ) {V : ℝ → ℝ}
    (p : FourPtDomain 2) (hV : DifferentiableAt ℝ V (‖seCellCenter p‖ ^ 2)) :
    grad4Pt4 (discreteSchrodingerLagrangian dt dx V) p =
      (1 / 4 : ℝ) • symplecticJ2 (seCellDt dt p) - (1 / (2 * dt)) • symplecticJ2 (seCellCenter p) -
        (1 / dx) • seCellDx dx p -
        ((1 / 2 : ℝ) * deriv V (‖seCellCenter p‖ ^ 2)) • seCellCenter p := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_grad4Pt4 (differentiableAt_discreteSchrodingerLagrangian dt dx p hV) v,
    inner_fderiv_discreteSchrodingerLagrangian_slice dt dx p hV (0, 0, 0, v)
      (1 / (2 * dt)) (1 / (2 * dx)) v
      (by simp [seCellCenter]) (by simp [seCellDt]) (by simp [seCellDx])]
  congr 1
  ext i; fin_cases i <;> simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    <;> ring

/-- **Exact nine-point discrete Euler–Lagrange derivation for the Schrödinger equation
(`Experiment_SE.tex`, Eq. `eq:DELSE`)**:
`DEL(L_d^ref)(u) = 2 J u_{Δt,cntr} + 2 u_{Δx²} - 2 (V'(‖u_cntr‖²) u_cntr)_cntr`. -/
theorem del4Pt_discreteSchrodingerLagrangian (dt dx : ℝ) {V : ℝ → ℝ} (s : NinePtStencil 2)
    (hV1 : DifferentiableAt ℝ V (‖seCellCenter (pr9Pt1 s)‖ ^ 2))
    (hV2 : DifferentiableAt ℝ V (‖seCellCenter (pr9Pt2 s)‖ ^ 2))
    (hV3 : DifferentiableAt ℝ V (‖seCellCenter (pr9Pt3 s)‖ ^ 2))
    (hV4 : DifferentiableAt ℝ V (‖seCellCenter (pr9Pt4 s)‖ ^ 2)) :
    del4Pt (discreteSchrodingerLagrangian dt dx V) s =
      (2 : ℝ) • symplecticJ2 (seStencilDtCntr dt s) + (2 : ℝ) • seStencilDx2 dx s -
        (2 : ℝ) •
          seStencilShiftAvg (fun p ↦ deriv V (‖seCellCenter p‖ ^ 2) • seCellCenter p) s := by
  rw [del4Pt_def, grad4Pt1_discreteSchrodingerLagrangian dt dx (pr9Pt1 s) hV1,
    grad4Pt2_discreteSchrodingerLagrangian dt dx (pr9Pt2 s) hV2,
    grad4Pt3_discreteSchrodingerLagrangian dt dx (pr9Pt3 s) hV3,
    grad4Pt4_discreteSchrodingerLagrangian dt dx (pr9Pt4 s) hV4]
  simp only [seStencilDtCntr, seStencilDx2, seStencilShiftAvg, seCellCenter, seCellDt, seCellDx,
    pr9Pt1_def, pr9Pt2_def, pr9Pt3_def, pr9Pt4_def, map_smul, map_add, map_sub, smul_add,
    smul_sub, smul_smul]
  module

/-- Equivalence `DEL(L_d^ref)(u) = 0 ↔ J u_{Δt,cntr} = -u_{Δx²} + (V'(‖u_cntr‖²) u_cntr)_cntr`
(corrected sign for `Experiment_SE.tex` Eq. `eq:DELSE`, line 29, matching Eq. `eq:SEReal`). -/
theorem del4Pt_discreteSchrodingerLagrangian_eq_zero_iff (dt dx : ℝ) {V : ℝ → ℝ}
    (s : NinePtStencil 2)
    (hV1 : DifferentiableAt ℝ V (‖seCellCenter (pr9Pt1 s)‖ ^ 2))
    (hV2 : DifferentiableAt ℝ V (‖seCellCenter (pr9Pt2 s)‖ ^ 2))
    (hV3 : DifferentiableAt ℝ V (‖seCellCenter (pr9Pt3 s)‖ ^ 2))
    (hV4 : DifferentiableAt ℝ V (‖seCellCenter (pr9Pt4 s)‖ ^ 2)) :
    del4Pt (discreteSchrodingerLagrangian dt dx V) s = 0 ↔
      symplecticJ2 (seStencilDtCntr dt s) =
        -seStencilDx2 dx s +
          seStencilShiftAvg (fun p ↦ deriv V (‖seCellCenter p‖ ^ 2) • seCellCenter p) s := by
  rw [del4Pt_discreteSchrodingerLagrangian dt dx s hV1 hV2 hV3 hV4, ← smul_add, ← smul_sub,
    smul_eq_zero, or_iff_right two_ne_zero, sub_eq_zero]
  exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩

private noncomputable def seCounterexampleStencil (dt : ℝ) : NinePtStencil 2 :=
  let uMinus : FieldVec 2 := WithLp.toLp 2 ![0, 0]
  let uCurr : FieldVec 2 := WithLp.toLp 2 ![-2, -dt]
  let uPlus : FieldVec 2 := WithLp.toLp 2 ![0, 2 * dt]
  ![uCurr, uPlus, uCurr, uPlus, uMinus, uMinus, uCurr, uPlus, uMinus]

private lemma seCounterexample_del_eq_zero {dt : ℝ} (hdt : dt ≠ 0) (dx : ℝ) :
    del4Pt (discreteSchrodingerLagrangian dt dx id) (seCounterexampleStencil dt) = 0 := by
  rw [del4Pt_discreteSchrodingerLagrangian dt dx (seCounterexampleStencil dt)
    differentiableAt_id differentiableAt_id differentiableAt_id differentiableAt_id]
  ext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;>
    · simp only [seCounterexampleStencil, seStencilDtCntr, seStencilDx2, seStencilShiftAvg,
        seCellCenter, pr9Pt1_def, pr9Pt2_def, pr9Pt3_def, pr9Pt4_def, deriv_id,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        symplecticJ2_apply_0, symplecticJ2_apply_1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
      field_simp [hdt]
      ring

/-- **Counterexample to `Experiment_SE.tex` line 34**: with the experiment's parameters
`V = id`, `Δt = 7 / 400`, `Δx = 1 / 10`, there exists a nine-point stencil `s` solving
`DEL(L_d^ref)(s) = 0` for which `seStencilDtCntrPrinted34` disagrees with `(u_{Δt})_cntr` and
fails Eq. `eq:DELSE` line 28. -/
theorem experiment_SE_line34_counterexample :
    let dt : ℝ := 7 / 400
    let dx : ℝ := 1 / 10
    ∃ s : NinePtStencil 2,
      del4Pt (discreteSchrodingerLagrangian dt dx id) s = 0 ∧
      seStencilShiftAvg (seCellDt dt) s ≠ seStencilDtCntrPrinted34 dt s ∧
      (2 : ℝ) • symplecticJ2 (seStencilDtCntrPrinted34 dt s) + (2 : ℝ) • seStencilDx2 dx s -
        (2 : ℝ) • seStencilShiftAvg
          (fun p ↦ deriv id (‖seCellCenter p‖ ^ 2) • seCellCenter p) s ≠ 0 := by
  dsimp only
  let dt : ℝ := 7 / 400
  let dx : ℝ := 1 / 10
  let s := seCounterexampleStencil dt
  have hne_dt : seStencilShiftAvg (seCellDt dt) s ≠ seStencilDtCntrPrinted34 dt s := by
    intro h
    have h1 := congrArg (fun v : FieldVec 2 ↦ v 1) h
    simp only [s, seCounterexampleStencil, seStencilShiftAvg_seCellDt, seStencilDtCntr,
      seStencilDtCntrPrinted34, dt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at h1
    norm_num at h1
  have hne_eq :
      (2 : ℝ) • symplecticJ2 (seStencilDtCntrPrinted34 dt s) + (2 : ℝ) • seStencilDx2 dx s -
        (2 : ℝ) • seStencilShiftAvg
          (fun p ↦ deriv id (‖seCellCenter p‖ ^ 2) • seCellCenter p) s ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : FieldVec 2 ↦ v 0) h
    simp only [s, seCounterexampleStencil, seStencilDtCntrPrinted34, seStencilDx2,
      seStencilShiftAvg, seCellCenter, pr9Pt1_def, pr9Pt2_def, pr9Pt3_def, pr9Pt4_def, dt, dx,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, symplecticJ2_apply_0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at h0
    norm_num at h0
  exact ⟨s, seCounterexample_del_eq_zero (by norm_num : dt ≠ 0) dx, hne_dt, hne_eq⟩

/-- **Counterexample to `Experiment_SE.tex` line 29 (`eq:DELSE`)**: with `V = id`, `Δt = 7 / 400`,
`Δx = 1 / 10`, there exists a nine-point stencil `s` satisfying `DEL(L_d^ref)(s) = 0` that fails
the sign-reversed equivalence `J u_{Δt,cntr} = u_{Δx²} - (V'(‖u_cntr‖²) u_cntr)_cntr` printed
on line 29. -/
theorem experiment_SE_line29_counterexample :
    let dt : ℝ := 7 / 400
    let dx : ℝ := 1 / 10
    ∃ s : NinePtStencil 2,
      del4Pt (discreteSchrodingerLagrangian dt dx id) s = 0 ∧
      symplecticJ2 (seStencilDtCntr dt s) ≠
        seStencilDx2 dx s -
          seStencilShiftAvg (fun p ↦ deriv id (‖seCellCenter p‖ ^ 2) • seCellCenter p) s := by
  dsimp only
  let dt : ℝ := 7 / 400
  let dx : ℝ := 1 / 10
  let s := seCounterexampleStencil dt
  refine ⟨s, seCounterexample_del_eq_zero (by norm_num : dt ≠ 0) dx, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : FieldVec 2 ↦ v 0) h
  simp only [s, seCounterexampleStencil, seStencilDtCntr, seStencilDx2, seStencilShiftAvg,
    seCellCenter, pr9Pt1_def, pr9Pt2_def, pr9Pt3_def, pr9Pt4_def, dt, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, symplecticJ2_apply_0, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at h0
  norm_num at h0

/-- Real-linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] FieldVec 2` identifying `Ψ` with
`(Re(Ψ), Im(Ψ))ᵀ` (`Experiment_SE.tex` line 49). -/
noncomputable def complexToFieldVec2 : ℂ ≃ₗᵢ[ℝ] FieldVec 2 where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  left_inv z := by cases z; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
    simp [Real.norm_eq_abs, sq_abs]

@[simp, grind =] theorem complexToFieldVec2_apply_0 (z : ℂ) : complexToFieldVec2 z 0 = z.re := rfl
@[simp, grind =] theorem complexToFieldVec2_apply_1 (z : ℂ) : complexToFieldVec2 z 1 = z.im := rfl

/-- Multiplication by `i` in `ℂ` corresponds to `symplecticJ2` on `FieldVec 2`. -/
theorem complexToFieldVec2_I_mul (z : ℂ) :
    complexToFieldVec2 (Complex.I * z) = symplecticJ2 (complexToFieldVec2 z) := by
  ext i; fin_cases i <;> simp

/-- Squared Euclidean norm `‖(Re Ψ, Im Ψ)‖²` equals `‖Ψ‖²`. -/
theorem norm_sq_complexToFieldVec2 (z : ℂ) : ‖complexToFieldVec2 z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [complexToFieldVec2.norm_map]

/-- Algebraic equivalence between the complex Schrödinger equation Eq. `eq:SEComplex` and its real
two-component form Eq. `eq:SEReal`. -/
theorem complex_schrodinger_pointwise_iff_real (ℏ v' : ℝ) (ψ_t ψ_xx ψ : ℂ) :
    (ℏ : ℂ) * (Complex.I * ψ_t) = -ψ_xx + (v' : ℂ) * ψ ↔
      ℏ • symplecticJ2 (complexToFieldVec2 ψ_t) =
        -complexToFieldVec2 ψ_xx + v' • complexToFieldVec2 ψ := by
  have h1 : complexToFieldVec2 ((ℏ : ℂ) * (Complex.I * ψ_t)) =
      ℏ • symplecticJ2 (complexToFieldVec2 ψ_t) := by
    rw [show (ℏ : ℂ) * (Complex.I * ψ_t) = ℏ • (Complex.I * ψ_t) from Complex.real_smul,
      map_smul, complexToFieldVec2_I_mul]
  have h2 : complexToFieldVec2 (-ψ_xx + (v' : ℂ) * ψ) =
      -complexToFieldVec2 ψ_xx + v' • complexToFieldVec2 ψ := by
    rw [map_add, map_neg, show (v' : ℂ) * ψ = v' • ψ from Complex.real_smul, map_smul]
  rw [← complexToFieldVec2.injective.eq_iff, h1, h2]

/-- Differential-operator equivalence between Eq. `eq:SEComplex` and Eq. `eq:SEReal` for a field
`Ψ : ℝ × ℝ → ℂ` and its real representation `u(t, x) = (Re Ψ(t, x), Im Ψ(t, x))ᵀ`. -/
theorem complex_schrodinger_pde_iff_real (ℏ : ℝ) (V : ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (t x : ℝ)
    (ht : DifferentiableAt ℝ (fun τ ↦ Ψ (τ, x)) t)
    (hx2 : DifferentiableAt ℝ (deriv (fun ξ ↦ Ψ (t, ξ))) x) :
    let u : ℝ × ℝ → FieldVec 2 := fun p ↦ complexToFieldVec2 (Ψ p)
    ((ℏ : ℂ) * (Complex.I * deriv (fun τ ↦ Ψ (τ, x)) t) =
      -deriv (deriv (fun ξ ↦ Ψ (t, ξ))) x +
        ((deriv V (‖Ψ (t, x)‖ ^ 2) : ℝ) : ℂ) * Ψ (t, x)) ↔
    (ℏ • symplecticJ2 (deriv (fun τ ↦ u (τ, x)) t) =
      -deriv (deriv (fun ξ ↦ u (t, ξ))) x +
        deriv V (‖u (t, x)‖ ^ 2) • u (t, x)) := by
  dsimp only
  let toVec := complexToFieldVec2.toContinuousLinearEquiv.toContinuousLinearMap
  let fromVec := complexToFieldVec2.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hdt : deriv (fun τ ↦ complexToFieldVec2 (Ψ (τ, x))) t =
      complexToFieldVec2 (deriv (fun τ ↦ Ψ (τ, x)) t) :=
    (toVec.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  have hdx1 : (fun ξ ↦ deriv (fun ζ ↦ complexToFieldVec2 (Ψ (t, ζ))) ξ) =
      fun ξ ↦ complexToFieldVec2 (deriv (fun ζ ↦ Ψ (t, ζ)) ξ) := by
    funext ξ
    by_cases hξ : DifferentiableAt ℝ (fun ζ ↦ Ψ (t, ζ)) ξ
    · exact (toVec.hasFDerivAt.comp_hasDerivAt ξ hξ.hasDerivAt).deriv
    · have hcomp : (fun ζ ↦ Ψ (t, ζ)) =
          fromVec ∘ fun ζ ↦ complexToFieldVec2 (Ψ (t, ζ)) :=
        funext fun ζ ↦ (complexToFieldVec2.left_inv (Ψ (t, ζ))).symm
      have hξ' : ¬ DifferentiableAt ℝ (fun ζ ↦ complexToFieldVec2 (Ψ (t, ζ))) ξ := fun h ↦
        hξ (hcomp ▸ (fromVec.hasFDerivAt.comp_hasDerivAt ξ h.hasDerivAt).differentiableAt)
      simp [deriv_zero_of_not_differentiableAt hξ, deriv_zero_of_not_differentiableAt hξ']
  have hdx2 : deriv (fun ξ ↦ deriv (fun ζ ↦ complexToFieldVec2 (Ψ (t, ζ))) ξ) x =
      complexToFieldVec2 (deriv (deriv (fun ζ ↦ Ψ (t, ζ))) x) := by
    rw [hdx1]
    exact (toVec.hasFDerivAt.comp_hasDerivAt x hx2.hasDerivAt).deriv
  rw [hdt, hdx2, norm_sq_complexToFieldVec2]
  exact complex_schrodinger_pointwise_iff_real ℏ (deriv V (‖Ψ (t, x)‖ ^ 2)) _ _ _

end DiscreteSchrodinger

end Papers.arxiv_2407_07642

