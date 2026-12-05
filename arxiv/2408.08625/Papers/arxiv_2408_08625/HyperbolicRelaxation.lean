module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Gavrilyuk, Mario Ricchiuto, "A
   geometrical Green-Naghdi type system for dispersive-like waves in prismatic channels",
   arXiv:2408.08625 (v1), https://arxiv.org/abs/2408.08625v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08625.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Hyperbolic Relaxation, Variational Structure, and Strang-Residual Splitting

Formalizes the augmented-Lagrangian hyperbolic relaxation system, exact characteristic
eigenstructure and real diagonalizability, variational Legendre/Euler-Lagrange derivation, exact
relaxed energy conservation law, equilibrium initialization, analytical stiff-source Strang ODE
solver, Residual Distribution fluctuation conservation, and acoustic-relaxation CFL wave speed of
`arXiv:2408.08625v1` (*A geometrical Green-Naghdi type system for dispersive-like waves in
prismatic channels*, Sergey Gavrilyuk and Mario Ricchiuto) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08625.hypTotalPressure`,
  `Papers.arxiv_2408_08625.IsHyperbolicRelaxationSolution`,
  `Papers.arxiv_2408_08625.isHyperbolicRelaxationSolution_iff_material`,
  `Papers.arxiv_2408_08625.wave_eta_of_material_relaxation`,
  `Papers.arxiv_2408_08625.hypTotalPressure_eq_of_wave_eta`,
  `Papers.arxiv_2408_08625.hypTotalPressure_tendsto_ggn`: hyperbolic relaxation PDE system,
  second-order material wave equation for $\eta$, and formal $\mu \to \infty$ pressure recovery.
* `Papers.arxiv_2408_08625.hypConsState`, `Papers.arxiv_2408_08625.hypConsFlux`,
  `Papers.arxiv_2408_08625.hypFluxJacobian`,
  `Papers.arxiv_2408_08625.hasFDerivAt_hypConsFlux`, `Papers.arxiv_2408_08625.hypSoundSpeed`,
  `Papers.arxiv_2408_08625.charpoly_hypFluxJacobian`,
  `Papers.arxiv_2408_08625.hasEigenvalue_hypFluxJacobian_iff`,
  `Papers.arxiv_2408_08625.hypEigenvectorMatrix`,
  `Papers.arxiv_2408_08625.hypFluxJacobian_mul_eigenvectorMatrix`,
  `Papers.arxiv_2408_08625.det_hypEigenvectorMatrix_pos`,
  `Papers.arxiv_2408_08625.linearIndependent_cols_hypEigenvectorMatrix`: conservative
  state/flux, Fréchet Jacobian, characteristic polynomial, spectrum, and real diagonalizability.
* `Papers.arxiv_2408_08625.augmentedPotentialW`,
  `Papers.arxiv_2408_08625.legendre_augmentedPotentialW`,
  `Papers.arxiv_2408_08625.eulerLagrange_eta_augmentedPotentialW`,
  `Papers.arxiv_2408_08625.hyperbolic_relaxation_energy_conservation`,
  `Papers.arxiv_2408_08625.uniform_flow_isHyperbolicRelaxationSolution`: augmented-Lagrangian
  potential $W(h, \eta, \dot{\eta})$, partial Legendre transform, $\eta$ Euler-Lagrange identity,
  exact energy conservation law, and smooth non-vacuity witness.
* `Papers.arxiv_2408_08625.equilibrium_init_materialDeriv_eta`,
  `Papers.arxiv_2408_08625.stiffEtaSol`, `Papers.arxiv_2408_08625.stiffWSol`,
  `Papers.arxiv_2408_08625.stiffSol_zero`, `Papers.arxiv_2408_08625.stiffSol_semigroup`,
  `Papers.arxiv_2408_08625.stiffSol_hasDerivAt`, `Papers.arxiv_2408_08625.stiffSol_deriv_eq`,
  `Papers.arxiv_2408_08625.stiffSol_energy_conservation`,
  `Papers.arxiv_2408_08625.rdSplitLeft`, `Papers.arxiv_2408_08625.rdSplitRight`,
  `Papers.arxiv_2408_08625.rdSplit_sum_eq`, `Papers.arxiv_2408_08625.max_abs_hypEigenvalues`:
  equilibrium initialization, exact stiff ODE solver, Residual Distribution cell conservation, and
  CFL spectral radius.

## Source correspondence

* Section 4.2 (`\eqref{eq.wave-eta}`, `\eqref{eq:hyp-form}`, `\eqref{eq:hyp-pressure1}`,
  `\eqref{eq:Uhyp}`, `\eqref{eq:Uhyp1}`): `hypTotalPressure`, `IsHyperbolicRelaxationSolution`,
  `isHyperbolicRelaxationSolution_iff_material`, `wave_eta_of_material_relaxation`,
  `hypTotalPressure_eq_of_wave_eta`, `hypTotalPressure_tendsto_ggn`, `hypConsState`,
  `hypConsFlux`, `hypFluxJacobian`, `hasFDerivAt_hypConsFlux`, `hypSoundSpeed`,
  `charpoly_hypFluxJacobian`, `hasEigenvalue_hypFluxJacobian_iff`, `hypEigenvectorMatrix`,
  `hypFluxJacobian_mul_eigenvectorMatrix`, `det_hypEigenvectorMatrix_pos`,
  `linearIndependent_cols_hypEigenvectorMatrix`, `augmentedPotentialW`,
  `legendre_augmentedPotentialW`, `eulerLagrange_eta_augmentedPotentialW`,
  `hyperbolic_relaxation_energy_conservation`, `uniform_flow_isHyperbolicRelaxationSolution`.
* Appendix C (`\eqref{eq:ODE_hyp}`, `\eqref{eq:ODEsol}`, `\eqref{eq:RD-split}`,
  `\eqref{eq:cfl-hyp}`): `equilibrium_init_materialDeriv_eta`, `stiffEtaSol`, `stiffWSol`,
  `stiffSol_zero`, `stiffSol_semigroup`, `stiffSol_hasDerivAt`, `stiffSol_deriv_eq`,
  `stiffSol_energy_conservation`, `rdSplitLeft`, `rdSplitRight`, `rdSplit_sum_eq`,
  `max_abs_hypEigenvalues`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08625

open Filter Polynomial

/-! ### Internal Calculus Helpers -/

private lemma hasDerivAt_slice {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x)) :
    HasDerivAt (fun s ↦ f s x) (fderiv ℝ (Function.uncurry f) (t, x) (1, 0)) t ∧
      HasDerivAt (fun y ↦ f t y) (fderiv ℝ (Function.uncurry f) (t, x) (0, 1)) x :=
  ⟨(hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl),
    (hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)⟩

private lemma diffAt_slice {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x)) :
    DifferentiableAt ℝ (fun s ↦ f s x) t ∧ DifferentiableAt ℝ (fun y ↦ f t y) x :=
  ⟨(hasDerivAt_slice hf).1.differentiableAt, (hasDerivAt_slice hf).2.differentiableAt⟩

private lemma contDiff_materialDeriv1D {u f : ℝ → ℝ → ℝ} {n : ℕ}
    (hu : ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry u))
    (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry (materialDeriv1D u f)) := by
  have hT : Function.uncurry (partialT f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := funext fun ⟨t, x⟩ ↦ by
    rw [Function.uncurry_apply_pair, partialT_apply,
      (hasDerivAt_slice ((hf.differentiable (by simp)) (t, x))).1.deriv]
  have hX : Function.uncurry (partialX f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := funext fun ⟨t, x⟩ ↦ by
    rw [Function.uncurry_apply_pair, partialX_apply,
      (hasDerivAt_slice ((hf.differentiable (by simp)) (t, x))).2.deriv]
  have heq : Function.uncurry (materialDeriv1D u f) = fun p ↦
      Function.uncurry (partialT f) p + Function.uncurry u p * Function.uncurry (partialX f) p :=
    funext fun ⟨t, x⟩ ↦ by simp [materialDeriv1D_apply]
  rw [heq, hT, hX]
  exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp
    (hf.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))).add
    (hu.mul ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
      (hf.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))))

private lemma partialT_mul {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f s x) t) (hg : DifferentiableAt ℝ (fun s ↦ g s x) t) :
    partialT (fun s y ↦ f s y * g s y) t x = partialT f t x * g t x + f t x * partialT g t x := by
  simp only [partialT_apply]
  exact ((hf.hasDerivAt.mul hg.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma partialT_const_mul {f : ℝ → ℝ → ℝ} {t x : ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ (fun s ↦ f s x) t) :
    partialT (fun s y ↦ c * f s y) t x = c * partialT f t x := by
  simp only [partialT_apply]
  exact ((hf.hasDerivAt.const_mul c).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma partialX_add {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f t y) x) (hg : DifferentiableAt ℝ (fun y ↦ g t y) x) :
    partialX (fun s y ↦ f s y + g s y) t x = partialX f t x + partialX g t x := by
  simp only [partialX_apply]
  exact ((hf.hasDerivAt.add hg.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma partialX_mul {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f t y) x) (hg : DifferentiableAt ℝ (fun y ↦ g t y) x) :
    partialX (fun s y ↦ f s y * g s y) t x = partialX f t x * g t x + f t x * partialX g t x := by
  simp only [partialX_apply]
  exact ((hf.hasDerivAt.mul hg.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma partialX_const_mul {f : ℝ → ℝ → ℝ} {t x : ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ (fun y ↦ f t y) x) :
    partialX (fun s y ↦ c * f s y) t x = c * partialX f t x := by
  simp only [partialX_apply]
  exact ((hf.hasDerivAt.const_mul c).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).deriv

/-! ### 1. Hyperbolic Relaxation PDE System and Asymptotic Pressure Recovery -/

/-- Relaxed total pressure $p_{\mathrm{tot}} = \frac{g h^2}{2} + \mu (\eta - h^{-1})$ of the
augmented-Lagrangian hyperbolic approximation. -/
noncomputable def hypTotalPressure (g μ h η : ℝ) : ℝ := g * h ^ 2 / 2 + μ * (η - h⁻¹)

theorem hypTotalPressure_def (g μ : ℝ) :
    hypTotalPressure g μ = fun h η ↦ g * h ^ 2 / 2 + μ * (η - h⁻¹) := by rfl

@[simp] theorem hypTotalPressure_apply (g μ h η : ℝ) :
    hypTotalPressure g μ h η = g * h ^ 2 / 2 + μ * (η - h⁻¹) := by rfl

/-- Equivalent inverse-depth factored closure
$p_{\mathrm{tot}} = \frac{g h^2}{2} + \mu h^{-1} (h \eta - 1)$ for $h \neq 0$. -/
theorem hypTotalPressure_eq_tau_form {g μ h η : ℝ} (hh : h ≠ 0) :
    hypTotalPressure g μ h η = g * h ^ 2 / 2 + μ * h⁻¹ * (h * η - 1) := by
  rw [hypTotalPressure_apply]; field_simp [hh]

/-- First-order conservative hyperbolic relaxation system for $(h, u, \eta, w)$: positive depth
$h > 0$, mass conservation $h_t + (h u)_x = 0$, relaxed momentum balance
$(h u)_t + (h u^2 + p_{\mathrm{tot}})_x = 0$, and conservative relaxation equations
$(h \eta)_t + (h u \eta)_x = h w$ and $(h w)_t + (h u w)_x = -(\mu / \chi)(h \eta - 1)$. -/
def IsHyperbolicRelaxationSolution (g χ μ : ℝ) (h u η w : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x, 0 < h t x) ∧
    (∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) ∧
    (∀ t x, partialT (fun s y ↦ h s y * u s y) t x +
      partialX (fun s y ↦ h s y * (u s y) ^ 2 + hypTotalPressure g μ (h s y) (η s y)) t x = 0) ∧
    (∀ t x, partialT (fun s y ↦ h s y * η s y) t x +
      partialX (fun s y ↦ h s y * u s y * η s y) t x = h t x * w t x) ∧
    (∀ t x, partialT (fun s y ↦ h s y * w s y) t x +
      partialX (fun s y ↦ h s y * u s y * w s y) t x = -(μ / χ) * (h t x * η t x - 1))

@[simp] theorem isHyperbolicRelaxationSolution_iff (g χ μ : ℝ) (h u η w : ℝ → ℝ → ℝ) :
    IsHyperbolicRelaxationSolution g χ μ h u η w ↔
      (∀ t x, 0 < h t x) ∧
        (∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) ∧
        (∀ t x, partialT (fun s y ↦ h s y * u s y) t x +
          partialX (fun s y ↦
            h s y * (u s y) ^ 2 + hypTotalPressure g μ (h s y) (η s y)) t x = 0) ∧
        (∀ t x, partialT (fun s y ↦ h s y * η s y) t x +
          partialX (fun s y ↦ h s y * u s y * η s y) t x = h t x * w t x) ∧
        (∀ t x, partialT (fun s y ↦ h s y * w s y) t x +
          partialX (fun s y ↦ h s y * u s y * w s y) t x =
            -(μ / χ) * (h t x * η t x - 1)) := by rfl

/-- Equivalence of the conservative hyperbolic relaxation system and the non-conservative
material transport equations $\dot{\eta} = w$, $\dot{w} = -(\mu / \chi)(\eta - h^{-1})$ for
differentiable fields $(h, u, \eta, w)$. -/
theorem isHyperbolicRelaxationSolution_iff_material {g χ μ : ℝ} {h u η w : ℝ → ℝ → ℝ}
    (hh : Differentiable ℝ (Function.uncurry h)) (hu : Differentiable ℝ (Function.uncurry u))
    (hη : Differentiable ℝ (Function.uncurry η)) (hw : Differentiable ℝ (Function.uncurry w)) :
    IsHyperbolicRelaxationSolution g χ μ h u η w ↔
      (∀ t x, 0 < h t x) ∧
        (∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) ∧
        (∀ t x, partialT (fun s y ↦ h s y * u s y) t x +
          partialX (fun s y ↦
            h s y * (u s y) ^ 2 + hypTotalPressure g μ (h s y) (η s y)) t x = 0) ∧
        (∀ t x, materialDeriv1D u η t x = w t x) ∧
        (∀ t x, materialDeriv1D u w t x = -(μ / χ) * (η t x - invDepth h t x)) := by
  rw [isHyperbolicRelaxationSolution_iff]
  refine and_congr_right fun hpos ↦ and_congr_right fun hmass ↦ and_congr_right fun _ ↦ ?_
  have hscalar : ∀ (f src : ℝ → ℝ → ℝ) (hf : Differentiable ℝ (Function.uncurry f)) (t x : ℝ),
      partialT (fun s y ↦ h s y * f s y) t x +
        partialX (fun s y ↦ h s y * u s y * f s y) t x = h t x * src t x ↔
        materialDeriv1D u f t x = src t x := fun f src hf t x ↦ by
    obtain ⟨hht, hhx⟩ := diffAt_slice (hh (t, x)); have hux := (diffAt_slice (hu (t, x))).2
    obtain ⟨hft, hfx⟩ := diffAt_slice (hf (t, x))
    rw [partialT_mul hht hft,
      partialX_mul (f := fun s y ↦ h s y * u s y) (hhx.mul hux) hfx, materialDeriv1D_apply,
      show partialT h t x * f t x + h t x * partialT f t x +
          (partialX (fun s y ↦ h s y * u s y) t x * f t x + h t x * u t x * partialX f t x) =
          h t x * (partialT f t x + u t x * partialX f t x) by
        linear_combination f t x * hmass t x]
    exact ⟨fun heq ↦ mul_left_cancel₀ (hpos t x).ne' heq, fun heq ↦ by rw [heq]⟩
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun t x ↦ (hscalar η w hη t x).mp (h1 t x), fun t x ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun t x ↦ (hscalar η w hη t x).mpr (h1 t x), fun t x ↦ ?_⟩⟩
  · apply (hscalar w (fun s y ↦ -(μ / χ) * (η s y - invDepth h s y)) hw t x).mp
    rw [h2 t x, invDepth_apply]; field_simp [(hpos t x).ne']
  · rw [(hscalar w (fun s y ↦ -(μ / χ) * (η s y - invDepth h s y)) hw t x).mpr (h2 t x),
      invDepth_apply]; field_simp [(hpos t x).ne']

/-- Elimination of $w$ from the first-order transport equations $\dot{\eta} = w$ and
$\dot{w} = -(\mu / \chi)(\eta - \tau)$ yields the second-order wave-like relaxation equation
$\ddot{\eta} + (\mu / \chi)(\eta - \tau) = 0$. -/
theorem wave_eta_of_material_relaxation {χ μ : ℝ} {h u η w : ℝ → ℝ → ℝ}
    (h1 : ∀ t x, materialDeriv1D u η t x = w t x)
    (h2 : ∀ t x, materialDeriv1D u w t x = -(μ / χ) * (η t x - invDepth h t x)) (t x : ℝ) :
    materialDeriv1D u (materialDeriv1D u η) t x + (μ / χ) * (η t x - invDepth h t x) = 0 := by
  rw [show materialDeriv1D u η = w from funext fun s ↦ funext fun y ↦ h1 s y, h2 t x]; ring

/-- Exact pressure elimination identity: whenever $\ddot{\eta} + (\mu / \chi)(\eta - \tau) = 0$
holds with $\chi \neq 0$, the relaxed total pressure equals
$p_{\mathrm{tot}} = \frac{g h^2}{2} - \chi \ddot{\eta}$. -/
theorem hypTotalPressure_eq_of_wave_eta {g χ μ : ℝ} (hχ : χ ≠ 0) {h u η : ℝ → ℝ → ℝ} {t x : ℝ}
    (hwave :
      materialDeriv1D u (materialDeriv1D u η) t x + (μ / χ) * (η t x - invDepth h t x) = 0) :
    hypTotalPressure g μ (h t x) (η t x) =
      g * (h t x) ^ 2 / 2 - χ * materialDeriv1D u (materialDeriv1D u η) t x := by
  rw [hypTotalPressure_apply]; rw [invDepth_apply] at hwave
  linear_combination χ * hwave - (η t x - (h t x)⁻¹) * mul_div_cancel₀ μ hχ

/-- Formal $\mu \to \infty$ asymptotic pressure recovery: along any family $\eta_\mu$ satisfying
$\ddot{\eta}_\mu + (\mu / \chi)(\eta_\mu - \tau) = 0$ ($\chi \neq 0$) whose second material
derivative converges $\ddot{\eta}_\mu(t, x) \to \ddot{\tau}(t, x)$ as $\mu \to \infty$, the
relaxed total pressure converges to the geometrical Green-Naghdi pressure
$\frac{g h^2}{2} - \chi \ddot{\tau}$. -/
theorem hypTotalPressure_tendsto_ggn {g χ : ℝ} (hχ : χ ≠ 0) {h u : ℝ → ℝ → ℝ}
    {ηFam : ℝ → ℝ → ℝ → ℝ} {t x : ℝ}
    (hwave : ∀ᶠ μ in atTop, materialDeriv1D u (materialDeriv1D u (ηFam μ)) t x +
      (μ / χ) * (ηFam μ t x - invDepth h t x) = 0)
    (hdd : Tendsto (fun μ ↦ materialDeriv1D u (materialDeriv1D u (ηFam μ)) t x) atTop
      (nhds (materialDeriv1D u (materialDeriv1D u (invDepth h)) t x))) :
    Tendsto (fun μ ↦ hypTotalPressure g μ (h t x) (ηFam μ t x)) atTop
      (nhds (g * (h t x) ^ 2 / 2 -
        χ * materialDeriv1D u (materialDeriv1D u (invDepth h)) t x)) := by
  refine (tendsto_const_nhds.sub (hdd.const_mul χ)).congr' ?_
  filter_upwards [hwave] with μ hμ; exact (hypTotalPressure_eq_of_wave_eta hχ hμ).symm

/-! ### 2. Conservative State, Flux Jacobian, Eigenvalues, and Real Diagonalizability -/

/-- Conservative state vector $U_{\mathrm{Hyp}} = (h, h u, h \eta, h w)^T$. -/
def hypConsState (h u η w : ℝ) : Fin 4 → ℝ := ![h, h * u, h * η, h * w]

theorem hypConsState_def (h u η w : ℝ) : hypConsState h u η w = ![h, h * u, h * η, h * w] := by
  rfl

@[simp] theorem hypConsState_zero (h u η w : ℝ) : hypConsState h u η w 0 = h := by rfl
@[simp] theorem hypConsState_one (h u η w : ℝ) : hypConsState h u η w 1 = h * u := by rfl
@[simp] theorem hypConsState_two (h u η w : ℝ) : hypConsState h u η w 2 = h * η := by rfl
@[simp] theorem hypConsState_three (h u η w : ℝ) : hypConsState h u η w 3 = h * w := by rfl

/-- Physical conservative flux vector $F(U)$ of the homogeneous hyperbolic relaxation system. -/
noncomputable def hypConsFlux (g μ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 1, (U 1) ^ 2 / U 0 + g * (U 0) ^ 2 / 2 + μ * (U 2 / U 0 - 1 / U 0),
    U 1 * U 2 / U 0, U 1 * U 3 / U 0]

theorem hypConsFlux_def (g μ : ℝ) (U : Fin 4 → ℝ) : hypConsFlux g μ U =
    ![U 1, (U 1) ^ 2 / U 0 + g * (U 0) ^ 2 / 2 + μ * (U 2 / U 0 - 1 / U 0),
      U 1 * U 2 / U 0, U 1 * U 3 / U 0] := by rfl

@[simp] theorem hypConsFlux_zero (g μ : ℝ) (U : Fin 4 → ℝ) : hypConsFlux g μ U 0 = U 1 := by rfl
@[simp] theorem hypConsFlux_one (g μ : ℝ) (U : Fin 4 → ℝ) : hypConsFlux g μ U 1 =
    (U 1) ^ 2 / U 0 + g * (U 0) ^ 2 / 2 + μ * (U 2 / U 0 - 1 / U 0) := by rfl
@[simp] theorem hypConsFlux_two (g μ : ℝ) (U : Fin 4 → ℝ) :
    hypConsFlux g μ U 2 = U 1 * U 2 / U 0 := by rfl
@[simp] theorem hypConsFlux_three (g μ : ℝ) (U : Fin 4 → ℝ) :
    hypConsFlux g μ U 3 = U 1 * U 3 / U 0 := by rfl

/-- Consistency of `hypConsFlux` on `hypConsState` for $h \neq 0$. -/
theorem hypConsFlux_hypConsState {g μ h u η w : ℝ} (hh : h ≠ 0) :
    hypConsFlux g μ (hypConsState h u η w) =
      ![h * u, h * u ^ 2 + hypTotalPressure g μ h η, h * u * η, h * u * w] := by
  ext i; fin_cases i <;> simp [hypTotalPressure_apply] <;> field_simp [hh]; ring

/-- Conservative flux Jacobian $A(U) = \partial F / \partial U$ in primitive variables. -/
noncomputable def hypFluxJacobian (g μ h u η w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![g * h - u ^ 2 - μ * η / h + μ / h ^ 2, 2 * u, μ / h, 0],
    ![-u * η, η, u, 0], ![-u * w, w, 0, u]]

theorem hypFluxJacobian_def (g μ h u η w : ℝ) : hypFluxJacobian g μ h u η w =
    Matrix.of ![![0, 1, 0, 0], ![g * h - u ^ 2 - μ * η / h + μ / h ^ 2, 2 * u, μ / h, 0],
      ![-u * η, η, u, 0], ![-u * w, w, 0, u]] := by rfl

/-- Exact Fréchet derivative of `hypConsFlux g μ` at `hypConsState h u η w` for $h \neq 0$. -/
theorem hasFDerivAt_hypConsFlux {g μ h u η w : ℝ} (hh : h ≠ 0) :
    HasFDerivAt (hypConsFlux g μ)
      (Matrix.toLin' (hypFluxJacobian g μ h u η w)).toContinuousLinearMap
      (hypConsState h u η w) := by
  rw [hasFDerivAt_pi']; intro i; set U := hypConsState h u η w
  have hp : ∀ j : Fin 4, HasFDerivAt (fun V : Fin 4 → ℝ ↦ V j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) U :=
    fun j ↦ hasFDerivAt_apply (𝕜 := ℝ) j U
  have hinv : HasFDerivAt (fun V : Fin 4 → ℝ ↦ (V 0)⁻¹)
      ((-(U 0 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) U := by
    refine ((hasFDerivAt_inv (𝕜 := ℝ) hh).comp U (hp 0)).congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm, U]
  fin_cases i
  · refine (hp 1).congr_fderiv ?_
    ext v; simp [hypFluxJacobian_def, dotProduct, Fin.sum_univ_four]
  · have htot := (((hp 1).pow 2).mul hinv).add (((hp 0).pow 2).const_mul (g / 2)) |>.add
      ((((hp 2).sub_const 1).mul hinv).const_mul μ)
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun V ↦ by
        simp [div_eq_mul_inv]; ring)).congr_fderiv ?_
    ext v; simp [hypFluxJacobian_def, dotProduct, Fin.sum_univ_four, U]; field_simp [hh]; ring
  · refine ((((hp 1).mul (hp 2)).mul hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun V ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
    ext v; simp [hypFluxJacobian_def, dotProduct, Fin.sum_univ_four, U]; field_simp [hh]; ring
  · refine ((((hp 1).mul (hp 3)).mul hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun V ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
    ext v; simp [hypFluxJacobian_def, dotProduct, Fin.sum_univ_four, U]; field_simp [hh]; ring

/-- Relaxed acoustic wave speed $c = \sqrt{g h + \mu (h^{-1})^2}$. -/
noncomputable def hypSoundSpeed (g μ h : ℝ) : ℝ := Real.sqrt (g * h + μ * (h⁻¹) ^ 2)

theorem hypSoundSpeed_def (g μ h : ℝ) :
    hypSoundSpeed g μ h = Real.sqrt (g * h + μ * (h⁻¹) ^ 2) := by rfl

@[simp] theorem hypSoundSpeed_apply (g μ h : ℝ) :
    hypSoundSpeed g μ h = Real.sqrt (g * h + μ * (h⁻¹) ^ 2) := by rfl

/-- Characteristic polynomial factorization:
$\det(X I - A(U)) = (X - (u - c))(X - u)^2 (X - (u + c))$. -/
theorem charpoly_hypFluxJacobian {g μ h u η w : ℝ} (hc : 0 ≤ g * h + μ * (h⁻¹) ^ 2) :
    (hypFluxJacobian g μ h u η w).charpoly =
      (X - C (u - hypSoundSpeed g μ h)) * (X - C u) ^ 2 *
        (X - C (u + hypSoundSpeed g μ h)) := by
  have hc2 : C (hypSoundSpeed g μ h) ^ 2 = C (g * h + μ * (h⁻¹) ^ 2) := by
    rw [← map_pow, hypSoundSpeed_apply, Real.sq_sqrt hc]
  rw [Matrix.charpoly, Matrix.det_fin_four]
  simp only [Matrix.charmatrix_apply_eq, Fin.isValue, Matrix.charmatrix_apply_ne, ne_eq,
    Fin.reduceEq, not_false_eq_true, hypFluxJacobian_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, div_eq_mul_inv, map_zero, map_one, map_sub,
    map_add, map_mul, map_neg, map_pow, map_ofNat]
  rw [← inv_pow, map_pow]; simp only [map_add, map_mul, map_pow] at hc2
  linear_combination (X - C u) ^ 2 * hc2

/-- Exact eigenvalue spectrum of `hypFluxJacobian`: $u - c$, $u$, and $u + c$. -/
theorem hasEigenvalue_hypFluxJacobian_iff {g μ h u η w lam : ℝ}
    (hc : 0 ≤ g * h + μ * (h⁻¹) ^ 2) :
    Module.End.HasEigenvalue (Matrix.toLin' (hypFluxJacobian g μ h u η w)) lam ↔
      lam = u - hypSoundSpeed g μ h ∨ lam = u ∨ lam = u + hypSoundSpeed g μ h := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    charpoly_hypFluxJacobian hc, Polynomial.IsRoot.def]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero, sq_eq_zero_iff,
    sub_eq_zero]; tauto

/-- Right-eigenvector matrix $R(U)$ with columns associated to $(u - c, u, u, u + c)$. -/
noncomputable def hypEigenvectorMatrix (g μ h u η w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c := hypSoundSpeed g μ h
  Matrix.of ![![1, 0, μ, 1], ![u - c, 0, μ * u, u + c],
    ![η, 0, μ * η - g * h ^ 2 - μ / h, η], ![w, 1, 0, w]]

theorem hypEigenvectorMatrix_def (g μ h u η w : ℝ) : hypEigenvectorMatrix g μ h u η w =
    let c := hypSoundSpeed g μ h
    Matrix.of ![![1, 0, μ, 1], ![u - c, 0, μ * u, u + c],
      ![η, 0, μ * η - g * h ^ 2 - μ / h, η], ![w, 1, 0, w]] := by rfl

/-- Complete real diagonalization $A(U) R(U) = R(U) \mathrm{diag}(u - c, u, u, u + c)$. -/
theorem hypFluxJacobian_mul_eigenvectorMatrix {g μ h u η w : ℝ} (hh : 0 < h)
    (hc : 0 ≤ g * h + μ * (h⁻¹) ^ 2) :
    hypFluxJacobian g μ h u η w * hypEigenvectorMatrix g μ h u η w =
      hypEigenvectorMatrix g μ h u η w *
        Matrix.diagonal ![u - hypSoundSpeed g μ h, u, u, u + hypSoundSpeed g μ h] := by
  have hne : h ≠ 0 := hh.ne'
  have hc2 : (hypSoundSpeed g μ h) ^ 2 = g * h + μ / h ^ 2 := by
    rw [hypSoundSpeed_apply, Real.sq_sqrt hc]; field_simp [hne]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [-hypSoundSpeed_apply, hypFluxJacobian_def, hypEigenvectorMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_four]
  · linear_combination -hc2
  · field_simp [hne]; ring
  · linear_combination -hc2
  · ring
  · ring

/-- Closed-form determinant $\det R(U) = 2 c (g h^3 + \mu) / h$ for $h \neq 0$. -/
theorem det_hypEigenvectorMatrix {g μ h u η w : ℝ} (hh : h ≠ 0) :
    (hypEigenvectorMatrix g μ h u η w).det = 2 * hypSoundSpeed g μ h * (g * h ^ 3 + μ) / h := by
  rw [Matrix.det_fin_four]
  simp only [hypEigenvectorMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hh]; ring

/-- Positivity and invertibility (`IsUnit`) of `hypEigenvectorMatrix` for $h, g, \mu > 0$. -/
theorem det_hypEigenvectorMatrix_pos {g μ h u η w : ℝ} (hh : 0 < h) (hg : 0 < g) (hμ : 0 < μ) :
    0 < (hypEigenvectorMatrix g μ h u η w).det ∧ IsUnit (hypEigenvectorMatrix g μ h u η w) := by
  have hc_pos : 0 < hypSoundSpeed g μ h := by
    rw [hypSoundSpeed_apply]; exact Real.sqrt_pos.mpr (by positivity)
  have hdet : 0 < (hypEigenvectorMatrix g μ h u η w).det := by
    rw [det_hypEigenvectorMatrix hh.ne']; positivity
  exact ⟨hdet, (Matrix.isUnit_iff_isUnit_det _).mpr hdet.ne'.isUnit⟩

/-- Complete real hyperbolicity: linear independence of the columns of `hypEigenvectorMatrix`. -/
theorem linearIndependent_cols_hypEigenvectorMatrix {g μ h u η w : ℝ} (hh : 0 < h) (hg : 0 < g)
    (hμ : 0 < μ) : LinearIndependent ℝ (hypEigenvectorMatrix g μ h u η w).col :=
  Matrix.linearIndependent_cols_of_det_ne_zero (det_hypEigenvectorMatrix_pos hh hg hμ).1.ne'

/-! ### 3. Augmented Lagrangian Variational Structure and Exact Energy Conservation -/

/-- Augmented-Lagrangian potential $W(h, \eta, \dot{\eta})$. -/
noncomputable def augmentedPotentialW (g χ μ h η dη : ℝ) : ℝ :=
  g * h ^ 2 / 2 - χ * h * dη ^ 2 / 2 + μ * h / 2 * (η - 1 / h) ^ 2

theorem augmentedPotentialW_def (g χ μ : ℝ) : augmentedPotentialW g χ μ =
    fun h η dη ↦ g * h ^ 2 / 2 - χ * h * dη ^ 2 / 2 + μ * h / 2 * (η - 1 / h) ^ 2 := by rfl

@[simp] theorem augmentedPotentialW_apply (g χ μ h η dη : ℝ) : augmentedPotentialW g χ μ h η dη =
    g * h ^ 2 / 2 - χ * h * dη ^ 2 / 2 + μ * h / 2 * (η - 1 / h) ^ 2 := by rfl

/-- Partial Legendre transform identity
$h \frac{\partial W}{\partial h} - W = p_{\mathrm{tot}}$ for $h \neq 0$. -/
theorem legendre_augmentedPotentialW {g χ μ h η dη : ℝ} (hh : h ≠ 0) :
    h * deriv (fun r ↦ augmentedPotentialW g χ μ r η dη) h -
      augmentedPotentialW g χ μ h η dη = hypTotalPressure g μ h η := by
  have hd : HasDerivAt (fun r ↦ augmentedPotentialW g χ μ r η dη)
      (g * h - χ * dη ^ 2 / 2 + (μ / 2 * η ^ 2 - μ / (2 * h ^ 2))) h := by
    have hcomb := ((((hasDerivAt_id' h).pow 2).const_mul (g / 2)).sub
      ((hasDerivAt_id' h).const_mul (χ * dη ^ 2 / 2))).add
      ((((hasDerivAt_id' h).const_mul (μ / 2 * η ^ 2)).sub (hasDerivAt_const h (μ * η))).add
        ((hasDerivAt_inv hh).const_mul (μ / 2)))
    refine (hcomb.congr_of_eventuallyEq ?_).congr_deriv (by field_simp [hh]; ring)
    filter_upwards [eventually_ne_nhds hh] with r hr
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, augmentedPotentialW_apply]
    field_simp [hr]; ring
  rw [hd.deriv, augmentedPotentialW_apply, hypTotalPressure_apply]; field_simp [hh]; ring

/-- Euler-Lagrange identity for $\eta$ under mass conservation $h_t + (h u)_x = 0$. -/
theorem eulerLagrange_eta_augmentedPotentialW {g χ μ : ℝ} {h u η : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hη : ContDiff ℝ 2 (Function.uncurry η))
    (hmass : ∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) (t x : ℝ) :
    deriv (fun r ↦ augmentedPotentialW g χ μ (h t x) r (materialDeriv1D u η t x)) (η t x) -
      partialT (fun s y ↦ deriv (fun r ↦ augmentedPotentialW g χ μ (h s y) (η s y) r)
        (materialDeriv1D u η s y)) t x -
      partialX (fun s y ↦ deriv (fun r ↦ augmentedPotentialW g χ μ (h s y) (η s y) r)
        (materialDeriv1D u η s y) * u s y) t x =
      h t x * (χ * materialDeriv1D u (materialDeriv1D u η) t x +
        μ * (η t x - invDepth h t x)) := by
  have hd_eta : deriv (fun r ↦ augmentedPotentialW g χ μ (h t x) r (materialDeriv1D u η t x))
      (η t x) = μ * h t x * (η t x - (h t x)⁻¹) :=
    (((hasDerivAt_const (η t x) _).add
      ((((hasDerivAt_id (η t x)).sub_const (1 / h t x)).pow 2).const_mul (μ * h t x / 2)))
      |>.congr_deriv (by simp only [one_div, id_eq]; ring)).deriv
  have hd_deta : ∀ s y,
      deriv (fun r ↦ augmentedPotentialW g χ μ (h s y) (η s y) r) (materialDeriv1D u η s y) =
        -(χ * h s y * materialDeriv1D u η s y) := fun s y ↦ by
    set d₀ := materialDeriv1D u η s y
    exact ((((hasDerivAt_const d₀ (g * (h s y) ^ 2 / 2)).sub
      (((hasDerivAt_id d₀).pow 2).const_mul (χ * h s y / 2))).add
      (hasDerivAt_const d₀ (μ * h s y / 2 * (η s y - 1 / h s y) ^ 2))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp; ring))
      |>.congr_deriv (by simp only [id_eq]; ring)).deriv
  have hdh := hh.differentiable (by simp); have hdu := hu.differentiable (by simp)
  have hdη' := (contDiff_materialDeriv1D (n := 1) hu hη).differentiable (by simp)
  set dη := materialDeriv1D u η
  obtain ⟨hht, hhx⟩ := diffAt_slice (hdh (t, x)); have hux := (diffAt_slice (hdu (t, x))).2
  obtain ⟨hdηt, hdηx⟩ := diffAt_slice (hdη' (t, x))
  have heq1 : (fun s y ↦ deriv (fun r ↦ augmentedPotentialW g χ μ (h s y) (η s y) r) (dη s y)) =
      fun s y ↦ (-χ) * (h s y * dη s y) := by ext s y; rw [hd_deta]; ring
  have heq2 : (fun s y ↦
        deriv (fun r ↦ augmentedPotentialW g χ μ (h s y) (η s y) r) (dη s y) * u s y) =
      fun s y ↦ (-χ) * ((h s y * u s y) * dη s y) := by ext s y; rw [hd_deta]; ring
  rw [hd_eta, heq1, heq2,
    partialT_const_mul (-χ) (f := fun s y ↦ h s y * dη s y) (hht.mul hdηt),
    partialT_mul hht hdηt,
    partialX_const_mul (-χ) (f := fun s y ↦ (h s y * u s y) * dη s y) ((hhx.mul hux).mul hdηx),
    partialX_mul (f := fun s y ↦ h s y * u s y) (hhx.mul hux) hdηx,
    materialDeriv1D_apply u dη, invDepth_apply]
  linear_combination χ * dη t x * hmass t x

/-- Exact energy conservation law for any $C^1$ solution of `IsHyperbolicRelaxationSolution`. -/
theorem hyperbolic_relaxation_energy_conservation {g χ μ : ℝ} (hχ : χ ≠ 0)
    {h u η w : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hη : ContDiff ℝ 1 (Function.uncurry η)) (hw : ContDiff ℝ 1 (Function.uncurry w))
    (hsol : IsHyperbolicRelaxationSolution g χ μ h u η w) (t x : ℝ) :
    partialT (fun s y ↦ h s y * ((u s y) ^ 2 / 2 + g * h s y / 2 + χ * (w s y) ^ 2 / 2 +
        μ * (η s y - invDepth h s y) ^ 2 / 2)) t x +
      partialX (fun s y ↦ h s y * u s y * ((u s y) ^ 2 / 2 + g * h s y / 2 +
          χ * (w s y) ^ 2 / 2 + μ * (η s y - invDepth h s y) ^ 2 / 2) +
        hypTotalPressure g μ (h s y) (η s y) * u s y) t x = 0 := by
  have hdh := hh.differentiable (by simp); have hdu := hu.differentiable (by simp)
  have hdη := hη.differentiable (by simp); have hdw := hw.differentiable (by simp)
  obtain ⟨hpos, hmass, hmom, hmat_η, hmat_w⟩ :=
    (isHyperbolicRelaxationSolution_iff_material hdh hdu hdη hdw).mp hsol
  have hne : h t x ≠ 0 := (hpos t x).ne'
  obtain ⟨hht, hhx⟩ := diffAt_slice (hdh (t, x)); obtain ⟨hut, hux⟩ := diffAt_slice (hdu (t, x))
  obtain ⟨hηt, hηx⟩ := diffAt_slice (hdη (t, x)); obtain ⟨hwt, hwx⟩ := diffAt_slice (hdw (t, x))
  have hmass_exp : partialT h t x + (partialX h t x * u t x + h t x * partialX u t x) = 0 := by
    rw [← partialX_mul hhx hux]; exact hmass t x
  have hP_hd : HasDerivAt (fun y ↦ hypTotalPressure g μ (h t y) (η t y))
      (g * h t x * partialX h t x + μ * (partialX η t x + partialX h t x / (h t x) ^ 2)) x := by
    refine ((((hhx.hasDerivAt.pow 2).const_mul (g / 2)).add
      ((hηx.hasDerivAt.sub (hhx.hasDerivAt.inv hne)).const_mul μ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp; ring)).congr_deriv ?_
    rw [← partialX_apply h, ← partialX_apply η]; field_simp [hne]; ring
  have hP_px : partialX (fun s y ↦ hypTotalPressure g μ (h s y) (η s y)) t x =
      g * h t x * partialX h t x + μ * (partialX η t x + partialX h t x / (h t x) ^ 2) := by
    rw [partialX_apply, hP_hd.deriv]
  have hu2_x : partialX (fun s y ↦ (u s y) ^ 2) t x = 2 * u t x * partialX u t x := by
    have hd : HasDerivAt (fun y ↦ (u t y) ^ 2) _ x :=
      (hux.hasDerivAt.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [partialX_apply, hd.deriv, ← partialX_apply]; ring
  have hmom_u : h t x * (partialT u t x + u t x * partialX u t x) +
      (g * h t x * partialX h t x + μ * (partialX η t x + partialX h t x / (h t x) ^ 2)) = 0 := by
    have hm := hmom t x
    rw [partialT_mul hht hut, partialX_add (hhx.mul (hux.pow 2)) hP_hd.differentiableAt,
      partialX_mul hhx (hux.pow 2), hu2_x, hP_px] at hm
    linear_combination hm - u t x * hmass_exp
  set eField : ℝ → ℝ → ℝ := fun s y ↦
    (u s y) ^ 2 / 2 + g * h s y / 2 + χ * (w s y) ^ 2 / 2 + μ * (η s y - invDepth h s y) ^ 2 / 2
  have he_slice : ∀ (h₁ u₁ η₁ w₁ : ℝ → ℝ) (p : ℝ), h₁ p ≠ 0 →
      DifferentiableAt ℝ h₁ p → DifferentiableAt ℝ u₁ p → DifferentiableAt ℝ η₁ p →
      DifferentiableAt ℝ w₁ p →
      HasDerivAt (fun q ↦ (u₁ q) ^ 2 / 2 + g * h₁ q / 2 + χ * (w₁ q) ^ 2 / 2 +
          μ * (η₁ q - (h₁ q)⁻¹) ^ 2 / 2)
        (u₁ p * deriv u₁ p + g / 2 * deriv h₁ p + χ * w₁ p * deriv w₁ p +
          μ * (η₁ p - (h₁ p)⁻¹) * (deriv η₁ p + deriv h₁ p / (h₁ p) ^ 2)) p :=
    fun h₁ u₁ η₁ w₁ p hp1 dh1 du1 dη1 dw1 ↦ by
      have hd_diff : HasDerivAt (fun q ↦ η₁ q - (h₁ q)⁻¹) _ p :=
        (dη1.hasDerivAt.sub (dh1.hasDerivAt.inv hp1)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      refine (((((du1.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).add
        (dh1.hasDerivAt.const_mul (g / 2))).add ((dw1.hasDerivAt.pow 2).const_mul (χ / 2))).add
        ((hd_diff.pow 2).const_mul (μ / 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ by simp only [Pi.add_apply, Pi.pow_apply]; ring)
        |>.congr_deriv ?_
      simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, div_eq_mul_inv]; ring
  have he_t : HasDerivAt (fun s ↦ eField s x)
      (u t x * partialT u t x + g / 2 * partialT h t x + χ * w t x * partialT w t x +
        μ * (η t x - (h t x)⁻¹) * (partialT η t x + partialT h t x / (h t x) ^ 2)) t := by
    simpa only [partialT_apply] using
      (he_slice (fun s ↦ h s x) (fun s ↦ u s x) (fun s ↦ η s x) (fun s ↦ w s x) t
        hne hht hut hηt hwt).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only [eField]; simp [invDepth_apply])
  have he_x : HasDerivAt (fun y ↦ eField t y)
      (u t x * partialX u t x + g / 2 * partialX h t x + χ * w t x * partialX w t x +
        μ * (η t x - (h t x)⁻¹) * (partialX η t x + partialX h t x / (h t x) ^ 2)) x := by
    simpa only [partialX_apply] using
      (he_slice (fun y ↦ h t y) (fun y ↦ u t y) (fun y ↦ η t y) (fun y ↦ w t y) x
        hne hhx hux hηx hwx).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only [eField]; simp [invDepth_apply])
  change partialT (fun s y ↦ h s y * eField s y) t x +
    partialX (fun s y ↦ (h s y * u s y) * eField s y +
      hypTotalPressure g μ (h s y) (η s y) * u s y) t x = 0
  rw [partialT_mul hht he_t.differentiableAt,
    partialX_add (f := fun s y ↦ (h s y * u s y) * eField s y)
      ((hhx.mul hux).mul he_x.differentiableAt) (hP_hd.differentiableAt.mul hux),
    partialX_mul (f := fun s y ↦ h s y * u s y) (hhx.mul hux) he_x.differentiableAt,
    partialX_mul hhx hux, partialX_mul hP_hd.differentiableAt hux, partialT_apply eField,
    he_t.deriv, partialX_apply eField, he_x.deriv, hP_px, hypTotalPressure_apply]
  have hη_eq := hmat_η t x; have hw_eq := hmat_w t x
  rw [materialDeriv1D_apply] at hη_eq hw_eq; rw [invDepth_apply] at hw_eq
  have hχ_eq : χ * (partialT w t x + u t x * partialX w t x) = -μ * (η t x - (h t x)⁻¹) := by
    rw [hw_eq]; field_simp [hχ]
  dsimp only [eField]; rw [invDepth_apply]
  simp only [div_eq_mul_inv] at hmom_u ⊢; rw [← inv_pow] at hmom_u ⊢
  linear_combination
    ((u t x) ^ 2 * 2⁻¹ + g * h t x + χ * (w t x) ^ 2 * 2⁻¹ +
      μ * (η t x - (h t x)⁻¹) ^ 2 * 2⁻¹ + μ * (η t x - (h t x)⁻¹) * (h t x)⁻¹) * hmass_exp +
    u t x * hmom_u + h t x * w t x * hχ_eq + h t x * μ * (η t x - (h t x)⁻¹) * hη_eq +
    μ * (η t x - (h t x)⁻¹) * (-partialX u t x + (h t x)⁻¹ * partialT h t x +
      (h t x)⁻¹ * u t x * partialX h t x) * mul_inv_cancel₀ hne

/-- Smooth non-vacuity witness: a positive uniform flow $(h_0, u_0, h_0^{-1}, 0)$ with
$h_0 > 0$, $g > 0$, and $u_0 \neq 0$ satisfies `IsHyperbolicRelaxationSolution`. -/
theorem uniform_flow_isHyperbolicRelaxationSolution {g χ μ h₀ u₀ : ℝ}
    (hg : 0 < g) (hh₀ : 0 < h₀) (hu₀ : u₀ ≠ 0) :
    IsHyperbolicRelaxationSolution g χ μ
      (fun _ _ ↦ h₀) (fun _ _ ↦ u₀) (fun _ _ ↦ h₀⁻¹) (fun _ _ ↦ 0) ∧
      0 < h₀ * (u₀ ^ 2 / 2 + g * h₀ / 2) ∧
      h₀ * u₀ * (u₀ ^ 2 / 2 + g * h₀ / 2) + hypTotalPressure g μ h₀ h₀⁻¹ * u₀ ≠ 0 := by
  refine ⟨⟨fun _ _ ↦ hh₀, fun _ _ ↦ by simp [partialT_apply, partialX_apply],
    fun _ _ ↦ by simp [partialT_apply, partialX_apply],
    fun _ _ ↦ by simp [partialT_apply, partialX_apply],
    fun _ _ ↦ by simp [partialT_apply, partialX_apply, mul_inv_cancel₀ hh₀.ne']⟩,
    by positivity, ?_⟩
  rw [hypTotalPressure_apply, sub_self, mul_zero, add_zero,
    show h₀ * u₀ * (u₀ ^ 2 / 2 + g * h₀ / 2) + g * h₀ ^ 2 / 2 * u₀ =
      u₀ * (h₀ * (u₀ ^ 2 / 2 + g * h₀)) by ring]
  exact mul_ne_zero hu₀ (by positivity)

/-! ### 4. Appendix C: Equilibrium Initialization, Stiff ODE Solver, RD Splitting, and CFL -/

/-- Equilibrium initialization of the auxiliary relaxation velocity: if $h(0, x) > 0$,
$h_t + (h u)_x = 0$, and $\eta = h^{-1}$, then $\dot{\eta}(0, x) = u_x(0, x) / h(0, x)$. -/
theorem equilibrium_init_materialDeriv_eta {h u η : ℝ → ℝ → ℝ} {x : ℝ}
    (hh_pos : 0 < h 0 x) (hh_t : DifferentiableAt ℝ (fun s ↦ h s x) 0)
    (hh_x : DifferentiableAt ℝ (fun y ↦ h 0 y) x) (hu_x : DifferentiableAt ℝ (fun y ↦ u 0 y) x)
    (hmass : partialT h 0 x + partialX (fun s y ↦ h s y * u s y) 0 x = 0) (hη : η = invDepth h) :
    materialDeriv1D u η 0 x = partialX u 0 x / h 0 x := by
  subst hη; have hne : h 0 x ≠ 0 := hh_pos.ne'
  have hd_t : HasDerivAt (fun s ↦ (h s x)⁻¹) _ 0 :=
    (hh_t.hasDerivAt.inv hne).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd_x : HasDerivAt (fun y ↦ (h 0 y)⁻¹) _ x :=
    (hh_x.hasDerivAt.inv hne).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [partialX_mul hh_x hu_x] at hmass
  rw [materialDeriv1D_apply, invDepth_def, partialT_apply, hd_t.deriv, ← partialT_apply,
    partialX_apply, hd_x.deriv, ← partialX_apply]
  field_simp [hne]; linarith

/-- Analytical solution $\eta(t)$ of the stiff relaxation step $O_1(t)$. -/
noncomputable def stiffEtaSol (α τ₀ η₀ w₀ t : ℝ) : ℝ :=
  η₀ * Real.cos (Real.sqrt α * t) + τ₀ * (1 - Real.cos (Real.sqrt α * t)) +
    (w₀ / Real.sqrt α) * Real.sin (Real.sqrt α * t)

theorem stiffEtaSol_def (α τ₀ η₀ w₀ : ℝ) : stiffEtaSol α τ₀ η₀ w₀ = fun t ↦
    η₀ * Real.cos (Real.sqrt α * t) + τ₀ * (1 - Real.cos (Real.sqrt α * t)) +
      (w₀ / Real.sqrt α) * Real.sin (Real.sqrt α * t) := by rfl

@[simp] theorem stiffEtaSol_apply (α τ₀ η₀ w₀ t : ℝ) : stiffEtaSol α τ₀ η₀ w₀ t =
    η₀ * Real.cos (Real.sqrt α * t) + τ₀ * (1 - Real.cos (Real.sqrt α * t)) +
      (w₀ / Real.sqrt α) * Real.sin (Real.sqrt α * t) := by rfl

/-- Analytical solution $w(t)$ of the stiff relaxation step $O_1(t)$. -/
noncomputable def stiffWSol (α τ₀ η₀ w₀ t : ℝ) : ℝ :=
  w₀ * Real.cos (Real.sqrt α * t) - (η₀ - τ₀) * Real.sqrt α * Real.sin (Real.sqrt α * t)

theorem stiffWSol_def (α τ₀ η₀ w₀ : ℝ) : stiffWSol α τ₀ η₀ w₀ = fun t ↦
    w₀ * Real.cos (Real.sqrt α * t) -
      (η₀ - τ₀) * Real.sqrt α * Real.sin (Real.sqrt α * t) := by rfl

@[simp] theorem stiffWSol_apply (α τ₀ η₀ w₀ t : ℝ) : stiffWSol α τ₀ η₀ w₀ t =
    w₀ * Real.cos (Real.sqrt α * t) -
      (η₀ - τ₀) * Real.sqrt α * Real.sin (Real.sqrt α * t) := by rfl

/-- Initial-value consistency $(O_1(0)(\eta_0, w_0)) = (\eta_0, w_0)$. -/
theorem stiffSol_zero (α τ₀ η₀ w₀ : ℝ) :
    stiffEtaSol α τ₀ η₀ w₀ 0 = η₀ ∧ stiffWSol α τ₀ η₀ w₀ 0 = w₀ := by simp

/-- Exact flow semigroup property $O_1(s)(O_1(t)(\eta_0, w_0)) = O_1(s + t)(\eta_0, w_0)$. -/
theorem stiffSol_semigroup {α τ₀ η₀ w₀ s t : ℝ} (hα : 0 < α) :
    stiffEtaSol α τ₀ (stiffEtaSol α τ₀ η₀ w₀ t) (stiffWSol α τ₀ η₀ w₀ t) s =
        stiffEtaSol α τ₀ η₀ w₀ (s + t) ∧
      stiffWSol α τ₀ (stiffEtaSol α τ₀ η₀ w₀ t) (stiffWSol α τ₀ η₀ w₀ t) s =
        stiffWSol α τ₀ η₀ w₀ (s + t) := by
  have hsq_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have harg : Real.sqrt α * (s + t) = Real.sqrt α * s + Real.sqrt α * t := by ring
  constructor <;>
    · simp only [stiffEtaSol_apply, stiffWSol_apply, harg, Real.cos_add, Real.sin_add]
      field_simp [hsq_ne]; ring

/-- Exact ODE satisfaction for the stiff Strang sub-step $O_1(t)$ with $h_0 = \tau_0^{-1}$. -/
theorem stiffSol_hasDerivAt {χ μ τ₀ η₀ w₀ t : ℝ} (hχ : 0 < χ) (hμ : 0 < μ) (hτ₀ : 0 < τ₀) :
    let α := μ / χ; let h₀ := τ₀⁻¹
    HasDerivAt (fun s ↦ h₀ * stiffEtaSol α τ₀ η₀ w₀ s) (h₀ * stiffWSol α τ₀ η₀ w₀ t) t ∧
      HasDerivAt (fun s ↦ h₀ * stiffWSol α τ₀ η₀ w₀ s)
        (-(μ / χ) * (h₀ * stiffEtaSol α τ₀ η₀ w₀ t - 1)) t := by
  intro α h₀; have hα : 0 < α := div_pos hμ hχ
  have hsq_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα.le
  have hθ : HasDerivAt (fun s ↦ Real.sqrt α * s) (Real.sqrt α) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt α)
  have hcos := hθ.cos; have hsin := hθ.sin
  constructor
  · refine (((((hcos.const_mul η₀).add (((hasDerivAt_const t 1).sub hcos).const_mul τ₀)).add
        (hsin.const_mul (w₀ / Real.sqrt α))).const_mul h₀).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [stiffWSol_apply]; field_simp [hsq_ne]; ring
  · refine ((((hcos.const_mul w₀).sub
        (hsin.const_mul ((η₀ - τ₀) * Real.sqrt α))).const_mul h₀).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [stiffEtaSol_apply]; dsimp only [α, h₀] at hsq_ne hsq ⊢
    field_simp [hsq_ne, hτ₀.ne', hχ.ne']; rw [hsq]; field_simp [hχ.ne']; ring

/-- Pointwise `deriv` form of `stiffSol_hasDerivAt` for the stiff Strang ODE sub-step. -/
theorem stiffSol_deriv_eq {χ μ τ₀ η₀ w₀ t : ℝ} (hχ : 0 < χ) (hμ : 0 < μ) (hτ₀ : 0 < τ₀) :
    deriv (fun s ↦ τ₀⁻¹ * stiffEtaSol (μ / χ) τ₀ η₀ w₀ s) t =
        τ₀⁻¹ * stiffWSol (μ / χ) τ₀ η₀ w₀ t ∧
      deriv (fun s ↦ τ₀⁻¹ * stiffWSol (μ / χ) τ₀ η₀ w₀ s) t =
        -(μ / χ) * (τ₀⁻¹ * stiffEtaSol (μ / χ) τ₀ η₀ w₀ t - 1) :=
  ⟨(stiffSol_hasDerivAt hχ hμ hτ₀).1.deriv, (stiffSol_hasDerivAt hχ hμ hτ₀).2.deriv⟩

/-- Exact stiff-step energy conservation: $\frac{\chi}{2} w^2 + \frac{\mu}{2}(\eta - \tau_0)^2$
is strictly invariant in time $t$. -/
theorem stiffSol_energy_conservation {χ μ : ℝ} (hχ : 0 < χ) (hμ : 0 < μ)
    (τ₀ η₀ w₀ t : ℝ) :
    χ * (stiffWSol (μ / χ) τ₀ η₀ w₀ t) ^ 2 / 2 +
        μ * (stiffEtaSol (μ / χ) τ₀ η₀ w₀ t - τ₀) ^ 2 / 2 =
      χ * w₀ ^ 2 / 2 + μ * (η₀ - τ₀) ^ 2 / 2 := by
  set s := Real.sqrt (μ / χ); have hα : 0 < μ / χ := div_pos hμ hχ
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hcs2 : χ * s ^ 2 = μ := by rw [Real.sq_sqrt hα.le]; exact mul_div_cancel₀ μ hχ.ne'
  have htrig := Real.cos_sq_add_sin_sq (s * t)
  simp only [stiffEtaSol_apply, stiffWSol_apply, show Real.sqrt (μ / χ) = s from rfl]
  field_simp [hs_ne]; rw [← hcs2]
  linear_combination (χ * w₀ ^ 2 * s ^ 2 + χ * s ^ 4 * (η₀ - τ₀) ^ 2) * htrig

/-- Left-biased Residual Distribution cell fluctuation $\varphi / 2 + \delta A \varphi$. -/
noncomputable def rdSplitLeft {n : Type*} [Fintype n] (δ A : Matrix n n ℝ) (φ : n → ℝ) : n → ℝ :=
  (2 : ℝ)⁻¹ • φ + (δ * A).mulVec φ

theorem rdSplitLeft_def {n : Type*} [Fintype n] (δ A : Matrix n n ℝ) (φ : n → ℝ) :
    rdSplitLeft δ A φ = (2 : ℝ)⁻¹ • φ + (δ * A).mulVec φ := by rfl

@[simp] theorem rdSplitLeft_apply {n : Type*} [Fintype n] (δ A : Matrix n n ℝ) (φ : n → ℝ)
    (i : n) : rdSplitLeft δ A φ i = (2 : ℝ)⁻¹ * φ i + (δ * A).mulVec φ i := by rfl

/-- Right-biased Residual Distribution cell fluctuation $\varphi / 2 - \delta A \varphi$. -/
noncomputable def rdSplitRight {n : Type*} [Fintype n] (δ A : Matrix n n ℝ) (φ : n → ℝ) : n → ℝ :=
  (2 : ℝ)⁻¹ • φ - (δ * A).mulVec φ

theorem rdSplitRight_def {n : Type*} [Fintype n] (δ A : Matrix n n ℝ) (φ : n → ℝ) :
    rdSplitRight δ A φ = (2 : ℝ)⁻¹ • φ - (δ * A).mulVec φ := by rfl

@[simp] theorem rdSplitRight_apply {n : Type*} [Fintype n] (δ A : Matrix n n ℝ) (φ : n → ℝ)
    (i : n) : rdSplitRight δ A φ i = (2 : ℝ)⁻¹ * φ i - (δ * A).mulVec φ i := by rfl

/-- Exact Residual Distribution cell conservation recovering the full residual $\varphi$. -/
theorem rdSplit_sum_eq {n : Type*} [Fintype n] (δ A : Matrix n n ℝ) (φ : n → ℝ) :
    ((2 : ℝ)⁻¹ • φ + (δ * A).mulVec φ) + ((2 : ℝ)⁻¹ • φ - (δ * A).mulVec φ) = φ ∧
      rdSplitLeft δ A φ + rdSplitRight δ A φ = φ := by
  have hsum : ((2 : ℝ)⁻¹ • φ + (δ * A).mulVec φ) + ((2 : ℝ)⁻¹ • φ - (δ * A).mulVec φ) = φ := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨hsum, hsum⟩

/-- Maximum absolute characteristic wave speed $\max(|u - c|, |u|, |u + c|) = |u| + c$. -/
theorem max_abs_hypEigenvalues (g μ h u : ℝ) :
    max (max |u - hypSoundSpeed g μ h| |u|) |u + hypSoundSpeed g μ h| =
      |u| + hypSoundSpeed g μ h := by
  set c := hypSoundSpeed g μ h; have hc : 0 ≤ c := Real.sqrt_nonneg _
  apply le_antisymm
  · refine max_le (max_le ?_ (by linarith)) ((abs_add_le u c).trans (by rw [abs_of_nonneg hc]))
    rw [abs_le]
    constructor <;> cases le_total 0 u <;> simp [abs_of_nonneg, abs_of_nonpos, *] <;> linarith
  · by_cases hu : 0 ≤ u
    · rw [← show |u + c| = |u| + c by rw [abs_of_nonneg (by linarith), abs_of_nonneg hu]]
      exact le_max_right _ _
    · push Not at hu
      rw [← show |u - c| = |u| + c by rw [abs_of_neg (by linarith), abs_of_neg hu]; ring]
      exact (le_max_left _ _).trans (le_max_left _ _)

end Papers.arxiv_2408_08625
