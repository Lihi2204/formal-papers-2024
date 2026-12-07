module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Zhou, Yuezhou Ma, Haixu Wu, Haowen
   Wang, Mingsheng Long, "Unisolver: PDE-Conditional Transformers Towards Universal Neural PDE
   Solvers", arXiv:2405.17527 (v5), https://arxiv.org/abs/2405.17527. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Wave1D.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Wave Solution Operators, Characteristic Splitting, and Duhamel Principle

This module formalizes the analytical wave-operator foundations supporting Appendix F of Zhou et
al. (2025, following Evans 2022): the homogeneous velocity/position wave operators `waveVelSolOp`
and `wavePosSol`, the inhomogeneous Duhamel forcing operator `waveForceSol`, and the full Cauchy
solution `waveCauchySol`, together with:

* Oddness and $P$-periodicity preservation under spatial odd/periodic extensions.
* Characteristic-splitting representation (`lemma_integral_characteristic`, `contDiff_waveVelSolOp`,
  `isWave1DSolOn_waveVelSolOp`, `waveVelSolOp_pde`, `deriv_waveVelSolOp_time_zero`) for
  $S_\Psi(x,t) = \frac{1}{2a} \int_{x-at}^{x+at} \Psi(\xi)\,\mathrm{d}\xi$ and verification of
  the homogeneous wave Cauchy problem.
* Time-derivative identity (`wavePosSol_eq_deriv_waveVelSolOp`) and $C^2$ Duhamel verification for
  `waveForceSol` and `waveCauchySol` on $[0, T] \times \mathbb{R}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_17527

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Wave Solution Operators and Symmetries -/

/-- Homogeneous velocity wave operator
$S_g(x, t) = \frac{1}{2a} \int_{x - a t}^{x + a t} g(\xi)\,\mathrm{d}\xi$. -/
def waveVelSolOp (a : ℝ) (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (2 * a)⁻¹ * ∫ ξ in x - a * t..x + a * t, g ξ

/-- Definitional equality for `waveVelSolOp`. -/
theorem waveVelSolOp_def (a : ℝ) (g : ℝ → ℝ) :
    waveVelSolOp a g = fun x t ↦ (2 * a)⁻¹ * ∫ ξ in x - a * t..x + a * t, g ξ := by
  rfl

/-- Pointwise evaluation of `waveVelSolOp`. -/
@[simp]
theorem waveVelSolOp_apply (a : ℝ) (g : ℝ → ℝ) (x t : ℝ) :
    waveVelSolOp a g x t = (2 * a)⁻¹ * ∫ ξ in x - a * t..x + a * t, g ξ := by
  rfl

/-- Representation of `waveVelSolOp` in terms of `TauCeti.PDE.dAlembert`. -/
theorem waveVelSolOp_eq_dAlembert {a : ℝ} (ha : a ≠ 0) (g : ℝ → ℝ) (x t : ℝ) :
    waveVelSolOp a g x t = TauCeti.PDE.dAlembert 0 (fun ξ ↦ a⁻¹ * g ξ) (a * t) x := by
  simp only [waveVelSolOp_apply, TauCeti.PDE.dAlembert_def, Pi.zero_apply, add_zero,
    smul_eq_mul, mul_zero, zero_add, intervalIntegral.integral_const_mul]
  field_simp [ha]

/-- At `t = 0`, `waveVelSolOp a g x 0 = 0`. -/
theorem waveVelSolOp_time_zero (a : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    waveVelSolOp a g x 0 = 0 := by
  simp [waveVelSolOp_apply]

/-- Spatial oddness of `g` is preserved by `waveVelSolOp a g · t`. -/
theorem waveVelSolOp_odd_of_odd {a : ℝ} {g : ℝ → ℝ} (hodd : Function.Odd g) (t : ℝ) :
    Function.Odd (fun x ↦ waveVelSolOp a g x t) := by
  intro x
  simp only [waveVelSolOp_apply]
  have hint : ∫ ξ in -x - a * t..-x + a * t, g ξ = -∫ ξ in x - a * t..x + a * t, g ξ := by
    have h1 := intervalIntegral.integral_comp_neg g (a := x - a * t) (b := x + a * t)
    have hneg : ∀ ξ, g (-ξ) = -g ξ := fun ξ ↦ hodd ξ
    rw [show -(x + a * t) = -x - a * t by ring, show -(x - a * t) = -x + a * t by ring] at h1
    rw [← h1]
    simp_rw [hneg]
    exact intervalIntegral.integral_neg
  rw [hint, mul_neg]

/-- Spatial `P`-periodicity of `g` is preserved by `waveVelSolOp a g · t`. -/
theorem waveVelSolOp_periodic_of_periodic {a P : ℝ} {g : ℝ → ℝ}
    (hper : Function.Periodic g P) (t : ℝ) :
    Function.Periodic (fun x ↦ waveVelSolOp a g x t) P := by
  intro x
  simp only [waveVelSolOp_apply]
  have h1 := intervalIntegral.integral_comp_add_right g P (a := x - a * t) (b := x + a * t)
  have hper' : ∀ ξ, g (ξ + P) = g ξ := fun ξ ↦ hper ξ
  simp_rw [hper'] at h1
  rw [show x + P - a * t = x - a * t + P by ring, show x + P + a * t = x + a * t + P by ring,
    ← h1]

/-- Homogeneous initial-position wave operator
$U_1(x, t) = \frac{1}{2}(\Phi(x + a t) + \Phi(x - a t))$. -/
def wavePosSol (a : ℝ) (Φ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (Φ (x + a * t) + Φ (x - a * t))

/-- Definitional equality for `wavePosSol`. -/
theorem wavePosSol_def (a : ℝ) (Φ : ℝ → ℝ) :
    wavePosSol a Φ = fun x t ↦ (2 : ℝ)⁻¹ * (Φ (x + a * t) + Φ (x - a * t)) := by
  rfl

/-- Pointwise evaluation of `wavePosSol`. -/
@[simp]
theorem wavePosSol_apply (a : ℝ) (Φ : ℝ → ℝ) (x t : ℝ) :
    wavePosSol a Φ x t = (2 : ℝ)⁻¹ * (Φ (x + a * t) + Φ (x - a * t)) := by
  rfl

/-- Representation of `wavePosSol` in terms of `TauCeti.PDE.dAlembert`. -/
theorem wavePosSol_eq_dAlembert (a : ℝ) (Φ : ℝ → ℝ) (x t : ℝ) :
    wavePosSol a Φ x t = TauCeti.PDE.dAlembert Φ 0 (a * t) x := by
  simp [wavePosSol_apply, TauCeti.PDE.dAlembert_zero_right]

/-- At `t = 0`, `wavePosSol a Φ x 0 = Φ x`. -/
theorem wavePosSol_time_zero (a : ℝ) (Φ : ℝ → ℝ) (x : ℝ) :
    wavePosSol a Φ x 0 = Φ x := by
  simp [wavePosSol_apply]
  ring

/-- Spatial oddness of `Φ` is preserved by `wavePosSol a Φ · t`. -/
theorem wavePosSol_odd_of_odd {a : ℝ} {Φ : ℝ → ℝ} (hodd : Function.Odd Φ) (t : ℝ) :
    Function.Odd (fun x ↦ wavePosSol a Φ x t) := by
  intro x
  simp only [wavePosSol_apply]
  rw [show -x + a * t = -(x - a * t) by ring, show -x - a * t = -(x + a * t) by ring,
    hodd, hodd]
  ring

/-- Spatial `P`-periodicity of `Φ` is preserved by `wavePosSol a Φ · t`. -/
theorem wavePosSol_periodic_of_periodic {a P : ℝ} {Φ : ℝ → ℝ}
    (hper : Function.Periodic Φ P) (t : ℝ) :
    Function.Periodic (fun x ↦ wavePosSol a Φ x t) P := by
  intro x
  simp only [wavePosSol_apply]
  rw [show x + P + a * t = x + a * t + P by ring, show x + P - a * t = x - a * t + P by ring,
    hper, hper]

/-- Inhomogeneous Duhamel forcing operator
$U_3(x, t) = \int_0^t S_{F(\cdot, \tau)}(x, t - \tau)\,\mathrm{d}\tau$. -/
def waveForceSol (a : ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, waveVelSolOp a (fun ξ ↦ F ξ τ) x (t - τ)

/-- Definitional equality for `waveForceSol`. -/
theorem waveForceSol_def (a : ℝ) (F : ℝ → ℝ → ℝ) :
    waveForceSol a F = fun x t ↦ ∫ τ in (0 : ℝ)..t, waveVelSolOp a (fun ξ ↦ F ξ τ) x (t - τ) := by
  rfl

/-- Pointwise evaluation of `waveForceSol`. -/
@[simp]
theorem waveForceSol_apply (a : ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    waveForceSol a F x t = ∫ τ in (0 : ℝ)..t, waveVelSolOp a (fun ξ ↦ F ξ τ) x (t - τ) := by
  rfl

/-- Double-integral form of `waveForceSol`. -/
theorem waveForceSol_eq_double_integral (a : ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    waveForceSol a F x t =
      (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..t, ∫ ξ in x - a * (t - τ)..x + a * (t - τ), F ξ τ := by
  simp [waveForceSol_apply, waveVelSolOp_apply, intervalIntegral.integral_const_mul]

/-- At `t = 0`, `waveForceSol a F x 0 = 0`. -/
theorem waveForceSol_time_zero (a : ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    waveForceSol a F x 0 = 0 := by
  simp [waveForceSol_apply]

/-- Spatial oddness of `F · τ` for `τ ∈ uIcc 0 t` is preserved by `waveForceSol a F · t`. -/
theorem waveForceSol_odd_of_oddOn {a t : ℝ} {F : ℝ → ℝ → ℝ}
    (hodd : ∀ τ ∈ uIcc 0 t, Function.Odd (fun ξ ↦ F ξ τ)) :
    Function.Odd (fun x ↦ waveForceSol a F x t) := by
  intro x
  simp only [waveForceSol_apply]
  have hcongr : EqOn (fun τ ↦ waveVelSolOp a (fun ξ ↦ F ξ τ) (-x) (t - τ))
      (fun τ ↦ -waveVelSolOp a (fun ξ ↦ F ξ τ) x (t - τ)) (uIcc 0 t) :=
    fun τ hτ ↦ waveVelSolOp_odd_of_odd (hodd τ hτ) (t - τ) x
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]

/-- Global spatial oddness of `F · τ` is preserved by `waveForceSol a F · t`. -/
theorem waveForceSol_odd_of_odd {a : ℝ} {F : ℝ → ℝ → ℝ}
    (hodd : ∀ τ, Function.Odd (fun ξ ↦ F ξ τ)) (t : ℝ) :
    Function.Odd (fun x ↦ waveForceSol a F x t) :=
  waveForceSol_odd_of_oddOn fun τ _ ↦ hodd τ

/-- Spatial `P`-periodicity of `F · τ` for `τ ∈ uIcc 0 t` is preserved by
`waveForceSol a F · t`. -/
theorem waveForceSol_periodic_of_periodicOn {a P t : ℝ} {F : ℝ → ℝ → ℝ}
    (hper : ∀ τ ∈ uIcc 0 t, Function.Periodic (fun ξ ↦ F ξ τ) P) :
    Function.Periodic (fun x ↦ waveForceSol a F x t) P := by
  intro x
  simp only [waveForceSol_apply]
  exact intervalIntegral.integral_congr fun τ hτ ↦
    waveVelSolOp_periodic_of_periodic (hper τ hτ) (t - τ) x

/-- Global spatial `P`-periodicity of `F · τ` is preserved by `waveForceSol a F · t`. -/
theorem waveForceSol_periodic_of_periodic {a P : ℝ} {F : ℝ → ℝ → ℝ}
    (hper : ∀ τ, Function.Periodic (fun ξ ↦ F ξ τ) P) (t : ℝ) :
    Function.Periodic (fun x ↦ waveForceSol a F x t) P :=
  waveForceSol_periodic_of_periodicOn fun τ _ ↦ hper τ

/-- Full inhomogeneous 1D wave Cauchy solution `U = U₁ + U₂ + U₃`. -/
def waveCauchySol (a : ℝ) (Φ Ψ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  wavePosSol a Φ x t + waveVelSolOp a Ψ x t + waveForceSol a F x t

/-- Definitional equality for `waveCauchySol`. -/
theorem waveCauchySol_def (a : ℝ) (Φ Ψ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) :
    waveCauchySol a Φ Ψ F =
      fun x t ↦ wavePosSol a Φ x t + waveVelSolOp a Ψ x t + waveForceSol a F x t := by
  rfl

/-- Pointwise evaluation of `waveCauchySol`. -/
@[simp]
theorem waveCauchySol_apply (a : ℝ) (Φ Ψ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    waveCauchySol a Φ Ψ F x t =
      wavePosSol a Φ x t + waveVelSolOp a Ψ x t + waveForceSol a F x t := by
  rfl

/-- At `t = 0`, `waveCauchySol a Φ Ψ F x 0 = Φ x`. -/
theorem waveCauchySol_time_zero (a : ℝ) (Φ Ψ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    waveCauchySol a Φ Ψ F x 0 = Φ x := by
  rw [waveCauchySol_apply, wavePosSol_time_zero, waveVelSolOp_time_zero, waveForceSol_time_zero,
    add_zero, add_zero]

/-- Spatial oddness of `Φ`, `Ψ`, and `F · τ` (`τ ∈ uIcc 0 t`) is preserved by
`waveCauchySol a Φ Ψ F · t`. -/
theorem waveCauchySol_odd_of_oddOn {a t : ℝ} {Φ Ψ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hΦ : Function.Odd Φ) (hΨ : Function.Odd Ψ)
    (hF : ∀ τ ∈ uIcc 0 t, Function.Odd (fun ξ ↦ F ξ τ)) :
    Function.Odd (fun x ↦ waveCauchySol a Φ Ψ F x t) := by
  intro x
  simp only [waveCauchySol_apply]
  have h1 : wavePosSol a Φ (-x) t = -wavePosSol a Φ x t := wavePosSol_odd_of_odd hΦ t x
  have h2 : waveVelSolOp a Ψ (-x) t = -waveVelSolOp a Ψ x t := waveVelSolOp_odd_of_odd hΨ t x
  have h3 : waveForceSol a F (-x) t = -waveForceSol a F x t := waveForceSol_odd_of_oddOn hF x
  rw [h1, h2, h3]
  ring

/-- Global spatial oddness of `Φ`, `Ψ`, and `F` is preserved by `waveCauchySol a Φ Ψ F · t`. -/
theorem waveCauchySol_odd_of_odd {a : ℝ} {Φ Ψ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hΦ : Function.Odd Φ) (hΨ : Function.Odd Ψ)
    (hF : ∀ τ, Function.Odd (fun ξ ↦ F ξ τ)) (t : ℝ) :
    Function.Odd (fun x ↦ waveCauchySol a Φ Ψ F x t) :=
  waveCauchySol_odd_of_oddOn hΦ hΨ fun τ _ ↦ hF τ

/-- Spatial `P`-periodicity of `Φ`, `Ψ`, and `F · τ` (`τ ∈ uIcc 0 t`) is preserved by
`waveCauchySol a Φ Ψ F · t`. -/
theorem waveCauchySol_periodic_of_periodicOn {a P t : ℝ} {Φ Ψ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hΦ : Function.Periodic Φ P) (hΨ : Function.Periodic Ψ P)
    (hF : ∀ τ ∈ uIcc 0 t, Function.Periodic (fun ξ ↦ F ξ τ) P) :
    Function.Periodic (fun x ↦ waveCauchySol a Φ Ψ F x t) P := by
  intro x
  simp only [waveCauchySol_apply]
  have h1 : wavePosSol a Φ (x + P) t = wavePosSol a Φ x t := wavePosSol_periodic_of_periodic hΦ t x
  have h2 : waveVelSolOp a Ψ (x + P) t = waveVelSolOp a Ψ x t :=
    waveVelSolOp_periodic_of_periodic hΨ t x
  have h3 : waveForceSol a F (x + P) t = waveForceSol a F x t :=
    waveForceSol_periodic_of_periodicOn hF x
  rw [h1, h2, h3]

/-- Global spatial `P`-periodicity of `Φ`, `Ψ`, and `F` is preserved by
`waveCauchySol a Φ Ψ F · t`. -/
theorem waveCauchySol_periodic_of_periodic {a P : ℝ} {Φ Ψ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hΦ : Function.Periodic Φ P) (hΨ : Function.Periodic Ψ P)
    (hF : ∀ τ, Function.Periodic (fun ξ ↦ F ξ τ) P) (t : ℝ) :
    Function.Periodic (fun x ↦ waveCauchySol a Φ Ψ F x t) P :=
  waveCauchySol_periodic_of_periodicOn hΦ hΨ fun τ _ ↦ hF τ

/-! ### 2. Characteristic Splitting and `waveVelSolOp` Verification -/

/-- **Characteristic-splitting derivation** (Appendix F / Evans 2022): any global $C^2$ solution
$U$ of $\partial_{tt} U = a^2 \partial_{xx} U$ ($a \neq 0$) with $U(x, 0) = 0$ and
$\partial_t U(x, 0) = \Psi(x)$ equals $S_\Psi(x, t)$. Derived via operator splitting
$V = (\partial_t + a \partial_x) U$ and integration along characteristics. -/
theorem lemma_integral_characteristic {a : ℝ} (ha : a ≠ 0) {U : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ}
    (hU : ContDiff ℝ 2 (uncurry fun t x ↦ U x t))
    (hpde : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ U x r) s) t =
      a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ U z t) y) x)
    (h0 : ∀ x, U x 0 = 0) (h1 : ∀ x, deriv (fun s ↦ U x s) 0 = Ψ x) (x t : ℝ) :
    U x t = waveVelSolOp a Ψ x t := by
  let W : ℝ × ℝ → ℝ := uncurry fun t x ↦ U x t
  have hW_diff : Differentiable ℝ W := hU.differentiable (by norm_num)
  have hDW_cd : ContDiff ℝ 1 (fderiv ℝ W) := hU.fderiv_right (m := 1) (by norm_num)
  have hDW_diff : Differentiable ℝ (fderiv ℝ W) := hDW_cd.differentiable one_ne_zero
  have hUt : ∀ x' t', deriv (fun s ↦ U x' s) t' = fderiv ℝ W (t', x') (1, 0) := fun x' t' ↦ by
    have hd : HasDerivAt (fun s ↦ W (s, x')) (fderiv ℝ W (t', x') (1, 0)) t' := by
      simpa [Function.comp_def] using (hW_diff (t', x')).hasFDerivAt.comp_hasDerivAt t'
        ((hasDerivAt_id' t').prodMk (hasDerivAt_const t' x'))
    exact hd.deriv
  have hUx : ∀ x' t', deriv (fun y ↦ U y t') x' = fderiv ℝ W (t', x') (0, 1) := fun x' t' ↦ by
    have hd : HasDerivAt (fun y ↦ W (t', y)) (fderiv ℝ W (t', x') (0, 1)) x' := by
      simpa [Function.comp_def] using (hW_diff (t', x')).hasFDerivAt.comp_hasDerivAt x'
        ((hasDerivAt_const x' t').prodMk (hasDerivAt_id' x'))
    exact hd.deriv
  have hUtt : ∀ t' x', deriv (fun s ↦ deriv (fun r ↦ U x' r) s) t' =
      fderiv ℝ (fderiv ℝ W) (t', x') (1, 0) (1, 0) := fun t' x' ↦ by
    have hfun : (fun s ↦ deriv (fun r ↦ U x' r) s) = fun s ↦ fderiv ℝ W (s, x') (1, 0) :=
      funext fun s ↦ hUt x' s
    rw [hfun]
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ W (s, x'))
        (fderiv ℝ (fderiv ℝ W) (t', x') (1, 0)) t' := by
      simpa [Function.comp_def] using (hDW_diff (t', x')).hasFDerivAt.comp_hasDerivAt t'
        ((hasDerivAt_id' t').prodMk (hasDerivAt_const t' x'))
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt
      t' hcomp).deriv
  have hUxx : ∀ t' x', deriv (fun y ↦ deriv (fun z ↦ U z t') y) x' =
      fderiv ℝ (fderiv ℝ W) (t', x') (0, 1) (0, 1) := fun t' x' ↦ by
    have hfun : (fun y ↦ deriv (fun z ↦ U z t') y) = fun y ↦ fderiv ℝ W (t', y) (0, 1) :=
      funext fun y ↦ hUx y t'
    rw [hfun]
    have hcomp : HasDerivAt (fun y ↦ fderiv ℝ W (t', y))
        (fderiv ℝ (fderiv ℝ W) (t', x') (0, 1)) x' := by
      simpa [Function.comp_def] using (hDW_diff (t', x')).hasFDerivAt.comp_hasDerivAt x'
        ((hasDerivAt_const x' t').prodMk (hasDerivAt_id' x'))
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt
      x' hcomp).deriv
  let V : ℝ → ℝ → ℝ := fun x' t' ↦ deriv (fun s ↦ U x' s) t' + a * deriv (fun y ↦ U y t') x'
  have hV_eq : ∀ x' t', V x' t' = fderiv ℝ W (t', x') (1, 0) + a * fderiv ℝ W (t', x') (0, 1) :=
    fun x' t' ↦ by simp only [V, hUt, hUx]
  have hV_zero : ∀ y, V y 0 = Ψ y := fun y ↦ by
    have hz : (fun z ↦ U z 0) = fun _ ↦ (0 : ℝ) := funext h0
    simp only [V, h1 y, hz, deriv_const', mul_zero, add_zero]
  have hV_char : ∀ x' t', V x' t' = Ψ (x' + a * t') := by
    intro x' t'
    let γ : ℝ → ℝ × ℝ := fun s ↦ (s, x' + a * t' - a * s)
    have hγ : ∀ s, HasDerivAt γ (1, -a) s := fun s ↦ by
      have h2 : HasDerivAt (fun r ↦ x' + a * t' - a * r) (-a) s :=
        ((((hasDerivAt_id' s).const_mul a).const_sub (x' + a * t')).congr_deriv (by ring))
      exact (hasDerivAt_id' s).prodMk h2
    let Φline : ℝ → ℝ := fun s ↦ V (x' + a * t' - a * s) s
    have hΦ_deriv : ∀ s, HasDerivAt Φline 0 s := fun s ↦ by
      have hcomp : HasDerivAt (fun r ↦ fderiv ℝ W (γ r))
          (fderiv ℝ (fderiv ℝ W) (γ s) (1, -a)) s :=
        (hDW_diff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
      have h10 : HasDerivAt (fun r ↦ fderiv ℝ W (γ r) (1, 0))
          (fderiv ℝ (fderiv ℝ W) (γ s) (1, -a) (1, 0)) s :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt s hcomp
      have h01 : HasDerivAt (fun r ↦ fderiv ℝ W (γ r) (0, 1))
          (fderiv ℝ (fderiv ℝ W) (γ s) (1, -a) (0, 1)) s :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt s hcomp
      have hsum : HasDerivAt Φline
          (fderiv ℝ (fderiv ℝ W) (γ s) (1, -a) (1, 0) +
            a * fderiv ℝ (fderiv ℝ W) (γ s) (1, -a) (0, 1)) s := by
        convert h10.add (h01.const_mul a) using 1
        ext r
        simp [Φline, hV_eq, γ]
      have hdir : ((1 : ℝ), -a) = (1, 0) + (-a) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have hsymm : IsSymmSndFDerivAt ℝ W (γ s) := hU.contDiffAt.isSymmSndFDerivAt (by simp)
      have hmix : fderiv ℝ (fderiv ℝ W) (γ s) (0, 1) (1, 0) =
          fderiv ℝ (fderiv ℝ W) (γ s) (1, 0) (0, 1) := hsymm.eq (0, 1) (1, 0)
      have hwave := hpde s (x' + a * t' - a * s)
      rw [hUtt, hUxx] at hwave
      refine hsum.congr_deriv ?_
      rw [hdir, map_add, map_smul, add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, hmix, hwave]
      ring
    have hconst : Φline t' = Φline 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hΦ_deriv s).differentiableAt)
        (fun s ↦ (hΦ_deriv s).deriv) t' 0
    have hL : Φline t' = V x' t' := by simp [Φline]
    have hR : Φline 0 = Ψ (x' + a * t') := by simp [Φline, hV_zero]
    rw [← hL, hconst, hR]
  let η : ℝ → ℝ × ℝ := fun s ↦ (s, x - a * t + a * s)
  have hη : ∀ s, HasDerivAt η (1, a) s := fun s ↦
    (hasDerivAt_id' s).prodMk
      ((((hasDerivAt_id' s).const_mul a).const_add (x - a * t)).congr_deriv (by ring))
  have hφ_deriv : ∀ s, HasDerivAt (fun s ↦ U (x - a * t + a * s) s)
      (Ψ (x - a * t + 2 * a * s)) s := fun s ↦ by
    have hd : HasDerivAt (fun r ↦ W (η r)) (fderiv ℝ W (η s) (1, a)) s :=
      (hW_diff (η s)).hasFDerivAt.comp_hasDerivAt s (hη s)
    have hdir : ((1 : ℝ), a) = (1, 0) + a • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    refine hd.congr_deriv ?_
    rw [hdir, map_add, map_smul, smul_eq_mul, ← hV_eq (x - a * t + a * s) s,
      hV_char (x - a * t + a * s) s]
    ring_nf
  have hΨ_cont : Continuous Ψ := by
    have hfun : Ψ = fun y ↦ fderiv ℝ W (0, y) (1, 0) :=
      funext fun y ↦ (h1 y).symm.trans (hUt y 0)
    rw [hfun]
    have hcomp : Continuous fun y ↦ fderiv ℝ W (0, y) :=
      hDW_cd.continuous.comp (continuous_const.prodMk continuous_id)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hcomp
  have hint : IntervalIntegrable (fun s ↦ Ψ (x - a * t + 2 * a * s)) volume 0 t :=
    (hΨ_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable
      0 t
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s) hint
  have hleft : U (x - a * t + a * t) t - U (x - a * t + a * 0) 0 = U x t := by
    rw [show x - a * t + a * t = x by ring, show x - a * t + a * 0 = x - a * t by ring,
      h0 (x - a * t), sub_zero]
  rw [hleft] at hsub
  have hcv := intervalIntegral.integral_comp_mul_add Ψ (a := 0) (b := t)
    (mul_ne_zero two_ne_zero ha) (x - a * t)
  rw [show (2 * a) * 0 + (x - a * t) = x - a * t by ring,
    show (2 * a) * t + (x - a * t) = x + a * t by ring, smul_eq_mul] at hcv
  rw [← hsub, show (fun s ↦ Ψ (x - a * t + 2 * a * s)) = fun s ↦ Ψ ((2 * a) * s + (x - a * t))
    by ext s; ring, hcv]
  rfl

/-- Time derivative of `waveVelSolOp a Ψ x ·` for continuous `Ψ` ($a \neq 0$). -/
theorem hasDerivAt_waveVelSolOp_time {a : ℝ} (ha : a ≠ 0) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (x t : ℝ) :
    HasDerivAt (fun s ↦ waveVelSolOp a Ψ x s)
      ((2 : ℝ)⁻¹ * (Ψ (x + a * t) + Ψ (x - a * t))) t := by
  have heq : (fun s ↦ waveVelSolOp a Ψ x s) =
      fun s ↦ TauCeti.PDE.dAlembert 0 (fun ξ ↦ a⁻¹ * Ψ ξ) (a * s) x :=
    funext fun s ↦ waveVelSolOp_eq_dAlembert ha Ψ x s
  rw [heq]
  have hd := TauCeti.PDE.hasDerivAt_dAlembert_time (f := fun _ : ℝ ↦ (0 : ℝ))
    (g := fun ξ ↦ a⁻¹ * Ψ ξ) (differentiable_const (0 : ℝ))
    (continuous_const.mul hΨ : Continuous fun ξ ↦ a⁻¹ * Ψ ξ) (a * t) x
  have hmul : HasDerivAt (fun s ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hcomp := hd.comp t hmul
  rw [Function.comp_def] at hcomp
  refine hcomp.congr_deriv ?_
  simp only [deriv_const', zero_add, zero_sub, smul_eq_mul]
  field_simp [ha]
  ring

/-- Spatial derivative of `waveVelSolOp a Ψ · t` for continuous `Ψ`. -/
theorem hasDerivAt_waveVelSolOp_space (a : ℝ) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) (x t : ℝ) :
    HasDerivAt (fun y ↦ waveVelSolOp a Ψ y t)
      ((2 * a)⁻¹ * (Ψ (x + a * t) - Ψ (x - a * t))) x := by
  by_cases ha : a = 0
  · subst ha
    simpa [waveVelSolOp_apply] using hasDerivAt_const x (0 : ℝ)
  · have heq : (fun y ↦ waveVelSolOp a Ψ y t) =
        TauCeti.PDE.dAlembert 0 (fun ξ ↦ a⁻¹ * Ψ ξ) (a * t) :=
      funext fun y ↦ waveVelSolOp_eq_dAlembert ha Ψ y t
    rw [heq]
    have hd := TauCeti.PDE.hasDerivAt_dAlembert_space (f := fun _ : ℝ ↦ (0 : ℝ))
      (g := fun ξ ↦ a⁻¹ * Ψ ξ) (differentiable_const (0 : ℝ))
      (continuous_const.mul hΨ : Continuous fun ξ ↦ a⁻¹ * Ψ ξ) (a * t) x
    refine hd.congr_deriv ?_
    simp only [deriv_const', zero_add, zero_sub, smul_eq_mul]
    field_simp [ha]
    ring

/-- Global $C^2$ regularity of `(t, x) ↦ waveVelSolOp a Ψ x t` when `Ψ` is $C^1$. -/
theorem contDiff_waveVelSolOp (a : ℝ) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 1 Ψ) :
    ContDiff ℝ 2 (uncurry fun t x ↦ waveVelSolOp a Ψ x t) := by
  by_cases ha : a = 0
  · subst ha
    rw [show (uncurry fun t x ↦ waveVelSolOp 0 Ψ x t) = fun _ : ℝ × ℝ ↦ (0 : ℝ) by
      ext ⟨t, x⟩; simp [waveVelSolOp_apply]]
    exact contDiff_const
  · have heq : (uncurry fun t x ↦ waveVelSolOp a Ψ x t) =
        uncurry fun t x ↦ TauCeti.PDE.dAlembert 0 (fun ξ ↦ a⁻¹ * Ψ ξ) (a * t) x := by
      ext ⟨t, x⟩
      exact waveVelSolOp_eq_dAlembert ha Ψ x t
    rw [heq]
    exact (TauCeti.PDE.contDiff_dAlembert contDiff_const (contDiff_const.mul hΨ)).comp
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

/-- `fun t x ↦ waveVelSolOp a Ψ x t` satisfies `Wave1D.IsWave1DSolOn a I Ω` when `Ψ` is $C^1$. -/
theorem isWave1DSolOn_waveVelSolOp (a : ℝ) {I Ω : Set ℝ} {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ 1 Ψ) (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω) :
    Wave1D.IsWave1DSolOn a I Ω (fun t x ↦ waveVelSolOp a Ψ x t) := by
  by_cases ha : a = 0
  · subst ha
    have heq : EqOn (uncurry (0 : ℝ → ℝ → ℝ))
        (uncurry fun t x ↦ waveVelSolOp 0 Ψ x t) (I ×ˢ Ω) := by
      rintro ⟨t, x⟩ _
      simp [waveVelSolOp_apply]
    exact (Wave1D.IsWave1DSolOn.zero 0 I Ω).congrOn heq
  · have hda := Wave1D.isWave1DSolOn_of_dAlembert (a := a) (f := (0 : ℝ → ℝ))
      (g := fun ξ ↦ a⁻¹ * Ψ ξ) contDiff_const (contDiff_const.mul hΨ) hI hΩ
    refine hda.congrOn ?_
    rintro ⟨t, x⟩ _
    exact (waveVelSolOp_eq_dAlembert ha Ψ x t).symm

/-- Global wave PDE identity for `waveVelSolOp a Ψ`. -/
theorem waveVelSolOp_pde (a : ℝ) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 1 Ψ) (t x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ waveVelSolOp a Ψ x r) s) t =
      a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ waveVelSolOp a Ψ z t) y) x := by
  have hsol := (isWave1DSolOn_waveVelSolOp a hΨ uniqueDiffOn_univ uniqueDiffOn_univ).pde
    (mem_univ t) (mem_univ x)
  have hdx : Wave1D.spaceDerivWithin univ (fun s y ↦ waveVelSolOp a Ψ y s) t =
      deriv (fun z ↦ waveVelSolOp a Ψ z t) :=
    funext fun y ↦ by rw [Wave1D.spaceDerivWithin_def, derivWithin_univ]
  rw [Wave1D.timeDerivWithin_def, Wave1D.spaceDerivWithin_def, derivWithin_univ,
    derivWithin_univ, hdx] at hsol
  simpa [Wave1D.timeDerivWithin_def, derivWithin_univ] using hsol

/-- Initial velocity $\partial_t S_\Psi(x, 0) = \Psi(x)$ for continuous `Ψ` ($a \neq 0$). -/
theorem deriv_waveVelSolOp_time_zero {a : ℝ} (ha : a ≠ 0) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (x : ℝ) :
    deriv (fun s ↦ waveVelSolOp a Ψ x s) 0 = Ψ x := by
  have hd := (hasDerivAt_waveVelSolOp_time ha hΨ x 0).deriv
  simpa using hd.trans (wavePosSol_time_zero a Ψ x)

/-- Intrinsic initial velocity `Wave1D.timeDerivWithin I ... 0 x = Ψ x` ($a \neq 0$). -/
theorem timeDerivWithin_waveVelSolOp_time_zero {a : ℝ} (ha : a ≠ 0) {I : Set ℝ} {Ψ : ℝ → ℝ}
    (hΨ : Continuous Ψ) (hI : UniqueDiffOn ℝ I) (h0 : (0 : ℝ) ∈ I) (x : ℝ) :
    Wave1D.timeDerivWithin I (fun s y ↦ waveVelSolOp a Ψ y s) 0 x = Ψ x := by
  have hd := (hasDerivAt_waveVelSolOp_time ha hΨ x 0).hasDerivWithinAt.derivWithin (hI 0 h0)
  rw [Wave1D.timeDerivWithin_def, hd]
  simpa using wavePosSol_time_zero a Ψ x

/-! ### 3. Time-Derivative Identity (`U₁ = ∂_t S_Φ`) and `wavePosSol` Verification -/

/-- **Time-derivative identity** (Appendix F / Evans 2022):
$U_1(x, t) = \partial_t S_\Phi(x, t)$ for $a \neq 0$. -/
theorem wavePosSol_eq_deriv_waveVelSolOp {a : ℝ} (ha : a ≠ 0) {Φ : ℝ → ℝ}
    (hΦ : Continuous Φ) (x t : ℝ) :
    wavePosSol a Φ x t = deriv (fun s ↦ waveVelSolOp a Φ x s) t :=
  (hasDerivAt_waveVelSolOp_time ha hΦ x t).deriv.symm

/-- Global $C^2$ regularity of `(t, x) ↦ wavePosSol a Φ x t` when `Φ` is $C^2$. -/
theorem contDiff_wavePosSol (a : ℝ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    ContDiff ℝ 2 (uncurry fun t x ↦ wavePosSol a Φ x t) := by
  have heq : (uncurry fun t x ↦ wavePosSol a Φ x t) =
      uncurry fun t x ↦ TauCeti.PDE.dAlembert Φ 0 (a * t) x := by
    ext ⟨t, x⟩
    exact wavePosSol_eq_dAlembert a Φ x t
  rw [heq]
  exact (TauCeti.PDE.contDiff_dAlembert hΦ contDiff_const).comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

/-- `fun t x ↦ wavePosSol a Φ x t` satisfies `Wave1D.IsWave1DSolOn a I Ω` when `Φ` is $C^2$. -/
theorem isWave1DSolOn_wavePosSol (a : ℝ) {I Ω : Set ℝ} {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω) :
    Wave1D.IsWave1DSolOn a I Ω (fun t x ↦ wavePosSol a Φ x t) := by
  have hda := Wave1D.isWave1DSolOn_of_dAlembert (a := a) (f := Φ) (g := 0)
    hΦ contDiff_const hI hΩ
  refine hda.congrOn ?_
  rintro ⟨t, x⟩ _
  exact (wavePosSol_eq_dAlembert a Φ x t).symm

/-- Global wave PDE identity for `wavePosSol a Φ`. -/
theorem wavePosSol_pde (a : ℝ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (t x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ wavePosSol a Φ x r) s) t =
      a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ wavePosSol a Φ z t) y) x := by
  have hsol := (isWave1DSolOn_wavePosSol a hΦ uniqueDiffOn_univ uniqueDiffOn_univ).pde
    (mem_univ t) (mem_univ x)
  have hdx : Wave1D.spaceDerivWithin univ (fun s y ↦ wavePosSol a Φ y s) t =
      deriv (fun z ↦ wavePosSol a Φ z t) :=
    funext fun y ↦ by rw [Wave1D.spaceDerivWithin_def, derivWithin_univ]
  rw [Wave1D.timeDerivWithin_def, Wave1D.spaceDerivWithin_def, derivWithin_univ,
    derivWithin_univ, hdx] at hsol
  simpa [Wave1D.timeDerivWithin_def, derivWithin_univ] using hsol

/-- Time derivative of `wavePosSol a Φ x ·` for differentiable `Φ`. -/
theorem hasDerivAt_wavePosSol_time (a : ℝ) {Φ : ℝ → ℝ} (hΦ : Differentiable ℝ Φ) (x t : ℝ) :
    HasDerivAt (fun s ↦ wavePosSol a Φ x s)
      ((2 : ℝ)⁻¹ * (a * deriv Φ (x + a * t) - a * deriv Φ (x - a * t))) t := by
  have hplus : HasDerivAt (fun s ↦ Φ (x + a * s)) (a * deriv Φ (x + a * t)) t := by
    have ha1 : HasDerivAt (fun s ↦ x + a * s) a t :=
      (((hasDerivAt_id t).const_mul a).const_add x).congr_deriv (by ring)
    simpa [Function.comp_def, mul_comm] using (hΦ (x + a * t)).hasDerivAt.comp t ha1
  have hminus : HasDerivAt (fun s ↦ Φ (x - a * s)) (-a * deriv Φ (x - a * t)) t := by
    have ha2 : HasDerivAt (fun s ↦ x - a * s) (-a) t :=
      (((hasDerivAt_id t).const_mul a).const_sub x).congr_deriv (by ring)
    simpa [Function.comp_def, mul_comm] using (hΦ (x - a * t)).hasDerivAt.comp t ha2
  refine ((hplus.add hminus).const_mul (2 : ℝ)⁻¹).congr_deriv ?_
  ring

/-- Vanishing initial velocity $\partial_t U_1(x, 0) = 0$. -/
theorem deriv_wavePosSol_time_zero (a : ℝ) {Φ : ℝ → ℝ} (hΦ : Differentiable ℝ Φ) (x : ℝ) :
    deriv (fun s ↦ wavePosSol a Φ x s) 0 = 0 := by
  simpa using (hasDerivAt_wavePosSol_time a hΦ x 0).deriv

/-- Intrinsic initial velocity `Wave1D.timeDerivWithin I ... 0 x = 0` for `wavePosSol`. -/
theorem timeDerivWithin_wavePosSol_time_zero (a : ℝ) {I : Set ℝ} {Φ : ℝ → ℝ}
    (hΦ : Differentiable ℝ Φ) (hI : UniqueDiffOn ℝ I) (h0 : (0 : ℝ) ∈ I) (x : ℝ) :
    Wave1D.timeDerivWithin I (fun s y ↦ wavePosSol a Φ y s) 0 x = 0 := by
  have hd := (hasDerivAt_wavePosSol_time a hΦ x 0).hasDerivWithinAt.derivWithin (hI 0 h0)
  rw [Wave1D.timeDerivWithin_def, hd]
  simp

/-! ### 4. Duhamel's Principle (`U₃ = waveForceSol a F`) and Inhomogeneous PDE Verification -/

private lemma continuousOn_integral_param {P : Type*} [PseudoMetricSpace P] {K : Set P}
    (hK : IsCompact K) {g : ℝ → P → ℝ} {r s : P → ℝ} {A B : ℝ}
    (hg : ContinuousOn (fun q : ℝ × P ↦ g q.1 q.2) (Icc A B ×ˢ K))
    (hr : ContinuousOn r K) (hs : ContinuousOn s K)
    (hr_mem : MapsTo r K (Icc A B)) (hs_mem : MapsTo s K (Icc A B)) :
    ContinuousOn (fun p ↦ ∫ ξ in r p..s p, g ξ p) K := by
  intro p₀ hp₀
  have hr₀ : r p₀ ∈ Icc A B := hr_mem hp₀
  have hs₀ : s p₀ ∈ Icc A B := hs_mem hp₀
  have hK_prod : IsCompact (Icc A B ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨q₀, _, hq₀_max⟩ :=
    hK_prod.exists_isMaxOn ⟨(r p₀, p₀), hr₀, hp₀⟩ (continuous_norm.comp_continuousOn hg)
  set M : ℝ := ‖g q₀.1 q₀.2‖
  have hg_le : ∀ ξ ∈ Icc A B, ∀ p ∈ K, |g ξ p| ≤ M := fun ξ hξ p hp ↦ by
    have hle : ‖g ξ p‖ ≤ M := isMaxOn_iff.mp hq₀_max (ξ, p) ⟨hξ, hp⟩
    rwa [Real.norm_eq_abs] at hle
  have hunif := Metric.uniformContinuousOn_iff.mp (hK_prod.uniformContinuousOn_of_continuous hg)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hBA1 : 0 < B - A + 1 := by linarith [hr₀.1, hr₀.2]
  have hM1 : 0 < M + 1 := by positivity
  obtain ⟨δ₁, hδ₁, hg_unif⟩ := hunif (ε / (3 * (B - A + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, hr_cont⟩ := Metric.continuousWithinAt_iff.mp (hr p₀ hp₀)
    (ε / (3 * (M + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₃, hδ₃, hs_cont⟩ := Metric.continuousWithinAt_iff.mp (hs p₀ hp₀)
    (ε / (3 * (M + 1))) (div_pos hε (by positivity))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun p hp hdist ↦ ?_⟩
  have hrp : r p ∈ Icc A B := hr_mem hp
  have hsp : s p ∈ Icc A B := hs_mem hp
  have hint_slice : ∀ p' ∈ K, ∀ u ∈ Icc A B, ∀ v ∈ Icc A B,
      IntervalIntegrable (fun ξ ↦ g ξ p') volume u v := fun p' hp' u hu v hv ↦
    ((hg.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hp'⟩).mono
      (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hsplit : (∫ ξ in r p..s p, g ξ p) - (∫ ξ in r p₀..s p₀, g ξ p₀) =
      (∫ ξ in r p..r p₀, g ξ p) + (∫ ξ in r p₀..s p₀, (g ξ p - g ξ p₀)) +
        (∫ ξ in s p₀..s p, g ξ p) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_slice p hp (r p) hrp (r p₀) hr₀) (hint_slice p hp (r p₀) hr₀ (s p) hsp)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_slice p hp (r p₀) hr₀ (s p₀) hs₀) (hint_slice p hp (s p₀) hs₀ (s p) hsp)
    have hsub := intervalIntegral.integral_sub
      (hint_slice p hp (r p₀) hr₀ (s p₀) hs₀) (hint_slice p₀ hp₀ (r p₀) hr₀ (s p₀) hs₀)
    linarith
  have hI1 : ‖∫ ξ in r p..r p₀, g ξ p‖ ≤ M * |r p₀ - r p| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ by
      simpa [Real.norm_eq_abs] using
        hg_le ξ (uIcc_subset_Icc hrp hr₀ (uIoc_subset_uIcc hξ)) p hp
  have hI3 : ‖∫ ξ in s p₀..s p, g ξ p‖ ≤ M * |s p - s p₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ by
      simpa [Real.norm_eq_abs] using
        hg_le ξ (uIcc_subset_Icc hs₀ hsp (uIoc_subset_uIcc hξ)) p hp
  have hI2 : ‖∫ ξ in r p₀..s p₀, (g ξ p - g ξ p₀)‖ ≤ (ε / (3 * (B - A + 1))) * |s p₀ - r p₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ by
      rw [← dist_eq_norm]
      have hdp : dist (ξ, p) (ξ, p₀) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact lt_of_lt_of_le hdist (min_le_left _ _)
      exact (hg_unif (ξ, p) ⟨uIcc_subset_Icc hr₀ hs₀ (uIoc_subset_uIcc hξ), hp⟩
        (ξ, p₀) ⟨uIcc_subset_Icc hr₀ hs₀ (uIoc_subset_uIcc hξ), hp₀⟩ hdp).le
  have hsr : |s p₀ - r p₀| ≤ B - A :=
    abs_sub_le_iff.mpr ⟨by linarith [hs₀.2, hr₀.1], by linarith [hr₀.2, hs₀.1]⟩
  have hr_lt : |r p₀ - r p| < ε / (3 * (M + 1)) := by
    rw [abs_sub_comm]
    simpa [Real.dist_eq] using hr_cont hp
      (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _)))
  have hs_lt : |s p - s p₀| < ε / (3 * (M + 1)) := by
    simpa [Real.dist_eq] using hs_cont hp
      (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))
  have hb1 : M * |r p₀ - r p| < ε / 3 :=
    calc M * |r p₀ - r p|
        ≤ (M + 1) * |r p₀ - r p| := by nlinarith [abs_nonneg (r p₀ - r p)]
      _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left hr_lt hM1
      _ = ε / 3 := by field_simp [hM1.ne']
  have hb3 : M * |s p - s p₀| < ε / 3 :=
    calc M * |s p - s p₀|
        ≤ (M + 1) * |s p - s p₀| := by nlinarith [abs_nonneg (s p - s p₀)]
      _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left hs_lt hM1
      _ = ε / 3 := by field_simp [hM1.ne']
  have hb2 : (ε / (3 * (B - A + 1))) * |s p₀ - r p₀| < ε / 3 :=
    calc (ε / (3 * (B - A + 1))) * |s p₀ - r p₀|
        ≤ (ε / (3 * (B - A + 1))) * (B - A) :=
          mul_le_mul_of_nonneg_left hsr (div_nonneg hε.le (by positivity))
      _ < (ε / (3 * (B - A + 1))) * (B - A + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      _ = ε / 3 := by field_simp [hBA1.ne']
  rw [Real.dist_eq, hsplit]
  have htri1 := norm_add_le
    ((∫ ξ in r p..r p₀, g ξ p) + (∫ ξ in r p₀..s p₀, (g ξ p - g ξ p₀)))
    (∫ ξ in s p₀..s p, g ξ p)
  have htri2 := norm_add_le (∫ ξ in r p..r p₀, g ξ p)
    (∫ ξ in r p₀..s p₀, (g ξ p - g ξ p₀))
  simp only [Real.norm_eq_abs] at hI1 hI2 hI3 htri1 htri2
  linarith

private lemma continuousOn_waveVelSolOp_shifted {a T : ℝ} {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ waveVelSolOp a (fun ξ ↦ F ξ q.1) q.2.2 (q.2.1 - q.1))
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) := by
  rintro ⟨τ₀, t₀, x₀⟩ ⟨hτ₀, ht₀, _⟩
  set A : ℝ := x₀ - 1 - |a| * T
  set B : ℝ := x₀ + 1 + |a| * T
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 T ×ˢ (Icc 0 T ×ˢ Icc (x₀ - 1) (x₀ + 1))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hr_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2 - a * (q.2.1 - q.1)) K :=
    (continuous_snd.snd.sub
      (continuous_const.mul (continuous_snd.fst.sub continuous_fst))).continuousOn
  have hs_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2 + a * (q.2.1 - q.1)) K :=
    (continuous_snd.snd.add
      (continuous_const.mul (continuous_snd.fst.sub continuous_fst))).continuousOn
  have hbd : ∀ q ∈ K, |a * (q.2.1 - q.1)| ≤ |a| * T := fun ⟨τ, t, x⟩ ⟨hτ, ht, _⟩ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_sub_le_iff.mpr ⟨by linarith [ht.2, hτ.1], by linarith [hτ.2, ht.1]⟩) (abs_nonneg a)
  have hr_mem : MapsTo (fun q : ℝ × ℝ × ℝ ↦ q.2.2 - a * (q.2.1 - q.1)) K (Icc A B) := by
    intro q hq
    have hq_bd := abs_le.mp (hbd q hq)
    exact ⟨by linarith [hq.2.2.1, hq_bd.2], by linarith [hq.2.2.2, hq_bd.1]⟩
  have hs_mem : MapsTo (fun q : ℝ × ℝ × ℝ ↦ q.2.2 + a * (q.2.1 - q.1)) K (Icc A B) := by
    intro q hq
    have hq_bd := abs_le.mp (hbd q hq)
    exact ⟨by linarith [hq.2.2.1, hq_bd.1], by linarith [hq.2.2.2, hq_bd.2]⟩
  have hg_cont : ContinuousOn (fun r : ℝ × (ℝ × ℝ × ℝ) ↦ F r.1 r.2.1) (Icc A B ×ˢ K) :=
    hF_cont.comp (continuous_snd.fst.prodMk continuous_fst).continuousOn
      fun ⟨ξ, τ, t, x⟩ ⟨_, hτ, _⟩ ↦ ⟨hτ, trivial⟩
  have hcontK : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ (2 * a)⁻¹ *
        ∫ ξ in q.2.2 - a * (q.2.1 - q.1)..q.2.2 + a * (q.2.1 - q.1), F ξ q.1) K :=
    continuousOn_const.mul
      (continuousOn_integral_param hK hg_cont hr_cont hs_cont hr_mem hs_mem)
  have hK_mem : K ∈ 𝓝[Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)] (τ₀, t₀, x₀) := by
    refine mem_nhdsWithin.mpr ⟨univ ×ˢ (univ ×ˢ Ioo (x₀ - 1) (x₀ + 1)),
      isOpen_univ.prod (isOpen_univ.prod isOpen_Ioo), ⟨trivial, trivial, by linarith, by linarith⟩,
      ?_⟩
    rintro ⟨τ, t, x⟩ ⟨⟨_, _, hx⟩, ⟨hτ, ht, _⟩⟩
    exact ⟨hτ, ht, hx.1.le, hx.2.le⟩
  exact ((hcontK (τ₀, t₀, x₀) ⟨hτ₀, ht₀, by linarith, by linarith⟩).mono_of_mem_nhdsWithin
    hK_mem).congr (fun q _ ↦ rfl) rfl

private lemma continuousOn_int_pm {a T : ℝ} (σ : ℝ) {G : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (uncurry fun t x ↦ G x t) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry fun t x ↦
      ∫ τ in (0 : ℝ)..t, (G (x + a * (t - τ)) τ + σ * G (x - a * (t - τ)) τ))
      (Icc 0 T ×ˢ univ) := by
  have hg : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
      G (q.2.2 + a * (q.2.1 - q.1)) q.1 + σ * G (q.2.2 - a * (q.2.1 - q.1)) q.1)
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) := by
    have hp : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G (q.2.2 + a * (q.2.1 - q.1)) q.1)
        (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      hG_cont.comp (continuous_fst.prodMk (continuous_snd.snd.add
        (continuous_const.mul (continuous_snd.fst.sub continuous_fst)))).continuousOn
        fun ⟨_, _, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    have hm : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G (q.2.2 - a * (q.2.1 - q.1)) q.1)
        (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      hG_cont.comp (continuous_fst.prodMk (continuous_snd.snd.sub
        (continuous_const.mul (continuous_snd.fst.sub continuous_fst)))).continuousOn
        fun ⟨_, _, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    exact hp.add (continuousOn_const.mul hm)
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  set K : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc (x₀ - 1) (x₀ + 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hgK : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦
      G (q.2.2 + a * (q.2.1 - q.1)) q.1 + σ * G (q.2.2 - a * (q.2.1 - q.1)) q.1)
      (Icc 0 T ×ˢ K) :=
    hg.mono (prod_mono Subset.rfl (prod_mono Subset.rfl (subset_univ _)))
  have hcontK := continuousOn_integral_param hK
    (g := fun τ (p : ℝ × ℝ) ↦ G (p.2 + a * (p.1 - τ)) τ + σ * G (p.2 - a * (p.1 - τ)) τ)
    hgK continuousOn_const continuousOn_fst (fun _ _ ↦ ⟨le_rfl, ht₀.1.trans ht₀.2⟩)
    (fun _ hp ↦ hp.1)
  have hK_mem : K ∈ 𝓝[Icc 0 T ×ˢ univ] (t₀, x₀) := by
    refine mem_nhdsWithin.mpr ⟨univ ×ˢ Ioo (x₀ - 1) (x₀ + 1), isOpen_univ.prod isOpen_Ioo,
      ⟨trivial, by linarith, by linarith⟩, ?_⟩
    rintro ⟨t, x⟩ ⟨⟨_, hx⟩, ⟨ht, _⟩⟩
    exact ⟨ht, hx.1.le, hx.2.le⟩
  exact (hcontK (t₀, x₀) ⟨ht₀, by linarith, by linarith⟩).mono_of_mem_nhdsWithin hK_mem

private lemma hasFDerivWithinAt_of_partial_Icc_univ {T : ℝ} {g gt gx : ℝ → ℝ → ℝ}
    {t₀ x₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T)
    (hgt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s ↦ g s x) (gt t x) (Icc 0 T) t)
    (hgx : HasDerivAt (fun y ↦ g t₀ y) (gx t₀ x₀) x₀)
    (hgt_cont : ContinuousWithinAt (uncurry gt) (Icc 0 T ×ˢ univ) (t₀, x₀)) :
    HasFDerivWithinAt (uncurry g)
      (gt t₀ x₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gx t₀ x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Icc 0 T ×ˢ univ) (t₀, x₀) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hgt_close⟩ := Metric.continuousWithinAt_iff.mp hgt_cont (ε / 2) (half_pos hε)
  have hgx_o : ∀ᶠ y in 𝓝 x₀, ‖g t₀ y - g t₀ x₀ - (y - x₀) * gx t₀ x₀‖ ≤
      (ε / 2) * ‖y - x₀‖ := by
    simpa [Real.norm_eq_abs, smul_eq_mul] using
      Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hgx) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hgx_close⟩ := Metric.eventually_nhds_iff.mp hgx_o
  have hball₁ : ∀ᶠ p : ℝ × ℝ in 𝓝[Icc 0 T ×ˢ univ] (t₀, x₀), dist p (t₀, x₀) < δ₁ :=
    tendsto_id.mono_left nhdsWithin_le_nhds |>.eventually
      (Metric.ball_mem_nhds (t₀, x₀) hδ₁)
  have hball₂ : ∀ᶠ p : ℝ × ℝ in 𝓝[Icc 0 T ×ˢ univ] (t₀, x₀), dist p.2 x₀ < δ₂ :=
    ((continuous_snd.continuousAt (x := (t₀, x₀))).mono_left nhdsWithin_le_nhds).eventually
      (Metric.ball_mem_nhds x₀ hδ₂)
  filter_upwards [eventually_mem_nhdsWithin, hball₁, hball₂] with ⟨t, x⟩ ⟨ht, _⟩ hd₁ hd₂
  have hmvt : |g t x - g t₀ x - (t - t₀) * gt t₀ x₀| ≤ (ε / 2) * |t - t₀| := by
    let φ : ℝ → ℝ := fun s ↦ g s x - (s - t₀) * gt t₀ x₀
    have hφ_deriv : ∀ s ∈ uIcc t₀ t,
        HasDerivWithinAt φ (gt s x - gt t₀ x₀) (uIcc t₀ t) s := fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 T := uIcc_subset_Icc ht₀ ht hs
      have hlin : HasDerivWithinAt (fun r ↦ (r - t₀) * gt t₀ x₀) (gt t₀ x₀) (uIcc t₀ t) s := by
        simpa using ((hasDerivWithinAt_id s (uIcc t₀ t)).sub_const t₀).mul_const (gt t₀ x₀)
      exact ((hgt s hs_Icc x).mono (uIcc_subset_Icc ht₀ ht)).sub hlin
    have hφ_bd : ∀ s ∈ uIcc t₀ t, ‖gt s x - gt t₀ x₀‖ ≤ ε / 2 := fun s hs ↦ by
      have hst_dist : dist s t₀ ≤ dist t t₀ := by
        rw [Real.dist_eq, Real.dist_eq]
        rcases le_total t₀ t with hle | hle
        · have hs' : s ∈ Icc t₀ t := uIcc_of_le hle ▸ hs
          rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hs'.1)]
          exact sub_le_sub_right hs'.2 t₀
        · have hs' : s ∈ Icc t t₀ := uIcc_of_ge hle ▸ hs
          rw [abs_sub_comm s t₀, abs_sub_comm t t₀,
            abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hs'.2)]
          exact sub_le_sub_left hs'.1 t₀
      have hdist_sx : dist (s, x) (t₀, x₀) < δ₁ := by
        rw [Prod.dist_eq] at hd₁ ⊢
        exact max_lt (lt_of_le_of_lt hst_dist (lt_of_le_of_lt (le_max_left _ _) hd₁))
          (lt_of_le_of_lt (le_max_right _ _) hd₁)
      rw [← dist_eq_norm]
      exact (hgt_close ⟨uIcc_subset_Icc ht₀ ht hs, trivial⟩ hdist_sx).le
    have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bd
      (convex_uIcc t₀ t) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs] at hres
    rwa [show g t x - g t₀ x - (t - t₀) * gt t₀ x₀ = φ t - φ t₀ by dsimp [φ]; ring]
  have hx_bd : |g t₀ x - g t₀ x₀ - (x - x₀) * gx t₀ x₀| ≤ (ε / 2) * |x - x₀| := by
    simpa [Real.norm_eq_abs] using hgx_close hd₂
  have hnorm_t : |t - t₀| ≤ ‖(t, x) - (t₀, x₀)‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact le_max_left _ _
  have hnorm_x : |x - x₀| ≤ ‖(t, x) - (t₀, x₀)‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact le_max_right _ _
  have hlin_eval : (gt t₀ x₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      gx t₀ x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) ((t, x) - (t₀, x₀)) =
      (t - t₀) * gt t₀ x₀ + (x - x₀) * gx t₀ x₀ := by
    change gt t₀ x₀ * (t - t₀) + gx t₀ x₀ * (x - x₀) =
      (t - t₀) * gt t₀ x₀ + (x - x₀) * gx t₀ x₀
    ring
  rw [Real.norm_eq_abs, uncurry_apply_pair, uncurry_apply_pair, hlin_eval]
  have hsplit : g t x - g t₀ x₀ - ((t - t₀) * gt t₀ x₀ + (x - x₀) * gx t₀ x₀) =
      (g t x - g t₀ x - (t - t₀) * gt t₀ x₀) + (g t₀ x - g t₀ x₀ - (x - x₀) * gx t₀ x₀) := by
    ring
  rw [hsplit]
  have htri := abs_add_le (g t x - g t₀ x - (t - t₀) * gt t₀ x₀)
    (g t₀ x - g t₀ x₀ - (x - x₀) * gx t₀ x₀)
  nlinarith [abs_nonneg (t - t₀), abs_nonneg (x - x₀)]

private lemma contDiffOn_one_of_partial_Icc_univ {T : ℝ} (hT : 0 < T) {g gt gx : ℝ → ℝ → ℝ}
    (hgt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s ↦ g s x) (gt t x) (Icc 0 T) t)
    (hgx : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun y ↦ g t y) (gx t x) x)
    (hgt_cont : ContinuousOn (uncurry gt) (Icc 0 T ×ˢ univ))
    (hgx_cont : ContinuousOn (uncurry gx) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ 1 (uncurry g) (Icc 0 T ×ˢ univ) := by
  have hunique : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hunique]
  refine ⟨fun h ↦ absurd h (by simp),
    fun p ↦ gt p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      gx p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ,
    ?_, ?_⟩
  · rw [contDiffOn_zero]
    exact (hgt_cont.smul continuousOn_const).add (hgx_cont.smul continuousOn_const)
  · rintro ⟨t, x⟩ ⟨ht, _⟩
    exact hasFDerivWithinAt_of_partial_Icc_univ ht hgt (hgx t ht x) (hgt_cont (t, x) ⟨ht, trivial⟩)

/-- First time derivative of the Duhamel integral `waveForceSol a F x ·` on `Icc 0 T`
($a \neq 0$). -/
theorem hasDerivWithinAt_waveForceSol_time {a T : ℝ} (ha : a ≠ 0) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ waveForceSol a F x s)
      ((2 : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..t, (F (x + a * (t - τ)) τ + F (x - a * (t - τ)) τ))
      (Icc 0 T) t := by
  let K : ℝ → ℝ → ℝ := fun τ s ↦ waveVelSolOp a (fun ξ ↦ F ξ τ) x (s - τ)
  let Kt : ℝ → ℝ → ℝ := fun τ s ↦
    (2 : ℝ)⁻¹ * (F (x + a * (s - τ)) τ + F (x - a * (s - τ)) τ)
  have hK_cont : ContinuousOn (uncurry K) (Icc 0 T ×ˢ Icc 0 T) :=
    (continuousOn_waveVelSolOp_shifted hF_cont).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      fun ⟨τ, s⟩ ⟨hτ, hs⟩ ↦ ⟨hτ, hs, trivial⟩
  have hKt_cont : ContinuousOn (uncurry Kt) (Icc 0 T ×ˢ Icc 0 T) := by
    have hp : ContinuousOn (fun p : ℝ × ℝ ↦ F (x + a * (p.2 - p.1)) p.1) (Icc 0 T ×ˢ Icc 0 T) :=
      hF_cont.comp (continuous_fst.prodMk (continuous_const.add
        (continuous_const.mul (continuous_snd.sub continuous_fst)))).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    have hm : ContinuousOn (fun p : ℝ × ℝ ↦ F (x - a * (p.2 - p.1)) p.1) (Icc 0 T ×ˢ Icc 0 T) :=
      hF_cont.comp (continuous_fst.prodMk (continuous_const.sub
        (continuous_const.mul (continuous_snd.sub continuous_fst)))).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    exact continuousOn_const.mul (hp.add hm)
  have hderiv : ∀ τ ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ K τ r) (Kt τ s) (Icc 0 T) s := by
    intro τ hτ s _
    have hFτ : Continuous fun ξ ↦ F ξ τ :=
      hF_cont.comp_continuous (continuous_const.prodMk continuous_id) fun ξ ↦ ⟨hτ, trivial⟩
    have hd := (hasDerivAt_waveVelSolOp_time ha hFτ x (s - τ)).comp s
      ((hasDerivAt_id s).sub_const τ)
    exact (hd.congr_deriv (by simp [Kt])).hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hmain := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hK_cont hKt_cont hderiv h0 ht eventually_mem_nhdsWithin (hasDerivWithinAt_id t (Icc 0 T))
  have hKtt : K t t = 0 := by simp [K]
  refine hmain.congr_deriv ?_
  rw [hKtt, mul_one, zero_add]
  simp [Kt, intervalIntegral.integral_const_mul]

/-- First spatial derivative of the Duhamel integral `waveForceSol a F · t` on `Icc 0 T`. -/
theorem hasDerivAt_waveForceSol_space {a T : ℝ} {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ waveForceSol a F y t)
      ((2 * a)⁻¹ * ∫ τ in (0 : ℝ)..t, (F (x + a * (t - τ)) τ - F (x - a * (t - τ)) τ)) x := by
  let H : ℝ → ℝ → ℝ := fun τ y ↦ waveVelSolOp a (fun ξ ↦ F ξ τ) y (t - τ)
  let Hx : ℝ → ℝ → ℝ := fun τ y ↦
    (2 * a)⁻¹ * (F (y + a * (t - τ)) τ - F (y - a * (t - τ)) τ)
  have hH_cont : ContinuousOn (uncurry H) (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
    (continuousOn_waveVelSolOp_shifted hF_cont).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, ht, trivial⟩
  have hHx_cont : ContinuousOn (uncurry Hx) (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) := by
    have hp : ContinuousOn (fun p : ℝ × ℝ ↦ F (p.2 + a * (t - p.1)) p.1)
        (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
      hF_cont.comp (continuous_fst.prodMk (continuous_snd.add
        (continuous_const.mul (continuous_const.sub continuous_fst)))).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    have hm : ContinuousOn (fun p : ℝ × ℝ ↦ F (p.2 - a * (t - p.1)) p.1)
        (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
      hF_cont.comp (continuous_fst.prodMk (continuous_snd.sub
        (continuous_const.mul (continuous_const.sub continuous_fst)))).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    exact continuousOn_const.mul (hp.sub hm)
  have hderiv : ∀ τ ∈ Icc 0 T, ∀ y ∈ Icc (x - 1) (x + 1),
      HasDerivAt (fun z ↦ H τ z) (Hx τ y) y := fun τ hτ y _ ↦ by
    have hFτ : Continuous fun ξ ↦ F ξ τ :=
      hF_cont.comp_continuous (continuous_const.prodMk continuous_id) fun ξ ↦ ⟨hτ, trivial⟩
    exact hasDerivAt_waveVelSolOp_space a hFτ y (t - τ)
  have hmain := intervalIntegral.hasDerivAt_integral_of_continuousOn (r := fun _ ↦ (0 : ℝ))
    (s := fun _ ↦ t) one_pos hH_cont hHx_cont hderiv
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, ht.1.trans ht.2⟩)
    (Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const x (0 : ℝ)) (hasDerivAt_const x t)
  refine hmain.congr_deriv ?_
  simp [Hx, intervalIntegral.integral_const_mul]

private lemma hasDerivWithinAt_int_pm_time {a T : ℝ} (σ : ℝ) {G : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (uncurry fun t x ↦ G x t) (Icc 0 T ×ˢ univ))
    (hGx_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ G x t))
    (hGx_cont : ContinuousOn (uncurry fun t x ↦ deriv (fun y ↦ G y t) x) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt
      (fun s ↦ ∫ τ in (0 : ℝ)..s, (G (x + a * (s - τ)) τ + σ * G (x - a * (s - τ)) τ))
      ((1 + σ) * G x t + a * ∫ τ in (0 : ℝ)..t,
        (deriv (fun y ↦ G y τ) (x + a * (t - τ)) -
          σ * deriv (fun y ↦ G y τ) (x - a * (t - τ))))
      (Icc 0 T) t := by
  let A : ℝ → ℝ → ℝ := fun τ s ↦ G (x + a * (s - τ)) τ + σ * G (x - a * (s - τ)) τ
  let At : ℝ → ℝ → ℝ := fun τ s ↦
    a * (deriv (fun y ↦ G y τ) (x + a * (s - τ)) - σ * deriv (fun y ↦ G y τ) (x - a * (s - τ)))
  have hA_cont : ContinuousOn (uncurry A) (Icc 0 T ×ˢ Icc 0 T) := by
    have hp : ContinuousOn (fun p : ℝ × ℝ ↦ G (x + a * (p.2 - p.1)) p.1) (Icc 0 T ×ˢ Icc 0 T) :=
      hG_cont.comp (continuous_fst.prodMk (continuous_const.add
        (continuous_const.mul (continuous_snd.sub continuous_fst)))).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    have hm : ContinuousOn (fun p : ℝ × ℝ ↦ G (x - a * (p.2 - p.1)) p.1) (Icc 0 T ×ˢ Icc 0 T) :=
      hG_cont.comp (continuous_fst.prodMk (continuous_const.sub
        (continuous_const.mul (continuous_snd.sub continuous_fst)))).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    exact hp.add (continuousOn_const.mul hm)
  have hAt_cont : ContinuousOn (uncurry At) (Icc 0 T ×ˢ Icc 0 T) := by
    have hp : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ G y p.1) (x + a * (p.2 - p.1)))
        (Icc 0 T ×ˢ Icc 0 T) :=
      hGx_cont.comp (continuous_fst.prodMk (continuous_const.add
        (continuous_const.mul (continuous_snd.sub continuous_fst)))).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    have hm : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ G y p.1) (x - a * (p.2 - p.1)))
        (Icc 0 T ×ˢ Icc 0 T) :=
      hGx_cont.comp (continuous_fst.prodMk (continuous_const.sub
        (continuous_const.mul (continuous_snd.sub continuous_fst)))).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    exact continuousOn_const.mul (hp.sub (continuousOn_const.mul hm))
  have hderiv : ∀ τ ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ A τ r) (At τ s) (Icc 0 T) s := fun τ hτ s _ ↦ by
    have hp : HasDerivAt (fun r ↦ G (x + a * (r - τ)) τ)
        (a * deriv (fun y ↦ G y τ) (x + a * (s - τ))) s := by
      have hl : HasDerivAt (fun r ↦ x + a * (r - τ)) a s :=
        ((((hasDerivAt_id s).sub_const τ).const_mul a).const_add x).congr_deriv (by ring)
      simpa [Function.comp_def, mul_comm] using
        (hGx_diff τ hτ (x + a * (s - τ))).hasDerivAt.comp s hl
    have hm : HasDerivAt (fun r ↦ G (x - a * (r - τ)) τ)
        (-a * deriv (fun y ↦ G y τ) (x - a * (s - τ))) s := by
      have hl : HasDerivAt (fun r ↦ x - a * (r - τ)) (-a) s :=
        ((((hasDerivAt_id s).sub_const τ).const_mul a).const_sub x).congr_deriv (by ring)
      simpa [Function.comp_def, mul_comm] using
        (hGx_diff τ hτ (x - a * (s - τ))).hasDerivAt.comp s hl
    exact ((hp.add (hm.const_mul σ)).congr_deriv (by dsimp [At]; ring)).hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hmain := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hA_cont hAt_cont hderiv h0 ht eventually_mem_nhdsWithin (hasDerivWithinAt_id t (Icc 0 T))
  refine hmain.congr_deriv ?_
  have hAtt : A t t = (1 + σ) * G x t := by simp [A]; ring
  rw [hAtt, mul_one]
  dsimp [At]
  rw [intervalIntegral.integral_const_mul]

private lemma hasDerivAt_int_pm_space {a T : ℝ} (σ : ℝ) {G : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (uncurry fun t x ↦ G x t) (Icc 0 T ×ˢ univ))
    (hGx_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ G x t))
    (hGx_cont : ContinuousOn (uncurry fun t x ↦ deriv (fun y ↦ G y t) x) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt
      (fun y ↦ ∫ τ in (0 : ℝ)..t, (G (y + a * (t - τ)) τ + σ * G (y - a * (t - τ)) τ))
      (∫ τ in (0 : ℝ)..t,
        (deriv (fun z ↦ G z τ) (x + a * (t - τ)) +
          σ * deriv (fun z ↦ G z τ) (x - a * (t - τ)))) x := by
  let A : ℝ → ℝ → ℝ := fun τ y ↦ G (y + a * (t - τ)) τ + σ * G (y - a * (t - τ)) τ
  let Ax : ℝ → ℝ → ℝ := fun τ y ↦
    deriv (fun z ↦ G z τ) (y + a * (t - τ)) + σ * deriv (fun z ↦ G z τ) (y - a * (t - τ))
  have hA_cont : ContinuousOn (uncurry A) (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) := by
    have hp : ContinuousOn (fun p : ℝ × ℝ ↦ G (p.2 + a * (t - p.1)) p.1)
        (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
      hG_cont.comp (continuous_fst.prodMk (continuous_snd.add
        (continuous_const.mul (continuous_const.sub continuous_fst)))).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    have hm : ContinuousOn (fun p : ℝ × ℝ ↦ G (p.2 - a * (t - p.1)) p.1)
        (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
      hG_cont.comp (continuous_fst.prodMk (continuous_snd.sub
        (continuous_const.mul (continuous_const.sub continuous_fst)))).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    exact hp.add (continuousOn_const.mul hm)
  have hAx_cont : ContinuousOn (uncurry Ax) (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) := by
    have hp : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun z ↦ G z p.1) (p.2 + a * (t - p.1)))
        (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
      hGx_cont.comp (continuous_fst.prodMk (continuous_snd.add
        (continuous_const.mul (continuous_const.sub continuous_fst)))).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    have hm : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun z ↦ G z p.1) (p.2 - a * (t - p.1)))
        (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
      hGx_cont.comp (continuous_fst.prodMk (continuous_snd.sub
        (continuous_const.mul (continuous_const.sub continuous_fst)))).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨hτ, trivial⟩
    exact hp.add (continuousOn_const.mul hm)
  have hderiv : ∀ τ ∈ Icc 0 T, ∀ y ∈ Icc (x - 1) (x + 1),
      HasDerivAt (fun z ↦ A τ z) (Ax τ y) y := fun τ hτ y _ ↦ by
    have hp : HasDerivAt (fun z ↦ G (z + a * (t - τ)) τ)
        (deriv (fun w ↦ G w τ) (y + a * (t - τ))) y := by
      simpa [Function.comp_def] using (hGx_diff τ hτ (y + a * (t - τ))).hasDerivAt.comp y
        ((hasDerivAt_id y).add_const (a * (t - τ)))
    have hm : HasDerivAt (fun z ↦ G (z - a * (t - τ)) τ)
        (deriv (fun w ↦ G w τ) (y - a * (t - τ))) y := by
      simpa [Function.comp_def] using (hGx_diff τ hτ (y - a * (t - τ))).hasDerivAt.comp y
        ((hasDerivAt_id y).sub_const (a * (t - τ)))
    exact hp.add (hm.const_mul σ)
  have hmain := intervalIntegral.hasDerivAt_integral_of_continuousOn (r := fun _ ↦ (0 : ℝ))
    (s := fun _ ↦ t) one_pos hA_cont hAx_cont hderiv
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, ht.1.trans ht.2⟩)
    (Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const x (0 : ℝ)) (hasDerivAt_const x t)
  refine hmain.congr_deriv ?_
  simp [Ax]

/-- Joint $C^2$ regularity of `(t, x) ↦ waveForceSol a F x t` on `Icc 0 T ×ˢ univ` when `F` and
$\partial_x F$ are jointly continuous on `Icc 0 T ×ˢ univ` and $0 < T$. -/
theorem contDiffOn_waveForceSol {a T : ℝ} (hT : 0 < T) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ))
    (hFx_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ F x t))
    (hFx_cont : ContinuousOn (uncurry fun t x ↦ deriv (fun y ↦ F y t) x) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ 2 (uncurry fun t x ↦ waveForceSol a F x t) (Icc 0 T ×ˢ univ) := by
  by_cases ha : a = 0
  · subst ha
    have heq : EqOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (uncurry fun t x ↦ waveForceSol 0 F x t)
        (Icc 0 T ×ˢ univ) := by
      rintro ⟨t, x⟩ _
      simp [waveForceSol_apply, waveVelSolOp_apply]
    exact (contDiffOn_const (c := (0 : ℝ))).congr heq.symm
  · let ut : ℝ → ℝ → ℝ := fun t x ↦
      (2 : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..t, (F (x + a * (t - τ)) τ + F (x - a * (t - τ)) τ)
    let ux : ℝ → ℝ → ℝ := fun t x ↦
      (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..t, (F (x + a * (t - τ)) τ - F (x - a * (t - τ)) τ)
    have hcont_add : ContinuousOn (uncurry fun t x ↦
        ∫ τ in (0 : ℝ)..t, (F (x + a * (t - τ)) τ + F (x - a * (t - τ)) τ))
        (Icc 0 T ×ˢ univ) := by
      simpa using continuousOn_int_pm (a := a) 1 hF_cont
    have hcont_dadd : ContinuousOn (uncurry fun t x ↦
        ∫ τ in (0 : ℝ)..t, (deriv (fun y ↦ F y τ) (x + a * (t - τ)) +
          deriv (fun y ↦ F y τ) (x - a * (t - τ)))) (Icc 0 T ×ˢ univ) := by
      simpa using continuousOn_int_pm (a := a) 1 hFx_cont
    have hcont_dsub : ContinuousOn (uncurry fun t x ↦
        ∫ τ in (0 : ℝ)..t, (deriv (fun y ↦ F y τ) (x + a * (t - τ)) -
          deriv (fun y ↦ F y τ) (x - a * (t - τ)))) (Icc 0 T ×ˢ univ) := by
      simpa [sub_eq_add_neg, neg_mul] using continuousOn_int_pm (a := a) (-1) hFx_cont
    have hut_cont : ContinuousOn (uncurry ut) (Icc 0 T ×ˢ univ) :=
      continuousOn_const.mul hcont_add
    have hutt_cont : ContinuousOn (uncurry fun t x ↦
        F x t + (a / 2) * ∫ τ in (0 : ℝ)..t,
          (deriv (fun y ↦ F y τ) (x + a * (t - τ)) -
            deriv (fun y ↦ F y τ) (x - a * (t - τ)))) (Icc 0 T ×ˢ univ) :=
      (hF_cont.add (continuousOn_const.mul hcont_dsub)).congr fun ⟨_, _⟩ _ ↦ rfl
    have hutx_cont : ContinuousOn (uncurry fun t x ↦
        (2 : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..t,
          (deriv (fun y ↦ F y τ) (x + a * (t - τ)) +
            deriv (fun y ↦ F y τ) (x - a * (t - τ)))) (Icc 0 T ×ˢ univ) :=
      ((continuousOn_const (c := (2 : ℝ)⁻¹)).mul hcont_dadd).congr fun ⟨_, _⟩ _ ↦ rfl
    have huxx_cont : ContinuousOn (uncurry fun t x ↦
        (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..t,
          (deriv (fun y ↦ F y τ) (x + a * (t - τ)) -
            deriv (fun y ↦ F y τ) (x - a * (t - τ)))) (Icc 0 T ×ˢ univ) :=
      ((continuousOn_const (c := (2 * a)⁻¹)).mul hcont_dsub).congr fun ⟨_, _⟩ _ ↦ rfl
    have hut_cd1 : ContDiffOn ℝ 1 (uncurry ut) (Icc 0 T ×ˢ univ) := by
      refine contDiffOn_one_of_partial_Icc_univ hT (fun t ht x ↦ ?_) (fun t ht x ↦ ?_)
        hutt_cont hutx_cont
      · have hd : HasDerivWithinAt _ _ (Icc 0 T) t :=
          (hasDerivWithinAt_int_pm_time (a := a) 1 hF_cont hFx_diff hFx_cont ht x).const_mul
            (2 : ℝ)⁻¹
        refine (hd.congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
        · simp [ut]
        · simp [ut]
        · ring
      · have hd := (hasDerivAt_int_pm_space (a := a) 1 hF_cont hFx_diff hFx_cont ht x).const_mul
          (2 : ℝ)⁻¹
        rw [show (fun y ↦ ut t y) = fun y ↦ (2 : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..t,
            (F (y + a * (t - τ)) τ + 1 * F (y - a * (t - τ)) τ) by ext y; simp [ut]]
        exact hd.congr_deriv (by simp)
    have hux_cd1 : ContDiffOn ℝ 1 (uncurry ux) (Icc 0 T ×ˢ univ) := by
      refine contDiffOn_one_of_partial_Icc_univ hT (fun t ht x ↦ ?_) (fun t ht x ↦ ?_)
        hutx_cont huxx_cont
      · have hd : HasDerivWithinAt _ _ (Icc 0 T) t :=
          (hasDerivWithinAt_int_pm_time (a := a) (-1) hF_cont hFx_diff hFx_cont ht x).const_mul
            (2 * a)⁻¹
        refine (hd.congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
        · simp [ux, sub_eq_add_neg]
        · simp [ux, sub_eq_add_neg]
        · field_simp [ha]
          ring_nf
      · have hd := (hasDerivAt_int_pm_space (a := a) (-1) hF_cont hFx_diff hFx_cont ht
          x).const_mul (2 * a)⁻¹
        rw [show (fun y ↦ ux t y) = fun y ↦ (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..t,
            (F (y + a * (t - τ)) τ + (-1 : ℝ) * F (y - a * (t - τ)) τ) by
          ext y; simp [ux, sub_eq_add_neg]]
        exact hd.congr_deriv (by simp [sub_eq_add_neg])
    have hunique : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set ℝ)) :=
      (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hunique]
    refine ⟨fun h ↦ absurd h (by simp),
      fun p ↦ ut p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ux p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ,
      (hut_cd1.smul contDiffOn_const).add (hux_cd1.smul contDiffOn_const), ?_⟩
    rintro ⟨t, x⟩ ⟨ht, _⟩
    exact hasFDerivWithinAt_of_partial_Icc_univ ht
      (fun s hs y ↦ hasDerivWithinAt_waveForceSol_time ha hF_cont hs y)
      (hasDerivAt_waveForceSol_space hF_cont ht x) (hut_cont (t, x) ⟨ht, trivial⟩)

/-- Duhamel PDE verification on `Icc 0 T ×ˢ univ` using `Wave1D.timeDerivWithin` and
`Wave1D.spaceDerivWithin` ($a \neq 0$, $0 < T$). -/
theorem waveForceSol_pde_within {a T : ℝ} (hT : 0 < T) (ha : a ≠ 0) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ))
    (hFx_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ F x t))
    (hFx_cont : ContinuousOn (uncurry fun t x ↦ deriv (fun y ↦ F y t) x) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    Wave1D.timeDerivWithin (Icc 0 T)
        (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ waveForceSol a F y s)) t x -
      a ^ 2 * Wave1D.spaceDerivWithin univ
        (Wave1D.spaceDerivWithin univ (fun s y ↦ waveForceSol a F y s)) t x = F x t := by
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  let ut : ℝ → ℝ → ℝ := fun s y ↦
    (2 : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..s, (F (y + a * (s - τ)) τ + F (y - a * (s - τ)) τ)
  let ux : ℝ → ℝ → ℝ := fun s y ↦
    (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..s, (F (y + a * (s - τ)) τ - F (y - a * (s - τ)) τ)
  have hut_eq : ∀ s ∈ Icc 0 T,
      Wave1D.timeDerivWithin (Icc 0 T) (fun r y ↦ waveForceSol a F y r) s x = ut s x :=
    fun s hs ↦ (hasDerivWithinAt_waveForceSol_time ha hF_cont hs x).derivWithin (hI s hs)
  have hux_eq : ∀ y ∈ univ,
      Wave1D.spaceDerivWithin univ (fun r z ↦ waveForceSol a F z r) t y = ux t y :=
    fun y hy ↦ (hasDerivAt_waveForceSol_space hF_cont ht y).hasDerivWithinAt.derivWithin (hΩ y hy)
  have hdt2 : Wave1D.timeDerivWithin (Icc 0 T)
      (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ waveForceSol a F y s)) t x =
      F x t + (a / 2) * ∫ τ in (0 : ℝ)..t,
        (deriv (fun y ↦ F y τ) (x + a * (t - τ)) - deriv (fun y ↦ F y τ) (x - a * (t - τ))) := by
    rw [Wave1D.timeDerivWithin_congrOn ht hut_eq]
    have hd : HasDerivWithinAt _ _ (Icc 0 T) t :=
      (hasDerivWithinAt_int_pm_time (a := a) 1 hF_cont hFx_diff hFx_cont ht x).const_mul
        (2 : ℝ)⁻¹
    have hd' : HasDerivWithinAt (fun s ↦ ut s x)
        (F x t + (a / 2) * ∫ τ in (0 : ℝ)..t,
          (deriv (fun y ↦ F y τ) (x + a * (t - τ)) - deriv (fun y ↦ F y τ) (x - a * (t - τ))))
        (Icc 0 T) t := by
      refine (hd.congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
      · simp [ut]
      · simp [ut]
      · ring
    exact hd'.derivWithin (hI t ht)
  have hdx2 : Wave1D.spaceDerivWithin univ
      (Wave1D.spaceDerivWithin univ (fun s y ↦ waveForceSol a F y s)) t x =
      (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..t,
        (deriv (fun y ↦ F y τ) (x + a * (t - τ)) - deriv (fun y ↦ F y τ) (x - a * (t - τ))) := by
    rw [Wave1D.spaceDerivWithin_congrOn (mem_univ x) hux_eq]
    have hd := (hasDerivAt_int_pm_space (a := a) (-1) hF_cont hFx_diff hFx_cont ht x).const_mul
      (2 * a)⁻¹
    have hd' : HasDerivAt (fun y ↦ ux t y)
        ((2 * a)⁻¹ * ∫ τ in (0 : ℝ)..t,
          (deriv (fun y ↦ F y τ) (x + a * (t - τ)) - deriv (fun y ↦ F y τ) (x - a * (t - τ))))
        x := by
      rw [show (fun y ↦ ux t y) = fun y ↦ (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..t,
          (F (y + a * (t - τ)) τ + (-1 : ℝ) * F (y - a * (t - τ)) τ) by
        ext y; simp [ux, sub_eq_add_neg]]
      exact hd.congr_deriv (by simp [sub_eq_add_neg])
    exact hd'.hasDerivWithinAt.derivWithin (hΩ x (mem_univ x))
  rw [hdt2, hdx2]
  field_simp [ha]
  ring

/-- Duhamel PDE verification on the open interior `Ioo 0 T ×ˢ univ` ($a \neq 0$). -/
theorem waveForceSol_pde_open {a T : ℝ} (ha : a ≠ 0) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ))
    (hFx_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ F x t))
    (hFx_cont : ContinuousOn (uncurry fun t x ↦ deriv (fun y ↦ F y t) x) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ waveForceSol a F x r) s) t -
      a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ waveForceSol a F z t) y) x = F x t := by
  have hT : 0 < T := ht.1.trans ht.2
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  have hwithin := waveForceSol_pde_within hT ha hF_cont hFx_diff hFx_cont (Ioo_subset_Icc_self ht) x
  have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have h1_ev : (fun s ↦ deriv (fun r ↦ waveForceSol a F x r) s) =ᶠ[𝓝 t]
      fun s ↦ Wave1D.timeDerivWithin (Icc 0 T) (fun r y ↦ waveForceSol a F y r) s x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hd := hasDerivWithinAt_waveForceSol_time ha hF_cont (Ioo_subset_Icc_self hs) x
    rw [Wave1D.timeDerivWithin_def, (hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv,
      hd.derivWithin (hI s (Ioo_subset_Icc_self hs))]
  have hdt_eq : deriv (fun s ↦ deriv (fun r ↦ waveForceSol a F x r) s) t =
      Wave1D.timeDerivWithin (Icc 0 T)
        (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ waveForceSol a F y s)) t x := by
    rw [Filter.EventuallyEq.deriv_eq h1_ev, Wave1D.timeDerivWithin_def]
    have hcd := contDiffOn_waveForceSol (a := a) hT hF_cont hFx_diff hFx_cont
    exact ((Wave1D.hasDerivWithinAt_timeDerivWithin_time hcd hI hΩ
      (Ioo_subset_Icc_self ht) (mem_univ x)).hasDerivAt hnhds).deriv
  have hdx1 : Wave1D.spaceDerivWithin univ (fun s y ↦ waveForceSol a F y s) t =
      deriv (fun z ↦ waveForceSol a F z t) :=
    funext fun y ↦ by rw [Wave1D.spaceDerivWithin_def, derivWithin_univ]
  have hdx_eq : deriv (fun y ↦ deriv (fun z ↦ waveForceSol a F z t) y) x =
      Wave1D.spaceDerivWithin univ
        (Wave1D.spaceDerivWithin univ (fun s y ↦ waveForceSol a F y s)) t x := by
    rw [Wave1D.spaceDerivWithin_def, derivWithin_univ, hdx1]
  rw [hdt_eq, hdx_eq]
  exact hwithin

/-- Vanishing initial velocity `Wave1D.timeDerivWithin (Icc 0 T) ... 0 x = 0` for
`waveForceSol`. -/
theorem waveForceSol_deriv_time_zero {a T : ℝ} (hT : 0 < T) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ)) (x : ℝ) :
    Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ waveForceSol a F y s) 0 x = 0 := by
  by_cases ha : a = 0
  · subst ha
    have hz : ∀ s ∈ Icc 0 T, waveForceSol 0 F x s = 0 := fun s _ ↦ by
      simp [waveForceSol_apply, waveVelSolOp_apply]
    exact Wave1D.timeDerivWithin_eq_zero_of_eq_zero_boundary hz ⟨le_rfl, hT.le⟩
  · have hd := (hasDerivWithinAt_waveForceSol_time ha hF_cont ⟨le_rfl, hT.le⟩ x).derivWithin
      (uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩)
    rw [Wave1D.timeDerivWithin_def, hd]
    simp

/-! ### 5. Full Cauchy Superposition Verification (`waveCauchySol`) -/

/-- Joint $C^2$ regularity of `(t, x) ↦ waveCauchySol a Φ Ψ F x t` on `Icc 0 T ×ˢ univ`. -/
theorem waveCauchySol_contDiffOn {a T : ℝ} (hT : 0 < T) {Φ Ψ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 1 Ψ)
    (hF_cont : ContinuousOn (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ))
    (hFx_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ F x t))
    (hFx_cont : ContinuousOn (uncurry fun t x ↦ deriv (fun y ↦ F y t) x) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ 2 (uncurry fun t x ↦ waveCauchySol a Φ Ψ F x t) (Icc 0 T ×ˢ univ) := by
  have heq : (uncurry fun t x ↦ waveCauchySol a Φ Ψ F x t) =
      (uncurry fun t x ↦ wavePosSol a Φ x t) + (uncurry fun t x ↦ waveVelSolOp a Ψ x t) +
        (uncurry fun t x ↦ waveForceSol a F x t) := by
    ext ⟨t, x⟩
    simp [waveCauchySol_apply]
  rw [heq]
  exact ((contDiff_wavePosSol a hΦ).contDiffOn.add
    (contDiff_waveVelSolOp a hΨ).contDiffOn).add
    (contDiffOn_waveForceSol hT hF_cont hFx_diff hFx_cont)

/-- Full Cauchy inhomogeneous PDE verification on `Icc 0 T ×ˢ univ` ($a \neq 0$, $0 < T$). -/
theorem waveCauchySol_pde_within {a T : ℝ} (hT : 0 < T) (ha : a ≠ 0) {Φ Ψ : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 1 Ψ)
    (hF_cont : ContinuousOn (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ))
    (hFx_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ F x t))
    (hFx_cont : ContinuousOn (uncurry fun t x ↦ deriv (fun y ↦ F y t) x) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    Wave1D.timeDerivWithin (Icc 0 T)
        (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ waveCauchySol a Φ Ψ F y s)) t x -
      a ^ 2 * Wave1D.spaceDerivWithin univ
        (Wave1D.spaceDerivWithin univ (fun s y ↦ waveCauchySol a Φ Ψ F y s)) t x = F x t := by
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  let u₁₂ : ℝ → ℝ → ℝ := fun s y ↦ wavePosSol a Φ y s + waveVelSolOp a Ψ y s
  let u₃ : ℝ → ℝ → ℝ := fun s y ↦ waveForceSol a F y s
  have hsol₁₂ : Wave1D.IsWave1DSolOn a (Icc 0 T) univ u₁₂ :=
    (isWave1DSolOn_wavePosSol a hΦ hI hΩ).add (isWave1DSolOn_waveVelSolOp a hΨ hI hΩ) hI hΩ
  have hcd₃ : ContDiffOn ℝ 2 (uncurry u₃) (Icc 0 T ×ˢ univ) :=
    contDiffOn_waveForceSol hT hF_cont hFx_diff hFx_cont
  have hsum : (fun s y ↦ waveCauchySol a Φ Ψ F y s) = u₁₂ + u₃ := by
    ext s y
    simp [u₁₂, u₃, waveCauchySol_apply]
  have hteq : ∀ s ∈ Icc 0 T,
      Wave1D.timeDerivWithin (Icc 0 T) (u₁₂ + u₃) s x =
        Wave1D.timeDerivWithin (Icc 0 T) u₁₂ s x + Wave1D.timeDerivWithin (Icc 0 T) u₃ s x :=
    fun s hs ↦ Wave1D.timeDerivWithin_add hsol₁₂.1 hcd₃ hI hs (mem_univ x)
  have hxeq : ∀ y ∈ univ,
      Wave1D.spaceDerivWithin univ (u₁₂ + u₃) t y =
        Wave1D.spaceDerivWithin univ u₁₂ t y + Wave1D.spaceDerivWithin univ u₃ t y :=
    fun y hy ↦ Wave1D.spaceDerivWithin_add hsol₁₂.1 hcd₃ hΩ ht hy
  have hdt2 : Wave1D.timeDerivWithin (Icc 0 T)
      (Wave1D.timeDerivWithin (Icc 0 T) (u₁₂ + u₃)) t x =
      Wave1D.timeDerivWithin (Icc 0 T) (Wave1D.timeDerivWithin (Icc 0 T) u₁₂) t x +
        Wave1D.timeDerivWithin (Icc 0 T) (Wave1D.timeDerivWithin (Icc 0 T) u₃) t x := by
    rw [Wave1D.timeDerivWithin_congrOn
      (v := fun s y ↦ Wave1D.timeDerivWithin (Icc 0 T) u₁₂ s y +
        Wave1D.timeDerivWithin (Icc 0 T) u₃ s y) ht hteq]
    exact ((Wave1D.hasDerivWithinAt_timeDerivWithin_time hsol₁₂.1 hI hΩ ht (mem_univ x)).add
      (Wave1D.hasDerivWithinAt_timeDerivWithin_time hcd₃ hI hΩ ht (mem_univ x))).derivWithin
      (hI t ht)
  have hdx2 : Wave1D.spaceDerivWithin univ
      (Wave1D.spaceDerivWithin univ (u₁₂ + u₃)) t x =
      Wave1D.spaceDerivWithin univ (Wave1D.spaceDerivWithin univ u₁₂) t x +
        Wave1D.spaceDerivWithin univ (Wave1D.spaceDerivWithin univ u₃) t x := by
    rw [Wave1D.spaceDerivWithin_congrOn
      (v := fun s y ↦ Wave1D.spaceDerivWithin univ u₁₂ s y +
        Wave1D.spaceDerivWithin univ u₃ s y) (mem_univ x) hxeq]
    exact ((Wave1D.hasDerivWithinAt_spaceDerivWithin_space hsol₁₂.1 hI hΩ ht (mem_univ x)).add
      (Wave1D.hasDerivWithinAt_spaceDerivWithin_space hcd₃ hI hΩ ht (mem_univ x))).derivWithin
      (hΩ x (mem_univ x))
  rw [hsum, hdt2, hdx2]
  have hpde₁₂ := hsol₁₂.pde ht (mem_univ x)
  have hpde₃ := waveForceSol_pde_within hT ha hF_cont hFx_diff hFx_cont ht x
  linarith

/-- Full Cauchy inhomogeneous PDE verification on the open interior `Ioo 0 T ×ˢ univ`
($a \neq 0$). -/
theorem waveCauchySol_pde_open {a T : ℝ} (ha : a ≠ 0) {Φ Ψ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 1 Ψ)
    (hF_cont : ContinuousOn (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ))
    (hFx_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ F x t))
    (hFx_cont : ContinuousOn (uncurry fun t x ↦ deriv (fun y ↦ F y t) x) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ waveCauchySol a Φ Ψ F x r) s) t -
      a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ waveCauchySol a Φ Ψ F z t) y) x = F x t := by
  have hT : 0 < T := ht.1.trans ht.2
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  have hcd_all : ContDiffOn ℝ 2 (uncurry fun s y ↦ waveCauchySol a Φ Ψ F y s) (Icc 0 T ×ˢ univ) :=
    waveCauchySol_contDiffOn hT hΦ hΨ hF_cont hFx_diff hFx_cont
  have hwithin := waveCauchySol_pde_within hT ha hΦ hΨ hF_cont hFx_diff hFx_cont
    (Ioo_subset_Icc_self ht) x
  have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have h1_ev : (fun s ↦ deriv (fun r ↦ waveCauchySol a Φ Ψ F x r) s) =ᶠ[𝓝 t]
      fun s ↦ Wave1D.timeDerivWithin (Icc 0 T) (fun r y ↦ waveCauchySol a Φ Ψ F y r) s x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hd := Wave1D.hasDerivWithinAt_timeDerivWithin hcd_all hI
      (Ioo_subset_Icc_self hs) (mem_univ x)
    exact (hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
  have hdt_eq : deriv (fun s ↦ deriv (fun r ↦ waveCauchySol a Φ Ψ F x r) s) t =
      Wave1D.timeDerivWithin (Icc 0 T)
        (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ waveCauchySol a Φ Ψ F y s)) t x := by
    rw [Filter.EventuallyEq.deriv_eq h1_ev, Wave1D.timeDerivWithin_def]
    exact ((Wave1D.hasDerivWithinAt_timeDerivWithin_time hcd_all hI hΩ
      (Ioo_subset_Icc_self ht) (mem_univ x)).hasDerivAt hnhds).deriv
  have hdx1 : Wave1D.spaceDerivWithin univ (fun s y ↦ waveCauchySol a Φ Ψ F y s) t =
      deriv (fun z ↦ waveCauchySol a Φ Ψ F z t) :=
    funext fun y ↦ by rw [Wave1D.spaceDerivWithin_def, derivWithin_univ]
  have hdx_eq : deriv (fun y ↦ deriv (fun z ↦ waveCauchySol a Φ Ψ F z t) y) x =
      Wave1D.spaceDerivWithin univ
        (Wave1D.spaceDerivWithin univ (fun s y ↦ waveCauchySol a Φ Ψ F y s)) t x := by
    rw [Wave1D.spaceDerivWithin_def, derivWithin_univ, hdx1]
  rw [hdt_eq, hdx_eq]
  exact hwithin

/-- Initial velocity `Wave1D.timeDerivWithin (Icc 0 T) ... 0 x = Ψ x` for `waveCauchySol`
($a \neq 0$, $0 < T$). -/
theorem waveCauchySol_deriv_time_zero {a T : ℝ} (hT : 0 < T) (ha : a ≠ 0)
    {Φ Ψ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 1 Ψ)
    (hF_cont : ContinuousOn (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ))
    (hFx_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ F x t))
    (hFx_cont : ContinuousOn (uncurry fun t x ↦ deriv (fun y ↦ F y t) x) (Icc 0 T ×ˢ univ))
    (x : ℝ) :
    Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ waveCauchySol a Φ Ψ F y s) 0 x = Ψ x := by
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  let u₁₂ : ℝ → ℝ → ℝ := fun s y ↦ wavePosSol a Φ y s + waveVelSolOp a Ψ y s
  let u₃ : ℝ → ℝ → ℝ := fun s y ↦ waveForceSol a F y s
  have hsol₁₂ : Wave1D.IsWave1DSolOn a (Icc 0 T) univ u₁₂ :=
    (isWave1DSolOn_wavePosSol a hΦ hI hΩ).add (isWave1DSolOn_waveVelSolOp a hΨ hI hΩ) hI hΩ
  have hcd_p : ContDiffOn ℝ 2 (uncurry fun s y ↦ wavePosSol a Φ y s) (Icc 0 T ×ˢ univ) :=
    (contDiff_wavePosSol a hΦ).contDiffOn
  have hcd_v : ContDiffOn ℝ 2 (uncurry fun s y ↦ waveVelSolOp a Ψ y s) (Icc 0 T ×ˢ univ) :=
    (contDiff_waveVelSolOp a hΨ).contDiffOn
  have hcd₃ : ContDiffOn ℝ 2 (uncurry u₃) (Icc 0 T ×ˢ univ) :=
    contDiffOn_waveForceSol hT hF_cont hFx_diff hFx_cont
  have hsum : (fun s y ↦ waveCauchySol a Φ Ψ F y s) = u₁₂ + u₃ := by
    ext s y
    simp [u₁₂, u₃, waveCauchySol_apply]
  have hsum₁₂ : u₁₂ = (fun s y ↦ wavePosSol a Φ y s) + (fun s y ↦ waveVelSolOp a Ψ y s) := rfl
  rw [hsum, Wave1D.timeDerivWithin_add hsol₁₂.1 hcd₃ hI h0 (mem_univ x), hsum₁₂,
    Wave1D.timeDerivWithin_add hcd_p hcd_v hI h0 (mem_univ x),
    timeDerivWithin_wavePosSol_time_zero a (hΦ.differentiable (by norm_num)) hI h0 x,
    timeDerivWithin_waveVelSolOp_time_zero ha hΨ.continuous hI h0 x,
    waveForceSol_deriv_time_zero hT hF_cont x]
  ring

end Papers.arxiv_2405_17527

end

end
