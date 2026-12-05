module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, Arjen Doelman, Peter van
   Heijster, Daniel Levy, Philip Maini, Erin Okey, Paige Yeung, "Deformations of acid-mediated
   invasive tumors in a model with Allee effect", arXiv:2408.16172,
   https://arxiv.org/abs/2408.16172. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2408_16172.TravelingWaveODE
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.MeasureTheory.Integral.Exp.Decay

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reduced Slow-Field ODEs, Hamiltonians, `w_*`, Slow Orbit `w⁺`, and Singular Orbits

Formalizes Sections 2.2–2.3 of `arXiv:2408.16172`: reduced slow-field ODEs on `M⁰` and `M⁺`,
conserved Hamiltonians `E₀` and `E₊`, sharp branch-equilibrium bound, unique transverse
intersection `w_*`, global slow orbit `w⁺(ζ)` via `ODE.globalSolution`, singular heteroclinic
concatenations across benign/malignant regimes, acellular gap width, and non-vacuity witnesses.
-/

namespace Papers.arxiv_2408_16172

open Filter MeasureTheory Set Topology
open scoped NNReal

@[expose] public section

/-! ### 1. Reduced ODE Systems on Critical Manifolds -/
section ReducedODEs

/-- Reduced slow-field ODE system `\eqref{eq:redM0}` on `M₀⁰` or `M₁⁰` (`v = 0`). -/
def SatisfiesReducedM0 (δ₃ : ℝ) (w p : ℝ → ℝ) : Prop :=
  Differentiable ℝ w ∧ Differentiable ℝ p ∧ ∀ ζ : ℝ, deriv w ζ = p ζ ∧ deriv p ζ = δ₃ * w ζ
theorem satisfiesReducedM0_iff (δ₃ : ℝ) (w p : ℝ → ℝ) : SatisfiesReducedM0 δ₃ w p ↔
    Differentiable ℝ w ∧ Differentiable ℝ p ∧
      ∀ ζ : ℝ, deriv w ζ = p ζ ∧ deriv p ζ = δ₃ * w ζ := Iff.rfl

/-- Reduced slow-field ODE system `\eqref{eq:redM+}` on `M₀⁺` or `M₁⁺` on `s : Set ℝ`. -/
def SatisfiesReducedMPlusOn (a δ₂ δ₃ ρ : ℝ) (s : Set ℝ) (w p : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ w s ∧ DifferentiableOn ℝ p s ∧
    ∀ ζ ∈ s, HasDerivAt w (p ζ) ζ ∧ HasDerivAt p (δ₃ * (w ζ - vPlusBranch a δ₂ ρ (w ζ))) ζ
theorem satisfiesReducedMPlusOn_iff (a δ₂ δ₃ ρ : ℝ) (s : Set ℝ) (w p : ℝ → ℝ) :
    SatisfiesReducedMPlusOn a δ₂ δ₃ ρ s w p ↔ DifferentiableOn ℝ w s ∧ DifferentiableOn ℝ p s ∧
      ∀ ζ ∈ s, HasDerivAt w (p ζ) ζ ∧
        HasDerivAt p (δ₃ * (w ζ - vPlusBranch a δ₂ ρ (w ζ))) ζ := Iff.rfl

/-- Global reduced slow-field ODE system `\eqref{eq:redM+}` on `M₀⁺` or `M₁⁺`. -/
def SatisfiesReducedMPlus (a δ₂ δ₃ ρ : ℝ) (w p : ℝ → ℝ) : Prop :=
  SatisfiesReducedMPlusOn a δ₂ δ₃ ρ Set.univ w p
theorem satisfiesReducedMPlus_iff (a δ₂ δ₃ ρ : ℝ) (w p : ℝ → ℝ) :
    SatisfiesReducedMPlus a δ₂ δ₃ ρ w p ↔
      SatisfiesReducedMPlusOn a δ₂ δ₃ ρ Set.univ w p := Iff.rfl

/-- Linearized `2 × 2` Jacobian matrix of `\eqref{eq:redM0}` around `(0, 0)`. -/
def reducedM0Matrix (δ₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => δ₃ | 1, 1 => 0
theorem reducedM0Matrix_trace (δ₃ : ℝ) : (reducedM0Matrix δ₃).trace = 0 := by
  rw [Matrix.trace_fin_two]; simp [reducedM0Matrix]
theorem reducedM0Matrix_det (δ₃ : ℝ) : (reducedM0Matrix δ₃).det = -δ₃ := by
  rw [Matrix.det_fin_two]; simp [reducedM0Matrix]

/-- For `δ₃ > 0`, `(0, 0)` of `\eqref{eq:redM0}` is a planar saddle (`det = -δ₃ < 0`). -/
theorem reducedM0Matrix_saddle {δ₃ : ℝ} (hδ₃ : 0 < δ₃) :
    (reducedM0Matrix δ₃).det < 0 ∧ ∃ μ : ℝ, 0 < μ ∧ ODE.IsPlanarCharRoot
      (reducedM0Matrix δ₃ 0 0) (reducedM0Matrix δ₃ 0 1)
      (reducedM0Matrix δ₃ 1 0) (reducedM0Matrix δ₃ 1 1) μ :=
  have hdet : (reducedM0Matrix δ₃).det < 0 := by rw [reducedM0Matrix_det]; linarith
  ⟨hdet, ODE.exists_pos_of_isPlanarCharRoot_of_det_neg (by simpa [Matrix.det_fin_two] using hdet)⟩

/-- Eigenvalues `±√δ₃` are characteristic roots of `reducedM0Matrix δ₃` for `0 ≤ δ₃`. -/
theorem isPlanarCharRoot_reducedM0Matrix_sqrt {δ₃ : ℝ} (hδ₃ : 0 ≤ δ₃) :
    ODE.IsPlanarCharRoot (reducedM0Matrix δ₃ 0 0) (reducedM0Matrix δ₃ 0 1)
        (reducedM0Matrix δ₃ 1 0) (reducedM0Matrix δ₃ 1 1) (Real.sqrt δ₃) ∧
      ODE.IsPlanarCharRoot (reducedM0Matrix δ₃ 0 0) (reducedM0Matrix δ₃ 0 1)
        (reducedM0Matrix δ₃ 1 0) (reducedM0Matrix δ₃ 1 1) (-Real.sqrt δ₃) := by
  have hsq := Real.sq_sqrt hδ₃
  simp only [ODE.isPlanarCharRoot_iff, reducedM0Matrix, Matrix.of_apply, add_zero, zero_mul,
    one_mul, zero_sub, Complex.ofReal_zero, Complex.ofReal_neg, sub_zero]
  exact ⟨by exact_mod_cast (by rw [hsq, add_neg_cancel] : Real.sqrt δ₃ ^ 2 + -δ₃ = 0),
    by exact_mod_cast (by rw [neg_sq, hsq, add_neg_cancel] : (-Real.sqrt δ₃) ^ 2 + -δ₃ = 0)⟩

/-- Slow orbit `w⁻(ζ) = w₀ exp(√δ₃ ζ)` along `W^u(0, 0)` on `M⁰` normalized by `w(0) = w₀`. -/
noncomputable def slowOrbitZero (w₀ δ₃ ζ : ℝ) : ℝ := w₀ * Real.exp (Real.sqrt δ₃ * ζ)
@[simp, grind =] theorem slowOrbitZero_apply (w₀ δ₃ ζ : ℝ) :
    slowOrbitZero w₀ δ₃ ζ = w₀ * Real.exp (Real.sqrt δ₃ * ζ) := rfl
/-- Companion momentum `p⁻(ζ) = √δ₃ w₀ exp(√δ₃ ζ)` along `W^u(0, 0)` on `M⁰`. -/
noncomputable def slowOrbitZeroP (w₀ δ₃ ζ : ℝ) : ℝ :=
  Real.sqrt δ₃ * w₀ * Real.exp (Real.sqrt δ₃ * ζ)
@[simp, grind =] theorem slowOrbitZeroP_apply (w₀ δ₃ ζ : ℝ) :
    slowOrbitZeroP w₀ δ₃ ζ = Real.sqrt δ₃ * w₀ * Real.exp (Real.sqrt δ₃ * ζ) := rfl
theorem slowOrbitZero_zero (w₀ δ₃ : ℝ) : slowOrbitZero w₀ δ₃ 0 = w₀ := by simp
theorem slowOrbitZeroP_zero (w₀ δ₃ : ℝ) : slowOrbitZeroP w₀ δ₃ 0 = Real.sqrt δ₃ * w₀ := by simp
theorem slowOrbitZeroP_eq_sqrt_mul (w₀ δ₃ ζ : ℝ) :
    slowOrbitZeroP w₀ δ₃ ζ = Real.sqrt δ₃ * slowOrbitZero w₀ δ₃ ζ := by simp; ring
theorem hasDerivAt_slowOrbitZero (w₀ δ₃ ζ : ℝ) :
    HasDerivAt (slowOrbitZero w₀ δ₃) (slowOrbitZeroP w₀ δ₃ ζ) ζ :=
  (((hasDerivAt_id ζ).const_mul (Real.sqrt δ₃)).exp.const_mul w₀).congr_deriv (by simp; ring)
theorem hasDerivAt_slowOrbitZeroP {w₀ δ₃ : ℝ} (hδ₃ : 0 ≤ δ₃) (ζ : ℝ) :
    HasDerivAt (slowOrbitZeroP w₀ δ₃) (δ₃ * slowOrbitZero w₀ δ₃ ζ) ζ := by
  refine (((hasDerivAt_id ζ).const_mul (Real.sqrt δ₃)).exp.const_mul
    (Real.sqrt δ₃ * w₀)).congr_deriv ?_
  simp only [slowOrbitZero_apply, id_eq, mul_one]
  linear_combination (w₀ * Real.exp (Real.sqrt δ₃ * ζ)) * (Real.mul_self_sqrt hδ₃)

/-- `(slowOrbitZero w₀ δ₃, slowOrbitZeroP w₀ δ₃)` solves `SatisfiesReducedM0 δ₃` for `0 ≤ δ₃`. -/
theorem slowOrbitZero_satisfiesReducedM0 {w₀ δ₃ : ℝ} (hδ₃ : 0 ≤ δ₃) :
    SatisfiesReducedM0 δ₃ (slowOrbitZero w₀ δ₃) (slowOrbitZeroP w₀ δ₃) :=
  ⟨fun ζ ↦ (hasDerivAt_slowOrbitZero w₀ δ₃ ζ).differentiableAt,
   fun ζ ↦ (hasDerivAt_slowOrbitZeroP hδ₃ ζ).differentiableAt,
   fun ζ ↦ ⟨(hasDerivAt_slowOrbitZero w₀ δ₃ ζ).deriv, (hasDerivAt_slowOrbitZeroP hδ₃ ζ).deriv⟩⟩
theorem tendsto_slowOrbitZero_atBot {w₀ δ₃ : ℝ} (hδ₃ : 0 < δ₃) :
    Tendsto (slowOrbitZero w₀ δ₃) atBot (𝓝 0) :=
  (funext (slowOrbitZero_apply w₀ δ₃)).symm ▸ (by
    simpa only [Function.comp_def, id_eq, mul_zero] using (tendsto_const_nhds (x := w₀)).mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (Real.sqrt_pos.mpr hδ₃))))
theorem tendsto_slowOrbitZeroP_atBot {w₀ δ₃ : ℝ} (hδ₃ : 0 < δ₃) :
    Tendsto (slowOrbitZeroP w₀ δ₃) atBot (𝓝 0) :=
  (funext (slowOrbitZeroP_eq_sqrt_mul w₀ δ₃)).symm ▸ (by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_slowOrbitZero_atBot hδ₃))
theorem strictMono_slowOrbitZero {w₀ δ₃ : ℝ} (hδ₃ : 0 < δ₃) (hw₀ : 0 < w₀) :
    StrictMono (slowOrbitZero w₀ δ₃) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_slowOrbitZero w₀ δ₃) fun _ ↦ by
    have hsq := Real.sqrt_pos.mpr hδ₃; simp only [slowOrbitZeroP_apply]; positivity
theorem slowOrbitZero_mem_Ioc {w₀ δ₃ : ℝ} (hδ₃ : 0 < δ₃) (hw₀ : 0 < w₀) {ζ : ℝ}
    (hζ : ζ ∈ Set.Iic 0) : slowOrbitZero w₀ δ₃ ζ ∈ Set.Ioc 0 w₀ :=
  ⟨by simp only [slowOrbitZero_apply]; positivity,
   by have hle := (strictMono_slowOrbitZero hδ₃ hw₀).monotone hζ; rwa [slowOrbitZero_zero] at hle⟩
private lemma deriv_slowOrbitZero_sq_eq (w₀ δ₃ : ℝ) (hδ₃ : 0 ≤ δ₃) (ζ : ℝ) :
    deriv (slowOrbitZero w₀ δ₃) ζ ^ 2 = (δ₃ * w₀ ^ 2) * Real.exp ((2 * Real.sqrt δ₃) * ζ) := by
  rw [(hasDerivAt_slowOrbitZero w₀ δ₃ ζ).deriv, slowOrbitZeroP_apply, mul_pow, mul_pow,
    Real.sq_sqrt hδ₃, show Real.exp (Real.sqrt δ₃ * ζ) ^ 2 = Real.exp ((2 * Real.sqrt δ₃) * ζ) by
      rw [sq, ← Real.exp_add]; congr 1; ring]

/-- `(w⁻')²` is integrable on `(-∞, 0]` for `0 < δ₃`. -/
theorem integrableOn_deriv_slowOrbitZero_sq {w₀ δ₃ : ℝ} (hδ₃ : 0 < δ₃) :
    IntegrableOn (fun ζ ↦ deriv (slowOrbitZero w₀ δ₃) ζ ^ 2) (Set.Iic 0) := by
  simp_rw [deriv_slowOrbitZero_sq_eq w₀ δ₃ hδ₃.le]
  exact (TauCeti.integrableOn_exp_mul_Iic_iff.mpr
    (mul_pos two_pos (Real.sqrt_pos.mpr hδ₃))).const_mul _

/-- Exact `L²(-∞, 0]` energy of `w⁻'`: `∫_{-∞}^0 (w⁻'(ζ))² dζ = (√δ₃ / 2) w₀²`. -/
theorem integral_deriv_slowOrbitZero_sq {w₀ δ₃ : ℝ} (hδ₃ : 0 < δ₃) :
    ∫ ζ in Set.Iic 0, deriv (slowOrbitZero w₀ δ₃) ζ ^ 2 = (Real.sqrt δ₃ / 2) * w₀ ^ 2 := by
  have hne := (Real.sqrt_pos.mpr hδ₃).ne'; simp_rw [deriv_slowOrbitZero_sq_eq w₀ δ₃ hδ₃.le]
  rw [MeasureTheory.integral_const_mul,
    integral_exp_mul_Iic (mul_pos two_pos (Real.sqrt_pos.mpr hδ₃)) 0, mul_zero, Real.exp_zero]
  field_simp [hne]; rw [Real.sq_sqrt hδ₃.le]; ring
end ReducedODEs

/-! ### 2. Reduced Hamiltonians `E₀`, `E₊`, and Sharp Branch Equilibrium -/
section Hamiltonians

/-- Conserved Hamiltonian `E₀(w, p) = p² / 2 - (δ₃ / 2) w²` of `\eqref{eq:redM0}`. -/
noncomputable def energyE0 (δ₃ w p : ℝ) : ℝ := p ^ 2 / 2 - (δ₃ / 2) * w ^ 2
@[simp, grind =] theorem energyE0_apply (δ₃ w p : ℝ) :
    energyE0 δ₃ w p = p ^ 2 / 2 - (δ₃ / 2) * w ^ 2 := rfl
theorem energyE0_zero (δ₃ : ℝ) : energyE0 δ₃ 0 0 = 0 := by simp
theorem energyE0_unstable_line {δ₃ : ℝ} (hδ₃ : 0 ≤ δ₃) (w : ℝ) :
    energyE0 δ₃ w (Real.sqrt δ₃ * w) = 0 := by
  simp only [energyE0_apply]; linear_combination (w ^ 2 / 2) * (Real.sq_sqrt hδ₃)

/-- Conserved Hamiltonian `E₊(w, p)` of `\eqref{eq:redM+}` normalized by `E₊(V⁺, 0) = 0`. -/
noncomputable def energyEPlus (a δ₂ δ₃ ρ w p : ℝ) : ℝ :=
  p ^ 2 / 2 - (δ₃ / 2) * w ^ 2 + (δ₃ / 2) * vEquilPlus a δ₂ ρ ^ 2 +
    ∫ s in vEquilPlus a δ₂ ρ..w, δ₃ * vPlusBranch a δ₂ ρ s
theorem energyEPlus_def (a δ₂ δ₃ ρ w p : ℝ) : energyEPlus a δ₂ δ₃ ρ w p = energyE0 δ₃ w p +
    (δ₃ / 2) * vEquilPlus a δ₂ ρ ^ 2 +
    ∫ s in vEquilPlus a δ₂ ρ..w, δ₃ * vPlusBranch a δ₂ ρ s := by simp [energyEPlus]
@[simp, grind =] theorem energyEPlus_apply (a δ₂ δ₃ ρ w p : ℝ) :
    energyEPlus a δ₂ δ₃ ρ w p = p ^ 2 / 2 - (δ₃ / 2) * w ^ 2 + (δ₃ / 2) * vEquilPlus a δ₂ ρ ^ 2 +
      ∫ s in vEquilPlus a δ₂ ρ..w, δ₃ * vPlusBranch a δ₂ ρ s := rfl
theorem energyEPlus_vEquilPlus (a δ₂ δ₃ ρ : ℝ) :
    energyEPlus a δ₂ δ₃ ρ (vEquilPlus a δ₂ ρ) 0 = 0 := by simp
theorem hasDerivAt_energyE0_along_reducedM0 {δ₃ : ℝ} {w p : ℝ → ℝ} {ζ : ℝ}
    (hw : HasDerivAt w (p ζ) ζ) (hp : HasDerivAt p (δ₃ * w ζ) ζ) :
    HasDerivAt (fun t ↦ energyE0 δ₃ (w t) (p t)) 0 ζ :=
  (((hp.pow 2).div_const 2).sub ((hw.pow 2).const_mul (δ₃ / 2))).congr_deriv (by ring)
theorem deriv_energyE0_along_reducedM0 {δ₃ : ℝ} {w p : ℝ → ℝ}
    (hODE : SatisfiesReducedM0 δ₃ w p) (ζ : ℝ) : deriv (fun t ↦ energyE0 δ₃ (w t) (p t)) ζ = 0 :=
  (hasDerivAt_energyE0_along_reducedM0 ((hODE.2.2 ζ).1 ▸ (hODE.1 ζ).hasDerivAt)
    ((hODE.2.2 ζ).2 ▸ (hODE.2.1 ζ).hasDerivAt)).deriv
theorem energyE0_const_along_reducedM0 {δ₃ : ℝ} {w p : ℝ → ℝ}
    (hODE : SatisfiesReducedM0 δ₃ w p) (ζ₁ ζ₂ : ℝ) :
    energyE0 δ₃ (w ζ₁) (p ζ₁) = energyE0 δ₃ (w ζ₂) (p ζ₂) :=
  is_const_of_deriv_eq_zero (((hODE.2.1.pow 2).div_const 2).sub
    ((hODE.1.pow 2).const_mul (δ₃ / 2))) (deriv_energyE0_along_reducedM0 hODE) ζ₁ ζ₂
private lemma continuous_layerDisc (a δ₂ ρ : ℝ) : Continuous (layerDisc a δ₂ ρ) :=
  (funext (layerDisc_apply a δ₂ ρ) : layerDisc a δ₂ ρ = _).symm ▸
    continuous_const.sub ((continuous_const.mul continuous_id).div_const ρ)
private lemma continuous_vPlusBranch (a δ₂ ρ : ℝ) : Continuous (vPlusBranch a δ₂ ρ) :=
  (funext (vPlusBranch_apply a δ₂ ρ) : vPlusBranch a δ₂ ρ = _).symm ▸
    (continuous_const.add (continuous_layerDisc a δ₂ ρ).sqrt).div_const 2
theorem hasDerivAt_energyEPlus_along_reducedMPlus {a δ₂ δ₃ ρ : ℝ} {w p : ℝ → ℝ} {ζ : ℝ}
    (hw : HasDerivAt w (p ζ) ζ) (hp : HasDerivAt p (δ₃ * (w ζ - vPlusBranch a δ₂ ρ (w ζ))) ζ) :
    HasDerivAt (fun t ↦ energyEPlus a δ₂ δ₃ ρ (w t) (p t)) 0 ζ :=
  have hg : Continuous (fun s ↦ δ₃ * vPlusBranch a δ₂ ρ s) :=
    continuous_const.mul (continuous_vPlusBranch a δ₂ ρ)
  ((((hp.pow 2).div_const 2).sub ((hw.pow 2).const_mul (δ₃ / 2))).add_const _ |>.add
    ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).comp ζ hw)).congr_deriv
    (by ring)
theorem energyEPlus_const_on_reducedMPlus {a δ₂ δ₃ ρ : ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    {w p : ℝ → ℝ} (hODE : SatisfiesReducedMPlusOn a δ₂ δ₃ ρ s w p) {ζ₁ ζ₂ : ℝ} (h₁ : ζ₁ ∈ s)
    (h₂ : ζ₂ ∈ s) :
    energyEPlus a δ₂ δ₃ ρ (w ζ₁) (p ζ₁) = energyEPlus a δ₂ δ₃ ρ (w ζ₂) (p ζ₂) := by
  have hn := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun ζ hζ ↦ (hasDerivAt_energyEPlus_along_reducedMPlus (hODE.2.2 ζ hζ).1
      (hODE.2.2 ζ hζ).2).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le) h₁ h₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hn; exact hn.symm

/-- Sharp branch-stability threshold `ρ (1 - a)² / (2 (1 + a)) < ρ (1 - √a)²` for `0 < a < 1`. -/
theorem sharp_delta2_lt_fold_threshold {a ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ) :
    ρ * (1 - a) ^ 2 / (2 * (1 + a)) < ρ * (1 - Real.sqrt a) ^ 2 := by
  set s := Real.sqrt a
  have hlt : s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ha.le ha1
  have hid : (1 - s) ^ 2 * (2 * (1 + a)) - (1 - a) ^ 2 = (1 - s) ^ 4 := by
    have hs : a = s ^ 2 := (Real.sq_sqrt ha.le).symm; rw [hs]; ring
  have hpos : 0 < ρ * ((1 - s) ^ 2 * (2 * (1 + a)) - (1 - a) ^ 2) := by
    rw [hid]; exact mul_pos hρ (pow_pos (sub_pos.mpr hlt) 4)
  rw [div_lt_iff₀ (by positivity : 0 < 2 * (1 + a))]; linarith
theorem layerDisc_vEquilPlus_eq {a δ₂ ρ : ℝ} (hρ : ρ ≠ 0) (hdisc : 0 ≤ steadyDisc a δ₂ ρ) :
    layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ) = (2 * vEquilPlus a δ₂ ρ - (1 + a)) ^ 2 := by
  have hq := vEquilPlus_sq_eq (a := a) (δ₂ := δ₂) hρ hdisc
  have hq' : ρ * vEquilPlus a δ₂ ρ ^ 2 - ρ * (1 + a) * vEquilPlus a δ₂ ρ +
      δ₂ * vEquilPlus a δ₂ ρ + ρ * a = 0 := by field_simp [hρ] at hq; linarith
  simp only [layerDisc_apply]; field_simp [hρ]; linear_combination -4 * hq'
theorem two_mul_vEquilPlus_sub_one_add {a δ₂ ρ : ℝ} (hρ : ρ ≠ 0) :
    2 * vEquilPlus a δ₂ ρ - (1 + a) = (Real.sqrt (steadyDisc a δ₂ ρ) - δ₂) / ρ := by
  simp only [vEquilPlus_apply]; field_simp [hρ]; ring

/-- `(V⁺, 0)` lies on `M⁺` (`v⁺(V⁺) = V⁺`) if and only if `δ₂ ≤ ρ (1 - a)² / (2 (1 + a))`. -/
theorem vPlusBranch_vEquilPlus_eq_iff {a δ₂ ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - Real.sqrt a) ^ 2) :
    vPlusBranch a δ₂ ρ (vEquilPlus a δ₂ ρ) = vEquilPlus a δ₂ ρ ↔
      δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a)) := by
  have hld := layerDisc_vEquilPlus_eq hρ.ne' (steadyDisc_nonneg_of_le ha.le hρ hδ₂)
  have hdiff := two_mul_vEquilPlus_sub_one_add (a := a) (δ₂ := δ₂) hρ.ne'
  refine Iff.trans ?_ (delta2_le_sqrt_steadyDisc_iff ha hρ hδ₂0 hδ₂)
  simp only [vPlusBranch_apply, hld, Real.sqrt_sq_eq_abs]
  exact ⟨fun h ↦ by
      have hge : 0 ≤ (Real.sqrt (steadyDisc a δ₂ ρ) - δ₂) / ρ := by
        rw [← hdiff]; linarith [abs_nonneg (2 * vEquilPlus a δ₂ ρ - (1 + a))]
      rcases div_nonneg_iff.mp hge with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith,
    fun hle ↦ by
      rw [abs_of_nonneg (by rw [hdiff]; exact div_nonneg (sub_nonneg.mpr hle) hρ.le)]; ring⟩
private lemma layerDisc_ge_at_vEquilPlus {a δ₂ ρ s : ℝ} (hρ : 0 < ρ) (hδ₂0 : 0 ≤ δ₂)
    (hs : s ≤ vEquilPlus a δ₂ ρ) : layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ) ≤ layerDisc a δ₂ ρ s := by
  simp only [layerDisc_apply]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by nlinarith) hρ.le) _
theorem layerDisc_nonneg_of_le_vEquilPlus {a δ₂ ρ s : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hs : s ≤ vEquilPlus a δ₂ ρ) :
    0 ≤ layerDisc a δ₂ ρ s := by
  have h0 : 0 ≤ layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ) := by
    rw [layerDisc_vEquilPlus_eq hρ.ne' (steadyDisc_pos_of_lt ha hρ
      (lt_of_le_of_lt hδ₂ (sharp_delta2_lt_fold_threshold ha ha1 hρ))).le]; exact sq_nonneg _
  linarith [layerDisc_ge_at_vEquilPlus hρ hδ₂0 hs]
theorem layerDisc_pos_of_le_vEquilPlus {a δ₂ ρ s : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hs : s ≤ vEquilPlus a δ₂ ρ) :
    0 < layerDisc a δ₂ ρ s := by
  have hfold := lt_trans hδ₂ (sharp_delta2_lt_fold_threshold ha ha1 hρ)
  have hdiff : 0 < 2 * vEquilPlus a δ₂ ρ - (1 + a) := by
    rw [two_mul_vEquilPlus_sub_one_add hρ.ne']
    exact div_pos (sub_pos.mpr ((delta2_lt_sqrt_steadyDisc_iff ha hρ hδ₂0 hfold.le).mpr hδ₂)) hρ
  have hld : 0 < layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ) := by
    rw [layerDisc_vEquilPlus_eq hρ.ne' (steadyDisc_pos_of_lt ha hρ hfold).le]; positivity
  linarith [layerDisc_ge_at_vEquilPlus hρ hδ₂0 hs]
theorem layerDisc_pos_of_lt_vEquilPlus {a δ₂ ρ s : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hs : s < vEquilPlus a δ₂ ρ) :
    0 < layerDisc a δ₂ ρ s := by
  rcases hδ₂.eq_or_lt with hEq | hlt
  · have h0 := layerDisc_nonneg_of_le_vEquilPlus ha ha1 hρ hδ₂0 hδ₂ le_rfl
    have hδ₂_pos : 0 < δ₂ := by rw [hEq]; positivity
    have hlt_ld : layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ) < layerDisc a δ₂ ρ s := by
      simp only [layerDisc_apply]
      exact sub_lt_sub_left (div_lt_div_of_pos_right (by nlinarith) hρ) _
    linarith
  · exact layerDisc_pos_of_le_vEquilPlus ha ha1 hρ hδ₂0 hlt hs.le
private lemma vEquilPlus_le_vPlusBranch_of_le {a δ₂ ρ s : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hρ : 0 < ρ) (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a)))
    (hs : s ≤ vEquilPlus a δ₂ ρ) : vEquilPlus a δ₂ ρ ≤ vPlusBranch a δ₂ ρ s := by
  rw [← (vPlusBranch_vEquilPlus_eq_iff ha hρ hδ₂0
    (lt_of_le_of_lt hδ₂ (sharp_delta2_lt_fold_threshold ha ha1 hρ)).le).mpr hδ₂]
  simp only [vPlusBranch_apply]
  linarith [Real.sqrt_le_sqrt (layerDisc_ge_at_vEquilPlus hρ hδ₂0 hs)]

/-- Along `(t V⁺, 0)` with `t ∈ (0, 1)`, `\eqref{eq:redM+}` flows strictly downwards. -/
theorem reducedMPlus_segment_flow_downwards {a δ₂ δ₃ ρ t : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hρ : 0 < ρ) (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    δ₃ * (t * vEquilPlus a δ₂ ρ - vPlusBranch a δ₂ ρ (t * vEquilPlus a δ₂ ρ)) < 0 := by
  have hvp := vEquilPlus_pos ha hρ
    (lt_of_le_of_lt hδ₂ (sharp_delta2_lt_fold_threshold ha ha1 hρ)).le
  have hle := vEquilPlus_le_vPlusBranch_of_le (s := t * vEquilPlus a δ₂ ρ)
    ha ha1 hρ hδ₂0 hδ₂ (by nlinarith [ht.1, ht.2, hvp])
  exact mul_neg_of_pos_of_neg hδ₃ (by nlinarith [ht.2, hvp])

/-- Along `(V⁺, t √δ₃ V⁺)` with `t ∈ (0, 1)`, `\eqref{eq:redM+}` flows strictly rightwards. -/
theorem reducedMPlus_segment_flow_rightwards {a δ₂ δ₃ ρ t : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : δ₂ ≤ ρ * (1 - Real.sqrt a) ^ 2) (hδ₃ : 0 < δ₃) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < t * Real.sqrt δ₃ * vEquilPlus a δ₂ ρ := by
  have hvp := vEquilPlus_pos ha hρ hδ₂; have hsq := Real.sqrt_pos.mpr hδ₃
  have ht0 := ht.1; positivity
end Hamiltonians

/-! ### 3. Unique Transverse Intersection `w_*` -/
section WStarIntersection

/-- Implicit defining integral `\eqref{eq:wstar_def}` for `w_*`. -/
noncomputable def wStarLHS (a δ₂ ρ w : ℝ) : ℝ :=
  vEquilPlus a δ₂ ρ ^ 2 +
    ∫ s in vEquilPlus a δ₂ ρ..w, (1 + a + Real.sqrt (layerDisc a δ₂ ρ s))
@[simp, grind =] theorem wStarLHS_apply (a δ₂ ρ w : ℝ) : wStarLHS a δ₂ ρ w =
    vEquilPlus a δ₂ ρ ^ 2 +
      ∫ s in vEquilPlus a δ₂ ρ..w, (1 + a + Real.sqrt (layerDisc a δ₂ ρ s)) := rfl
theorem energyEPlus_on_unstable_eq {a δ₂ δ₃ ρ : ℝ} (hδ₃ : 0 ≤ δ₃) (w : ℝ) :
    energyEPlus a δ₂ δ₃ ρ w (Real.sqrt δ₃ * w) = (δ₃ / 2) * wStarLHS a δ₂ ρ w := by
  have hint : ∫ s in vEquilPlus a δ₂ ρ..w, δ₃ * vPlusBranch a δ₂ ρ s =
      (δ₃ / 2) * ∫ s in vEquilPlus a δ₂ ρ..w, (1 + a + Real.sqrt (layerDisc a δ₂ ρ s)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [vPlusBranch_apply]; ring
  simp only [energyEPlus_apply, wStarLHS_apply, hint]
  linear_combination (w ^ 2 / 2) * (Real.sq_sqrt hδ₃)
private lemma continuous_wStarIntegrand (a δ₂ ρ : ℝ) :
    Continuous (fun s ↦ 1 + a + Real.sqrt (layerDisc a δ₂ ρ s)) :=
  continuous_const.add (continuous_layerDisc a δ₂ ρ).sqrt
theorem hasDerivAt_wStarLHS (a δ₂ ρ w : ℝ) :
    HasDerivAt (wStarLHS a δ₂ ρ) (1 + a + Real.sqrt (layerDisc a δ₂ ρ w)) w :=
  have hc := continuous_wStarIntegrand a δ₂ ρ
  (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
theorem continuous_wStarLHS (a δ₂ ρ : ℝ) : Continuous (wStarLHS a δ₂ ρ) :=
  continuous_iff_continuousAt.mpr fun w ↦ (hasDerivAt_wStarLHS a δ₂ ρ w).continuousAt
theorem strictMono_wStarLHS {a : ℝ} (ha : -1 < a) (δ₂ ρ : ℝ) : StrictMono (wStarLHS a δ₂ ρ) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_wStarLHS a δ₂ ρ) fun w ↦ by
    linarith [Real.sqrt_nonneg (layerDisc a δ₂ ρ w)]
theorem wStarLHS_vEquilPlus (a δ₂ ρ : ℝ) :
    wStarLHS a δ₂ ρ (vEquilPlus a δ₂ ρ) = vEquilPlus a δ₂ ρ ^ 2 := by simp

/-- Unique slow-jump coordinate `w_* ∈ (0, V⁺)` solving `\eqref{eq:wstar_def}`. -/
noncomputable def wStar (a δ₂ ρ : ℝ) : ℝ :=
  @dite ℝ (∃ w ∈ Set.Ioo 0 (vEquilPlus a δ₂ ρ), wStarLHS a δ₂ ρ w = 0)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

section WStarHyp
variable {a δ₂ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
  (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a)))
include ha ha1 hρ hδ₂0 hδ₂

private lemma integral_two_mul_vEquilPlus_le {c : ℝ} (hc : c ≤ vEquilPlus a δ₂ ρ) :
    2 * vEquilPlus a δ₂ ρ * (vEquilPlus a δ₂ ρ - c) ≤
      ∫ s in c..vEquilPlus a δ₂ ρ, (1 + a + Real.sqrt (layerDisc a δ₂ ρ s)) := by
  have hmono : ∫ _ in c..vEquilPlus a δ₂ ρ, 2 * vEquilPlus a δ₂ ρ ≤
      ∫ s in c..vEquilPlus a δ₂ ρ, (1 + a + Real.sqrt (layerDisc a δ₂ ρ s)) :=
    intervalIntegral.integral_mono_on hc intervalIntegrable_const
      ((continuous_wStarIntegrand a δ₂ ρ).intervalIntegrable _ _) fun s hs ↦ by
        have hle := vEquilPlus_le_vPlusBranch_of_le ha ha1 hρ hδ₂0 hδ₂ hs.2
        simp only [vPlusBranch_apply] at hle; linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
theorem wStarLHS_zero_le : wStarLHS a δ₂ ρ 0 ≤ -(vEquilPlus a δ₂ ρ ^ 2) := by
  have hvp := vEquilPlus_pos ha hρ
    (lt_of_le_of_lt hδ₂ (sharp_delta2_lt_fold_threshold ha ha1 hρ)).le
  rw [wStarLHS_apply, intervalIntegral.integral_symm]
  linarith [integral_two_mul_vEquilPlus_le (c := 0) ha ha1 hρ hδ₂0 hδ₂ hvp.le]

/-- Unique existence of `w_* ∈ (0, V⁺)` satisfying `\eqref{eq:wstar_def}`. -/
theorem existsUnique_wStar : ∃! w ∈ Set.Ioo 0 (vEquilPlus a δ₂ ρ), wStarLHS a δ₂ ρ w = 0 := by
  have hvp := vEquilPlus_pos ha hρ
    (lt_of_le_of_lt hδ₂ (sharp_delta2_lt_fold_threshold ha ha1 hρ)).le
  have h0 : wStarLHS a δ₂ ρ 0 < 0 := by
    nlinarith [wStarLHS_zero_le ha ha1 hρ hδ₂0 hδ₂, sq_pos_of_pos hvp]
  have hV : 0 < wStarLHS a δ₂ ρ (vEquilPlus a δ₂ ρ) := by rw [wStarLHS_vEquilPlus]; positivity
  obtain ⟨w, hwIcc, hw0⟩ := intermediate_value_Icc hvp.le
    (continuous_wStarLHS a δ₂ ρ).continuousOn ⟨h0.le, hV.le⟩
  exact ⟨w, ⟨⟨lt_of_le_of_ne hwIcc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hwIcc.2 (by rintro rfl; linarith)⟩, hw0⟩,
    fun y hy ↦ (strictMono_wStarLHS (a := a) (by linarith) δ₂ ρ).injective (hy.2.trans hw0.symm)⟩
private lemma wStar_spec :
    wStar a δ₂ ρ ∈ Set.Ioo 0 (vEquilPlus a δ₂ ρ) ∧ wStarLHS a δ₂ ρ (wStar a δ₂ ρ) = 0 := by
  obtain ⟨w, hw, _⟩ := existsUnique_wStar ha ha1 hρ hδ₂0 hδ₂
  have hex : ∃ w ∈ Set.Ioo 0 (vEquilPlus a δ₂ ρ), wStarLHS a δ₂ ρ w = 0 := ⟨w, hw⟩
  rw [wStar, dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex
theorem wStar_mem_Ioo : wStar a δ₂ ρ ∈ Set.Ioo 0 (vEquilPlus a δ₂ ρ) :=
  (wStar_spec ha ha1 hρ hδ₂0 hδ₂).1
theorem wStarLHS_wStar : wStarLHS a δ₂ ρ (wStar a δ₂ ρ) = 0 :=
  (wStar_spec ha ha1 hρ hδ₂0 hδ₂).2
theorem energyEPlus_wStar_eq_zero {δ₃ : ℝ} (hδ₃ : 0 ≤ δ₃) :
    energyEPlus a δ₂ δ₃ ρ (wStar a δ₂ ρ) (Real.sqrt δ₃ * wStar a δ₂ ρ) = 0 := by
  rw [energyEPlus_on_unstable_eq hδ₃, wStarLHS_wStar ha ha1 hρ hδ₂0 hδ₂, mul_zero]
theorem wStar_eq_of_wStarLHS {w : ℝ} (hw : wStarLHS a δ₂ ρ w = 0) : w = wStar a δ₂ ρ :=
  (strictMono_wStarLHS (a := a) (by linarith) δ₂ ρ).injective
    (hw.trans (wStarLHS_wStar ha ha1 hρ hδ₂0 hδ₂).symm)
theorem wStar_ge_half_vEquilPlus : vEquilPlus a δ₂ ρ / 2 ≤ wStar a δ₂ ρ := by
  have hvp := vEquilPlus_pos ha hρ
    (lt_of_le_of_lt hδ₂ (sharp_delta2_lt_fold_threshold ha ha1 hρ)).le
  have hmono := integral_two_mul_vEquilPlus_le (c := vEquilPlus a δ₂ ρ / 2)
    ha ha1 hρ hδ₂0 hδ₂ (by linarith)
  exact (strictMono_wStarLHS (a := a) (by linarith) δ₂ ρ).le_iff_le.mp (by
    rw [wStarLHS_wStar ha ha1 hρ hδ₂0 hδ₂, wStarLHS_apply, intervalIntegral.integral_symm]
    linarith)
theorem wStar_le_vEquilPlus_sub_sq_div_two :
    wStar a δ₂ ρ ≤ vEquilPlus a δ₂ ρ - vEquilPlus a δ₂ ρ ^ 2 / 2 := by
  have hw_mem := wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂; have hw0 := wStarLHS_wStar ha ha1 hρ hδ₂0 hδ₂
  have hmono : ∫ s in wStar a δ₂ ρ..vEquilPlus a δ₂ ρ, (1 + a + Real.sqrt (layerDisc a δ₂ ρ s)) ≤
      ∫ _ in wStar a δ₂ ρ..vEquilPlus a δ₂ ρ, (2 : ℝ) :=
    intervalIntegral.integral_mono_on hw_mem.2.le
      ((continuous_wStarIntegrand a δ₂ ρ).intervalIntegrable _ _) intervalIntegrable_const
      fun s hs ↦ by
        have hld : layerDisc a δ₂ ρ s ≤ (1 - a) ^ 2 := by
          simp only [layerDisc_apply]
          linarith [div_nonneg (by nlinarith [hw_mem.1.le, hs.1] : 0 ≤ 4 * δ₂ * s) hρ.le]
        linarith [(Real.sqrt_le_sqrt hld).trans_eq (Real.sqrt_sq (sub_nonneg.mpr ha1.le))]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [wStarLHS_apply, intervalIntegral.integral_symm] at hw0; linarith

/-- Transversality of `W^u(0, 0)` and `E₊ = 0` at `w = w_*`. -/
theorem transverse_intersection_at_wStar {δ₃ : ℝ} (hδ₃ : 0 < δ₃) :
    energyEPlus a δ₂ δ₃ ρ (wStar a δ₂ ρ) (Real.sqrt δ₃ * wStar a δ₂ ρ) = 0 ∧
      HasDerivAt (fun w ↦ energyEPlus a δ₂ δ₃ ρ w (Real.sqrt δ₃ * w))
        (δ₃ * vPlusBranch a δ₂ ρ (wStar a δ₂ ρ)) (wStar a δ₂ ρ) ∧
      0 < δ₃ * vPlusBranch a δ₂ ρ (wStar a δ₂ ρ) := by
  have hE := energyEPlus_wStar_eq_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃.le
  rw [show (fun w ↦ energyEPlus a δ₂ δ₃ ρ w (Real.sqrt δ₃ * w)) =
      fun w ↦ (δ₃ / 2) * wStarLHS a δ₂ ρ w from funext (energyEPlus_on_unstable_eq hδ₃.le)]
  exact ⟨hE, ((hasDerivAt_wStarLHS a δ₂ ρ (wStar a δ₂ ρ)).const_mul (δ₃ / 2)).congr_deriv
    (by simp only [vPlusBranch_apply]; ring), mul_pos hδ₃ (vPlusBranch_pos (by linarith))⟩
end WStarHyp

theorem wStar_eq_half_zero_acid {a ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ) :
    wStar a 0 ρ = 1 / 2 := by
  refine (wStar_eq_of_wStarLHS ha ha1 hρ le_rfl (by positivity) ?_).symm
  rw [wStarLHS_apply, vEquilPlus_zero_acid ha1.le hρ,
    show ∫ s in (1 : ℝ)..(1 / 2 : ℝ), (1 + a + Real.sqrt (layerDisc a 0 ρ s)) =
      ∫ _ in (1 : ℝ)..(1 / 2 : ℝ), (2 : ℝ) from intervalIntegral.integral_congr fun s _ ↦ by
        simp only [layerDisc_apply, mul_zero, zero_mul, zero_div, sub_zero,
          Real.sqrt_sq (sub_nonneg.mpr ha1.le)]; ring,
    intervalIntegral.integral_const, smul_eq_mul]; norm_num
end WStarIntersection

/-! ### 4. Stable-Manifold Slow Orbit `w⁺(ζ)` on `[0, ∞)` -/
section WPlusOrbit

private noncomputable def wPlusPotential (a δ₂ ρ w : ℝ) : ℝ :=
  ∫ s in w..vEquilPlus a δ₂ ρ, 2 * (vPlusBranch a δ₂ ρ s - s)
private lemma energyEPlus_eq_sub_wPlusPotential (a δ₂ δ₃ ρ w p : ℝ) :
    energyEPlus a δ₂ δ₃ ρ w p = p ^ 2 / 2 - (δ₃ / 2) * wPlusPotential a δ₂ ρ w := by
  have hc1 : Continuous (fun s : ℝ ↦ 2 * vPlusBranch a δ₂ ρ s) :=
    continuous_const.mul (continuous_vPlusBranch a δ₂ ρ)
  have hc2 : Continuous (fun s : ℝ ↦ 2 * s) := continuous_const.mul continuous_id
  have hsq : ∫ s in w..vEquilPlus a δ₂ ρ, 2 * s = vEquilPlus a δ₂ ρ ^ 2 - w ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hasDerivAt_pow 2 s).congr_deriv (by ring)) (hc2.intervalIntegrable _ _)
  have hlin : wPlusPotential a δ₂ ρ w = -(∫ s in vEquilPlus a δ₂ ρ..w,
      2 * vPlusBranch a δ₂ ρ s) - (vEquilPlus a δ₂ ρ ^ 2 - w ^ 2) := by
    rw [wPlusPotential, show (fun s ↦ 2 * (vPlusBranch a δ₂ ρ s - s)) =
        fun s ↦ 2 * vPlusBranch a δ₂ ρ s - 2 * s from funext fun _ ↦ by ring,
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      hsq, intervalIntegral.integral_symm (vEquilPlus a δ₂ ρ) w]
  have hsc : ∫ s in vEquilPlus a δ₂ ρ..w, δ₃ * vPlusBranch a δ₂ ρ s =
      (δ₃ / 2) * ∫ s in vEquilPlus a δ₂ ρ..w, 2 * vPlusBranch a δ₂ ρ s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [energyEPlus_apply, hsc, hlin]; ring

/-- Positive factor `(v⁺(s) - s) / (V⁺ - s)` on `s ≤ V⁺`. -/
noncomputable def wPlusFactor (a δ₂ ρ s : ℝ) : ℝ :=
  1 + 2 * δ₂ / (ρ * (Real.sqrt (layerDisc a δ₂ ρ s) +
    Real.sqrt (layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ))))
/-- Regularized quadratic potential quotient `Φ(w) / (V⁺ - w)²` on `w ≤ V⁺`. -/
noncomputable def wPlusQ (a δ₂ ρ w : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, 2 * t * wPlusFactor a δ₂ ρ (vEquilPlus a δ₂ ρ - t * (vEquilPlus a δ₂ ρ - w))
/-- Globally Lipschitz clamped square-root vector field generating `w⁺(ζ)` on `[0, ∞)`. -/
noncomputable def wPlusField (a δ₂ δ₃ ρ w : ℝ) : ℝ :=
  let z := max 0 (min (vEquilPlus a δ₂ ρ) w)
  (vEquilPlus a δ₂ ρ - z) * Real.sqrt (δ₃ * wPlusQ a δ₂ ρ z)
/-- Explicit global Lipschitz constant for `wPlusField`. -/
noncomputable def wPlusLipConst (a δ₂ δ₃ ρ : ℝ) : ℝ≥0 :=
  Real.toNNReal (vEquilPlus a δ₂ ρ * (Real.sqrt δ₃ / 2) *
    (2 * δ₂ ^ 2 / (ρ ^ 2 * Real.sqrt (layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ)) ^ 3)) +
    Real.sqrt (δ₃ * (1 + 2 * δ₂ / (ρ * Real.sqrt (layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ))))))

private abbrev SharpBranchHyp (a δ₂ ρ : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧ 0 < ρ ∧ 0 ≤ δ₂ ∧ δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))
private abbrev SlowOrbitHyp (a δ₂ δ₃ ρ : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧ 0 < ρ ∧ 0 ≤ δ₂ ∧ δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a)) ∧ 0 < δ₃
private lemma SlowOrbitHyp.toSharp {a δ₂ δ₃ ρ : ℝ} (h : SlowOrbitHyp a δ₂ δ₃ ρ) :
    SharpBranchHyp a δ₂ ρ := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private lemma abs_sqrt_sub_le {x y m : ℝ} (hm : 0 < m) (hx : m ^ 2 ≤ x) (hy : m ^ 2 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| / (2 * m) := by
  have hx0 := le_trans (sq_nonneg m) hx; have hy0 := le_trans (sq_nonneg m) hy
  have hmx : m ≤ Real.sqrt x := by simpa [Real.sqrt_sq hm.le] using Real.sqrt_le_sqrt hx
  have hmy : m ≤ Real.sqrt y := by simpa [Real.sqrt_sq hm.le] using Real.sqrt_le_sqrt hy
  have hmul : |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) = |x - y| := by
    rw [← abs_of_pos (by linarith : 0 < Real.sqrt x + Real.sqrt y), ← abs_mul,
      show (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) =
        Real.sqrt x ^ 2 - Real.sqrt y ^ 2 by ring, Real.sq_sqrt hx0, Real.sq_sqrt hy0]
  exact (le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans_eq hmul)

private lemma vPlusBranch_sub_self_eq {a δ₂ ρ s : ℝ} (h : SharpBranchHyp a δ₂ ρ)
    (hs : s ≤ vEquilPlus a δ₂ ρ) :
    vPlusBranch a δ₂ ρ s - s = (vEquilPlus a δ₂ ρ - s) * wPlusFactor a δ₂ ρ s := by
  obtain ⟨ha, ha1, hρ, hδ₂0, hδ₂⟩ := h
  have hveq := (vPlusBranch_vEquilPlus_eq_iff ha hρ hδ₂0
    (lt_trans hδ₂ (sharp_delta2_lt_fold_threshold ha ha1 hρ)).le).mpr hδ₂.le
  have hldV := layerDisc_pos_of_le_vEquilPlus ha ha1 hρ hδ₂0 hδ₂ le_rfl
  have hlds := layerDisc_pos_of_le_vEquilPlus ha ha1 hρ hδ₂0 hδ₂ hs
  set A := Real.sqrt (layerDisc a δ₂ ρ s)
  set B := Real.sqrt (layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ))
  have hAB : 0 < A + B := add_pos (Real.sqrt_pos.mpr hlds) (Real.sqrt_pos.mpr hldV)
  have hdiff : A - B = (4 * δ₂ * (vEquilPlus a δ₂ ρ - s) / ρ) / (A + B) :=
    eq_div_of_mul_eq hAB.ne' <| by
      have hsq : A ^ 2 - B ^ 2 = 4 * δ₂ * (vEquilPlus a δ₂ ρ - s) / ρ := by
        rw [Real.sq_sqrt hlds.le, Real.sq_sqrt hldV.le]; simp only [layerDisc_apply]; ring
      linarith [show (A - B) * (A + B) = A ^ 2 - B ^ 2 by ring]
  rw [show vPlusBranch a δ₂ ρ s - s =
    (vPlusBranch a δ₂ ρ s - vEquilPlus a δ₂ ρ) + (vEquilPlus a δ₂ ρ - s) by ring,
    show vPlusBranch a δ₂ ρ s - vEquilPlus a δ₂ ρ = (A - B) / 2 by
      rw [← hveq]; simp only [vPlusBranch_apply, A, B]; ring, hdiff, wPlusFactor]
  change (4 * δ₂ * (vEquilPlus a δ₂ ρ - s) / ρ) / (A + B) / 2 + (vEquilPlus a δ₂ ρ - s) = _
  field_simp [hρ.ne', hAB.ne']; ring

private lemma continuous_wPlusQ_integrand {a δ₂ ρ : ℝ} (h : SharpBranchHyp a δ₂ ρ) (w : ℝ) :
    Continuous (fun t : ℝ ↦
      2 * t * wPlusFactor a δ₂ ρ (vEquilPlus a δ₂ ρ - t * (vEquilPlus a δ₂ ρ - w))) := by
  obtain ⟨ha, ha1, hρ, hδ₂0, hδ₂⟩ := h
  have hc0 := Real.sqrt_pos.mpr (layerDisc_pos_of_le_vEquilPlus ha ha1 hρ hδ₂0 hδ₂ le_rfl)
  have hcf : Continuous (wPlusFactor a δ₂ ρ) := continuous_const.add (continuous_const.div
    (continuous_const.mul ((continuous_layerDisc a δ₂ ρ).sqrt.add continuous_const))
    fun s ↦ (mul_pos hρ (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hc0)).ne')
  exact (continuous_const.mul continuous_id).mul
    (hcf.comp (continuous_const.sub (continuous_id.mul continuous_const)))

private lemma wPlusPotential_eq_sq_mul_wPlusQ {a δ₂ ρ w : ℝ} (h : SharpBranchHyp a δ₂ ρ)
    (hw : w ≤ vEquilPlus a δ₂ ρ) :
    wPlusPotential a δ₂ ρ w = (vEquilPlus a δ₂ ρ - w) ^ 2 * wPlusQ a δ₂ ρ w := by
  rcases hw.eq_or_lt with rfl | hw_lt; · simp [wPlusPotential]
  have hne : vEquilPlus a δ₂ ρ - w ≠ 0 := sub_ne_zero.mpr hw_lt.ne'
  let f : ℝ → ℝ := fun s ↦ 2 * (vPlusBranch a δ₂ ρ s - s)
  have hsub := intervalIntegral.integral_comp_sub_mul f hne (vEquilPlus a δ₂ ρ)
    (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, sub_zero, mul_one, sub_sub_cancel, smul_eq_mul] at hsub
  have hcongr : ∫ t in (0 : ℝ)..1, f (vEquilPlus a δ₂ ρ - (vEquilPlus a δ₂ ρ - w) * t) =
      (vEquilPlus a δ₂ ρ - w) * wPlusQ a δ₂ ρ w := by
    rw [wPlusQ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hfac := vPlusBranch_sub_self_eq h (s := vEquilPlus a δ₂ ρ - t * (vEquilPlus a δ₂ ρ - w))
      (by linarith [mul_nonneg ht.1 (sub_nonneg.mpr hw)])
    dsimp only [f]
    rw [show (vEquilPlus a δ₂ ρ - w) * t = t * (vEquilPlus a δ₂ ρ - w) by ring, hfac]; ring
  change ∫ s in w..vEquilPlus a δ₂ ρ, f s = _
  rw [← mul_inv_cancel_left₀ hne (∫ s in w..vEquilPlus a δ₂ ρ, f s), ← hsub, hcongr]; ring

private lemma wPlusQ_bounds {a δ₂ ρ : ℝ} (h : SharpBranchHyp a δ₂ ρ) (w : ℝ) :
    1 ≤ wPlusQ a δ₂ ρ w ∧
      wPlusQ a δ₂ ρ w ≤ 1 + 2 * δ₂ / (ρ * Real.sqrt (layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ))) := by
  have ⟨ha, ha1, hρ, hδ₂0, hδ₂⟩ := h
  set B := 1 + 2 * δ₂ / (ρ * Real.sqrt (layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ)))
  have hc0 := Real.sqrt_pos.mpr (layerDisc_pos_of_le_vEquilPlus ha ha1 hρ hδ₂0 hδ₂ le_rfl)
  have hfb : ∀ s, 1 ≤ wPlusFactor a δ₂ ρ s ∧ wPlusFactor a δ₂ ρ s ≤ B := fun s ↦ by
    have hden := mul_pos hρ (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (layerDisc a δ₂ ρ s)) hc0)
    simp only [wPlusFactor, B]
    exact ⟨by linarith [div_nonneg (by linarith : 0 ≤ 2 * δ₂) hden.le],
      by gcongr; linarith [Real.sqrt_nonneg (layerDisc a δ₂ ρ s)]⟩
  have h1 : ∫ t in (0 : ℝ)..1, 2 * t = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  have h2t : Continuous (fun t : ℝ ↦ 2 * t) := continuous_const.mul continuous_id
  have h2tB : Continuous (fun t : ℝ ↦ 2 * t * B) := h2t.mul continuous_const
  have hlo := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (h2t.intervalIntegrable 0 1) ((continuous_wPlusQ_integrand h w).intervalIntegrable 0 1)
    fun t ht ↦ le_mul_of_one_le_right (by linarith [ht.1]) (hfb _).1
  have hhi := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((continuous_wPlusQ_integrand h w).intervalIntegrable 0 1) (h2tB.intervalIntegrable 0 1)
    fun t ht ↦ mul_le_mul_of_nonneg_left (hfb _).2 (by linarith [ht.1])
  rw [intervalIntegral.integral_mul_const, h1, one_mul] at hhi
  exact ⟨by rw [wPlusQ]; linarith, hhi⟩

private lemma abs_wPlusQ_sub_le {a δ₂ ρ w₁ w₂ : ℝ} (h : SharpBranchHyp a δ₂ ρ)
    (hw₁ : w₁ ≤ vEquilPlus a δ₂ ρ) (hw₂ : w₂ ≤ vEquilPlus a δ₂ ρ) :
    |wPlusQ a δ₂ ρ w₁ - wPlusQ a δ₂ ρ w₂| ≤ (2 * δ₂ ^ 2 /
      (ρ ^ 2 * Real.sqrt (layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ)) ^ 3)) * |w₁ - w₂| := by
  have ⟨ha, ha1, hρ, hδ₂0, hδ₂⟩ := h
  have hldV := layerDisc_pos_of_le_vEquilPlus ha ha1 hρ hδ₂0 hδ₂ le_rfl
  set c₀ := Real.sqrt (layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ))
  have hc0 : 0 < c₀ := Real.sqrt_pos.mpr hldV
  set Lf := δ₂ ^ 2 / (ρ ^ 2 * c₀ ^ 3)
  have hfac_lip : ∀ s₁ s₂, s₁ ≤ vEquilPlus a δ₂ ρ → s₂ ≤ vEquilPlus a δ₂ ρ →
      |wPlusFactor a δ₂ ρ s₁ - wPlusFactor a δ₂ ρ s₂| ≤ Lf * |s₁ - s₂| := fun s₁ s₂ hs₁ hs₂ ↦ by
    set A₁ := Real.sqrt (layerDisc a δ₂ ρ s₁); set A₂ := Real.sqrt (layerDisc a δ₂ ρ s₂)
    have hc1 := Real.sqrt_le_sqrt (layerDisc_ge_at_vEquilPlus hρ hδ₂0 hs₁)
    have hc2 := Real.sqrt_le_sqrt (layerDisc_ge_at_vEquilPlus hρ hδ₂0 hs₂)
    have hA : |A₂ - A₁| ≤ (2 * δ₂ / (ρ * c₀)) * |s₁ - s₂| := by
      have hs := abs_sqrt_sub_le (x := layerDisc a δ₂ ρ s₂) (y := layerDisc a δ₂ ρ s₁) hc0
        ((Real.sq_sqrt hldV.le).symm ▸ layerDisc_ge_at_vEquilPlus hρ hδ₂0 hs₂)
        ((Real.sq_sqrt hldV.le).symm ▸ layerDisc_ge_at_vEquilPlus hρ hδ₂0 hs₁)
      rw [show layerDisc a δ₂ ρ s₂ - layerDisc a δ₂ ρ s₁ = (4 * δ₂ / ρ) * (s₁ - s₂) by
        simp only [layerDisc_apply]; ring, abs_mul,
        abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hδ₂0) hρ.le)] at hs
      exact hs.trans_eq (by field_simp [hρ.ne', hc0.ne']; ring)
    have hfac : wPlusFactor a δ₂ ρ s₁ - wPlusFactor a δ₂ ρ s₂ =
        (2 * δ₂ / ρ) * (A₂ - A₁) / ((A₁ + c₀) * (A₂ + c₀)) := by
      change (1 + 2 * δ₂ / (ρ * (A₁ + c₀))) - (1 + 2 * δ₂ / (ρ * (A₂ + c₀))) = _
      field_simp [hρ.ne', (by linarith : A₁ + c₀ ≠ 0), (by linarith : A₂ + c₀ ≠ 0)]; ring
    have hden : 4 * c₀ ^ 2 ≤ (A₁ + c₀) * (A₂ + c₀) := by nlinarith
    rw [hfac, abs_div, abs_mul, abs_of_nonneg (by positivity),
      abs_of_pos (by positivity : 0 < (A₁ + c₀) * (A₂ + c₀))]
    calc (2 * δ₂ / ρ) * |A₂ - A₁| / ((A₁ + c₀) * (A₂ + c₀))
        ≤ (2 * δ₂ / ρ) * ((2 * δ₂ / (ρ * c₀)) * |s₁ - s₂|) / (4 * c₀ ^ 2) := by gcongr
      _ = Lf * |s₁ - s₂| := by simp only [Lf]; field_simp [hρ.ne', hc0.ne']; ring
  rw [wPlusQ, wPlusQ, ← intervalIntegral.integral_sub
    ((continuous_wPlusQ_integrand h w₁).intervalIntegrable 0 1)
    ((continuous_wPlusQ_integrand h w₂).intervalIntegrable 0 1)]
  have hnorm : ‖∫ t in (0 : ℝ)..1,
      (2 * t * wPlusFactor a δ₂ ρ (vEquilPlus a δ₂ ρ - t * (vEquilPlus a δ₂ ρ - w₁)) -
       2 * t * wPlusFactor a δ₂ ρ (vEquilPlus a δ₂ ρ - t * (vEquilPlus a δ₂ ρ - w₂)))‖ ≤
      (2 * Lf * |w₁ - w₂|) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le; have hLf : 0 ≤ Lf := by positivity
    have hfac := hfac_lip (vEquilPlus a δ₂ ρ - t * (vEquilPlus a δ₂ ρ - w₁))
      (vEquilPlus a δ₂ ρ - t * (vEquilPlus a δ₂ ρ - w₂)) (by nlinarith) (by nlinarith)
    rw [show (vEquilPlus a δ₂ ρ - t * (vEquilPlus a δ₂ ρ - w₁)) -
        (vEquilPlus a δ₂ ρ - t * (vEquilPlus a δ₂ ρ - w₂)) = t * (w₁ - w₂) by ring,
      abs_mul, abs_of_nonneg ht0] at hfac
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg two_pos.le, abs_of_nonneg ht0]
    calc 2 * t * |wPlusFactor a δ₂ ρ _ - wPlusFactor a δ₂ ρ _|
        ≤ 2 * t * (Lf * (t * |w₁ - w₂|)) := by gcongr
      _ ≤ 2 * 1 * (Lf * (1 * |w₁ - w₂|)) := by gcongr; exacts [ht.2, ht.2]
      _ = 2 * Lf * |w₁ - w₂| := by ring
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    hnorm.trans_eq (by simp only [Lf, c₀]; ring)

/-- Global Lipschitz bound for `wPlusField`. -/
theorem lipschitzWith_wPlusField {a δ₂ δ₃ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃) :
    LipschitzWith (wPlusLipConst a δ₂ δ₃ ρ) (wPlusField a δ₂ δ₃ ρ) := by
  have hS : SharpBranchHyp a δ₂ ρ := ⟨ha, ha1, hρ, hδ₂0, hδ₂⟩
  have hvp := vEquilPlus_pos ha hρ (lt_trans hδ₂ (sharp_delta2_lt_fold_threshold ha ha1 hρ)).le
  set V := vEquilPlus a δ₂ ρ; set B := 1 + 2 * δ₂ / (ρ * Real.sqrt (layerDisc a δ₂ ρ V))
  set Lq := 2 * δ₂ ^ 2 / (ρ ^ 2 * Real.sqrt (layerDisc a δ₂ ρ V) ^ 3)
  set Kraw := V * (Real.sqrt δ₃ / 2) * Lq + Real.sqrt (δ₃ * B)
  have hK_nn : 0 ≤ Kraw := by positivity
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, wPlusLipConst, Real.coe_toNNReal _ hK_nn]
  set z₁ := max 0 (min V w₁); set z₂ := max 0 (min V w₂)
  have hz₁ : z₁ ∈ Set.Icc 0 V := ⟨le_max_left _ _, max_le hvp.le (min_le_left _ _)⟩
  have hz₂ : z₂ ∈ Set.Icc 0 V := ⟨le_max_left _ _, max_le hvp.le (min_le_left _ _)⟩
  have hz_dist : |z₁ - z₂| ≤ |w₁ - w₂| := by
    simpa [Real.dist_eq, z₁, z₂] using
      ((LipschitzWith.id.const_min V).const_max 0).dist_le_mul w₁ w₂
  set R₁ := Real.sqrt (δ₃ * wPlusQ a δ₂ ρ z₁); set R₂ := Real.sqrt (δ₃ * wPlusQ a δ₂ ρ z₂)
  have hQ1 := (wPlusQ_bounds hS z₁).1; have hQ2 := (wPlusQ_bounds hS z₂).1
  have hR_diff : |R₁ - R₂| ≤ (Real.sqrt δ₃ / 2) * Lq * |z₁ - z₂| := by
    have hs := abs_sqrt_sub_le (x := δ₃ * wPlusQ a δ₂ ρ z₁) (y := δ₃ * wPlusQ a δ₂ ρ z₂)
      (Real.sqrt_pos.mpr hδ₃) (by rw [Real.sq_sqrt hδ₃.le]; nlinarith)
      (by rw [Real.sq_sqrt hδ₃.le]; nlinarith)
    rw [← mul_sub, abs_mul, abs_of_pos hδ₃] at hs
    refine (hs.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_wPlusQ_sub_le hS hz₁.2 hz₂.2) hδ₃.le) (by positivity))).trans_eq ?_
    dsimp only [Lq, V]; field_simp [(Real.sqrt_pos.mpr hδ₃).ne']; rw [Real.sq_sqrt hδ₃.le]; ring
  have hVz₁ : |V - z₁| ≤ V := by rw [abs_of_nonneg (sub_nonneg.mpr hz₁.2)]; linarith [hz₁.1]
  have hR₂a : |R₂| ≤ Real.sqrt (δ₃ * B) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (wPlusQ_bounds hS z₂).2 hδ₃.le)
  have h1 : |wPlusField a δ₂ δ₃ ρ w₁ - wPlusField a δ₂ δ₃ ρ w₂| ≤
      |V - z₁| * |R₁ - R₂| + |z₁ - z₂| * |R₂| := by
    rw [show wPlusField a δ₂ δ₃ ρ w₁ - wPlusField a δ₂ δ₃ ρ w₂ =
      (V - z₁) * (R₁ - R₂) + (z₂ - z₁) * R₂ by simp only [wPlusField, V, z₁, z₂, R₁, R₂]; ring]
    refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_mul, abs_sub_comm z₂ z₁]
  have ha1' := mul_le_mul hVz₁ hR_diff (abs_nonneg _) hvp.le
  have ha2' := mul_le_mul_of_nonneg_left hR₂a (abs_nonneg (z₁ - z₂))
  exact (h1.trans (by dsimp only [Kraw]; linarith)).trans
    (mul_le_mul_of_nonneg_left hz_dist hK_nn)

/-- Global stable-manifold slow orbit `w⁺(ζ)` on `M⁺` with `w⁺(0) = w_*`, constructed via
`ODE.globalSolution`. -/
noncomputable def wPlusOrbit (a δ₂ δ₃ ρ ζ : ℝ) : ℝ :=
  @dite ℝ (0 < a ∧ a < 1 ∧ 0 < ρ ∧ 0 ≤ δ₂ ∧
      δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a)) ∧ 0 < δ₃)
    (Classical.propDecidable _)
    (fun h ↦ ODE.globalSolution (wPlusField a δ₂ δ₃ ρ)
      (lipschitzWith_wPlusField h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
      (wStar a δ₂ ρ) ζ)
    (fun _ ↦ 0)
/-- Derivative component `p⁺(ζ) = (w⁺)'(ζ)` of the stable-manifold slow orbit on `M⁺`. -/
noncomputable def wPlusOrbitP (a δ₂ δ₃ ρ ζ : ℝ) : ℝ := deriv (wPlusOrbit a δ₂ δ₃ ρ) ζ
theorem wPlusOrbitP_apply (a δ₂ δ₃ ρ ζ : ℝ) :
    wPlusOrbitP a δ₂ δ₃ ρ ζ = deriv (wPlusOrbit a δ₂ δ₃ ρ) ζ := rfl
private lemma tendsto_exp_neg_sqrt_atTop {δ₃ : ℝ} (hδ₃ : 0 < δ₃) (C : ℝ) :
    Tendsto (fun ζ : ℝ ↦ C * Real.exp (-Real.sqrt δ₃ * ζ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using tendsto_const_nhds.mul
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr hδ₃))))

private lemma wPlusOrbit_eq_global {a δ₂ δ₃ ρ : ℝ} (h : SlowOrbitHyp a δ₂ δ₃ ρ) :
    wPlusOrbit a δ₂ δ₃ ρ = ODE.globalSolution (wPlusField a δ₂ δ₃ ρ)
      (lipschitzWith_wPlusField h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
      (wStar a δ₂ ρ) := by ext ζ; rw [wPlusOrbit, dite_eq_left_of_eq_true (eq_true h)]
private lemma hasDerivAt_wPlusOrbit_field {a δ₂ δ₃ ρ : ℝ} (h : SlowOrbitHyp a δ₂ δ₃ ρ) (ζ : ℝ) :
    HasDerivAt (wPlusOrbit a δ₂ δ₃ ρ) (wPlusField a δ₂ δ₃ ρ (wPlusOrbit a δ₂ δ₃ ρ ζ)) ζ := by
  rw [wPlusOrbit_eq_global h]; exact ODE.hasDerivAt_globalSolution _ _ _ ζ
private lemma hasDerivAt_wPlusOrbit {a δ₂ δ₃ ρ : ℝ} (h : SlowOrbitHyp a δ₂ δ₃ ρ) (ζ : ℝ) :
    HasDerivAt (wPlusOrbit a δ₂ δ₃ ρ) (wPlusOrbitP a δ₂ δ₃ ρ ζ) ζ := by
  have hW := hasDerivAt_wPlusOrbit_field h ζ; rw [wPlusOrbitP_apply, hW.deriv]; exact hW
private lemma wPlusOrbit_lt_vEquilPlus {a δ₂ δ₃ ρ : ℝ} (h : SlowOrbitHyp a δ₂ δ₃ ρ) (ζ : ℝ) :
    wPlusOrbit a δ₂ δ₃ ρ ζ < vEquilPlus a δ₂ ρ := by
  set F := wPlusField a δ₂ δ₃ ρ; set V := vEquilPlus a δ₂ ρ
  set hLip := lipschitzWith_wPlusField h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  have hvp := vEquilPlus_pos h.1 h.2.2.1
    (lt_trans h.2.2.2.2.1 (sharp_delta2_lt_fold_threshold h.1 h.2.1 h.2.2.1)).le
  have hconst_V : ODE.globalSolution F hLip V = fun _ ↦ V :=
    (ODE.eq_globalSolution F hLip (γ := fun _ ↦ V) fun t ↦ by
      have hFV : F V = 0 := by
        simp only [F, wPlusField, V, min_self, max_eq_right hvp.le, sub_self, zero_mul]
      simpa only [hFV] using hasDerivAt_const t V).symm
  have hw0 : wPlusOrbit a δ₂ δ₃ ρ 0 < V := by
    rw [wPlusOrbit_eq_global h, ODE.globalSolution_zero]
    exact (wStar_mem_Ioo h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1.le).2
  by_contra hge; push Not at hge
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 ζ
    (wPlusOrbit_eq_global h ▸ ODE.continuous_globalSolution_apply _ _ _) ⟨hw0.le, hge⟩
  have h0 : wPlusOrbit a δ₂ δ₃ ρ 0 = V := by
    rw [wPlusOrbit_eq_global h] at ht ⊢
    have hflow := ODE.globalSolution_add F hLip (wStar a δ₂ ρ) t (-t)
    rw [add_neg_cancel] at hflow; rw [hflow, ht, hconst_V]
  linarith
private lemma wPlusField_pos_of_lt {a δ₂ δ₃ ρ w : ℝ} (h : SlowOrbitHyp a δ₂ δ₃ ρ)
    (hw : w < vEquilPlus a δ₂ ρ) : 0 < wPlusField a δ₂ δ₃ ρ w := by
  have hvp := vEquilPlus_pos h.1 h.2.2.1
    (lt_trans h.2.2.2.2.1 (sharp_delta2_lt_fold_threshold h.1 h.2.1 h.2.2.1)).le
  have hz := max_lt hvp ((min_le_right (vEquilPlus a δ₂ ρ) w).trans_lt hw)
  have hQ := (wPlusQ_bounds h.toSharp (max 0 (min (vEquilPlus a δ₂ ρ) w))).1
  exact mul_pos (sub_pos.mpr hz) (Real.sqrt_pos.mpr (by nlinarith [h.2.2.2.2.2]))
private lemma wPlusOrbitP_eq_sqrt_potential {a δ₂ δ₃ ρ ζ : ℝ} (h : SlowOrbitHyp a δ₂ δ₃ ρ)
    (hmem : wPlusOrbit a δ₂ δ₃ ρ ζ ∈ Set.Ioo 0 (vEquilPlus a δ₂ ρ)) :
    wPlusOrbitP a δ₂ δ₃ ρ ζ =
      Real.sqrt (δ₃ * wPlusPotential a δ₂ ρ (wPlusOrbit a δ₂ δ₃ ρ ζ)) := by
  rw [wPlusOrbitP_apply, (hasDerivAt_wPlusOrbit_field h ζ).deriv, wPlusField,
    min_eq_right hmem.2.le, max_eq_right hmem.1.le,
    wPlusPotential_eq_sq_mul_wPlusQ h.toSharp hmem.2.le,
    show δ₃ * ((vEquilPlus a δ₂ ρ - wPlusOrbit a δ₂ δ₃ ρ ζ) ^ 2 *
      wPlusQ a δ₂ ρ (wPlusOrbit a δ₂ δ₃ ρ ζ)) = (vEquilPlus a δ₂ ρ - wPlusOrbit a δ₂ δ₃ ρ ζ) ^ 2 *
        (δ₃ * wPlusQ a δ₂ ρ (wPlusOrbit a δ₂ δ₃ ρ ζ)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hmem.2.le)]

section WPlusHyp
variable {a δ₂ δ₃ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
  (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃)
include ha ha1 hρ hδ₂0 hδ₂ hδ₃

theorem wPlusOrbit_zero : wPlusOrbit a δ₂ δ₃ ρ 0 = wStar a δ₂ ρ := by
  rw [wPlusOrbit_eq_global ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩, ODE.globalSolution_zero]
theorem strictMono_wPlusOrbit : StrictMono (wPlusOrbit a δ₂ δ₃ ρ) :=
  let h : SlowOrbitHyp a δ₂ δ₃ ρ := ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩
  strictMono_of_hasDerivAt_pos (hasDerivAt_wPlusOrbit_field h) fun ζ ↦
    wPlusField_pos_of_lt h (wPlusOrbit_lt_vEquilPlus h ζ)
theorem strictMonoOn_wPlusOrbit : StrictMonoOn (wPlusOrbit a δ₂ δ₃ ρ) (Set.Ici 0) :=
  (strictMono_wPlusOrbit ha ha1 hρ hδ₂0 hδ₂ hδ₃).strictMonoOn (Set.Ici 0)
theorem wPlusOrbit_mem_Ico {ζ : ℝ} (hζ : ζ ∈ Set.Ici 0) :
    wPlusOrbit a δ₂ δ₃ ρ ζ ∈ Set.Ico (wStar a δ₂ ρ) (vEquilPlus a δ₂ ρ) := by
  have hle := (strictMono_wPlusOrbit ha ha1 hρ hδ₂0 hδ₂ hδ₃).monotone hζ
  rw [wPlusOrbit_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃] at hle
  exact ⟨hle, wPlusOrbit_lt_vEquilPlus ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩ ζ⟩
theorem wPlusOrbitP_pos_of_nonneg {ζ : ℝ} (hζ : ζ ∈ Set.Ici 0) :
    0 < wPlusOrbitP a δ₂ δ₃ ρ ζ := by
  have h : SlowOrbitHyp a δ₂ δ₃ ρ := ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩
  rw [wPlusOrbitP_apply, (hasDerivAt_wPlusOrbit_field h ζ).deriv]
  exact wPlusField_pos_of_lt h (wPlusOrbit_mem_Ico ha ha1 hρ hδ₂0 hδ₂ hδ₃ hζ).2
theorem wPlusOrbitP_zero : wPlusOrbitP a δ₂ δ₃ ρ 0 = Real.sqrt δ₃ * wStar a δ₂ ρ := by
  have h : SlowOrbitHyp a δ₂ δ₃ ρ := ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩
  have hw_mem := wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le
  have h0_mem : wPlusOrbit a δ₂ δ₃ ρ 0 ∈ Set.Ioo 0 (vEquilPlus a δ₂ ρ) := by
    rwa [wPlusOrbit_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃]
  rw [wPlusOrbitP_eq_sqrt_potential h h0_mem, wPlusOrbit_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃]
  have hE0 := energyEPlus_wStar_eq_zero ha ha1 hρ hδ₂0 hδ₂.le hδ₃.le
  rw [energyEPlus_eq_sub_wPlusPotential] at hE0
  rw [show δ₃ * wPlusPotential a δ₂ ρ (wStar a δ₂ ρ) = (Real.sqrt δ₃ * wStar a δ₂ ρ) ^ 2 by
    linarith, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hw_mem.1.le)]

/-- `w⁺` solves `\eqref{eq:redM+}` on an open neighborhood `(-η, ∞)` of `[0, ∞)`, remaining in
`(0, V⁺)`. -/
theorem exists_neg_nhd_wPlusOrbit_satisfiesReducedMPlusOn :
    ∃ η : ℝ, 0 < η ∧ SatisfiesReducedMPlusOn a δ₂ δ₃ ρ (Set.Ioi (-η))
        (wPlusOrbit a δ₂ δ₃ ρ) (wPlusOrbitP a δ₂ δ₃ ρ) ∧
      ∀ ζ ∈ Set.Ioi (-η), wPlusOrbit a δ₂ δ₃ ρ ζ ∈ Set.Ioo 0 (vEquilPlus a δ₂ ρ) := by
  have h : SlowOrbitHyp a δ₂ δ₃ ρ := ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩
  have hw_mem := wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_wPlusOrbit_field h 0).continuousAt.eventually
      (Ioi_mem_nhds (by rw [wPlusOrbit_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃]; exact hw_mem.1)))
  have hnhd : ∀ ζ ∈ Set.Ioi (-(η₀ / 2)),
      wPlusOrbit a δ₂ δ₃ ρ ζ ∈ Set.Ioo 0 (vEquilPlus a δ₂ ρ) := fun ζ hζ ↦ by
    refine ⟨?_, wPlusOrbit_lt_vEquilPlus h ζ⟩
    rcases le_total ζ 0 with hle | hge
    · refine hball ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonpos hle]; linarith [Set.mem_Ioi.mp hζ]
    · exact lt_of_lt_of_le hw_mem.1 (wPlusOrbit_mem_Ico ha ha1 hρ hδ₂0 hδ₂ hδ₃ hge).1
  have hcΦ : Continuous (fun s ↦ 2 * (vPlusBranch a δ₂ ρ s - s)) :=
    continuous_const.mul ((continuous_vPlusBranch a δ₂ ρ).sub continuous_id)
  have hp_deriv : ∀ ζ ∈ Set.Ioi (-(η₀ / 2)), HasDerivAt (wPlusOrbitP a δ₂ δ₃ ρ)
      (δ₃ * (wPlusOrbit a δ₂ δ₃ ρ ζ - vPlusBranch a δ₂ ρ (wPlusOrbit a δ₂ δ₃ ρ ζ))) ζ := by
    intro ζ hζ
    have hevP : wPlusOrbitP a δ₂ δ₃ ρ =ᶠ[𝓝 ζ]
        fun t ↦ Real.sqrt (δ₃ * wPlusPotential a δ₂ ρ (wPlusOrbit a δ₂ δ₃ ρ t)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hζ] with t ht
      exact wPlusOrbitP_eq_sqrt_potential h (hnhd t ht)
    have hDΦ : HasDerivAt (fun t ↦ δ₃ * wPlusPotential a δ₂ ρ (wPlusOrbit a δ₂ δ₃ ρ t))
        (δ₃ * (-2 * (vPlusBranch a δ₂ ρ (wPlusOrbit a δ₂ δ₃ ρ ζ) - wPlusOrbit a δ₂ δ₃ ρ ζ) *
          wPlusOrbitP a δ₂ δ₃ ρ ζ)) ζ :=
      (((intervalIntegral.integral_hasDerivAt_left
          (hcΦ.intervalIntegrable (wPlusOrbit a δ₂ δ₃ ρ ζ) (vEquilPlus a δ₂ ρ))
          hcΦ.aestronglyMeasurable.stronglyMeasurableAtFilter hcΦ.continuousAt).comp ζ
        (hasDerivAt_wPlusOrbit h ζ)).const_mul δ₃).congr_deriv (by ring)
    have hp_pos : 0 < wPlusOrbitP a δ₂ δ₃ ρ ζ := by
      rw [wPlusOrbitP_apply, (hasDerivAt_wPlusOrbit_field h ζ).deriv]
      exact wPlusField_pos_of_lt h (hnhd ζ hζ).2
    have hsqrt_eq := (wPlusOrbitP_eq_sqrt_potential h (hnhd ζ hζ)).symm
    have harg_ne : δ₃ * wPlusPotential a δ₂ ρ (wPlusOrbit a δ₂ δ₃ ρ ζ) ≠ 0 := fun h0 ↦ by
      rw [h0, Real.sqrt_zero] at hsqrt_eq; linarith
    refine ((hDΦ.sqrt harg_ne).congr_of_eventuallyEq hevP).congr_deriv ?_
    rw [hsqrt_eq]; field_simp [hp_pos.ne']; ring
  exact ⟨η₀ / 2, half_pos hη₀, ⟨fun ζ _ ↦ (hasDerivAt_wPlusOrbit h
    ζ).differentiableAt.differentiableWithinAt, fun ζ hζ ↦ (hp_deriv ζ
    hζ).differentiableAt.differentiableWithinAt, fun ζ hζ ↦
    ⟨hasDerivAt_wPlusOrbit h ζ, hp_deriv ζ hζ⟩⟩, hnhd⟩

/-- `w⁺` solves `\eqref{eq:redM+}` on `[0, ∞)` with two-sided derivatives at `ζ ∈ [0, ∞)`. -/
theorem wPlusOrbit_satisfiesReducedMPlusOn : SatisfiesReducedMPlusOn a δ₂ δ₃ ρ (Set.Ici 0)
    (wPlusOrbit a δ₂ δ₃ ρ) (wPlusOrbitP a δ₂ δ₃ ρ) := by
  obtain ⟨η, hη, ⟨hwd, hpd, hODE⟩, _⟩ :=
    exists_neg_nhd_wPlusOrbit_satisfiesReducedMPlusOn ha ha1 hρ hδ₂0 hδ₂ hδ₃
  have hsub : Set.Ici (0 : ℝ) ⊆ Set.Ioi (-η) := fun ζ hζ ↦ lt_of_lt_of_le (neg_lt_zero.mpr hη) hζ
  exact ⟨hwd.mono hsub, hpd.mono hsub, fun ζ hζ ↦ hODE ζ (hsub hζ)⟩
theorem energyEPlus_wPlusOrbit_eq_zero {ζ : ℝ} (hζ : ζ ∈ Set.Ici 0) :
    energyEPlus a δ₂ δ₃ ρ (wPlusOrbit a δ₂ δ₃ ρ ζ) (wPlusOrbitP a δ₂ δ₃ ρ ζ) = 0 := by
  have hconst := energyEPlus_const_on_reducedMPlus (convex_Ici 0)
    (wPlusOrbit_satisfiesReducedMPlusOn ha ha1 hρ hδ₂0 hδ₂ hδ₃) hζ self_mem_Ici
  rw [hconst, wPlusOrbit_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃, wPlusOrbitP_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃]
  exact energyEPlus_wStar_eq_zero ha ha1 hρ hδ₂0 hδ₂.le hδ₃.le
private lemma sqrt_mul_vEquilPlus_sub_le_wPlusOrbitP {ζ : ℝ} (hζ : ζ ∈ Set.Ici 0) :
    Real.sqrt δ₃ * (vEquilPlus a δ₂ ρ - wPlusOrbit a δ₂ δ₃ ρ ζ) ≤ wPlusOrbitP a δ₂ δ₃ ρ ζ := by
  have h : SlowOrbitHyp a δ₂ δ₃ ρ := ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩
  have hmem := wPlusOrbit_mem_Ico ha ha1 hρ hδ₂0 hδ₂ hδ₃ hζ
  have hw_mem := wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le
  rw [wPlusOrbitP_apply, (hasDerivAt_wPlusOrbit_field h ζ).deriv, wPlusField,
    min_eq_right hmem.2.le, max_eq_right (lt_of_lt_of_le hw_mem.1 hmem.1).le,
    mul_comm (Real.sqrt δ₃)]
  have hQ := (wPlusQ_bounds h.toSharp (wPlusOrbit a δ₂ δ₃ ρ ζ)).1
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (sub_nonneg.mpr hmem.2.le)
theorem vEquilPlus_sub_wPlusOrbit_le_exp {ζ : ℝ} (hζ : ζ ∈ Set.Ici 0) :
    vEquilPlus a δ₂ ρ - wPlusOrbit a δ₂ δ₃ ρ ζ ≤
      (vEquilPlus a δ₂ ρ - wStar a δ₂ ρ) * Real.exp (-Real.sqrt δ₃ * ζ) := by
  have h : SlowOrbitHyp a δ₂ δ₃ ρ := ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩
  have hcW : Continuous (wPlusOrbit a δ₂ δ₃ ρ) :=
    wPlusOrbit_eq_global h ▸ ODE.continuous_globalSolution_apply _ _ _
  have hle0 := antitoneOn_of_hasDerivWithinAt_nonpos
    (f := fun t ↦ Real.exp (Real.sqrt δ₃ * t) * (vEquilPlus a δ₂ ρ - wPlusOrbit a δ₂ δ₃ ρ t))
    (convex_Ici 0)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.sub hcW)).continuousOn
    (fun t _ ↦ ((((hasDerivAt_id t).const_mul (Real.sqrt δ₃)).exp.mul
      ((hasDerivAt_wPlusOrbit h t).const_sub (vEquilPlus a δ₂ ρ))).congr_deriv
      (by simp only [id_eq]; ring : Real.exp (Real.sqrt δ₃ * id t) * (Real.sqrt δ₃ * 1) *
        (vEquilPlus a δ₂ ρ - wPlusOrbit a δ₂ δ₃ ρ t) +
        Real.exp (Real.sqrt δ₃ * id t) * -wPlusOrbitP a δ₂ δ₃ ρ t =
        Real.exp (Real.sqrt δ₃ * t) *
        (Real.sqrt δ₃ * (vEquilPlus a δ₂ ρ - wPlusOrbit a δ₂ δ₃ ρ t) -
          wPlusOrbitP a δ₂ δ₃ ρ t))).hasDerivWithinAt)
    (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr
      (sqrt_mul_vEquilPlus_sub_le_wPlusOrbitP ha ha1 hρ hδ₂0 hδ₂ hδ₃
        (by rw [interior_Ici] at ht; exact ht.le)))) self_mem_Ici hζ hζ
  dsimp only at hle0
  rw [mul_zero, Real.exp_zero, one_mul, wPlusOrbit_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃] at hle0
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)
theorem wPlusOrbitP_le_exp : ∃ C : ℝ, 0 < C ∧
    ∀ ζ ∈ Set.Ici 0, wPlusOrbitP a δ₂ δ₃ ρ ζ ≤ C * Real.exp (-Real.sqrt δ₃ * ζ) := by
  have h : SlowOrbitHyp a δ₂ δ₃ ρ := ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩
  set B := 1 + 2 * δ₂ / (ρ * Real.sqrt (layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ)))
  have hw_mem := wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le
  set C := Real.sqrt (δ₃ * B) * (vEquilPlus a δ₂ ρ - wStar a δ₂ ρ)
  refine ⟨C, mul_pos (Real.sqrt_pos.mpr (by positivity)) (sub_pos.mpr hw_mem.2), fun ζ hζ ↦ ?_⟩
  have hmem := wPlusOrbit_mem_Ico ha ha1 hρ hδ₂0 hδ₂ hδ₃ hζ
  rw [wPlusOrbitP_apply, (hasDerivAt_wPlusOrbit_field h ζ).deriv, wPlusField,
    min_eq_right hmem.2.le, max_eq_right (lt_of_lt_of_le hw_mem.1 hmem.1).le]
  have hsq_le := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (wPlusQ_bounds h.toSharp (wPlusOrbit a δ₂ δ₃ ρ ζ)).2 hδ₃.le)
  calc (vEquilPlus a δ₂ ρ - wPlusOrbit a δ₂ δ₃ ρ ζ) *
        Real.sqrt (δ₃ * wPlusQ a δ₂ ρ (wPlusOrbit a δ₂ δ₃ ρ ζ))
      ≤ ((vEquilPlus a δ₂ ρ - wStar a δ₂ ρ) * Real.exp (-Real.sqrt δ₃ * ζ)) *
          Real.sqrt (δ₃ * B) := mul_le_mul
        (vEquilPlus_sub_wPlusOrbit_le_exp ha ha1 hρ hδ₂0 hδ₂ hδ₃ hζ) hsq_le (Real.sqrt_nonneg _)
        (mul_nonneg (sub_nonneg.mpr hw_mem.2.le) (Real.exp_pos _).le)
    _ = C * Real.exp (-Real.sqrt δ₃ * ζ) := by simp only [C]; ring
theorem tendsto_wPlusOrbit_atTop :
    Tendsto (wPlusOrbit a δ₂ δ₃ ρ) atTop (𝓝 (vEquilPlus a δ₂ ρ)) := by
  have h : SlowOrbitHyp a δ₂ δ₃ ρ := ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩
  have hdiff : Tendsto (fun ζ ↦ vEquilPlus a δ₂ ρ - wPlusOrbit a δ₂ δ₃ ρ ζ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_exp_neg_sqrt_atTop hδ₃ (vEquilPlus a δ₂ ρ - wStar a δ₂ ρ))
      (Eventually.mono (Ici_mem_atTop 0) fun ζ _ ↦
        sub_nonneg.mpr (wPlusOrbit_lt_vEquilPlus h ζ).le)
      (Eventually.mono (Ici_mem_atTop 0) fun ζ hζ ↦
        vEquilPlus_sub_wPlusOrbit_le_exp ha ha1 hρ hδ₂0 hδ₂ hδ₃ hζ)
  rw [show wPlusOrbit a δ₂ δ₃ ρ =
      fun ζ ↦ vEquilPlus a δ₂ ρ - (vEquilPlus a δ₂ ρ - wPlusOrbit a δ₂ δ₃ ρ ζ) by ext; ring]
  simpa only [sub_zero] using (tendsto_const_nhds (x := vEquilPlus a δ₂ ρ)).sub hdiff
theorem tendsto_wPlusOrbitP_atTop : Tendsto (wPlusOrbitP a δ₂ δ₃ ρ) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := wPlusOrbitP_le_exp ha ha1 hρ hδ₂0 hδ₂ hδ₃
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_sqrt_atTop hδ₃ C)
    (Eventually.mono (Ici_mem_atTop 0) fun ζ hζ ↦
      (wPlusOrbitP_pos_of_nonneg ha ha1 hρ hδ₂0 hδ₂ hδ₃ hζ).le)
    (Eventually.mono (Ici_mem_atTop 0) fun ζ hζ ↦ hC ζ hζ)
private lemma continuous_wPlusOrbitP : Continuous (wPlusOrbitP a δ₂ δ₃ ρ) := by
  have h : SlowOrbitHyp a δ₂ δ₃ ρ := ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩
  rw [show wPlusOrbitP a δ₂ δ₃ ρ = fun ζ ↦ wPlusField a δ₂ δ₃ ρ (wPlusOrbit a δ₂ δ₃ ρ ζ) from
    funext fun ζ ↦ by rw [wPlusOrbitP_apply, (hasDerivAt_wPlusOrbit_field h ζ).deriv]]
  exact (lipschitzWith_wPlusField ha ha1 hρ hδ₂0 hδ₂ hδ₃).continuous.comp
    (wPlusOrbit_eq_global h ▸ ODE.continuous_globalSolution_apply _ _ _)
theorem integrableOn_wPlusOrbitP : IntegrableOn (wPlusOrbitP a δ₂ δ₃ ρ) (Set.Ioi 0) := by
  obtain ⟨C, _, hC⟩ := wPlusOrbitP_le_exp ha ha1 hρ hδ₂0 hδ₂ hδ₃
  refine ((TauCeti.integrableOn_exp_mul_Ioi_iff.mpr
    (neg_lt_zero.mpr (Real.sqrt_pos.mpr hδ₃))).const_mul C).mono'
    (continuous_wPlusOrbitP ha ha1 hρ hδ₂0 hδ₂ hδ₃).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
  rw [Real.norm_of_nonneg (wPlusOrbitP_pos_of_nonneg ha ha1 hρ hδ₂0 hδ₂ hδ₃ hζ.le).le]
  exact hC ζ hζ.le
theorem integral_wPlusOrbitP_eq :
    ∫ ζ in Set.Ioi 0, wPlusOrbitP a δ₂ δ₃ ρ ζ = vEquilPlus a δ₂ ρ - wStar a δ₂ ρ := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun ζ _ ↦ hasDerivAt_wPlusOrbit ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩ ζ)
    (integrableOn_wPlusOrbitP ha ha1 hρ hδ₂0 hδ₂ hδ₃)
    (tendsto_wPlusOrbit_atTop ha ha1 hρ hδ₂0 hδ₂ hδ₃),
    wPlusOrbit_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃]
theorem integrableOn_wPlusOrbitP_sq :
    IntegrableOn (fun ζ ↦ wPlusOrbitP a δ₂ δ₃ ρ ζ ^ 2) (Set.Ioi 0) := by
  obtain ⟨C, _, hC⟩ := wPlusOrbitP_le_exp ha ha1 hρ hδ₂0 hδ₂ hδ₃
  refine ((TauCeti.integrableOn_exp_mul_Ioi_iff.mpr
    (neg_lt_zero.mpr (mul_pos two_pos (Real.sqrt_pos.mpr hδ₃)))).const_mul (C ^ 2)).mono'
    ((continuous_wPlusOrbitP ha ha1 hρ hδ₂0 hδ₂ hδ₃).pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (wPlusOrbitP_pos_of_nonneg ha ha1 hρ hδ₂0 hδ₂ hδ₃ hζ.le).le
    (hC ζ hζ.le) 2).trans_eq ?_
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
theorem integral_wPlusOrbitP_sq_pos : 0 < ∫ ζ in Set.Ioi 0, wPlusOrbitP a δ₂ δ₃ ρ ζ ^ 2 := by
  set c := Real.sqrt δ₃ * (vEquilPlus a δ₂ ρ - wPlusOrbit a δ₂ δ₃ ρ 1)
  have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr hδ₃)
    (sub_pos.mpr (wPlusOrbit_lt_vEquilPlus ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩ 1))
  have hint_sq := integrableOn_wPlusOrbitP_sq ha ha1 hρ hδ₂0 hδ₂ hδ₃
  have h1 : ∫ _ in Set.Ioc (0 : ℝ) 1, c ^ 2 ≤
      ∫ ζ in Set.Ioc (0 : ℝ) 1, wPlusOrbitP a δ₂ δ₃ ρ ζ ^ 2 :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint_sq.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun ζ hζ ↦
      pow_le_pow_left₀ hc.le (le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
        ((strictMono_wPlusOrbit ha ha1 hρ hδ₂0 hδ₂ hδ₃).monotone hζ.2) _) (Real.sqrt_nonneg _))
        (sqrt_mul_vEquilPlus_sub_le_wPlusOrbitP ha ha1 hρ hδ₂0 hδ₂ hδ₃ hζ.1.le)) 2
  have h2 : ∫ ζ in Set.Ioc (0 : ℝ) 1, wPlusOrbitP a δ₂ δ₃ ρ ζ ^ 2 ≤
      ∫ ζ in Set.Ioi (0 : ℝ), wPlusOrbitP a δ₂ δ₃ ρ ζ ^ 2 :=
    setIntegral_mono_set hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      Ioc_subset_Ioi_self.eventuallySubset
  simp only [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, one_smul] at h1
  linarith [sq_pos_of_pos hc]
end WPlusHyp
end WPlusOrbit

/-! ### 5. Section 2.3: Singular Heteroclinic Orbits, Trichotomy, and Gap Width -/
section SingularHeteroclinicOrbits

/-- Benign parameter regime: `δ₁ V⁺ < 1` (equivalent to `IsBenignParams`). -/
noncomputable def IsBenignRegime (a δ₁ δ₂ ρ : ℝ) : Prop := IsBenignParams a δ₁ δ₂ ρ
theorem isBenignRegime_iff (a δ₁ δ₂ ρ : ℝ) :
    IsBenignRegime a δ₁ δ₂ ρ ↔ δ₁ * vEquilPlus a δ₂ ρ < 1 := Iff.rfl
theorem isBenignRegime_iff_isBenignParams (a δ₁ δ₂ ρ : ℝ) :
    IsBenignRegime a δ₁ δ₂ ρ ↔ IsBenignParams a δ₁ δ₂ ρ := Iff.rfl
/-- Malignant no-gap parameter regime: `1 < δ₁ V⁺` and `δ₁ w_* < 1`. -/
noncomputable def IsMalignantNoGapRegime (a δ₁ δ₂ ρ : ℝ) : Prop :=
  1 < δ₁ * vEquilPlus a δ₂ ρ ∧ δ₁ * wStar a δ₂ ρ < 1
theorem isMalignantNoGapRegime_iff (a δ₁ δ₂ ρ : ℝ) : IsMalignantNoGapRegime a δ₁ δ₂ ρ ↔
    1 < δ₁ * vEquilPlus a δ₂ ρ ∧ δ₁ * wStar a δ₂ ρ < 1 := Iff.rfl
/-- Critical crossover parameter regime: `1 < δ₁ V⁺` and `δ₁ w_* = 1`. -/
noncomputable def IsMalignantCrossoverRegime (a δ₁ δ₂ ρ : ℝ) : Prop :=
  1 < δ₁ * vEquilPlus a δ₂ ρ ∧ δ₁ * wStar a δ₂ ρ = 1
theorem isMalignantCrossoverRegime_iff (a δ₁ δ₂ ρ : ℝ) : IsMalignantCrossoverRegime a δ₁ δ₂ ρ ↔
    1 < δ₁ * vEquilPlus a δ₂ ρ ∧ δ₁ * wStar a δ₂ ρ = 1 := Iff.rfl
/-- Malignant acellular-gap parameter regime: `1 < δ₁ V⁺` and `1 < δ₁ w_*`. -/
noncomputable def IsMalignantGapRegime (a δ₁ δ₂ ρ : ℝ) : Prop :=
  1 < δ₁ * vEquilPlus a δ₂ ρ ∧ 1 < δ₁ * wStar a δ₂ ρ
theorem isMalignantGapRegime_iff (a δ₁ δ₂ ρ : ℝ) : IsMalignantGapRegime a δ₁ δ₂ ρ ↔
    1 < δ₁ * vEquilPlus a δ₂ ρ ∧ 1 < δ₁ * wStar a δ₂ ρ := Iff.rfl

/-- In the benign regime (`δ₁ V⁺ < 1`), `w_* < V⁺` guarantees `δ₁ w_* < 1`. -/
theorem delta1_mul_wStar_lt_one_of_benign {a δ₁ δ₂ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hρ : 0 < ρ) (hδ₁ : 0 ≤ δ₁) (hδ₂0 : 0 ≤ δ₂)
    (hδ₂ : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hben : IsBenignParams a δ₁ δ₂ ρ) :
    δ₁ * wStar a δ₂ ρ < 1 := by
  have hw_mem := wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂
  rw [isBenignParams_iff] at hben; linarith [mul_le_mul_of_nonneg_left hw_mem.2.le hδ₁]
theorem malignant_regime_trichotomy {a δ₁ δ₂ ρ : ℝ} (hmal : IsMalignantParams a δ₁ δ₂ ρ) :
    IsMalignantNoGapRegime a δ₁ δ₂ ρ ∨ IsMalignantCrossoverRegime a δ₁ δ₂ ρ ∨
      IsMalignantGapRegime a δ₁ δ₂ ρ := by
  rw [isMalignantParams_iff] at hmal
  rcases lt_trichotomy (δ₁ * wStar a δ₂ ρ) 1 with hlt | heq | hgt
  exacts [Or.inl ⟨hmal, hlt⟩, Or.inr (Or.inl ⟨hmal, heq⟩), Or.inr (Or.inr ⟨hmal, hgt⟩)]

/-- Boundary characterization between malignant no-gap, crossover, and gap regimes via the sign of
`wStarLHS a δ₂ ρ δ₁⁻¹`. -/
theorem crossover_iff_wStarLHS_inv {a δ₁ δ₂ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₁ : 0 < δ₁) (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a))) :
    (δ₁ * wStar a δ₂ ρ = 1 ↔ wStarLHS a δ₂ ρ δ₁⁻¹ = 0) ∧
      (δ₁ * wStar a δ₂ ρ < 1 ↔ 0 < wStarLHS a δ₂ ρ δ₁⁻¹) ∧
      (1 < δ₁ * wStar a δ₂ ρ ↔ wStarLHS a δ₂ ρ δ₁⁻¹ < 0) := by
  have hmono := strictMono_wStarLHS (a := a) (by linarith) δ₂ ρ
  have hw0 := wStarLHS_wStar ha ha1 hρ hδ₂0 hδ₂
  have hLt : δ₁ * wStar a δ₂ ρ < 1 ↔ wStar a δ₂ ρ < δ₁⁻¹ := by
    rw [← one_div, lt_div_iff₀ hδ₁, mul_comm]
  have hGt : 1 < δ₁ * wStar a δ₂ ρ ↔ δ₁⁻¹ < wStar a δ₂ ρ := by
    rw [← one_div, div_lt_iff₀ hδ₁, mul_comm]
  refine ⟨⟨fun h ↦ by rw [← eq_inv_of_mul_eq_one_right h, hw0], fun h ↦ by
      rw [hmono.injective (hw0.trans h.symm), mul_inv_cancel₀ hδ₁.ne']⟩,
    hLt.trans (by rw [← hw0]; exact hmono.lt_iff_lt.symm),
    hGt.trans (by rw [← hw0]; exact hmono.lt_iff_lt.symm)⟩

/-- Singular-limit acellular gap width `(1 / √δ₃) log(δ₁ w_*)`. -/
noncomputable def acellularGapWidth (a δ₁ δ₂ δ₃ ρ : ℝ) : ℝ :=
  (1 / Real.sqrt δ₃) * Real.log (δ₁ * wStar a δ₂ ρ)
@[simp, grind =] theorem acellularGapWidth_apply (a δ₁ δ₂ δ₃ ρ : ℝ) :
    acellularGapWidth a δ₁ δ₂ δ₃ ρ = (1 / Real.sqrt δ₃) * Real.log (δ₁ * wStar a δ₂ ρ) := rfl
theorem acellularGapWidth_pos {a δ₁ δ₂ δ₃ ρ : ℝ} (hδ₃ : 0 < δ₃)
    (hgap : 1 < δ₁ * wStar a δ₂ ρ) : 0 < acellularGapWidth a δ₁ δ₂ δ₃ ρ := by
  have hsq := Real.sqrt_pos.mpr hδ₃; have hlog := Real.log_pos hgap
  rw [acellularGapWidth_apply]; positivity
theorem strictMonoOn_acellularGapWidth_delta1 {a δ₂ δ₃ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hρ : 0 < ρ) (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃) :
    StrictMonoOn (fun d₁ ↦ acellularGapWidth a d₁ δ₂ δ₃ ρ) (Set.Ioi (wStar a δ₂ ρ)⁻¹) := by
  have hw_pos := (wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂).1; have hsq := Real.sqrt_pos.mpr hδ₃
  intro d₁ hd₁ d₂ _ hlt; simp only [acellularGapWidth_apply]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (mul_pos (lt_trans (inv_pos.mpr hw_pos) hd₁)
    hw_pos) (mul_lt_mul_of_pos_right hlt hw_pos)) (one_div_pos.mpr hsq)

/-- Crossing time `ζc = -acellularGapWidth` along `w⁻(ζ) = slowOrbitZero w_* δ₃ ζ`. -/
theorem slowOrbitZero_crossing_time {a δ₁ δ₂ δ₃ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₁ : 0 < δ₁) (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃)
    (hgap : 1 < δ₁ * wStar a δ₂ ρ) :
    let ζc := -acellularGapWidth a δ₁ δ₂ δ₃ ρ
    ζc < 0 ∧ 0 - ζc = acellularGapWidth a δ₁ δ₂ δ₃ ρ ∧
      slowOrbitZero (wStar a δ₂ ρ) δ₃ ζc = δ₁⁻¹ ∧
      (∀ ζ ∈ Set.Icc ζc 0, slowOrbitZero (wStar a δ₂ ρ) δ₃ ζ ∈ Set.Icc δ₁⁻¹ (wStar a δ₂ ρ)) ∧
      (∀ ζ ∈ Set.Ioc ζc 0, δ₁⁻¹ < slowOrbitZero (wStar a δ₂ ρ) δ₃ ζ) := by
  have hw_pos := (wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂).1
  have hsq_ne := (Real.sqrt_pos.mpr hδ₃).ne'; set ζc := -acellularGapWidth a δ₁ δ₂ δ₃ ρ
  have hcross : slowOrbitZero (wStar a δ₂ ρ) δ₃ ζc = δ₁⁻¹ := by
    rw [slowOrbitZero_apply, show Real.sqrt δ₃ * ζc = -Real.log (δ₁ * wStar a δ₂ ρ) by
        simp only [ζc, acellularGapWidth_apply]; field_simp [hsq_ne],
      Real.exp_neg, Real.exp_log (mul_pos hδ₁ hw_pos)]
    field_simp [hδ₁.ne', hw_pos.ne']
  have hmono := strictMono_slowOrbitZero (w₀ := wStar a δ₂ ρ) hδ₃ hw_pos
  exact ⟨neg_lt_zero.mpr (acellularGapWidth_pos hδ₃ hgap),
    by simp only [ζc, sub_neg_eq_add, zero_add], hcross,
    fun ζ hζ ↦ ⟨by rw [← hcross]; exact hmono.monotone hζ.1,
      by have hle := hmono.monotone hζ.2; rwa [slowOrbitZero_zero] at hle⟩,
    fun ζ hζ ↦ by rw [← hcross]; exact hmono hζ.1⟩

/-- Integrating `dw / (√δ₃ w)` along `\eqref{eq:redM0}` from `δ₁⁻¹` to `w_*` yields
`acellularGapWidth`. -/
theorem integral_inv_sqrt_mul_eq_acellularGapWidth {a δ₁ δ₂ δ₃ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hρ : 0 < ρ) (hδ₁ : 0 < δ₁) (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a)))
    (hδ₃ : 0 < δ₃) (hgap : 1 < δ₁ * wStar a δ₂ ρ) :
    ∫ w in δ₁⁻¹..wStar a δ₂ ρ, (Real.sqrt δ₃ * w)⁻¹ = acellularGapWidth a δ₁ δ₂ δ₃ ρ := by
  have hw_pos := (wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂).1; have hinv_pos := inv_pos.mpr hδ₁
  have hinv_lt : δ₁⁻¹ < wStar a δ₂ ρ := by rw [← one_div, div_lt_iff₀ hδ₁, mul_comm]; exact hgap
  have hsq_ne := (Real.sqrt_pos.mpr hδ₃).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ (1 / Real.sqrt δ₃) * Real.log x)
      (fun w hw ↦ by
        rw [uIcc_of_le hinv_lt.le] at hw; have hw_ne := (lt_of_lt_of_le hinv_pos hw.1).ne'
        exact ((Real.hasDerivAt_log hw_ne).const_mul (1 / Real.sqrt δ₃)).congr_deriv
          (by field_simp [hsq_ne, hw_ne]))
      (ContinuousOn.intervalIntegrable <| by
        rw [uIcc_of_le hinv_lt.le]
        exact (continuousOn_const.mul continuousOn_id).inv₀ fun w hw ↦
          mul_ne_zero hsq_ne (lt_of_lt_of_le hinv_pos hw.1).ne'),
    acellularGapWidth_apply, ← mul_sub, ← Real.log_div hw_pos.ne' hinv_pos.ne',
    div_inv_eq_mul, mul_comm (wStar a δ₂ ρ) δ₁]

private lemma tendsto_prod5 {α : Type*} {l : Filter α} {f₁ f₂ f₃ f₄ f₅ : α → ℝ}
    {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : Tendsto f₁ l (𝓝 a₁)) (h₂ : Tendsto f₂ l (𝓝 a₂))
    (h₃ : Tendsto f₃ l (𝓝 a₃)) (h₄ : Tendsto f₄ l (𝓝 a₄)) (h₅ : Tendsto f₅ l (𝓝 a₅)) :
    Tendsto (fun x ↦ (f₁ x, f₂ x, f₃ x, f₄ x, f₅ x)) l (𝓝 (a₁, a₂, a₃, a₄, a₅)) := by
  simp only [nhds_prod_eq]; exact h₁.prodMk (h₂.prodMk (h₃.prodMk (h₄.prodMk h₅)))
private lemma tendsto_slowOrbitZero_fastEqP2 {w₀ δ₁ δ₃ : ℝ} (hδ₃ : 0 < δ₃) :
    Tendsto (fun ζ ↦ (1 - δ₁ * slowOrbitZero w₀ δ₃ ζ, (0 : ℝ), (0 : ℝ),
      slowOrbitZero w₀ δ₃ ζ, slowOrbitZeroP w₀ δ₃ ζ)) atBot (𝓝 fastEqP2) :=
  have hm := tendsto_slowOrbitZero_atBot (w₀ := w₀) hδ₃
  tendsto_prod5 (by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := δ₁)).mul hm)) tendsto_const_nhds tendsto_const_nhds hm
    (tendsto_slowOrbitZeroP_atBot hδ₃)
private lemma tendsto_wPlusOrbit_vPlusBranch {a δ₂ δ₃ ρ : ℝ} (h : SlowOrbitHyp a δ₂ δ₃ ρ) :
    Tendsto (fun ζ ↦ vPlusBranch a δ₂ ρ (wPlusOrbit a δ₂ δ₃ ρ ζ))
      atTop (𝓝 (vEquilPlus a δ₂ ρ)) := by
  have hveq := (vPlusBranch_vEquilPlus_eq_iff h.1 h.2.2.1 h.2.2.2.1
    (lt_trans h.2.2.2.2.1 (sharp_delta2_lt_fold_threshold h.1 h.2.1 h.2.2.1)).le).mpr
    h.2.2.2.2.1.le
  have hc : Tendsto (vPlusBranch a δ₂ ρ) (𝓝 (vEquilPlus a δ₂ ρ))
      (𝓝 (vPlusBranch a δ₂ ρ (vEquilPlus a δ₂ ρ))) := (continuous_vPlusBranch a δ₂ ρ).continuousAt
  rw [hveq] at hc
  exact hc.comp (tendsto_wPlusOrbit_atTop h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)

private lemma singular_m1_prefix {a κ δ₁ δ₂ δ₃ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hκ : 0 < κ) (hδ₁ : 0 ≤ δ₁) (hρ : 0 < ρ) (hδ₂0 : 0 ≤ δ₂)
    (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃) (hw_lt : δ₁ * wStar a δ₂ ρ < 1) :
    let wM := slowOrbitZero (wStar a δ₂ ρ) δ₃; let pM := slowOrbitZeroP (wStar a δ₂ ρ) δ₃
    let wP := wPlusOrbit a δ₂ δ₃ ρ; let pP := wPlusOrbitP a δ₂ δ₃ ρ
    let wS := wStar a δ₂ ρ; let D₁ := κ + δ₁ * wS; let cS := fastFrontSpeed a δ₂ ρ D₁ wS
    let vF := fastFrontProfile a δ₂ ρ D₁ wS; let qF := fastFrontQ a δ₂ ρ D₁ wS
    (∀ ζ ∈ Set.Iic 0,
      InM1Zero δ₁ (1 - δ₁ * wM ζ, 0, 0, wM ζ, pM ζ) ∧ wM ζ ∈ Set.Ioc 0 wS ∧ δ₁ * wM ζ < 1) ∧
    Tendsto (fun ζ ↦ (1 - δ₁ * wM ζ, 0, 0, wM ζ, pM ζ)) atBot (𝓝 fastEqP2) ∧
    SatisfiesLayerODE a κ δ₁ δ₂ ρ cS wS (fun _ ↦ 1 - δ₁ * wS) vF qF ∧
    Tendsto (fun ξ ↦ (1 - δ₁ * wS, vF ξ, qF ξ, wS, Real.sqrt δ₃ * wS))
      atBot (𝓝 (1 - δ₁ * wM 0, 0, 0, wM 0, pM 0)) ∧
    Tendsto (fun ξ ↦ (1 - δ₁ * wS, vF ξ, qF ξ, wS, Real.sqrt δ₃ * wS))
      atTop (𝓝 (1 - δ₁ * wP 0, vPlusBranch a δ₂ ρ (wP 0),
        -cS * vPlusBranch a δ₂ ρ (wP 0), wP 0, pP 0)) := by
  have hw_mem := wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le
  have hD₁ : 0 < κ + δ₁ * wStar a δ₂ ρ := add_pos_of_pos_of_nonneg hκ (mul_nonneg hδ₁ hw_mem.1.le)
  have hdisc := (layerDisc_pos_of_le_vEquilPlus ha ha1 hρ hδ₂0 hδ₂ hw_mem.2.le).le
  have hvp : 0 < vPlusBranch a δ₂ ρ (wStar a δ₂ ρ) := vPlusBranch_pos (by linarith)
  refine ⟨fun ζ hζ ↦ ?_, tendsto_slowOrbitZero_fastEqP2 hδ₃,
    fastFront1_satisfiesLayerODE hρ hD₁ hdisc, ?_, ?_⟩
  · have hm := slowOrbitZero_mem_Ioc hδ₃ hw_mem.1 hζ
    exact ⟨by simp, hm, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm.2 hδ₁) hw_lt⟩
  · rw [slowOrbitZero_zero, slowOrbitZeroP_zero]
    exact tendsto_prod5 tendsto_const_nhds (tendsto_fastFrontProfile_atBot hρ hD₁ hvp)
      (tendsto_fastFrontQ_atBot hρ hD₁ hvp) tendsto_const_nhds tendsto_const_nhds
  · rw [wPlusOrbit_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃, wPlusOrbitP_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃]
    exact tendsto_prod5 tendsto_const_nhds (tendsto_fastFrontProfile_atTop hρ hD₁ hvp)
      (tendsto_fastFrontQ_atTop hρ hD₁ hvp) tendsto_const_nhds tendsto_const_nhds

/-- Singular heteroclinic concatenation in the **benign** regime (`δ₁ V⁺ < 1`). -/
theorem singular_benign_concatenation {a κ δ₁ δ₂ δ₃ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hκ : 0 < κ) (hδ₁ : 0 ≤ δ₁) (hρ : 0 < ρ) (hδ₂0 : 0 ≤ δ₂)
    (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃)
    (hben : IsBenignRegime a δ₁ δ₂ ρ) :
    let wM := slowOrbitZero (wStar a δ₂ ρ) δ₃; let pM := slowOrbitZeroP (wStar a δ₂ ρ) δ₃
    let wP := wPlusOrbit a δ₂ δ₃ ρ; let pP := wPlusOrbitP a δ₂ δ₃ ρ
    let wS := wStar a δ₂ ρ; let D₁ := κ + δ₁ * wS; let cS := fastFrontSpeed a δ₂ ρ D₁ wS
    let vF := fastFrontProfile a δ₂ ρ D₁ wS; let qF := fastFrontQ a δ₂ ρ D₁ wS
    SatisfiesReducedM0 δ₃ wM pM ∧ (∀ ζ ∈ Set.Iic 0,
        InM1Zero δ₁ (1 - δ₁ * wM ζ, 0, 0, wM ζ, pM ζ) ∧ wM ζ ∈ Set.Ioc 0 wS ∧ δ₁ * wM ζ < 1) ∧
      Tendsto (fun ζ ↦ (1 - δ₁ * wM ζ, 0, 0, wM ζ, pM ζ)) atBot (𝓝 fastEqP2) ∧
      SatisfiesLayerODE a κ δ₁ δ₂ ρ cS wS (fun _ ↦ 1 - δ₁ * wS) vF qF ∧ δ₁ * wS < 1 ∧
      Tendsto (fun ξ ↦ (1 - δ₁ * wS, vF ξ, qF ξ, wS, Real.sqrt δ₃ * wS))
        atBot (𝓝 (1 - δ₁ * wM 0, 0, 0, wM 0, pM 0)) ∧
      Tendsto (fun ξ ↦ (1 - δ₁ * wS, vF ξ, qF ξ, wS, Real.sqrt δ₃ * wS))
        atTop (𝓝 (1 - δ₁ * wP 0, vPlusBranch a δ₂ ρ (wP 0),
          -cS * vPlusBranch a δ₂ ρ (wP 0), wP 0, pP 0)) ∧
      SatisfiesReducedMPlusOn a δ₂ δ₃ ρ (Set.Ici 0) wP pP ∧
      (∀ ζ ∈ Set.Ici 0, InM1Plus a δ₁ δ₂ ρ cS (1 - δ₁ * wP ζ,
        vPlusBranch a δ₂ ρ (wP ζ), -cS * vPlusBranch a δ₂ ρ (wP ζ), wP ζ, pP ζ) ∧
        wP ζ ∈ Set.Ico wS (vEquilPlus a δ₂ ρ) ∧ δ₁ * wP ζ < 1) ∧
      Tendsto (fun ζ ↦ (1 - δ₁ * wP ζ, vPlusBranch a δ₂ ρ (wP ζ),
        -cS * vPlusBranch a δ₂ ρ (wP ζ), wP ζ, pP ζ)) atTop (𝓝 (fastEqP3Plus a δ₁ δ₂ ρ cS)) := by
  have hw_ben := delta1_mul_wStar_lt_one_of_benign ha ha1 hρ hδ₁ hδ₂0 hδ₂.le hben
  obtain ⟨h1, h2, h3, h4, h5⟩ := singular_m1_prefix ha ha1 hκ hδ₁ hρ hδ₂0 hδ₂ hδ₃ hw_ben
  have hwP := tendsto_wPlusOrbit_atTop ha ha1 hρ hδ₂0 hδ₂ hδ₃
  have hvP := tendsto_wPlusOrbit_vPlusBranch ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩
  refine ⟨slowOrbitZero_satisfiesReducedM0 hδ₃.le, h1, h2, h3, hw_ben, h4, h5,
    wPlusOrbit_satisfiesReducedMPlusOn ha ha1 hρ hδ₂0 hδ₂ hδ₃, fun ζ hζ ↦ ?_,
    tendsto_prod5 (tendsto_const_nhds.sub (tendsto_const_nhds.mul hwP)) hvP
      (tendsto_const_nhds.mul hvP) hwP (tendsto_wPlusOrbitP_atTop ha ha1 hρ hδ₂0 hδ₂ hδ₃)⟩
  have hm := wPlusOrbit_mem_Ico ha ha1 hρ hδ₂0 hδ₂ hδ₃ hζ; rw [isBenignRegime_iff] at hben
  exact ⟨by simp, hm, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm.2.le hδ₁) hben⟩

/-- Singular heteroclinic concatenation in the **malignant no-gap** regime
(`1 < δ₁ V⁺` and `δ₁ w_* < 1`). -/
theorem singular_malignant_nogap_concatenation {a κ δ₁ δ₂ δ₃ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hκ : 0 < κ) (hδ₁ : 0 < δ₁) (hρ : 0 < ρ) (hδ₂0 : 0 ≤ δ₂)
    (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃)
    (hmn : IsMalignantNoGapRegime a δ₁ δ₂ ρ) :
    let wM := slowOrbitZero (wStar a δ₂ ρ) δ₃; let pM := slowOrbitZeroP (wStar a δ₂ ρ) δ₃
    let wP := wPlusOrbit a δ₂ δ₃ ρ; let pP := wPlusOrbitP a δ₂ δ₃ ρ
    let wS := wStar a δ₂ ρ; let D₁ := κ + δ₁ * wS; let cS := fastFrontSpeed a δ₂ ρ D₁ wS
    let vF := fastFrontProfile a δ₂ ρ D₁ wS; let qF := fastFrontQ a δ₂ ρ D₁ wS
    SatisfiesReducedM0 δ₃ wM pM ∧ (∀ ζ ∈ Set.Iic 0,
        InM1Zero δ₁ (1 - δ₁ * wM ζ, 0, 0, wM ζ, pM ζ) ∧ wM ζ ∈ Set.Ioc 0 wS ∧ δ₁ * wM ζ < 1) ∧
      Tendsto (fun ζ ↦ (1 - δ₁ * wM ζ, 0, 0, wM ζ, pM ζ)) atBot (𝓝 fastEqP2) ∧
      SatisfiesLayerODE a κ δ₁ δ₂ ρ cS wS (fun _ ↦ 1 - δ₁ * wS) vF qF ∧ δ₁ * wS < 1 ∧
      Tendsto (fun ξ ↦ (1 - δ₁ * wS, vF ξ, qF ξ, wS, Real.sqrt δ₃ * wS))
        atBot (𝓝 (1 - δ₁ * wM 0, 0, 0, wM 0, pM 0)) ∧
      Tendsto (fun ξ ↦ (1 - δ₁ * wS, vF ξ, qF ξ, wS, Real.sqrt δ₃ * wS))
        atTop (𝓝 (1 - δ₁ * wP 0, vPlusBranch a δ₂ ρ (wP 0),
          -cS * vPlusBranch a δ₂ ρ (wP 0), wP 0, pP 0)) ∧
      SatisfiesReducedMPlusOn a δ₂ δ₃ ρ (Set.Ici 0) wP pP ∧
      (∃ ζc ∈ Set.Ioi (0 : ℝ), wP ζc = δ₁⁻¹ ∧ (∀ ζ ∈ Set.Icc 0 ζc, InM1Plus a δ₁ δ₂ ρ cS
          (1 - δ₁ * wP ζ, vPlusBranch a δ₂ ρ (wP ζ), -cS * vPlusBranch a δ₂ ρ (wP ζ), wP ζ, pP ζ)
          ∧ wP ζ ∈ Set.Icc wS δ₁⁻¹) ∧
        (∀ ζ ∈ Set.Ici ζc, InM0Plus a δ₂ ρ cS (0, vPlusBranch a δ₂ ρ (wP ζ),
          -cS * vPlusBranch a δ₂ ρ (wP ζ), wP ζ, pP ζ) ∧
          wP ζ ∈ Set.Ico δ₁⁻¹ (vEquilPlus a δ₂ ρ))) ∧
      Tendsto (fun ζ ↦ (0, vPlusBranch a δ₂ ρ (wP ζ), -cS * vPlusBranch a δ₂ ρ (wP ζ),
        wP ζ, pP ζ)) atTop (𝓝 (fastEqP4Plus a δ₂ ρ cS)) := by
  have h : SlowOrbitHyp a δ₂ δ₃ ρ := ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩
  obtain ⟨hmal, hnogap⟩ := hmn
  obtain ⟨h1, h2, h3, h4, h5⟩ := singular_m1_prefix ha ha1 hκ hδ₁.le hρ hδ₂0 hδ₂ hδ₃ hnogap
  have hinv_gt : wStar a δ₂ ρ < δ₁⁻¹ := by rw [← one_div, lt_div_iff₀ hδ₁, mul_comm]; exact hnogap
  have hinv_lt : δ₁⁻¹ < vEquilPlus a δ₂ ρ := by
    rw [← one_div, div_lt_iff₀ hδ₁, mul_comm]; exact hmal
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp
    ((tendsto_wPlusOrbit_atTop ha ha1 hρ hδ₂0 hδ₂ hδ₃).eventually (Ioi_mem_nhds hinv_lt))
  have h0_val : wPlusOrbit a δ₂ δ₃ ρ 0 < δ₁⁻¹ := by rwa [wPlusOrbit_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃]
  obtain ⟨ζc, hζc_Icc, hζc_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ max b 1)
    (wPlusOrbit_eq_global h ▸ ODE.continuous_globalSolution_apply _ _ _).continuousOn
    ⟨h0_val.le, (hb (max b 1) (le_max_left _ _)).le⟩
  have hmono := strictMono_wPlusOrbit ha ha1 hρ hδ₂0 hδ₂ hδ₃
  have hvP := tendsto_wPlusOrbit_vPlusBranch h
  refine ⟨slowOrbitZero_satisfiesReducedM0 hδ₃.le, h1, h2, h3, hnogap, h4, h5,
    wPlusOrbit_satisfiesReducedMPlusOn ha ha1 hρ hδ₂0 hδ₂ hδ₃, ?_,
    tendsto_prod5 tendsto_const_nhds hvP (tendsto_const_nhds.mul hvP)
      (tendsto_wPlusOrbit_atTop ha ha1 hρ hδ₂0 hδ₂ hδ₃)
      (tendsto_wPlusOrbitP_atTop ha ha1 hρ hδ₂0 hδ₂ hδ₃)⟩
  refine ⟨ζc, lt_of_le_of_ne hζc_Icc.1 (by rintro rfl; linarith), hζc_eq,
    fun ζ hζ ↦ ⟨by simp, ?_, by rw [← hζc_eq]; exact hmono.monotone hζ.2⟩,
    fun ζ hζ ↦ ⟨by simp, by rw [← hζc_eq]; exact hmono.monotone hζ,
      wPlusOrbit_lt_vEquilPlus h ζ⟩⟩
  have hle := hmono.monotone hζ.1; rwa [wPlusOrbit_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃] at hle

/-- Singular heteroclinic concatenation in the **malignant acellular-gap** regime
(`1 < δ₁ V⁺` and `1 < δ₁ w_*`). -/
theorem singular_malignant_gap_concatenation {a κ δ₁ δ₂ δ₃ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hκ : 0 < κ) (hδ₁ : 0 < δ₁) (hρ : 0 < ρ) (hδ₂0 : 0 ≤ δ₂)
    (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃)
    (hmg : IsMalignantGapRegime a δ₁ δ₂ ρ) :
    let wM := slowOrbitZero (wStar a δ₂ ρ) δ₃; let pM := slowOrbitZeroP (wStar a δ₂ ρ) δ₃
    let wP := wPlusOrbit a δ₂ δ₃ ρ; let pP := wPlusOrbitP a δ₂ δ₃ ρ
    let wS := wStar a δ₂ ρ; let D₀ := 1 + κ; let cS := fastFrontSpeed a δ₂ ρ D₀ wS
    let vF := fastFrontProfile a δ₂ ρ D₀ wS; let qF := fastFrontQ a δ₂ ρ D₀ wS
    let ζc := -acellularGapWidth a δ₁ δ₂ δ₃ ρ
    SatisfiesReducedM0 δ₃ wM pM ∧ ζc < 0 ∧ wM ζc = δ₁⁻¹ ∧
      0 - ζc = acellularGapWidth a δ₁ δ₂ δ₃ ρ ∧ (∀ ζ ∈ Set.Iic ζc,
        InM1Zero δ₁ (1 - δ₁ * wM ζ, 0, 0, wM ζ, pM ζ) ∧ wM ζ ∈ Set.Ioc 0 δ₁⁻¹) ∧
      Tendsto (fun ζ ↦ (1 - δ₁ * wM ζ, 0, 0, wM ζ, pM ζ)) atBot (𝓝 fastEqP2) ∧
      (∀ ζ ∈ Set.Icc ζc 0, InM0Zero (0, 0, 0, wM ζ, pM ζ) ∧ wM ζ ∈ Set.Icc δ₁⁻¹ wS) ∧
      SatisfiesLayerODE a κ δ₁ δ₂ ρ cS wS (fun _ ↦ 0) vF qF ∧ 1 < δ₁ * wS ∧
      Tendsto (fun ξ ↦ ((0 : ℝ), vF ξ, qF ξ, wS, Real.sqrt δ₃ * wS))
        atBot (𝓝 ((0 : ℝ), 0, 0, wM 0, pM 0)) ∧
      Tendsto (fun ξ ↦ ((0 : ℝ), vF ξ, qF ξ, wS, Real.sqrt δ₃ * wS))
        atTop (𝓝 ((0 : ℝ), vPlusBranch a δ₂ ρ (wP 0), -cS * vPlusBranch a δ₂ ρ (wP 0),
          wP 0, pP 0)) ∧
      SatisfiesReducedMPlusOn a δ₂ δ₃ ρ (Set.Ici 0) wP pP ∧
      (∀ ζ ∈ Set.Ici 0, InM0Plus a δ₂ ρ cS (0, vPlusBranch a δ₂ ρ (wP ζ),
        -cS * vPlusBranch a δ₂ ρ (wP ζ), wP ζ, pP ζ) ∧ wP ζ ∈ Set.Ico wS (vEquilPlus a δ₂ ρ)) ∧
      Tendsto (fun ζ ↦ (0, vPlusBranch a δ₂ ρ (wP ζ), -cS * vPlusBranch a δ₂ ρ (wP ζ),
        wP ζ, pP ζ)) atTop (𝓝 (fastEqP4Plus a δ₂ ρ cS)) := by
  have hw_mem := wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le; have hD₀ : 0 < 1 + κ := by linarith
  have hdisc := (layerDisc_pos_of_le_vEquilPlus ha ha1 hρ hδ₂0 hδ₂ hw_mem.2.le).le
  have hvp : 0 < vPlusBranch a δ₂ ρ (wStar a δ₂ ρ) := vPlusBranch_pos (by linarith)
  have hvP := tendsto_wPlusOrbit_vPlusBranch ⟨ha, ha1, hρ, hδ₂0, hδ₂, hδ₃⟩
  obtain ⟨hζc_neg, hdur, hcross, hIcc_gap, _⟩ :=
    slowOrbitZero_crossing_time ha ha1 hρ hδ₁ hδ₂0 hδ₂.le hδ₃ hmg.2
  refine ⟨slowOrbitZero_satisfiesReducedM0 hδ₃.le, hζc_neg, hcross, hdur,
    fun ζ hζ ↦ ⟨by simp, mul_pos hw_mem.1 (Real.exp_pos _),
      by rw [← hcross]; exact (strictMono_slowOrbitZero hδ₃ hw_mem.1).monotone hζ⟩,
    tendsto_slowOrbitZero_fastEqP2 hδ₃, fun ζ hζ ↦ ⟨by simp, hIcc_gap ζ hζ⟩,
    fastFront0_satisfiesLayerODE hρ hD₀ hdisc, hmg.2, ?_, ?_,
    wPlusOrbit_satisfiesReducedMPlusOn ha ha1 hρ hδ₂0 hδ₂ hδ₃,
    fun ζ hζ ↦ ⟨by simp, wPlusOrbit_mem_Ico ha ha1 hρ hδ₂0 hδ₂ hδ₃ hζ⟩,
    tendsto_prod5 tendsto_const_nhds hvP (tendsto_const_nhds.mul hvP)
      (tendsto_wPlusOrbit_atTop ha ha1 hρ hδ₂0 hδ₂ hδ₃)
      (tendsto_wPlusOrbitP_atTop ha ha1 hρ hδ₂0 hδ₂ hδ₃)⟩
  · rw [slowOrbitZero_zero, slowOrbitZeroP_zero]
    exact tendsto_prod5 tendsto_const_nhds (tendsto_fastFrontProfile_atBot hρ hD₀ hvp)
      (tendsto_fastFrontQ_atBot hρ hD₀ hvp) tendsto_const_nhds tendsto_const_nhds
  · rw [wPlusOrbit_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃, wPlusOrbitP_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃]
    exact tendsto_prod5 tendsto_const_nhds (tendsto_fastFrontProfile_atTop hρ hD₀ hvp)
      (tendsto_fastFrontQ_atTop hρ hD₀ hvp) tendsto_const_nhds tendsto_const_nhds
end SingularHeteroclinicOrbits

/-! ### 6. Joint Intended-Domain Non-Vacuity Witnesses -/
section NonVacuity

/-- Concrete parameter witnesses establishing joint satisfiability of all four singular regimes
together with their slow orbits and gap widths at `(a, ρ, κ, δ₃) = (1/4, 1, 1/10, 70)`. -/
theorem regime_nonvacuity_witnesses :
    (IsBenignRegime (1 / 4) (1 / 2) (1 / 10) 1 ∧
      (0 : ℝ) < ∫ ζ in Set.Ioi 0, wPlusOrbitP (1 / 4) (1 / 10) 70 1 ζ ^ 2) ∧
    (IsMalignantNoGapRegime (1 / 4) (3 / 2) 0 1 ∧
      (0 : ℝ) < ∫ ζ in Set.Ioi 0, wPlusOrbitP (1 / 4) 0 70 1 ζ ^ 2) ∧
    IsMalignantCrossoverRegime (1 / 4) 2 0 1 ∧ (IsMalignantGapRegime (1 / 4) 5 (1 / 10) 1 ∧
      0 < acellularGapWidth (1 / 4) 5 (1 / 10) 70 1 ∧
      (0 : ℝ) < ∫ ζ in Set.Ioi 0, wPlusOrbitP (1 / 4) (1 / 10) 70 1 ζ ^ 2) := by
  have hsqrt4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hthr10 : (1 / 10 : ℝ) < 1 * (1 - Real.sqrt (1 / 4)) ^ 2 := by rw [hsqrt4]; norm_num
  have hsharp10 : (1 / 10 : ℝ) < 1 * (1 - 1 / 4) ^ 2 / (2 * (1 + 1 / 4)) := by norm_num
  have hvp_le := vEquilPlus_le_one (by norm_num) (by norm_num) one_pos (by norm_num) hthr10.le
  have hs : (9 / 20 : ℝ) < Real.sqrt (steadyDisc (1 / 4) (1 / 10) 1) :=
    Real.lt_sqrt_of_sq_lt (by simp only [steadyDisc_apply]; norm_num)
  have hvp_gt : (4 / 5 : ℝ) < vEquilPlus (1 / 4) (1 / 10) 1 := by
    simp only [vEquilPlus_apply]; linarith
  have hw_ge10 :=
    wStar_ge_half_vEquilPlus (by norm_num) (by norm_num) one_pos (by norm_num) hsharp10.le
  have hvp0 := vEquilPlus_zero_acid (a := 1 / 4) (ρ := 1) (by norm_num) one_pos
  have hw0 := wStar_eq_half_zero_acid (a := 1 / 4) (ρ := 1) (by norm_num) (by norm_num) one_pos
  have hint10 := integral_wPlusOrbitP_sq_pos (δ₃ := 70) (by norm_num) (by norm_num) one_pos
    (by norm_num) hsharp10 (by norm_num)
  have hint0 := integral_wPlusOrbitP_sq_pos (a := 1 / 4) (δ₂ := 0) (δ₃ := 70) (ρ := 1)
    (by norm_num) (by norm_num) one_pos le_rfl (by norm_num) (by norm_num)
  have hgap : IsMalignantGapRegime (1 / 4) 5 (1 / 10) 1 := by
    rw [isMalignantGapRegime_iff]; constructor <;> linarith
  exact ⟨⟨by rw [isBenignRegime_iff]; linarith, hint10⟩,
    ⟨by rw [isMalignantNoGapRegime_iff, hvp0, hw0]; constructor <;> norm_num, hint0⟩,
    by rw [isMalignantCrossoverRegime_iff, hvp0, hw0]; constructor <;> norm_num,
    ⟨hgap, acellularGapWidth_pos (by norm_num) hgap.2, hint10⟩⟩
end NonVacuity

end
end Papers.arxiv_2408_16172
