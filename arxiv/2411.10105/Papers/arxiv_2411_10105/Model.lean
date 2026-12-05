module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somnath Roy, Mattia Coccolo, Miguel A. F.
   Sanjuán, "Parametric Autoresonance with Time-Delayed Control", arXiv:2411.10105 (v1),
   https://arxiv.org/abs/2411.10105v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ConstantDelay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parametric Autoresonant Oscillator with Time-Delayed Control: Physical and Dimensionless Models

This module formalizes the physical and dimensionless delayed differential equations governing a
chirped parametric Duffing–Ueda oscillator with constant negative time-delayed feedback:

1. **Physical equation**:
   `x''(t) + γ * x'(t) + ω₀² * (1 + h * cos(2 * ω * t - μ * t²)) * x(t) - α * x(t)³ +`
   `k * x(t - βbar) = 0`,
   formalized both directly via `HasDerivAt` (`IsPhysicalAutoresonantSol`) and in first-order
   phase space `ℝ × ℝ` via `ODE.IsGlobalConstantDelaySol` (`physicalDelayField`), together with
   step-Lipschitz regularity and method-of-steps well-posedness in the linear Mathieu-delay regime
   (`α = 0`).
2. **Dimensionless rescaling**:
   under `τ = ω * t` (`ω ≠ 0`), `Γ = γ / ω`, `Λ = α / ω²`, `g = k / ω²`, `β = ω * βbar`, and
   `ζ = μ / ω²`, we prove the exact bidirectional equivalence between physical solutions `x(t)` and
   dimensionless solutions `y(τ) = x(τ / ω)` (`isDimensionlessAutoresonantSol_rescale_iff` and
   `isPhysicalAutoresonantSol_unscale_iff`).

## Main declarations

* `chirpPhase`, `chirpPhase_def`, `chirpPhase_apply`, `hasDerivAt_chirpPhase`.
* `IsPhysicalAutoresonantSol`, `isPhysicalAutoresonantSol_def`, `isPhysicalAutoresonantSol_iff`.
* `physicalDelayField`, `physicalDelayField_def`, `physicalDelayField_apply`,
  `IsPhysicalAutoresonantSol.isGlobalConstantDelaySol`,
  `isPhysicalEq_on_Ioi_of_isGlobalConstantDelaySol`,
  `continuous_physicalDelayField`,
  `isStepLipschitzOn_physicalDelayField_of_alpha_zero`,
  `existsUnique_physicalDelaySol_of_alpha_zero`.
* `IsDimensionlessAutoresonantSol`, `isDimensionlessAutoresonantSol_def`,
  `isDimensionlessAutoresonantSol_iff`, `isDimensionlessAutoresonantSol_rescale_iff`,
  `isPhysicalAutoresonantSol_unscale_iff`.

## Source correspondence

- `SANJUAN_main_R1.tex`, Section II (`The model`):
  - Eq.: `IsPhysicalAutoresonantSol`, `physicalDelayField`,
    `IsPhysicalAutoresonantSol.isGlobalConstantDelaySol`,
    `isPhysicalEq_on_Ioi_of_isGlobalConstantDelaySol`.
  - Eq.: `IsDimensionlessAutoresonantSol`,
    `isDimensionlessAutoresonantSol_rescale_iff`, `isPhysicalAutoresonantSol_unscale_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_10105

open Filter Set Topology

/-! ### 1. Physical Parametric Autoresonant Oscillator with Time Delay -/

section PhysicalModel

/-- The chirped parametric excitation phase `ν(t) = 2 * ω * t - μ * t ^ 2`, satisfying
`ν'(t) = 2 * ω - 2 * μ * t`. -/
def chirpPhase (ω μ t : ℝ) : ℝ :=
  2 * ω * t - μ * t ^ 2

theorem chirpPhase_def (ω μ t : ℝ) :
    chirpPhase ω μ t = 2 * ω * t - μ * t ^ 2 := rfl

@[simp, grind =]
theorem chirpPhase_apply (ω μ t : ℝ) :
    chirpPhase ω μ t = 2 * ω * t - μ * t ^ 2 := rfl

/-- The instantaneous driving frequency satisfies
`d/dt (2 * ω * t - μ * t ^ 2) = 2 * ω - 2 * μ * t`. -/
theorem hasDerivAt_chirpPhase (ω μ t : ℝ) :
    HasDerivAt (chirpPhase ω μ) (2 * ω - 2 * μ * t) t := by
  unfold chirpPhase
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω * 1) t :=
    (hasDerivAt_id t).const_mul (2 * ω)
  have h2 : HasDerivAt (fun s : ℝ ↦ μ * s ^ 2) (μ * ((2 : ℕ) * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul μ
  convert h1.sub h2 using 1
  norm_num
  ring

/-- A function `x : ℝ → ℝ` solves the physical time-delayed parametric autoresonant equation
`x'' + γ * x' + ω₀ ^ 2 * (1 + h * cos(2 * ω * t - μ * t ^ 2)) * x - α * x ^ 3 + k * x(t - βbar) = 0`
on `ℝ`. -/
def IsPhysicalAutoresonantSol (γ ω₀ ω μ α h k βbar : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x (deriv x t) t ∧
      HasDerivAt (deriv x)
        (-γ * deriv x t - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * x t +
          α * x t ^ 3 - k * x (t - βbar)) t

theorem isPhysicalAutoresonantSol_def (γ ω₀ ω μ α h k βbar : ℝ) (x : ℝ → ℝ) :
    IsPhysicalAutoresonantSol γ ω₀ ω μ α h k βbar x =
      (∀ t : ℝ,
        HasDerivAt x (deriv x t) t ∧
          HasDerivAt (deriv x)
            (-γ * deriv x t - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * x t +
              α * x t ^ 3 - k * x (t - βbar)) t) := rfl

@[simp, grind =]
theorem isPhysicalAutoresonantSol_iff (γ ω₀ ω μ α h k βbar : ℝ) (x : ℝ → ℝ) :
    IsPhysicalAutoresonantSol γ ω₀ ω μ α h k βbar x ↔
      ∀ t : ℝ,
        HasDerivAt x (deriv x t) t ∧
          HasDerivAt (deriv x)
            (-γ * deriv x t - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * x t +
              α * x t ^ 3 - k * x (t - βbar)) t := Iff.rfl

/-- First-order phase-space vector field on `ℝ × ℝ` corresponding to the physical delayed
Duffing–Ueda equation, mapping `(t, (x, v), (x_del, v_del))` to
`(v, -γ * v - ω₀ ^ 2 * (1 + h * cos(2 * ω * t - μ * t ^ 2)) * x + α * x ^ 3 - k * x_del)`. -/
noncomputable def physicalDelayField (γ ω₀ ω μ α h k : ℝ) (t : ℝ) (u uDel : ℝ × ℝ) : ℝ × ℝ :=
  (u.2,
    -γ * u.2 - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * u.1 +
      α * u.1 ^ 3 - k * uDel.1)

theorem physicalDelayField_def (γ ω₀ ω μ α h k : ℝ) :
    physicalDelayField γ ω₀ ω μ α h k = fun t u uDel ↦
      (u.2,
        -γ * u.2 - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * u.1 +
          α * u.1 ^ 3 - k * uDel.1) := rfl

@[simp, grind =]
theorem physicalDelayField_apply (γ ω₀ ω μ α h k t : ℝ) (u uDel : ℝ × ℝ) :
    physicalDelayField γ ω₀ ω μ α h k t u uDel =
      (u.2,
        -γ * u.2 - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * u.1 +
          α * u.1 ^ 3 - k * uDel.1) := rfl

/-- Any global physical solution `x : ℝ → ℝ` induces a global constant-delay phase-space solution
`t ↦ (x t, deriv x t)` of `physicalDelayField` on `[-βbar, ∞)` for any initial history
agreeing with `t ↦ (x t, deriv x t)` on `[-βbar, 0]`. -/
theorem IsPhysicalAutoresonantSol.isGlobalConstantDelaySol
    {γ ω₀ ω μ α h k βbar : ℝ} {x : ℝ → ℝ}
    (hx : IsPhysicalAutoresonantSol γ ω₀ ω μ α h k βbar x)
    {hist : ℝ → ℝ × ℝ} (hhist : EqOn (fun t ↦ (x t, deriv x t)) hist (Icc (-βbar) 0)) :
    ODE.IsGlobalConstantDelaySol βbar (physicalDelayField γ ω₀ ω μ α h k) hist
      (fun t ↦ (x t, deriv x t)) := by
  rw [ODE.isGlobalConstantDelaySol_iff]
  refine ⟨hhist, ?_, ?_⟩
  · refine Continuous.continuousOn ?_
    have hcont1 : Continuous x :=
      Differentiable.continuous fun t ↦ (hx t).1.differentiableAt
    have hcont2 : Continuous (deriv x) :=
      Differentiable.continuous fun t ↦ (hx t).2.differentiableAt
    exact hcont1.prodMk hcont2
  · intro t _
    exact (hx t).1.prodMk (hx t).2

/-- Conversely, a global constant-delay phase-space trajectory `u : ℝ → ℝ × ℝ` of
`physicalDelayField` satisfies the second-order physical equation on `(0, ∞)` with velocity
`deriv (fun s ↦ (u s).1) t = (u t).2`. -/
theorem isPhysicalEq_on_Ioi_of_isGlobalConstantDelaySol
    {γ ω₀ ω μ α h k βbar : ℝ} {hist u : ℝ → ℝ × ℝ}
    (hu : ODE.IsGlobalConstantDelaySol βbar (physicalDelayField γ ω₀ ω μ α h k) hist u)
    {t : ℝ} (ht : t ∈ Ioi 0) :
    HasDerivAt (fun s ↦ (u s).1) (u t).2 t ∧
      HasDerivAt (fun s ↦ (u s).2)
        (-γ * (u t).2 - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * (u t).1 +
          α * (u t).1 ^ 3 - k * (u (t - βbar)).1) t := by
  have hd := hu.hasDerivAt ht
  rw [physicalDelayField_apply] at hd
  exact ⟨hd.fst, hd.snd⟩

/-- Continuity of `physicalDelayField` in `(t, u, uDel)`. -/
theorem continuous_physicalDelayField (γ ω₀ ω μ α h k : ℝ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦
      physicalDelayField γ ω₀ ω μ α h k p.1 p.2.1 p.2.2) := by
  unfold physicalDelayField chirpPhase
  fun_prop

private lemma norm_physicalDelayField_sub_le_of_alpha_zero
    (γ ω₀ ω μ h k t : ℝ) (v x y : ℝ × ℝ) :
    ‖physicalDelayField γ ω₀ ω μ 0 h k t x v - physicalDelayField γ ω₀ ω μ 0 h k t y v‖ ≤
      (1 + |γ| + ω₀ ^ 2 * (1 + |h|)) * ‖x - y‖ := by
  rw [physicalDelayField_apply, physicalDelayField_apply]
  have hcos : |Real.cos (chirpPhase ω μ t)| ≤ 1 := Real.abs_cos_le_one _
  have h1 : |x.2 - y.2| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le (x - y)
  have h2_fst : |x.1 - y.1| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (x - y)
  have hcoeff : |ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t))| ≤ ω₀ ^ 2 * (1 + |h|) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ω₀)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ω₀)
    calc
      |1 + h * Real.cos (chirpPhase ω μ t)| ≤ |1| + |h * Real.cos (chirpPhase ω μ t)| :=
        abs_add_le _ _
      _ = 1 + |h| * |Real.cos (chirpPhase ω μ t)| := by rw [abs_one, abs_mul]
      _ ≤ 1 + |h| * 1 := by gcongr
      _ = 1 + |h| := by rw [mul_one]
  have hdiff :
      (-γ * x.2 - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * x.1 + 0 * x.1 ^ 3 - k * v.1) -
      (-γ * y.2 - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * y.1 + 0 * y.1 ^ 3 - k * v.1) =
        -γ * (x.2 - y.2) - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * (x.1 - y.1) := by
    ring
  rw [Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · change |x.2 - y.2| ≤ (1 + |γ| + ω₀ ^ 2 * (1 + |h|)) * ‖x - y‖
    have hnonneg : 0 ≤ (|γ| + ω₀ ^ 2 * (1 + |h|)) * ‖x - y‖ := by positivity
    linarith
  · change |(-γ * x.2 - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * x.1 +
        0 * x.1 ^ 3 - k * v.1) -
      (-γ * y.2 - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * y.1 +
        0 * y.1 ^ 3 - k * v.1)| ≤ (1 + |γ| + ω₀ ^ 2 * (1 + |h|)) * ‖x - y‖
    rw [hdiff]
    calc
      |-γ * (x.2 - y.2) - ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * (x.1 - y.1)|
          ≤ |-γ * (x.2 - y.2)| +
            |ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t)) * (x.1 - y.1)| := abs_sub _ _
      _ = |γ| * |x.2 - y.2| + |ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ t))| * |x.1 - y.1| := by
        rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |γ| * ‖x - y‖ + (ω₀ ^ 2 * (1 + |h|)) * ‖x - y‖ := by
        gcongr
      _ ≤ (1 + |γ| + ω₀ ^ 2 * (1 + |h|)) * ‖x - y‖ := by
        have hnonneg : 0 ≤ ‖x - y‖ := norm_nonneg _
        linarith

/-- In the linear parametric Mathieu-delay regime (`α = 0`), `physicalDelayField` is globally
step-Lipschitz on any set `S : Set ℝ`, ensuring global existence and uniqueness of
constant-delay solutions via `ODE.existsUnique_isGlobalConstantDelaySol`. -/
theorem isStepLipschitzOn_physicalDelayField_of_alpha_zero
    (γ ω₀ ω μ h k : ℝ) (S : Set ℝ) :
    ODE.IsStepLipschitzOn (physicalDelayField γ ω₀ ω μ 0 h k) S :=
  ODE.isStepLipschitzOn_of_lipschitz
    (continuous_physicalDelayField γ ω₀ ω μ 0 h k).continuousOn
    (K := 1 + |γ| + ω₀ ^ 2 * (1 + |h|))
    fun t _ v x y ↦ norm_physicalDelayField_sub_le_of_alpha_zero γ ω₀ ω μ h k t v x y

/-- Global existence and uniqueness of constant-delay phase-space trajectories for the linear
parametric autoresonant model (`α = 0`, `βbar > 0`) for any continuous initial history. -/
theorem existsUnique_physicalDelaySol_of_alpha_zero
    {γ ω₀ ω μ h k βbar : ℝ} (hβ : 0 < βbar) {hist : ℝ → ℝ × ℝ}
    (hhist : ContinuousOn hist (Icc (-βbar) 0)) :
    ∃ u : ℝ → ℝ × ℝ,
      ODE.IsGlobalConstantDelaySol βbar (physicalDelayField γ ω₀ ω μ 0 h k) hist u ∧
        ∀ v : ℝ → ℝ × ℝ,
          ODE.IsGlobalConstantDelaySol βbar (physicalDelayField γ ω₀ ω μ 0 h k) hist v →
            EqOn v u (Ici (-βbar)) :=
  ODE.existsUnique_isGlobalConstantDelaySol hβ hhist
    (isStepLipschitzOn_physicalDelayField_of_alpha_zero γ ω₀ ω μ h k (Ici 0))

end PhysicalModel

/-! ### 2. Dimensionless Rescaling -/

section DimensionlessModel

/-- A function `y : ℝ → ℝ` solves the dimensionless delayed parametric autoresonant equation
`y''(τ) + Γ * y'(τ) + ratioSq * (1 + h * cos(2 * τ - ζ * τ ^ 2)) * y(τ) - Λ * y(τ) ^ 3 +`
`g * y(τ - β) = 0` on `ℝ`, where `ratioSq = ω₀ ^ 2 / ω ^ 2`. -/
def IsDimensionlessAutoresonantSol (Γ ratioSq Λ h g β ζ : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ τ : ℝ,
    HasDerivAt y (deriv y τ) τ ∧
      HasDerivAt (deriv y)
        (-Γ * deriv y τ - ratioSq * (1 + h * Real.cos (2 * τ - ζ * τ ^ 2)) * y τ +
          Λ * y τ ^ 3 - g * y (τ - β)) τ

theorem isDimensionlessAutoresonantSol_def (Γ ratioSq Λ h g β ζ : ℝ) (y : ℝ → ℝ) :
    IsDimensionlessAutoresonantSol Γ ratioSq Λ h g β ζ y =
      (∀ τ : ℝ,
        HasDerivAt y (deriv y τ) τ ∧
          HasDerivAt (deriv y)
            (-Γ * deriv y τ - ratioSq * (1 + h * Real.cos (2 * τ - ζ * τ ^ 2)) * y τ +
              Λ * y τ ^ 3 - g * y (τ - β)) τ) := rfl

@[simp, grind =]
theorem isDimensionlessAutoresonantSol_iff (Γ ratioSq Λ h g β ζ : ℝ) (y : ℝ → ℝ) :
    IsDimensionlessAutoresonantSol Γ ratioSq Λ h g β ζ y ↔
      ∀ τ : ℝ,
        HasDerivAt y (deriv y τ) τ ∧
          HasDerivAt (deriv y)
            (-Γ * deriv y τ - ratioSq * (1 + h * Real.cos (2 * τ - ζ * τ ^ 2)) * y τ +
              Λ * y τ ^ 3 - g * y (τ - β)) τ := Iff.rfl

private lemma hasDerivAt_rescale_fun {x : ℝ → ℝ} {ω τ : ℝ}
    (hx : HasDerivAt x (deriv x (τ / ω)) (τ / ω)) :
    HasDerivAt (fun s ↦ x (s / ω)) (deriv x (τ / ω) * ω⁻¹) τ := by
  have hs : HasDerivAt (fun s : ℝ ↦ s / ω) ω⁻¹ τ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const ω⁻¹
  exact hx.comp τ hs

private lemma deriv_rescale_eq {x : ℝ → ℝ} {ω τ : ℝ}
    (hx : HasDerivAt x (deriv x (τ / ω)) (τ / ω)) :
    deriv (fun s ↦ x (s / ω)) τ = deriv x (τ / ω) * ω⁻¹ :=
  (hasDerivAt_rescale_fun hx).deriv

/-- **Dimensionless rescaling equivalence**: for `ω ≠ 0`, `x : ℝ → ℝ` solves the physical delayed
autoresonant equation if and only if `y(τ) = x(τ / ω)` solves the dimensionless delayed
autoresonant equation with parameters `Γ = γ / ω`, `ratioSq = ω₀ ^ 2 / ω ^ 2`, `Λ = α / ω ^ 2`,
`g = k / ω ^ 2`, `β = ω * βbar`, and `ζ = μ / ω ^ 2`. -/
theorem isDimensionlessAutoresonantSol_rescale_iff
    {γ ω₀ ω μ α h k βbar : ℝ} (hω : ω ≠ 0) (x : ℝ → ℝ) :
    IsPhysicalAutoresonantSol γ ω₀ ω μ α h k βbar x ↔
      IsDimensionlessAutoresonantSol (γ / ω) (ω₀ ^ 2 / ω ^ 2) (α / ω ^ 2) h (k / ω ^ 2)
        (ω * βbar) (μ / ω ^ 2) (fun τ ↦ x (τ / ω)) := by
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  constructor
  · intro hx τ
    obtain ⟨hx1, hx2⟩ := hx (τ / ω)
    have hy1 : HasDerivAt (fun s ↦ x (s / ω)) (deriv (fun s ↦ x (s / ω)) τ) τ := by
      rw [deriv_rescale_eq hx1]
      exact hasDerivAt_rescale_fun hx1
    have hderiv_eq : deriv (fun s ↦ x (s / ω)) = fun s ↦ deriv x (s / ω) * ω⁻¹ := by
      ext s
      exact deriv_rescale_eq (hx (s / ω)).1
    have hcomp2 :
        HasDerivAt (fun s ↦ deriv x (s / ω) * ω⁻¹)
          ((-γ * deriv x (τ / ω) -
              ω₀ ^ 2 * (1 + h * Real.cos (chirpPhase ω μ (τ / ω))) * x (τ / ω) +
              α * x (τ / ω) ^ 3 - k * x (τ / ω - βbar)) * ω⁻¹ * ω⁻¹) τ := by
      have hs : HasDerivAt (fun s : ℝ ↦ s / ω) ω⁻¹ τ := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const ω⁻¹
      exact (hx2.comp τ hs).mul_const ω⁻¹
    refine ⟨hy1, ?_⟩
    rw [hderiv_eq]
    convert hcomp2 using 1
    have hphase : chirpPhase ω μ (τ / ω) = 2 * τ - μ / ω ^ 2 * τ ^ 2 := by
      unfold chirpPhase
      field_simp [hω, hω2]
    have hdel : τ / ω - βbar = (τ - ω * βbar) / ω := by
      field_simp [hω]
    rw [hphase, hdel]
    field_simp [hω, hω2]
  · intro hy t
    obtain ⟨hy1, hy2⟩ := hy (ω * t)
    have hdiv : ω * t / ω = t := mul_div_cancel_left₀ t hω
    have hs : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hx1_raw : HasDerivAt x (deriv (fun u ↦ x (u / ω)) (ω * t) * ω) t := by
      convert hy1.comp t hs using 1
      ext s
      exact (congrArg x (mul_div_cancel_left₀ s hω)).symm
    have hx1 : HasDerivAt x (deriv x t) t := by
      rwa [hx1_raw.deriv]
    have hderiv_eq : deriv x = fun s ↦ deriv (fun u ↦ x (u / ω)) (ω * s) * ω := by
      ext s
      have hs' : HasDerivAt (fun r : ℝ ↦ ω * r) ω s := by
        simpa using (hasDerivAt_id s).const_mul ω
      have h' : HasDerivAt x (deriv (fun u ↦ x (u / ω)) (ω * s) * ω) s := by
        convert (hy (ω * s)).1.comp s hs' using 1
        ext r
        exact (congrArg x (mul_div_cancel_left₀ r hω)).symm
      exact h'.deriv
    refine ⟨hx1, ?_⟩
    rw [hderiv_eq]
    have hcomp2 := (hy2.comp t hs).mul_const ω
    have hphase : chirpPhase ω μ t = 2 * (ω * t) - μ / ω ^ 2 * (ω * t) ^ 2 := by
      unfold chirpPhase
      field_simp [hω, hω2]
    have hdel : (ω * t - ω * βbar) / ω = t - βbar := by
      field_simp [hω]
    convert hcomp2 using 1
    · rfl
    · dsimp only
      rw [hdiv, hdel, ← hphase]
      field_simp [hω, hω2]

/-- Inverse rescaling equivalence: `y : ℝ → ℝ` solves the dimensionless delayed autoresonant
equation if and only if `x(t) = y(ω * t)` solves the physical delayed autoresonant equation. -/
theorem isPhysicalAutoresonantSol_unscale_iff
    {γ ω₀ ω μ α h k βbar : ℝ} (hω : ω ≠ 0) (y : ℝ → ℝ) :
    IsPhysicalAutoresonantSol γ ω₀ ω μ α h k βbar (fun t ↦ y (ω * t)) ↔
      IsDimensionlessAutoresonantSol (γ / ω) (ω₀ ^ 2 / ω ^ 2) (α / ω ^ 2) h (k / ω ^ 2)
        (ω * βbar) (μ / ω ^ 2) y := by
  rw [isDimensionlessAutoresonantSol_rescale_iff hω]
  have hfun : (fun τ ↦ y (ω * (τ / ω))) = y := by
    ext τ
    exact congrArg y (mul_div_cancel₀ τ hω)
  rw [hfun]

end DimensionlessModel

end Papers.arxiv_2411_10105
