module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coghi, "Current fluctuations of a
   self-interacting diffusion on a ring", arXiv:2406.15561 (v1),
   https://arxiv.org/abs/2406.15561v1, DOI: https://doi.org/10.1088/1751-8121/ad9788. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_15561.Defs
public import Papers.arxiv_2406_15561.FokkerPlanck

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2406_15561.PhaseDiagram

/-!
# First-Order Current Perturbation Theory Around Stationary Gibbs Densities

Formalization of the small-current perturbative expansion of the Euler–Lagrange equation around a
stationary self-consistent Gibbs density `ρ_inv = gibbsDensity c D π α₁ α₂`, under standard Lean
axioms.

## Main declarations

* Exact derivative and drift identities: `hasDerivAt_gibbsDensity_pi`, `deriv_gibbsDensity_pi`,
  `deriv_deriv_gibbsDensity_pi`, `effectiveDrift_pi_eq_trig`, `deriv_effectiveDrift_pi`,
  `effectiveDrift_gibbs_pi`, `deriv_effectiveDrift_gibbs_pi`.
* Linearized perturbation ODE and structural factorization: `pertOp`, `pertEqExact`,
  `pertEqPaper`, `actionResidual1`, `pertEqExact_sub_pertEqPaper`,
  `pertEqExact_eq_neg_two_mul_actionResidual1`, `hasDerivAt_eulerLagrangeResidual_zero`,
  `pertEqExact_smul`, `pertEqPaper_smul`.
* Homogeneous basis, Wronskian, variation of parameters, periodicity, Goldstone mode, and parity:
  `homogY0_solves_pertOp`, `homogY1_solves_pertOp`, `wronskian_homogY1_homogY0`,
  `pertSolution_solves_ode`, `pertSolution_solves_pertOp`, `c1Exact`,
  `pertSolution_periodic_bc_iff`, `existsUnique_c0tilde_zero_mean`,
  `goldstone_solves_pertEqExact`, `gibbsDensity_pi_even_of_alpha2_zero`,
  `pertSolution_odd_of_even_odd`.
* Source discrepancies: `erratum_asymptDrift_missing_two_c`,
  `erratum_firstOrderEL_factor_two`,
  `erratum_pertG_factor_two`, `erratum_particularRho1_limits`, `erratum_c1Constant_factor`.

## Source correspondence

* `SIDRing_JPAResub.tex` (`arXiv:2406.15561v1`), §3.2.4
  (`:594–705`) and §3.2.5 (`:716`, Fig. 2 `Perturbations.pdf`):
  - Exact relations: lines `:613–618`.
  - Linearized Euler–Lagrange equation: Eqs. (61), (77)–(78) (`:607`, `:644`, `:651`).
  - Homogeneous basis, Wronskian, particular & general solutions, boundary & mean constants:
    Eqs. (79)–(84) (`:661–694`).

## Formalization Notes

* Line `:615` omits the factor `2c` in `F_{ρ_inv}(θ) = -α₁ sin θ + α₂ cos θ`
  (`erratum_asymptDrift_missing_two_c`).
* Line `:607` omits the factor `2` in `(d/dω)|_{ω=0} (F_ρ²) = 2 F_{ρ₀} F_{ρ₁}`
  (`erratum_firstOrderEL_factor_two`), which propagates into the `2c/D` coefficient in `:651`
  (`pertG` vs. `pertGExact`, `erratum_pertG_factor_two`).
* Line `:677` fixes both integral upper limits to `2π` in `y_P` instead of `θ`, yielding a
  homogeneous solution (`erratum_particularRho1_limits`).
* Line `:692` retains a spurious `exp(-4c α₁ / D)` factor in `c₁` (`erratum_c1Constant_factor`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace Papers.arxiv_2406_15561

private lemma ci {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

private lemma hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun ω : ℝ ↦ a + ω * b) b x := by
  simpa using (hasDerivAt_const x a).fun_add ((hasDerivAt_id' x).mul_const b)

private lemma gibbsDensity_contDiff {n : WithTop ℕ∞} (c D φ α₁ α₂ : ℝ) :
    ContDiff ℝ n (gibbsDensity c D φ α₁ α₂) := by
  rw [gibbsDensity_def]
  have hcos : ContDiff ℝ n (fun θ : ℝ ↦ Real.cos (θ - φ)) :=
    Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)
  have hsin : ContDiff ℝ n (fun θ : ℝ ↦ Real.sin (θ - φ)) :=
    Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)
  exact (Real.contDiff_exp.comp
    (contDiff_const.mul ((hcos.mul contDiff_const).add (hsin.mul contDiff_const)))).div_const _

private lemma selfConsistent_witness_one_one :
    ∃ r ∈ Ioo (0 : ℝ) 1,
      alpha1 (gibbsDensity 1 1 π r 0) = r ∧ alpha2 (gibbsDensity 1 1 π r 0) = 0 := by
  have hk : (2 : ℝ) < 4 := by norm_num
  refine ⟨orderParam 4, orderParam_mem_Ioo hk, ?_⟩
  have hspec : orderParam 4 = Real.besselIRatio 0 (4 * 1 * orderParam 4 / 1) := by
    rw [show (4 * 1 * orderParam 4 / 1 : ℝ) = 4 * orderParam 4 by ring]
    exact orderParam_spec hk
  have hsc := selfConsistency_phi_pi_iff.mpr hspec 0
  simpa only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero] using hsc

private lemma periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T)
    (hdiff : Differentiable ℝ f) : Function.Periodic (deriv f) T := fun θ ↦ by
  have hc : (fun t ↦ f (t + T)) = f := funext hper
  have hd : HasDerivAt (fun t ↦ f (t + T)) (deriv f (θ + T)) θ := by
    have h1 := ((hdiff (θ + T)).hasDerivAt).comp θ ((hasDerivAt_id' θ).add_const T)
    simpa only [Function.comp_def, id_eq, mul_one] using h1
  rw [hc] at hd
  exact hd.deriv.symm

/-! ### Exact derivative relations and the `:615` drift erratum -/

/-- Exact first derivative of `gibbsDensity c D π α₁ α₂` at `θ`. -/
theorem hasDerivAt_gibbsDensity_pi (c D α₁ α₂ θ : ℝ) :
    HasDerivAt (gibbsDensity c D π α₁ α₂)
      (gibbsDensity c D π α₁ α₂ θ * (4 * c / D) * (α₂ * Real.cos θ - α₁ * Real.sin θ)) θ := by
  refine (hasDerivAt_gibbsDensity c D π α₁ α₂ θ).congr_deriv ?_
  rw [Real.sin_sub_pi, Real.cos_sub_pi]
  ring

/-- First derivative `deriv (gibbsDensity c D π α₁ α₂) θ`. -/
theorem deriv_gibbsDensity_pi (c D α₁ α₂ θ : ℝ) :
    deriv (gibbsDensity c D π α₁ α₂) θ =
      gibbsDensity c D π α₁ α₂ θ * (4 * c / D) * (α₂ * Real.cos θ - α₁ * Real.sin θ) :=
  (hasDerivAt_gibbsDensity_pi c D α₁ α₂ θ).deriv

/-- Second derivative `deriv (deriv (gibbsDensity c D π α₁ α₂)) θ`. -/
theorem deriv_deriv_gibbsDensity_pi (c D α₁ α₂ θ : ℝ) :
    deriv (deriv (gibbsDensity c D π α₁ α₂)) θ =
      gibbsDensity c D π α₁ α₂ θ * (16 * c ^ 2 / D ^ 2) *
          (α₂ * Real.cos θ - α₁ * Real.sin θ) ^ 2 +
        gibbsDensity c D π α₁ α₂ θ * (4 * c / D) * (-α₂ * Real.sin θ - α₁ * Real.cos θ) := by
  have hfun : deriv (gibbsDensity c D π α₁ α₂) =
      fun t ↦ gibbsDensity c D π α₁ α₂ t * (4 * c / D) * (α₂ * Real.cos t - α₁ * Real.sin t) :=
    funext (deriv_gibbsDensity_pi c D α₁ α₂)
  rw [hfun]
  have hρ := hasDerivAt_gibbsDensity_pi c D α₁ α₂ θ
  have htrig : HasDerivAt (fun t ↦ α₂ * Real.cos t - α₁ * Real.sin t)
      (-α₂ * Real.sin θ - α₁ * Real.cos θ) θ :=
    (((Real.hasDerivAt_cos θ).const_mul α₂).fun_sub
      ((Real.hasDerivAt_sin θ).const_mul α₁)).congr_deriv (by ring)
  exact ((hρ.mul_const (4 * c / D)).fun_mul htrig).congr_deriv (by ring) |>.deriv

/-- Trigonometric reduction of `effectiveDrift c π ρ` at `φ = π`. -/
theorem effectiveDrift_pi_eq_trig (c : ℝ) {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π)) (θ : ℝ) :
    effectiveDrift c π ρ θ = 2 * c * (alpha2 ρ * Real.cos θ - alpha1 ρ * Real.sin θ) := by
  rw [effectiveDrift_eq_trig c π hρ θ, Real.sin_sub_pi, Real.cos_sub_pi]
  ring

/-- Derivative of `effectiveDrift c π ρ` at `φ = π`. -/
theorem deriv_effectiveDrift_pi (c : ℝ) {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π)) (θ : ℝ) :
    deriv (effectiveDrift c π ρ) θ =
      2 * c * (-alpha2 ρ * Real.sin θ - alpha1 ρ * Real.cos θ) := by
  rw [show effectiveDrift c π ρ =
      fun t ↦ 2 * c * (alpha2 ρ * Real.cos t - alpha1 ρ * Real.sin t) from
    funext (effectiveDrift_pi_eq_trig c hρ)]
  have htrig : HasDerivAt (fun t ↦ alpha2 ρ * Real.cos t - alpha1 ρ * Real.sin t)
      (-alpha2 ρ * Real.sin θ - alpha1 ρ * Real.cos θ) θ :=
    (((Real.hasDerivAt_cos θ).const_mul _).fun_sub
      ((Real.hasDerivAt_sin θ).const_mul _)).congr_deriv (by ring)
  exact (htrig.const_mul (2 * c)).deriv

/-- Effective drift of a self-consistent stationary Gibbs density at `φ = π`. -/
theorem effectiveDrift_gibbs_pi (c D α₁ α₂ : ℝ)
    (h1 : alpha1 (gibbsDensity c D π α₁ α₂) = α₁)
    (h2 : alpha2 (gibbsDensity c D π α₁ α₂) = α₂) (θ : ℝ) :
    effectiveDrift c π (gibbsDensity c D π α₁ α₂) θ =
      2 * c * (α₂ * Real.cos θ - α₁ * Real.sin θ) := by
  have hint := ci (gibbsDensity_contDiff c D π α₁ α₂ (n := 0)).continuous 0 (2 * π)
  rw [effectiveDrift_pi_eq_trig c hint θ, h1, h2]

/-- Derivative of the effective drift of a self-consistent stationary Gibbs density at `φ = π`. -/
theorem deriv_effectiveDrift_gibbs_pi (c D α₁ α₂ : ℝ)
    (h1 : alpha1 (gibbsDensity c D π α₁ α₂) = α₁)
    (h2 : alpha2 (gibbsDensity c D π α₁ α₂) = α₂) (θ : ℝ) :
    deriv (effectiveDrift c π (gibbsDensity c D π α₁ α₂)) θ =
      2 * c * (-α₁ * Real.cos θ - α₂ * Real.sin θ) := by
  have hint := ci (gibbsDensity_contDiff c D π α₁ α₂ (n := 0)).continuous 0 (2 * π)
  rw [deriv_effectiveDrift_pi c hint θ, h1, h2]
  ring

/-- Disproof of the literal `F_{ρ_inv}(θ) = -α₁ sin θ + α₂ cos θ` identity lacking the `2c`
prefactor: on the self-consistent localized stationary solution `gibbsDensity 1 1 π r 0` with
`0 < r`, `effectiveDrift 1 π ρ₀ (π / 2) = -2 r ≠ -r`. -/
theorem erratum_asymptDrift_missing_two_c :
    ¬ (∀ (c D α₁ α₂ θ : ℝ), 0 < c → 0 < D →
      alpha1 (gibbsDensity c D π α₁ α₂) = α₁ →
      alpha2 (gibbsDensity c D π α₁ α₂) = α₂ →
      effectiveDrift c π (gibbsDensity c D π α₁ α₂) θ = -α₁ * Real.sin θ + α₂ * Real.cos θ) := by
  intro hall
  obtain ⟨r, ⟨hr_pos, _⟩, ha1, ha2⟩ := selfConsistent_witness_one_one
  have h := hall 1 1 r 0 (π / 2) zero_lt_one zero_lt_one ha1 ha2
  rw [effectiveDrift_gibbs_pi 1 1 r 0 ha1 ha2 (π / 2), Real.cos_pi_div_two,
    Real.sin_pi_div_two] at h
  linarith

/-! ### Linearized Euler–Lagrange equation and structural factorization -/

/-- Homogeneous second-order linear differential operator acting on `ρ₁` around `ρ₀`:
`-ρ₁''(θ) + (4c/D) ρ₁'(θ) (α₂ cos θ - α₁ sin θ) - (4c/D) ρ₁(θ) (α₁ cos θ + α₂ sin θ)`. -/
@[nolint defsWithUnderscore]
def pertOp (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -deriv (deriv ρ₁) θ +
    (4 * c / D) * deriv ρ₁ θ * (alpha2 ρ₀ * Real.cos θ - alpha1 ρ₀ * Real.sin θ) -
    (4 * c / D) * ρ₁ θ * (alpha1 ρ₀ * Real.cos θ + alpha2 ρ₀ * Real.sin θ)

/-- Function-level unfolding of `pertOp`. -/
theorem pertOp_def (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) :
    pertOp c D ρ₀ ρ₁ = fun θ ↦
      -deriv (deriv ρ₁) θ +
        (4 * c / D) * deriv ρ₁ θ * (alpha2 ρ₀ * Real.cos θ - alpha1 ρ₀ * Real.sin θ) -
        (4 * c / D) * ρ₁ θ * (alpha1 ρ₀ * Real.cos θ + alpha2 ρ₀ * Real.sin θ) := by rfl

/-- Pointwise evaluation of `pertOp`. -/
@[simp] theorem pertOp_apply (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertOp c D ρ₀ ρ₁ θ =
      -deriv (deriv ρ₁) θ +
        (4 * c / D) * deriv ρ₁ θ * (alpha2 ρ₀ * Real.cos θ - alpha1 ρ₀ * Real.sin θ) -
        (4 * c / D) * ρ₁ θ * (alpha1 ρ₀ * Real.cos θ + alpha2 ρ₀ * Real.sin θ) := by rfl

/-- Exact linearized perturbation residual `pertOp + pertGExact`. -/
@[nolint defsWithUnderscore]
def pertEqExact (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  pertOp c D ρ₀ ρ₁ θ + pertGExact c D ρ₀ ρ₁ θ

/-- Function-level unfolding of `pertEqExact`. -/
theorem pertEqExact_def (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) :
    pertEqExact c D ρ₀ ρ₁ = fun θ ↦ pertOp c D ρ₀ ρ₁ θ + pertGExact c D ρ₀ ρ₁ θ := by rfl

/-- Pointwise evaluation of `pertEqExact`. -/
@[simp] theorem pertEqExact_apply (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertEqExact c D ρ₀ ρ₁ θ = pertOp c D ρ₀ ρ₁ θ + pertGExact c D ρ₀ ρ₁ θ := by rfl

/-- Literal perturbation residual `pertOp + pertG` carrying the `2c/D` source coefficient. -/
@[nolint defsWithUnderscore]
def pertEqPaper (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  pertOp c D ρ₀ ρ₁ θ + pertG c D ρ₀ ρ₁ θ

/-- Function-level unfolding of `pertEqPaper`. -/
theorem pertEqPaper_def (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) :
    pertEqPaper c D ρ₀ ρ₁ = fun θ ↦ pertOp c D ρ₀ ρ₁ θ + pertG c D ρ₀ ρ₁ θ := by rfl

/-- Pointwise evaluation of `pertEqPaper`. -/
@[simp] theorem pertEqPaper_apply (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertEqPaper c D ρ₀ ρ₁ θ = pertOp c D ρ₀ ρ₁ θ + pertG c D ρ₀ ρ₁ θ := by rfl

/-- First-order action residual
`A₁(θ) = (1 / 2) (d/dθ)(ρ₁(θ) / ρ₀(θ)) - F_{ρ₁}(θ) / D`. -/
@[nolint defsWithUnderscore]
def actionResidual1 (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ - effectiveDrift c π ρ₁ θ / D

/-- Function-level unfolding of `actionResidual1`. -/
theorem actionResidual1_def (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) :
    actionResidual1 c D ρ₀ ρ₁ =
      fun θ ↦ (1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ - effectiveDrift c π ρ₁ θ / D := by
  rfl

/-- Pointwise evaluation of `actionResidual1`. -/
@[simp] theorem actionResidual1_apply (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) :
    actionResidual1 c D ρ₀ ρ₁ θ =
      (1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ - effectiveDrift c π ρ₁ θ / D := by rfl

/-- Exact discrepancy between `pertEqExact` and the literal `pertEqPaper` expression. -/
theorem pertEqExact_sub_pertEqPaper (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertEqExact c D ρ₀ ρ₁ θ - pertEqPaper c D ρ₀ ρ₁ θ =
      (8 * c ^ 2 / D ^ 2) * ρ₀ θ *
        (alpha2 ρ₀ * Real.cos θ - alpha1 ρ₀ * Real.sin θ) *
        (alpha2 ρ₁ * Real.cos θ - alpha1 ρ₁ * Real.sin θ) := by
  rw [pertEqExact_apply, pertEqPaper_apply, pertGExact_apply, pertG_apply]
  ring

private lemma deriv_div_gibbs (c D α₁ α₂ : ℝ) {ρ₁ : ℝ → ℝ} (hρ₁ : Differentiable ℝ ρ₁) (t : ℝ) :
    deriv (fun s ↦ ρ₁ s / gibbsDensity c D π α₁ α₂ s) t =
      (deriv ρ₁ t * gibbsDensity c D π α₁ α₂ t -
          ρ₁ t * deriv (gibbsDensity c D π α₁ α₂) t) /
        gibbsDensity c D π α₁ α₂ t ^ 2 := by
  have hd := (hρ₁ t).hasDerivAt.fun_div (hasDerivAt_gibbsDensity_pi c D α₁ α₂ t)
    (gibbsDensity_pos c D π α₁ α₂ t).ne'
  rw [hd.deriv, deriv_gibbsDensity_pi]

private lemma deriv_actionResidual1_gibbs (c D α₁ α₂ : ℝ) {ρ₁ : ℝ → ℝ}
    (hρ₁_cd : ContDiff ℝ 2 ρ₁) (θ : ℝ) :
    deriv (actionResidual1 c D (gibbsDensity c D π α₁ α₂) ρ₁) θ =
      (1 / 2 : ℝ) *
        (((deriv (deriv ρ₁) θ * gibbsDensity c D π α₁ α₂ θ -
              ρ₁ θ * deriv (deriv (gibbsDensity c D π α₁ α₂)) θ) *
            gibbsDensity c D π α₁ α₂ θ ^ 2 -
            (deriv ρ₁ θ * gibbsDensity c D π α₁ α₂ θ -
              ρ₁ θ * deriv (gibbsDensity c D π α₁ α₂) θ) *
              (2 * gibbsDensity c D π α₁ α₂ θ * deriv (gibbsDensity c D π α₁ α₂) θ)) /
          (gibbsDensity c D π α₁ α₂ θ ^ 2) ^ 2) -
        deriv (effectiveDrift c π ρ₁) θ / D := by
  let ρ₀ := gibbsDensity c D π α₁ α₂
  have hρ₀_c2 : ContDiff ℝ 2 ρ₀ := gibbsDensity_contDiff c D π α₁ α₂
  have hρ₁_d : Differentiable ℝ ρ₁ := hρ₁_cd.differentiable (by decide)
  have hρ₁_int := ci hρ₁_cd.continuous 0 (2 * π)
  have hfun : actionResidual1 c D ρ₀ ρ₁ = fun t ↦
      (1 / 2 : ℝ) * ((deriv ρ₁ t * ρ₀ t - ρ₁ t * deriv ρ₀ t) / ρ₀ t ^ 2) -
        effectiveDrift c π ρ₁ t / D := by
    ext t; rw [actionResidual1_apply, deriv_div_gibbs c D α₁ α₂ hρ₁_d t]
  rw [show deriv (actionResidual1 c D ρ₀ ρ₁) θ = _ from ?_]
  rw [hfun]
  have hnum : HasDerivAt (fun t ↦ deriv ρ₁ t * ρ₀ t - ρ₁ t * deriv ρ₀ t)
      (deriv (deriv ρ₁) θ * ρ₀ θ - ρ₁ θ * deriv (deriv ρ₀) θ) θ :=
    (((hρ₁_cd.differentiable_deriv_two θ).hasDerivAt.fun_mul
      ((hρ₀_c2.differentiable (by decide) θ).hasDerivAt)).fun_sub
      ((hρ₁_d θ).hasDerivAt.fun_mul (hρ₀_c2.differentiable_deriv_two θ).hasDerivAt)).congr_deriv
      (by ring)
  have hden : HasDerivAt (fun t ↦ ρ₀ t ^ 2) (2 * ρ₀ θ * deriv ρ₀ θ) θ :=
    ((hρ₀_c2.differentiable (by decide) θ).hasDerivAt.fun_pow 2).congr_deriv (by simp)
  have hq := (hnum.fun_div hden (pow_ne_zero 2 (gibbsDensity_pos c D π α₁ α₂ θ).ne')).const_mul
    (1 / 2 : ℝ)
  have hF : HasDerivAt (fun t ↦ effectiveDrift c π ρ₁ t / D)
      (deriv (effectiveDrift c π ρ₁) θ / D) θ :=
    (((effectiveDrift_smooth c π hρ₁_int).differentiable (by decide) θ).hasDerivAt).div_const D
  exact (hq.fun_sub hF).deriv

private lemma integral_deriv_mul_sin_sub {ρ₁ : ℝ → ℝ} (hρ₁ : ContDiff ℝ 2 ρ₁)
    (hper : Function.Periodic ρ₁ (2 * π)) (θ : ℝ) :
    ∫ θ₁ in (0 : ℝ)..(2 * π), deriv ρ₁ θ₁ * Real.sin (θ - θ₁) =
      alpha1 ρ₁ * Real.cos θ + alpha2 ρ₁ * Real.sin θ := by
  have hρ₁_c1 : ContDiff ℝ 1 ρ₁ := hρ₁.of_le (by simp)
  have hhd : ∀ t, HasDerivAt (fun s ↦ ρ₁ s * Real.sin (θ - s))
      (deriv ρ₁ t * Real.sin (θ - t) - ρ₁ t * Real.cos (θ - t)) t := fun t ↦ by
    have hsin : HasDerivAt (fun s ↦ Real.sin (θ - s)) (-Real.cos (θ - t)) t := by
      have hc := (Real.hasDerivAt_sin (θ - t)).comp t
        ((hasDerivAt_const t θ).fun_sub (hasDerivAt_id' t))
      simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using hc
    exact ((hρ₁.differentiable (by decide) t).hasDerivAt.fun_mul hsin).congr_deriv (by ring)
  have hsin_cont : Continuous fun t ↦ Real.sin (θ - t) :=
    Real.continuous_sin.comp (continuous_const.sub continuous_id)
  have hint_d : IntervalIntegrable (fun t ↦ deriv ρ₁ t * Real.sin (θ - t)) volume 0 (2 * π) :=
    ci (hρ₁_c1.continuous_deriv_one.mul hsin_cont) 0 (2 * π)
  have hint_c : IntervalIntegrable (fun t ↦ ρ₁ t * Real.cos (θ - t)) volume 0 (2 * π) :=
    ci (hρ₁.continuous.mul (Real.continuous_cos.comp (continuous_const.sub continuous_id)))
      0 (2 * π)
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hhd t) (hint_d.sub hint_c)
  have hbd : ρ₁ (2 * π) * Real.sin (θ - 2 * π) - ρ₁ 0 * Real.sin (θ - 0) = 0 := by
    have hp := hper 0; rw [zero_add] at hp; rw [hp, Real.sin_sub_two_pi, sub_zero, sub_self]
  rw [hbd, intervalIntegral.integral_sub hint_d hint_c] at hftc
  have hid : (fun t ↦ ρ₁ t * Real.cos (θ - t)) =
      fun t ↦ Real.cos θ * (ρ₁ t * Real.cos t) + Real.sin θ * (ρ₁ t * Real.sin t) := by
    ext t; rw [Real.cos_sub]; ring
  rw [show ∫ t in (0 : ℝ)..(2 * π), deriv ρ₁ t * Real.sin (θ - t) =
      ∫ t in (0 : ℝ)..(2 * π), ρ₁ t * Real.cos (θ - t) by linarith, hid]
  have hc := ci (by have := hρ₁.continuous; fun_prop :
    Continuous fun t ↦ Real.cos θ * (ρ₁ t * Real.cos t)) 0 (2 * π)
  have hs := ci (by have := hρ₁.continuous; fun_prop :
    Continuous fun t ↦ Real.sin θ * (ρ₁ t * Real.sin t)) 0 (2 * π)
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← alpha1_apply, ← alpha2_apply]
  ring

private lemma integral_trig_quad_sin_sub {ρ : ℝ → ℝ} (hρ : Continuous ρ) (a b θ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * π), ρ t * (a * Real.cos t - b * Real.sin t) * Real.sin (θ - t) =
      a * (alpha3 ρ * Real.sin θ - alpha4 ρ * Real.cos θ) +
        b * (alpha5 ρ * Real.cos θ - alpha4 ρ * Real.sin θ) := by
  have hid : (fun t ↦ ρ t * (a * Real.cos t - b * Real.sin t) * Real.sin (θ - t)) =
      fun t ↦ (a * Real.sin θ) * (ρ t * Real.cos t ^ 2) -
        (a * Real.cos θ + b * Real.sin θ) * (ρ t * Real.cos t * Real.sin t) +
        (b * Real.cos θ) * (ρ t * Real.sin t ^ 2) := by
    ext t; rw [Real.sin_sub]; ring
  have hc2 := ci (by fun_prop : Continuous fun t ↦ (a * Real.sin θ) * (ρ t * Real.cos t ^ 2))
    0 (2 * π)
  have hcs := ci (by fun_prop :
    Continuous fun t ↦ (a * Real.cos θ + b * Real.sin θ) * (ρ t * Real.cos t * Real.sin t))
    0 (2 * π)
  have hs2 := ci (by fun_prop : Continuous fun t ↦ (b * Real.cos θ) * (ρ t * Real.sin t ^ 2))
    0 (2 * π)
  rw [hid, intervalIntegral.integral_add (hc2.sub hcs) hs2, intervalIntegral.integral_sub hc2 hcs,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← alpha3_apply, ← alpha4_apply, ← alpha5_apply]
  ring

/-- Exact structural factorization of `pertEqExact` in terms of `actionResidual1`, showing how
the non-local `sin (θ - θ₁)` integral generates the second-harmonic `α₃, α₄, α₅` moments and
doubles the `-2 (α₂[ρ₁] sin θ + α₁[ρ₁] cos θ)` first-harmonic source term. -/
theorem pertEqExact_eq_neg_two_mul_actionResidual1 (c D α₁ α₂ : ℝ) (hD : 0 < D)
    (h1 : alpha1 (gibbsDensity c D π α₁ α₂) = α₁)
    (h2 : alpha2 (gibbsDensity c D π α₁ α₂) = α₂)
    {ρ₁ : ℝ → ℝ} (hρ₁_cd : ContDiff ℝ 2 ρ₁) (hρ₁_per : Function.Periodic ρ₁ (2 * π))
    (θ : ℝ) :
    pertEqExact c D (gibbsDensity c D π α₁ α₂) ρ₁ θ =
      -2 * gibbsDensity c D π α₁ α₂ θ * (
        deriv (actionResidual1 c D (gibbsDensity c D π α₁ α₂) ρ₁) θ +
        (deriv (gibbsDensity c D π α₁ α₂) θ / gibbsDensity c D π α₁ α₂ θ) *
          actionResidual1 c D (gibbsDensity c D π α₁ α₂) ρ₁ θ +
        (4 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π),
          gibbsDensity c D π α₁ α₂ θ₁ *
            actionResidual1 c D (gibbsDensity c D π α₁ α₂) ρ₁ θ₁ * Real.sin (θ - θ₁)) := by
  let ρ₀ := gibbsDensity c D π α₁ α₂
  change pertEqExact c D ρ₀ ρ₁ θ = -2 * ρ₀ θ * _
  have hρ₀_cd : ContDiff ℝ ⊤ ρ₀ := gibbsDensity_contDiff c D π α₁ α₂
  have hρ₁_c1 : ContDiff ℝ 1 ρ₁ := hρ₁_cd.of_le (by simp)
  have hρ₁_int := ci hρ₁_cd.continuous 0 (2 * π)
  have hρ₁_d1 : Differentiable ℝ ρ₁ := hρ₁_cd.differentiable (by decide)
  have hA1_fun : ∀ t, actionResidual1 c D ρ₀ ρ₁ t =
      (1 / 2 : ℝ) * ((deriv ρ₁ t * ρ₀ t - ρ₁ t * deriv ρ₀ t) / ρ₀ t ^ 2) -
        2 * c * (alpha2 ρ₁ * Real.cos t - alpha1 ρ₁ * Real.sin t) / D := fun t ↦ by
    rw [actionResidual1_apply, deriv_div_gibbs c D α₁ α₂ hρ₁_d1 t,
      effectiveDrift_pi_eq_trig c hρ₁_int t]
  have hd_A1 := deriv_actionResidual1_gibbs c D α₁ α₂ hρ₁_cd θ
  rw [deriv_effectiveDrift_pi c hρ₁_int θ] at hd_A1
  have hd_ρ₀ : ∀ θ₁, deriv ρ₀ θ₁ =
      ρ₀ θ₁ * (4 * c / D) * (alpha2 ρ₀ * Real.cos θ₁ - alpha1 ρ₀ * Real.sin θ₁) :=
    fun θ₁ ↦ by rw [deriv_gibbsDensity_pi c D α₁ α₂ θ₁, h1, h2]
  have hint_id : (fun θ₁ ↦ ρ₀ θ₁ * actionResidual1 c D ρ₀ ρ₁ θ₁ * Real.sin (θ - θ₁)) =
      fun θ₁ ↦ (1 / 2 : ℝ) * (deriv ρ₁ θ₁ * Real.sin (θ - θ₁)) -
        ((2 * c / D) * (ρ₁ θ₁ * (alpha2 ρ₀ * Real.cos θ₁ - alpha1 ρ₀ * Real.sin θ₁) *
          Real.sin (θ - θ₁))) -
        ((2 * c / D) * (ρ₀ θ₁ * (alpha2 ρ₁ * Real.cos θ₁ - alpha1 ρ₁ * Real.sin θ₁) *
          Real.sin (θ - θ₁))) := by
    ext θ₁
    have hρ0_ne : gibbsDensity c D π α₁ α₂ θ₁ ≠ 0 := (gibbsDensity_pos c D π α₁ α₂ θ₁).ne'
    have hD_ne : D ≠ 0 := hD.ne'
    rw [hA1_fun θ₁, hd_ρ₀ θ₁]; dsimp only [ρ₀] at hρ0_ne ⊢; field_simp; ring
  have hi1 := ci (by have := hρ₁_c1.continuous_deriv_one; fun_prop :
    Continuous fun θ₁ ↦ (1 / 2 : ℝ) * (deriv ρ₁ θ₁ * Real.sin (θ - θ₁))) 0 (2 * π)
  have hi2 := ci (by have := hρ₁_cd.continuous; fun_prop : Continuous fun θ₁ ↦
    (2 * c / D) * (ρ₁ θ₁ * (alpha2 ρ₀ * Real.cos θ₁ - alpha1 ρ₀ * Real.sin θ₁) *
      Real.sin (θ - θ₁))) 0 (2 * π)
  have hi3 := ci (by have := hρ₀_cd.continuous; fun_prop : Continuous fun θ₁ ↦
    (2 * c / D) * (ρ₀ θ₁ * (alpha2 ρ₁ * Real.cos θ₁ - alpha1 ρ₁ * Real.sin θ₁) *
      Real.sin (θ - θ₁))) 0 (2 * π)
  rw [hint_id, intervalIntegral.integral_sub (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_deriv_mul_sin_sub hρ₁_cd hρ₁_per θ,
    integral_trig_quad_sin_sub hρ₁_cd.continuous (alpha2 ρ₀) (alpha1 ρ₀) θ,
    integral_trig_quad_sin_sub hρ₀_cd.continuous (alpha2 ρ₁) (alpha1 ρ₁) θ]
  have hρ0_ne : gibbsDensity c D π α₁ α₂ θ ≠ 0 := (gibbsDensity_pos c D π α₁ α₂ θ).ne'
  have hD_ne : D ≠ 0 := hD.ne'
  rw [pertEqExact_apply, pertOp_apply, pertGExact_apply, hd_A1, hA1_fun θ,
    deriv_gibbsDensity_pi c D α₁ α₂ θ, deriv_deriv_gibbsDensity_pi c D α₁ α₂ θ, h1, h2]
  dsimp only [ρ₀]
  field_simp
  ring

private lemma gibbsDensity_pos_lower_bound (c D φ α₁ α₂ : ℝ) (hD : 0 < D) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, m ≤ gibbsDensity c D φ α₁ α₂ t := by
  refine ⟨Real.exp (-(4 * |c| / D) * (|α₁| + |α₂|)) / gibbsZ c D φ α₁ α₂,
    div_pos (Real.exp_pos _) (gibbsZ_pos c D φ α₁ α₂), fun t ↦ ?_⟩
  rw [gibbsDensity_apply]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (gibbsZ_pos c D φ α₁ α₂).le
  have h1 : |Real.cos (t - φ) * α₁ + Real.sin (t - φ) * α₂| ≤ |α₁| + |α₂| := by
    calc |Real.cos (t - φ) * α₁ + Real.sin (t - φ) * α₂|
        ≤ |Real.cos (t - φ) * α₁| + |Real.sin (t - φ) * α₂| := abs_add_le _ _
      _ = |Real.cos (t - φ)| * |α₁| + |Real.sin (t - φ)| * |α₂| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |α₁| + 1 * |α₂| := by
          gcongr <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _]
      _ = |α₁| + |α₂| := by ring
  have h2 : |-(4 * c / D) * (Real.cos (t - φ) * α₁ + Real.sin (t - φ) * α₂)| ≤
      (4 * |c| / D) * (|α₁| + |α₂|) := by
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4),
      abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith [neg_le_of_abs_le h2]

private lemma periodic_bounded_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * π)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |f t| ≤ M := by
  let S := (fun t ↦ |f t|) '' Icc (0 : ℝ) (2 * π)
  have hbdd : BddAbove S := (isCompact_Icc.image hf.abs).bddAbove
  refine ⟨sSup S, le_trans (abs_nonneg (f 0))
    (le_csSup hbdd ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩), fun t ↦ ?_⟩
  let n : ℤ := ⌊t / (2 * π)⌋
  have hs_mem : t - n • (2 * π) ∈ Icc (0 : ℝ) (2 * π) := by
    rw [zsmul_eq_mul]; have hpi := Real.two_pi_pos
    exact ⟨by nlinarith [(le_div_iff₀ hpi).mp (Int.floor_le (t / (2 * π)))],
      by linarith [(div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (t / (2 * π)))]⟩
  rw [← hper.sub_zsmul_eq n]
  exact le_csSup hbdd ⟨t - n • (2 * π), hs_mem, rfl⟩

/-- Gateaux derivative of the Euler–Lagrange residual around a stationary self-consistent Gibbs
density `ρ₀` for `k(ω) = O(ω²)`:
`(d/dω)|_{ω=0} eulerLagrangeResidual c D π ω (k ω) (ρ₀ + ω ρ₁) θ = (2 ρ₀ θ)⁻¹ * pertEqExact`. -/
theorem hasDerivAt_eulerLagrangeResidual_zero (c D α₁ α₂ : ℝ) (hD : 0 < D)
    (h1 : alpha1 (gibbsDensity c D π α₁ α₂) = α₁)
    (h2 : alpha2 (gibbsDensity c D π α₁ α₂) = α₂)
    {ρ₁ k : ℝ → ℝ} (hρ₁_cd : ContDiff ℝ 2 ρ₁) (hρ₁_per : Function.Periodic ρ₁ (2 * π))
    (hk0 : k 0 = 0) (hkd : HasDerivAt k 0 0) (θ : ℝ) :
    eulerLagrangeResidual c D π 0 (k 0) (gibbsDensity c D π α₁ α₂) θ = 0 ∧
      HasDerivAt
        (fun ω ↦ eulerLagrangeResidual c D π ω (k ω)
          (fun t ↦ gibbsDensity c D π α₁ α₂ t + ω * ρ₁ t) θ)
        ((2 * gibbsDensity c D π α₁ α₂ θ)⁻¹ *
          pertEqExact c D (gibbsDensity c D π α₁ α₂) ρ₁ θ) 0 := by
  let ρ₀ := gibbsDensity c D π α₁ α₂
  have hρ₀_cd : ContDiff ℝ ⊤ ρ₀ := gibbsDensity_contDiff c D π α₁ α₂
  have hρ₀_c2 : ContDiff ℝ 2 ρ₀ := gibbsDensity_contDiff c D π α₁ α₂
  have hρ₀_c1 : ContDiff ℝ 1 ρ₀ := gibbsDensity_contDiff c D π α₁ α₂
  have hρ₁_c1 : ContDiff ℝ 1 ρ₁ := hρ₁_cd.of_le (by simp)
  have hρ₀_int := ci hρ₀_cd.continuous 0 (2 * π)
  have hρ₁_int := ci hρ₁_cd.continuous 0 (2 * π)
  have hD_ne : D ≠ 0 := hD.ne'
  have hA0 : ∀ t, actionResidual c D π ρ₀ t = 0 := fun t ↦ by
    have hρ0t_ne : gibbsDensity c D π α₁ α₂ t ≠ 0 := (gibbsDensity_pos c D π α₁ α₂ t).ne'
    rw [actionResidual_apply, deriv_gibbsDensity_pi c D α₁ α₂ t,
      effectiveDrift_gibbs_pi c D α₁ α₂ h1 h2 t]
    dsimp only [ρ₀]; field_simp; ring
  have hEL0 : eulerLagrangeResidual c D π 0 (k 0) ρ₀ θ = 0 := by
    rw [eulerLagrangeResidual_apply, hk0, hA0 θ,
      show actionResidual c D π ρ₀ = fun _ ↦ (0 : ℝ) from funext hA0,
      show (fun θ₁ ↦ ρ₀ θ₁ * (0 : ℝ) * Real.sin (θ - θ₁)) = fun _ ↦ (0 : ℝ) from
        funext fun _ ↦ by ring]
    simp
  refine ⟨hEL0, ?_⟩
  obtain ⟨m, hm_pos, hm_bd⟩ := gibbsDensity_pos_lower_bound c D π α₁ α₂ hD
  obtain ⟨M, _, hM_bd⟩ := periodic_bounded_of_continuous hρ₁_cd.continuous hρ₁_per
  let δ : ℝ := m / (M + 1)
  have hδ : 0 < δ := div_pos hm_pos (by linarith [abs_nonneg (ρ₁ 0), hM_bd 0])
  have hpos_ball : ∀ ω ∈ Metric.ball (0 : ℝ) δ, ∀ t : ℝ, 0 < ρ₀ t + ω * ρ₁ t := fun ω hω t ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hω
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (ρ₁ 0)) (hM_bd 0)
    have hmul : |ω * ρ₁ t| < m := by
      rw [abs_mul]
      calc |ω| * |ρ₁ t| ≤ |ω| * M := mul_le_mul_of_nonneg_left (hM_bd t) (abs_nonneg ω)
        _ < δ * (M + 1) := by nlinarith [abs_nonneg ω, hm_pos, hω]
        _ = m := by dsimp [δ]; field_simp [(by linarith : M + 1 ≠ 0)]
    linarith [(abs_lt.mp hmul).1, hm_bd t]
  let F₀ := effectiveDrift c π ρ₀
  let F₁ := effectiveDrift c π ρ₁
  have hF_lin : ∀ ω t, effectiveDrift c π (fun s ↦ ρ₀ s + ω * ρ₁ s) t = F₀ t + ω * F₁ t := by
    intro ω t; simp only [F₀, F₁, effectiveDrift_apply]
    have hid : (fun s ↦ 2 * c * Real.sin (s - t + π) * (ρ₀ s + ω * ρ₁ s)) = fun s ↦
        (2 * c * Real.sin (s - t + π) * ρ₀ s) + ω * (2 * c * Real.sin (s - t + π) * ρ₁ s) := by
      ext s; ring
    have ha := ci (by have := hρ₀_cd.continuous; fun_prop :
      Continuous fun s ↦ 2 * c * Real.sin (s - t + π) * ρ₀ s) 0 (2 * π)
    have hb := ci (by have := hρ₁_cd.continuous; fun_prop :
      Continuous fun s ↦ 2 * c * Real.sin (s - t + π) * ρ₁ s) 0 (2 * π)
    rw [hid, intervalIntegral.integral_add ha (hb.const_mul ω),
      intervalIntegral.integral_const_mul]; ring
  have hA_eq : ∀ ω ∈ Metric.ball (0 : ℝ) δ, ∀ t : ℝ,
      actionResidual c D π (fun s ↦ ρ₀ s + ω * ρ₁ s) t =
        (deriv ρ₀ t + ω * deriv ρ₁ t) / (2 * (ρ₀ t + ω * ρ₁ t)) - (F₀ t + ω * F₁ t) / D := by
    intro ω _ t; rw [actionResidual_apply, hF_lin]
    rw [((hρ₀_cd.differentiable (by decide) t).hasDerivAt.fun_add
      (((hρ₁_cd.differentiable (by decide) t).hasDerivAt).const_mul ω)).deriv]
  have hdA_eq : ∀ ω ∈ Metric.ball (0 : ℝ) δ,
      deriv (actionResidual c D π (fun s ↦ ρ₀ s + ω * ρ₁ s)) θ =
        (((deriv (deriv ρ₀) θ + ω * deriv (deriv ρ₁) θ) * (ρ₀ θ + ω * ρ₁ θ) -
            (deriv ρ₀ θ + ω * deriv ρ₁ θ) ^ 2) / (2 * (ρ₀ θ + ω * ρ₁ θ) ^ 2)) -
          (deriv F₀ θ + ω * deriv F₁ θ) / D := by
    intro ω hω
    rw [show actionResidual c D π (fun s ↦ ρ₀ s + ω * ρ₁ s) = fun t ↦
        (deriv ρ₀ t + ω * deriv ρ₁ t) / (2 * (ρ₀ t + ω * ρ₁ t)) - (F₀ t + ω * F₁ t) / D from
      funext (hA_eq ω hω)]
    have hnum := (hρ₀_c2.differentiable_deriv_two θ).hasDerivAt.fun_add
      ((hρ₁_cd.differentiable_deriv_two θ).hasDerivAt.const_mul ω)
    have hden := ((hρ₀_cd.differentiable (by decide) θ).hasDerivAt.fun_add
      ((hρ₁_cd.differentiable (by decide) θ).hasDerivAt.const_mul ω)).const_mul 2
    have hF0d := ((effectiveDrift_smooth c π hρ₀_int).differentiable (by decide) θ).hasDerivAt
    have hF1d := ((effectiveDrift_smooth c π hρ₁_int).differentiable (by decide) θ).hasDerivAt
    have hne : ρ₀ θ + ω * ρ₁ θ ≠ 0 := (hpos_ball ω hω θ).ne'
    exact (((hnum.fun_div hden (mul_ne_zero two_ne_zero hne)).fun_sub
      ((hF0d.fun_add (hF1d.const_mul ω)).div_const D)).congr_deriv
      (by dsimp only [F₀, F₁]; field_simp)).deriv
  let I₀ : ℝ := ∫ θ₁ in (0 : ℝ)..(2 * π),
    (deriv ρ₀ θ₁ / 2 - ρ₀ θ₁ * F₀ θ₁ / D) * Real.sin (θ - θ₁)
  let I₁ : ℝ := ∫ θ₁ in (0 : ℝ)..(2 * π),
    (deriv ρ₁ θ₁ / 2 - (ρ₁ θ₁ * F₀ θ₁ + ρ₀ θ₁ * F₁ θ₁) / D) * Real.sin (θ - θ₁)
  let I₂ : ℝ := ∫ θ₁ in (0 : ℝ)..(2 * π), (-(ρ₁ θ₁ * F₁ θ₁ / D)) * Real.sin (θ - θ₁)
  have hI_eq : ∀ ω ∈ Metric.ball (0 : ℝ) δ,
      (∫ θ₁ in (0 : ℝ)..(2 * π), (ρ₀ θ₁ + ω * ρ₁ θ₁) *
          actionResidual c D π (fun s ↦ ρ₀ s + ω * ρ₁ s) θ₁ * Real.sin (θ - θ₁)) =
      I₀ + ω * I₁ + ω ^ 2 * I₂ := fun ω hω ↦ by
    have hid : (fun θ₁ ↦ (ρ₀ θ₁ + ω * ρ₁ θ₁) *
          actionResidual c D π (fun s ↦ ρ₀ s + ω * ρ₁ s) θ₁ * Real.sin (θ - θ₁)) =
        fun θ₁ ↦ (deriv ρ₀ θ₁ / 2 - ρ₀ θ₁ * F₀ θ₁ / D) * Real.sin (θ - θ₁) +
          ω * ((deriv ρ₁ θ₁ / 2 - (ρ₁ θ₁ * F₀ θ₁ + ρ₀ θ₁ * F₁ θ₁) / D) * Real.sin (θ - θ₁)) +
          ω ^ 2 * ((-(ρ₁ θ₁ * F₁ θ₁ / D)) * Real.sin (θ - θ₁)) := by
      ext θ₁; have hne := (hpos_ball ω hω θ₁).ne'; rw [hA_eq ω hω θ₁]; field_simp; ring
    have hF₀_cont := (effectiveDrift_smooth c π hρ₀_int).continuous
    have hF₁_cont := (effectiveDrift_smooth c π hρ₁_int).continuous
    have h0 := ci (by have := hρ₀_cd.continuous; have := hρ₀_c1.continuous_deriv_one; fun_prop :
      Continuous fun θ₁ ↦ (deriv ρ₀ θ₁ / 2 - ρ₀ θ₁ * F₀ θ₁ / D) * Real.sin (θ - θ₁)) 0 (2 * π)
    have h1i := ci (by have := hρ₀_cd.continuous; have := hρ₁_cd.continuous
                       have := hρ₁_c1.continuous_deriv_one; fun_prop :
      Continuous fun θ₁ ↦ (deriv ρ₁ θ₁ / 2 - (ρ₁ θ₁ * F₀ θ₁ + ρ₀ θ₁ * F₁ θ₁) / D) *
        Real.sin (θ - θ₁)) 0 (2 * π)
    have h2i := ci (by have := hρ₁_cd.continuous; fun_prop :
      Continuous fun θ₁ ↦ (-(ρ₁ θ₁ * F₁ θ₁ / D)) * Real.sin (θ - θ₁)) 0 (2 * π)
    rw [hid, intervalIntegral.integral_add (h0.add (h1i.const_mul _)) (h2i.const_mul _),
      intervalIntegral.integral_add h0 (h1i.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let g_rat : ℝ → ℝ := fun ω ↦
    (deriv ρ₀ θ + ω * deriv ρ₁ θ) / (2 * (ρ₀ θ + ω * ρ₁ θ)) - (F₀ θ + ω * F₁ θ) / D
  let g_der : ℝ → ℝ := fun ω ↦
    (((deriv (deriv ρ₀) θ + ω * deriv (deriv ρ₁) θ) * (ρ₀ θ + ω * ρ₁ θ) -
        (deriv ρ₀ θ + ω * deriv ρ₁ θ) ^ 2) / (2 * (ρ₀ θ + ω * ρ₁ θ) ^ 2)) -
      (deriv F₀ θ + ω * deriv F₁ θ) / D
  have hEL_ev : (fun ω ↦ eulerLagrangeResidual c D π ω (k ω) (fun t ↦ ρ₀ t + ω * ρ₁ t) θ) =ᶠ[𝓝 0]
      fun ω ↦ g_rat ω ^ 2 + k ω - (ρ₀ θ + ω * ρ₁ θ) ^ (-2 : ℤ) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) -
        g_der ω - ((deriv ρ₀ θ + ω * deriv ρ₁ θ) / (ρ₀ θ + ω * ρ₁ θ)) * g_rat ω -
        (4 * c / D) * (I₀ + ω * I₁ + ω ^ 2 * I₂) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ω hω
    rw [eulerLagrangeResidual_apply, hA_eq ω hω θ, hdA_eq ω hω, hI_eq ω hω,
      ((hρ₀_cd.differentiable (by decide) θ).hasDerivAt.fun_add
        ((hρ₁_cd.differentiable (by decide) θ).hasDerivAt.const_mul ω)).deriv]
  have hρ₀_ne : ρ₀ θ ≠ 0 := (gibbsDensity_pos c D π α₁ α₂ θ).ne'
  have hg_rat0 : g_rat 0 = 0 := by simpa [g_rat, F₀, F₁] using hA0 θ
  have hg_rat_d : HasDerivAt g_rat (actionResidual1 c D ρ₀ ρ₁ θ) 0 := by
    have hnum := hasDerivAt_affine (deriv ρ₀ θ) (deriv ρ₁ θ) 0
    have hden := (hasDerivAt_affine (ρ₀ θ) (ρ₁ θ) 0).const_mul 2
    have hF := (hasDerivAt_affine (F₀ θ) (F₁ θ) 0).div_const D
    refine ((hnum.fun_div hden (by simpa using mul_ne_zero two_ne_zero hρ₀_ne)).fun_sub
      hF).congr_deriv ?_
    rw [actionResidual1_apply, deriv_div_gibbs c D α₁ α₂ (hρ₁_cd.differentiable (by decide)) θ]
    simp only [zero_mul, add_zero]
    change (deriv ρ₁ θ * (2 * ρ₀ θ) - deriv ρ₀ θ * (2 * ρ₁ θ)) / (2 * ρ₀ θ) ^ 2 - F₁ θ / D =
      1 / 2 * ((deriv ρ₁ θ * ρ₀ θ - ρ₁ θ * deriv ρ₀ θ) / ρ₀ θ ^ 2) - F₁ θ / D
    field_simp
  have hg_sq_d : HasDerivAt (fun ω ↦ g_rat ω ^ 2) 0 0 := by
    simpa [hg_rat0] using hg_rat_d.fun_pow 2
  have hpow_d : HasDerivAt (fun ω ↦ (ρ₀ θ + ω * ρ₁ θ) ^ (-2 : ℤ) *
      (ω ^ 2 / (4 * π ^ 2 * D ^ 2))) 0 0 := by
    have hb : HasDerivAt (fun ω ↦ (ρ₀ θ + ω * ρ₁ θ) ^ (-2 : ℤ))
        ((-2 : ℝ) * (ρ₀ θ + 0 * ρ₁ θ) ^ (-3 : ℤ) * ρ₁ θ) 0 := by
      have hz := ((hasDerivAt_zpow (-2) (ρ₀ θ + 0 * ρ₁ θ)
        (Or.inl (by simpa using hρ₀_ne))).comp 0 (hasDerivAt_affine (ρ₀ θ) (ρ₁ θ) 0))
      simpa only [Function.comp_def, Int.cast_neg, Int.cast_ofNat,
        show (-2 - 1 : ℤ) = -3 by rfl] using hz
    have hw : HasDerivAt (fun ω : ℝ ↦ ω ^ 2 / (4 * π ^ 2 * D ^ 2)) 0 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).div_const (4 * π ^ 2 * D ^ 2)
    simpa using hb.fun_mul hw
  have hg_der_d : HasDerivAt g_der (deriv (actionResidual1 c D ρ₀ ρ₁) θ) 0 := by
    have ha := hasDerivAt_affine (deriv (deriv ρ₀) θ) (deriv (deriv ρ₁) θ) 0
    have hb := hasDerivAt_affine (ρ₀ θ) (ρ₁ θ) 0
    have hc := hasDerivAt_affine (deriv ρ₀ θ) (deriv ρ₁ θ) 0
    have hnum2 : HasDerivAt (fun ω ↦ (deriv ρ₀ θ + ω * deriv ρ₁ θ) ^ 2)
        (2 * deriv ρ₀ θ * deriv ρ₁ θ) 0 := (hc.fun_pow 2).congr_deriv (by simp)
    have hden : HasDerivAt (fun ω ↦ 2 * (ρ₀ θ + ω * ρ₁ θ) ^ 2) (4 * ρ₀ θ * ρ₁ θ) 0 :=
      ((hb.fun_pow 2).const_mul 2).congr_deriv (by simp; ring)
    have hF := (hasDerivAt_affine (deriv F₀ θ) (deriv F₁ θ) 0).div_const D
    have hq := ((ha.fun_mul hb).fun_sub hnum2).fun_div hden
      (by simp only [zero_mul, add_zero]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hρ₀_ne))
    refine (hq.fun_sub hF).congr_deriv ?_
    have hρ₀_ne' : gibbsDensity c D π α₁ α₂ θ ≠ 0 := hρ₀_ne
    rw [deriv_actionResidual1_gibbs c D α₁ α₂ hρ₁_cd θ]
    simp only [zero_mul, add_zero]; dsimp only [ρ₀]; field_simp; ring
  have hcross_d : HasDerivAt (fun ω ↦ ((deriv ρ₀ θ + ω * deriv ρ₁ θ) / (ρ₀ θ + ω * ρ₁ θ)) *
      g_rat ω) ((deriv ρ₀ θ / ρ₀ θ) * actionResidual1 c D ρ₀ ρ₁ θ) 0 := by
    have hq := (hasDerivAt_affine (deriv ρ₀ θ) (deriv ρ₁ θ) 0).fun_div
      (hasDerivAt_affine (ρ₀ θ) (ρ₁ θ) 0) (by simpa using hρ₀_ne)
    simpa [hg_rat0] using hq.fun_mul hg_rat_d
  have hI_d : HasDerivAt (fun ω ↦ (4 * c / D) * (I₀ + ω * I₁ + ω ^ 2 * I₂))
      ((4 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π),
        ρ₀ θ₁ * actionResidual1 c D ρ₀ ρ₁ θ₁ * Real.sin (θ - θ₁)) 0 := by
    have hb : HasDerivAt (fun ω : ℝ ↦ ω ^ 2 * I₂) 0 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const I₂
    have hd : HasDerivAt (fun ω : ℝ ↦ (4 * c / D) * (I₀ + ω * I₁ + ω ^ 2 * I₂))
        ((4 * c / D) * I₁) 0 := by
      simpa using ((hasDerivAt_affine I₀ I₁ 0).fun_add hb).const_mul (4 * c / D)
    refine hd.congr_deriv ?_; congr 1; dsimp only [I₁]
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_; congr 1
    rw [actionResidual1_apply, deriv_div_gibbs c D α₁ α₂ (hρ₁_cd.differentiable (by decide)) θ₁]
    have hA0t := hA0 θ₁; rw [actionResidual_apply] at hA0t
    have hF0t : F₀ θ₁ / D = deriv ρ₀ θ₁ / (2 * ρ₀ θ₁) := by dsimp [F₀]; linarith
    have hρ0t_ne : gibbsDensity c D π α₁ α₂ θ₁ ≠ 0 := (gibbsDensity_pos c D π α₁ α₂ θ₁).ne'
    dsimp only [F₁, ρ₀] at hρ0t_ne ⊢
    rw [show deriv ρ₁ θ₁ / 2 - (ρ₁ θ₁ * F₀ θ₁ + gibbsDensity c D π α₁ α₂ θ₁ *
          effectiveDrift c π ρ₁ θ₁) / D =
        deriv ρ₁ θ₁ / 2 - ρ₁ θ₁ * (F₀ θ₁ / D) -
          gibbsDensity c D π α₁ α₂ θ₁ * (effectiveDrift c π ρ₁ θ₁ / D) by ring, hF0t]
    dsimp only [ρ₀]; field_simp
  have hcomb := ((((hg_sq_d.fun_add hkd).fun_sub hpow_d).fun_sub hg_der_d).fun_sub
    hcross_d).fun_sub hI_d
  refine (hcomb.congr_of_eventuallyEq hEL_ev).congr_deriv ?_
  rw [pertEqExact_eq_neg_two_mul_actionResidual1 c D α₁ α₂ hD h1 h2 hρ₁_cd hρ₁_per θ]
  have hρ0_ne : gibbsDensity c D π α₁ α₂ θ ≠ 0 := (gibbsDensity_pos c D π α₁ α₂ θ).ne'
  dsimp only [ρ₀]; field_simp; ring

private lemma deriv_gibbs_c2 (c D α₁ α₂ : ℝ) :
    ContDiff ℝ 2 (deriv (gibbsDensity c D π α₁ α₂)) := by
  have hρ₀_c2 : ContDiff ℝ 2 (gibbsDensity c D π α₁ α₂) := gibbsDensity_contDiff c D π α₁ α₂
  rw [show deriv (gibbsDensity c D π α₁ α₂) = fun t ↦
      gibbsDensity c D π α₁ α₂ t * (4 * c / D) * (α₂ * Real.cos t - α₁ * Real.sin t) from
    funext (deriv_gibbsDensity_pi c D α₁ α₂)]
  exact (hρ₀_c2.mul contDiff_const).mul
    ((contDiff_const.mul Real.contDiff_cos).sub (contDiff_const.mul Real.contDiff_sin))

private lemma alpha_deriv_gibbs (c D α₁ α₂ : ℝ)
    (h1 : alpha1 (gibbsDensity c D π α₁ α₂) = α₁)
    (h2 : alpha2 (gibbsDensity c D π α₁ α₂) = α₂) :
    alpha1 (deriv (gibbsDensity c D π α₁ α₂)) = α₂ ∧
      alpha2 (deriv (gibbsDensity c D π α₁ α₂)) = -α₁ := by
  let ρ₀ := gibbsDensity c D π α₁ α₂
  let ρ₁ := deriv ρ₀
  have hρ₀_cd : ContDiff ℝ ⊤ ρ₀ := gibbsDensity_contDiff c D π α₁ α₂
  have hρ₀_per : Function.Periodic ρ₀ (2 * π) := gibbsDensity_periodic c D π α₁ α₂
  have hρ₁_cd : ContDiff ℝ 2 ρ₁ := deriv_gibbs_c2 c D α₁ α₂
  have hp := hρ₀_per 0; rw [zero_add] at hp
  have ha1 : alpha1 ρ₁ = α₂ := by
    have hhd : ∀ s, HasDerivAt (fun u ↦ ρ₀ u * Real.cos u)
        (ρ₁ s * Real.cos s - ρ₀ s * Real.sin s) s := fun s ↦
      ((hρ₀_cd.differentiable (by decide) s).hasDerivAt.fun_mul
        (Real.hasDerivAt_cos s)).congr_deriv (by ring)
    have h1i := ci (by have := hρ₁_cd.continuous; fun_prop : Continuous fun s ↦ ρ₁ s * Real.cos s)
      0 (2 * π)
    have h2i := ci (by have := hρ₀_cd.continuous; fun_prop : Continuous fun s ↦ ρ₀ s * Real.sin s)
      0 (2 * π)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hhd s) (h1i.sub h2i)
    rw [show ρ₀ (2 * π) * Real.cos (2 * π) - ρ₀ 0 * Real.cos 0 = 0 by
          rw [hp, Real.cos_two_pi, Real.cos_zero, sub_self],
      intervalIntegral.integral_sub h1i h2i, ← alpha1_apply, ← alpha2_apply, h2] at hftc
    linarith
  have ha2 : alpha2 ρ₁ = -α₁ := by
    have hhd : ∀ s, HasDerivAt (fun u ↦ ρ₀ u * Real.sin u)
        (ρ₁ s * Real.sin s + ρ₀ s * Real.cos s) s := fun s ↦
      ((hρ₀_cd.differentiable (by decide) s).hasDerivAt.fun_mul
        (Real.hasDerivAt_sin s)).congr_deriv (by ring)
    have h1i := ci (by have := hρ₁_cd.continuous; fun_prop : Continuous fun s ↦ ρ₁ s * Real.sin s)
      0 (2 * π)
    have h2i := ci (by have := hρ₀_cd.continuous; fun_prop : Continuous fun s ↦ ρ₀ s * Real.cos s)
      0 (2 * π)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hhd s) (h1i.add h2i)
    rw [show ρ₀ (2 * π) * Real.sin (2 * π) - ρ₀ 0 * Real.sin 0 = 0 by
          rw [hp, Real.sin_two_pi, Real.sin_zero, sub_self],
      intervalIntegral.integral_add h1i h2i, ← alpha2_apply, ← alpha1_apply, h1] at hftc
    linarith
  exact ⟨ha1, ha2⟩

/-- Goldstone rotational zero mode: `ρ₁ = deriv ρ₀` around a self-consistent stationary Gibbs
density `ρ₀ = gibbsDensity c D π α₁ α₂` (`0 < D`) is `2π`-periodic, has zero integral over
`[0, 2π]`, annihilates `actionResidual1`, and solves `pertEqExact c D ρ₀ (deriv ρ₀) θ = 0`. -/
theorem goldstone_solves_pertEqExact (c D α₁ α₂ : ℝ) (hD : 0 < D)
    (h1 : alpha1 (gibbsDensity c D π α₁ α₂) = α₁)
    (h2 : alpha2 (gibbsDensity c D π α₁ α₂) = α₂) :
    let ρ₀ := gibbsDensity c D π α₁ α₂
    let ρ₁ := deriv ρ₀
    Function.Periodic ρ₁ (2 * π) ∧
      (∫ θ in (0 : ℝ)..(2 * π), ρ₁ θ = 0) ∧
      (∀ θ, actionResidual1 c D ρ₀ ρ₁ θ = 0) ∧
      (∀ θ, pertEqExact c D ρ₀ ρ₁ θ = 0) := by
  intro ρ₀ ρ₁
  have hρ₀_cd : ContDiff ℝ ⊤ ρ₀ := gibbsDensity_contDiff c D π α₁ α₂
  have hρ₀_c1 : ContDiff ℝ 1 ρ₀ := gibbsDensity_contDiff c D π α₁ α₂
  have hρ₀_per : Function.Periodic ρ₀ (2 * π) := gibbsDensity_periodic c D π α₁ α₂
  have hρ₁_cd : ContDiff ℝ 2 ρ₁ := deriv_gibbs_c2 c D α₁ α₂
  have hρ₁_per : Function.Periodic ρ₁ (2 * π) :=
    periodic_deriv hρ₀_per (hρ₀_cd.differentiable (by decide))
  have hρ₁_mean : ∫ θ in (0 : ℝ)..(2 * π), ρ₁ θ = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hρ₀_cd.differentiable (by decide) x)
        (ci hρ₀_c1.continuous_deriv_one 0 (2 * π))]
    have hp := hρ₀_per 0; rw [zero_add] at hp; linarith
  obtain ⟨ha1_1, ha2_1⟩ := alpha_deriv_gibbs c D α₁ α₂ h1 h2
  have hA1 : ∀ θ, actionResidual1 c D ρ₀ ρ₁ θ = 0 := fun θ ↦ by
    have hfun0 : (fun s ↦ deriv ρ₀ s / (2 * ρ₀ s)) = fun s ↦ effectiveDrift c π ρ₀ s / D := by
      ext s
      have hρ0_ne : gibbsDensity c D π α₁ α₂ s ≠ 0 := (gibbsDensity_pos c D π α₁ α₂ s).ne'
      have hD_ne : D ≠ 0 := hD.ne'
      rw [deriv_gibbsDensity_pi c D α₁ α₂ s, effectiveDrift_gibbs_pi c D α₁ α₂ h1 h2 s]
      dsimp only [ρ₀]; field_simp; ring
    have hd_eq := congrArg (fun f ↦ deriv f θ) hfun0
    have hdrift : effectiveDrift c π ρ₁ θ / D =
        deriv (fun s ↦ effectiveDrift c π ρ₀ s / D) θ := by
      rw [effectiveDrift_pi_eq_trig c (ci hρ₁_cd.continuous 0 (2 * π)) θ, ha1_1, ha2_1,
        deriv_div_const, deriv_effectiveDrift_gibbs_pi c D α₁ α₂ h1 h2 θ]
    have hratio : (1 / 2 : ℝ) * deriv (fun s ↦ ρ₁ s / ρ₀ s) θ =
        deriv (fun s ↦ deriv ρ₀ s / (2 * ρ₀ s)) θ := by
      have h1_fun : (fun s ↦ (1 / 2 : ℝ) * (ρ₁ s / ρ₀ s)) = fun s ↦ deriv ρ₀ s / (2 * ρ₀ s) := by
        ext s; dsimp only [ρ₁]; ring
      rw [← h1_fun, deriv_const_mul_field]
    rw [actionResidual1_apply, hratio, hd_eq, hdrift, sub_self]
  have hpert : ∀ θ, pertEqExact c D ρ₀ ρ₁ θ = 0 := fun θ ↦ by
    rw [pertEqExact_eq_neg_two_mul_actionResidual1 c D α₁ α₂ hD h1 h2 hρ₁_cd hρ₁_per θ,
      show actionResidual1 c D ρ₀ ρ₁ = fun _ ↦ (0 : ℝ) from funext hA1,
      show (fun θ₁ ↦ ρ₀ θ₁ * (0 : ℝ) * Real.sin (θ - θ₁)) = fun _ ↦ (0 : ℝ) from
        funext fun _ ↦ by ring]
    simp
  exact ⟨hρ₁_per, hρ₁_mean, hA1, hpert⟩

/-- Disproof of the linearized Euler–Lagrange identity (Eq. (61), `:607`) lacking the factor `2` in
`(d/dω)|_{ω=0} (F_ρ²)`: for `c = 1`, `D = 1`, `k = 0`, `ρ₀ = gibbsDensity 1 1 π r 0`, and
`ρ₁ = deriv ρ₀`, the true derivative at `θ = π / 4` is `0` while the literal formula is
`-2 r² ρ₀(π/4)² < 0`. -/
theorem erratum_firstOrderEL_factor_two :
    ¬ (∀ (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (k θ : ℝ),
      0 < c → 0 < D → IsRingDensity ρ₀ → ContDiff ℝ 2 ρ₀ → ContDiff ℝ 2 ρ₁ →
      Function.Periodic ρ₁ (2 * π) → (∫ t in (0 : ℝ)..(2 * π), ρ₁ t = 0) →
      (∀ t, eulerLagrangeResidual c D π 0 k ρ₀ t = 0) →
      deriv (fun ω ↦ (ρ₀ θ + ω * ρ₁ θ) ^ 2 *
          eulerLagrangeResidual c D π ω k (fun t ↦ ρ₀ t + ω * ρ₁ t) θ) 0 =
        deriv ρ₀ θ * deriv ρ₁ θ / 2 +
          (2 * ρ₀ θ * ρ₁ θ * effectiveDrift c π ρ₀ θ ^ 2 +
            ρ₀ θ ^ 2 * effectiveDrift c π ρ₀ θ * effectiveDrift c π ρ₁ θ) / D ^ 2 +
          k * ρ₀ θ * ρ₁ θ -
          (ρ₁ θ * deriv (deriv ρ₀) θ + deriv (deriv ρ₁) θ * ρ₀ θ) / 2 +
          (2 * ρ₀ θ * ρ₁ θ * deriv (effectiveDrift c π ρ₀) θ +
            ρ₀ θ ^ 2 * deriv (effectiveDrift c π ρ₁) θ) / D -
          (4 * c / D) * ρ₀ θ ^ 2 * ∫ θ₁ in (0 : ℝ)..(2 * π),
            Real.sin (θ - θ₁) * ρ₀ θ₁ * actionResidual1 c D ρ₀ ρ₁ θ₁) := by
  intro hall
  obtain ⟨r, ⟨hr_pos, _⟩, ha1, ha2⟩ := selfConsistent_witness_one_one
  let ρ₀ := gibbsDensity 1 1 π r 0
  let ρ₁ := deriv ρ₀
  have hρ₀_c2 : ContDiff ℝ 2 ρ₀ := gibbsDensity_contDiff 1 1 π r 0
  have hρ₁_cd : ContDiff ℝ 2 ρ₁ := deriv_gibbs_c2 1 1 r 0
  obtain ⟨hρ₁_per, hρ₁_mean, hA1_zero, hpert_zero⟩ :=
    goldstone_solves_pertEqExact 1 1 r 0 zero_lt_one ha1 ha2
  obtain ⟨ha1_1, ha2_1⟩ := alpha_deriv_gibbs 1 1 r 0 ha1 ha2
  have hEL0 : ∀ t, eulerLagrangeResidual 1 1 π 0 0 ρ₀ t = 0 := fun t ↦
    (hasDerivAt_eulerLagrangeResidual_zero 1 1 r 0 zero_lt_one ha1 ha2 hρ₁_cd hρ₁_per rfl
      (hasDerivAt_const 0 0) t).1
  have hgd := (hasDerivAt_eulerLagrangeResidual_zero 1 1 r 0 zero_lt_one ha1 ha2 hρ₁_cd hρ₁_per
    rfl (hasDerivAt_const 0 0) (π / 4)).2
  have hlhs : deriv (fun ω ↦ (ρ₀ (π / 4) + ω * ρ₁ (π / 4)) ^ 2 *
      eulerLagrangeResidual 1 1 π ω 0 (fun t ↦ ρ₀ t + ω * ρ₁ t) (π / 4)) 0 = 0 := by
    have hb : HasDerivAt (fun ω ↦ (ρ₀ (π / 4) + ω * ρ₁ (π / 4)) ^ 2)
        (2 * ρ₀ (π / 4) * ρ₁ (π / 4)) 0 :=
      ((hasDerivAt_affine (ρ₀ (π / 4)) (ρ₁ (π / 4)) 0).fun_pow 2).congr_deriv (by simp)
    have hEL_0 : eulerLagrangeResidual 1 1 π 0 0 (fun t ↦ ρ₀ t + 0 * ρ₁ t) (π / 4) = 0 := by
      simpa using hEL0 (π / 4)
    have hp := hb.fun_mul hgd
    rw [hEL_0, hpert_zero (π / 4)] at hp
    simp only [mul_zero, zero_mul, add_zero] at hp
    have hpd := hp.deriv; dsimp only [ρ₀] at hpd ⊢; exact hpd
  have hfalse := hall 1 1 ρ₀ ρ₁ 0 (π / 4) zero_lt_one zero_lt_one
    (isRingDensity_gibbsDensity 1 1 π r 0) hρ₀_c2 hρ₁_cd hρ₁_per hρ₁_mean hEL0
  rw [hlhs, show actionResidual1 1 1 ρ₀ ρ₁ = fun _ ↦ (0 : ℝ) from funext hA1_zero] at hfalse
  simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, sub_zero, one_pow,
    div_one] at hfalse
  have hdr0 : deriv ρ₀ (π / 4) = ρ₀ (π / 4) * (-4 * r * Real.sin (π / 4)) := by
    rw [deriv_gibbsDensity_pi 1 1 r 0 (π / 4)]; ring
  have hdr0' : deriv (deriv ρ₀) (π / 4) =
      ρ₀ (π / 4) * (16 * r ^ 2 * Real.sin (π / 4) ^ 2 - 4 * r * Real.cos (π / 4)) := by
    rw [deriv_deriv_gibbsDensity_pi 1 1 r 0 (π / 4)]; ring
  have hdr1' : deriv (deriv ρ₁) (π / 4) =
      ρ₀ (π / 4) * (-64 * r ^ 3 * Real.sin (π / 4) ^ 3 +
        48 * r ^ 2 * Real.sin (π / 4) * Real.cos (π / 4) + 4 * r * Real.sin (π / 4)) := by
    have hd1 : deriv ρ₁ = fun t ↦ deriv ρ₀ t * 4 * (-r * Real.sin t) +
        ρ₀ t * 4 * (-r * Real.cos t) := by
      ext t; rw [show ρ₁ = fun s ↦ ρ₀ s * 4 * (-r * Real.sin s) from
        funext fun s ↦ (deriv_gibbsDensity_pi 1 1 r 0 s).trans (by ring)]
      have hd := ((hasDerivAt_gibbsDensity_pi 1 1 r 0 t).mul_const 4).fun_mul
        ((Real.hasDerivAt_sin t).const_mul (-r))
      exact (hd.congr_deriv (by rw [deriv_gibbsDensity_pi 1 1 r 0 t])).deriv
    rw [hd1]
    have hd2 := (((hρ₀_c2.differentiable_deriv_two (π / 4)).hasDerivAt.mul_const 4).fun_mul
        ((Real.hasDerivAt_sin (π / 4)).const_mul (-r))).fun_add
      (((hasDerivAt_gibbsDensity_pi 1 1 r 0 (π / 4)).mul_const 4).fun_mul
        ((Real.hasDerivAt_cos (π / 4)).const_mul (-r)))
    rw [hd2.deriv, deriv_gibbsDensity_pi 1 1 r 0 (π / 4),
      deriv_deriv_gibbsDensity_pi 1 1 r 0 (π / 4)]
    have hsc := Real.sin_sq_add_cos_sq (π / 4); ring_nf at hsc ⊢; nlinarith
  have hF0 : effectiveDrift 1 π ρ₀ (π / 4) = -2 * r * Real.sin (π / 4) := by
    rw [effectiveDrift_gibbs_pi 1 1 r 0 ha1 ha2 (π / 4)]; ring
  have hF1 : effectiveDrift 1 π ρ₁ (π / 4) = -2 * r * Real.cos (π / 4) := by
    rw [effectiveDrift_pi_eq_trig 1 (ci hρ₁_cd.continuous 0 (2 * π)) (π / 4), ha1_1, ha2_1]; ring
  have hdF0 : deriv (effectiveDrift 1 π ρ₀) (π / 4) = -2 * r * Real.cos (π / 4) := by
    rw [deriv_effectiveDrift_gibbs_pi 1 1 r 0 ha1 ha2 (π / 4)]; ring
  have hdF1 : deriv (effectiveDrift 1 π ρ₁) (π / 4) = 2 * r * Real.sin (π / 4) := by
    rw [deriv_effectiveDrift_pi 1 (ci hρ₁_cd.continuous 0 (2 * π)) (π / 4), ha1_1, ha2_1]; ring
  have hρ₁_val : ρ₁ (π / 4) = ρ₀ (π / 4) * (-4 * r * Real.sin (π / 4)) := hdr0
  have hdr1 : deriv ρ₁ (π / 4) = deriv (deriv ρ₀) (π / 4) := rfl
  rw [hρ₁_val, hdr1, hdr0, hdr0', hdr1', hF0, hF1, hdF0, hdF1] at hfalse
  have hsc : Real.sin (π / 4) * Real.cos (π / 4) = 1 / 2 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four, ← sq, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsc2 := Real.sin_sq_add_cos_sq (π / 4)
  have hρ0_pos := gibbsDensity_pos 1 1 π r 0 (π / 4)
  have hfalse2 : (0 : ℝ) =
      -4 * r ^ 2 * ρ₀ (π / 4) ^ 2 * (Real.sin (π / 4) * Real.cos (π / 4)) := by
    nlinarith [hfalse, hsc2]
  rw [hsc] at hfalse2
  have hpos2 : 0 < 4 * r ^ 2 * ρ₀ (π / 4) ^ 2 * (1 / 2 : ℝ) := by positivity
  linarith

/-- Disproof of the literal `pertEqPaper` equation (`2c/D` in the first bracket of `pertG`,
Eq. (78), `:651`) as the first-order linearized Euler–Lagrange equation around a self-consistent
stationary Gibbs density: on the Goldstone mode `ρ₁ = deriv ρ₀` of `gibbsDensity 1 1 π r 0`
(`0 < r`), the Euler–Lagrange Gateaux derivative vanishes identically while
`pertEqPaper 1 1 ρ₀ ρ₁ (π/4) ≠ 0`. -/
theorem erratum_pertG_factor_two :
    ¬ (∀ (c D α₁ α₂ : ℝ) (ρ₁ : ℝ → ℝ) (θ : ℝ),
      0 < c → 0 < D → alpha1 (gibbsDensity c D π α₁ α₂) = α₁ →
      alpha2 (gibbsDensity c D π α₁ α₂) = α₂ →
      ContDiff ℝ 2 ρ₁ → Function.Periodic ρ₁ (2 * π) → (∫ t in (0 : ℝ)..(2 * π), ρ₁ t = 0) →
      (∀ t, deriv (fun ω ↦ eulerLagrangeResidual c D π ω 0
        (fun s ↦ gibbsDensity c D π α₁ α₂ s + ω * ρ₁ s) t) 0 = 0) →
      pertEqPaper c D (gibbsDensity c D π α₁ α₂) ρ₁ θ = 0) := by
  intro hall
  obtain ⟨r, ⟨hr_pos, _⟩, ha1, ha2⟩ := selfConsistent_witness_one_one
  let ρ₀ := gibbsDensity 1 1 π r 0
  let ρ₁ := deriv ρ₀
  have hρ₁_cd : ContDiff ℝ 2 ρ₁ := deriv_gibbs_c2 1 1 r 0
  obtain ⟨hρ₁_per, hρ₁_mean, _, hpert_zero⟩ :=
    goldstone_solves_pertEqExact 1 1 r 0 zero_lt_one ha1 ha2
  obtain ⟨ha1_1, ha2_1⟩ := alpha_deriv_gibbs 1 1 r 0 ha1 ha2
  have hgateaux : ∀ t, deriv (fun ω ↦ eulerLagrangeResidual 1 1 π ω 0
      (fun s ↦ ρ₀ s + ω * ρ₁ s) t) 0 = 0 := fun t ↦ by
    have hd := (hasDerivAt_eulerLagrangeResidual_zero 1 1 r 0 zero_lt_one ha1 ha2 hρ₁_cd hρ₁_per
      rfl (hasDerivAt_const 0 0) t).2.deriv
    rw [hpert_zero t, mul_zero] at hd; exact hd
  have hpaper := hall 1 1 r 0 ρ₁ (π / 4) zero_lt_one zero_lt_one ha1 ha2 hρ₁_cd hρ₁_per hρ₁_mean
    hgateaux
  have hdiff := pertEqExact_sub_pertEqPaper 1 1 ρ₀ ρ₁ (π / 4)
  rw [hpert_zero (π / 4), hpaper, sub_zero, ha1, ha2, ha1_1, ha2_1] at hdiff
  have hsin : 0 < Real.sin (π / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hcos : 0 < Real.cos (π / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hρ0p := gibbsDensity_pos 1 1 π r 0 (π / 4)
  nlinarith [mul_pos (mul_pos hr_pos hsin) (mul_pos hr_pos hcos)]

private lemma alpha1_smul (C : ℝ) (ρ : ℝ → ℝ) : alpha1 (C • ρ) = C * alpha1 ρ := by
  simp [alpha1_apply, mul_assoc]

private lemma alpha2_smul (C : ℝ) (ρ : ℝ → ℝ) : alpha2 (C • ρ) = C * alpha2 ρ := by
  simp [alpha2_apply, mul_assoc]

private lemma alpha3_smul (C : ℝ) (ρ : ℝ → ℝ) : alpha3 (C • ρ) = C * alpha3 ρ := by
  simp [alpha3_apply, mul_assoc]

private lemma alpha4_smul (C : ℝ) (ρ : ℝ → ℝ) : alpha4 (C • ρ) = C * alpha4 ρ := by
  simp [alpha4_apply, mul_assoc]

private lemma alpha5_smul (C : ℝ) (ρ : ℝ → ℝ) : alpha5 (C • ρ) = C * alpha5 ρ := by
  simp [alpha5_apply, mul_assoc]

/-- Linear homogeneity of `pertOp` under scalar rescaling `ρ₁ ↦ C • ρ₁`. -/
theorem pertOp_smul (c D C : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertOp c D ρ₀ (C • ρ₁) θ = C * pertOp c D ρ₀ ρ₁ θ := by
  rw [pertOp_apply, pertOp_apply]
  have hd1 : deriv (C • ρ₁) = fun t ↦ C * deriv ρ₁ t := funext fun _ ↦ deriv_const_mul_field C
  have hd1' : deriv (C • ρ₁) θ = C * deriv ρ₁ θ := congrFun hd1 θ
  have hd2 : deriv (deriv (C • ρ₁)) θ = C * deriv (deriv ρ₁) θ := by
    rw [hd1, deriv_const_mul_field]
  simp only [Pi.smul_apply, smul_eq_mul, hd1', hd2]; ring

/-- Linear homogeneity of `pertGExact` under scalar rescaling `ρ₁ ↦ C • ρ₁`. -/
theorem pertGExact_smul (c D C : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertGExact c D ρ₀ (C • ρ₁) θ = C * pertGExact c D ρ₀ ρ₁ θ := by
  rw [pertGExact_apply, pertGExact_apply, alpha1_smul, alpha2_smul, alpha3_smul, alpha4_smul,
    alpha5_smul]; ring

/-- Linear homogeneity of `pertG` under scalar rescaling `ρ₁ ↦ C • ρ₁`. -/
theorem pertG_smul (c D C : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertG c D ρ₀ (C • ρ₁) θ = C * pertG c D ρ₀ ρ₁ θ := by
  rw [pertG_apply, pertG_apply, alpha1_smul, alpha2_smul, alpha3_smul, alpha4_smul,
    alpha5_smul]; ring

/-- Rescaling invariance of `pertEqExact` under `ρ₁ ↦ C • ρ₁`. -/
theorem pertEqExact_smul (c D C : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertEqExact c D ρ₀ (C • ρ₁) θ = C * pertEqExact c D ρ₀ ρ₁ θ := by
  rw [pertEqExact_apply, pertEqExact_apply, pertOp_smul, pertGExact_smul]; ring

/-- Rescaling invariance of `pertEqPaper` under `ρ₁ ↦ C • ρ₁`. -/
theorem pertEqPaper_smul (c D C : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertEqPaper c D ρ₀ (C • ρ₁) θ = C * pertEqPaper c D ρ₀ ρ₁ θ := by
  rw [pertEqPaper_apply, pertEqPaper_apply, pertOp_smul, pertG_smul]; ring

/-! ### Homogeneous basis, Wronskian, variation of parameters, periodicity, parity -/

private lemma gibbsZ_mul_gibbsDensity_eq_exp (c D α₁ α₂ θ : ℝ) :
    gibbsZ c D π α₁ α₂ * gibbsDensity c D π α₁ α₂ θ =
      Real.exp ((4 * c / D) * (α₁ * Real.cos θ + α₂ * Real.sin θ)) := by
  rw [gibbsDensity_apply, mul_div_cancel₀ _ (gibbsZ_pos c D π α₁ α₂).ne',
    Real.cos_sub_pi, Real.sin_sub_pi]
  congr 1; ring

private lemma deriv_homogY0 (c D α₁ α₂ θ : ℝ) :
    deriv (homogY0 c D α₁ α₂) θ =
      gibbsZ c D π α₁ α₂ * Real.exp (-(4 * c / D) * α₁) * deriv (gibbsDensity c D π α₁ α₂) θ := by
  rw [show homogY0 c D α₁ α₂ = fun t ↦
      (gibbsZ c D π α₁ α₂ * Real.exp (-(4 * c / D) * α₁)) * gibbsDensity c D π α₁ α₂ t from
    funext fun t ↦ by rw [homogY0_apply]; ring, deriv_const_mul_field]

private lemma deriv_homogY1 (c D α₁ α₂ θ : ℝ) :
    deriv (homogY1 c D α₁ α₂) θ =
      gibbsZ c D π α₁ α₂ * deriv (gibbsDensity c D π α₁ α₂) θ *
        (∫ θ₁ in (0 : ℝ)..θ, Real.exp (-(4 * c / D) * (α₁ * Real.cos θ₁ + α₂ * Real.sin θ₁))) +
        1 := by
  let L : ℝ → ℝ := fun t ↦
    ∫ θ₁ in (0 : ℝ)..t, Real.exp (-(4 * c / D) * (α₁ * Real.cos θ₁ + α₂ * Real.sin θ₁))
  have hL_cont : Continuous fun θ₁ : ℝ ↦
      Real.exp (-(4 * c / D) * (α₁ * Real.cos θ₁ + α₂ * Real.sin θ₁)) := by fun_prop
  have hL_d : HasDerivAt L
      (Real.exp (-(4 * c / D) * (α₁ * Real.cos θ + α₂ * Real.sin θ))) θ :=
    intervalIntegral.integral_hasDerivAt_right (ci hL_cont 0 θ)
      (hL_cont.stronglyMeasurableAtFilter volume (𝓝 θ)) hL_cont.continuousAt
  rw [show homogY1 c D α₁ α₂ =
      fun t ↦ gibbsZ c D π α₁ α₂ * gibbsDensity c D π α₁ α₂ t * L t from
    funext (homogY1_apply c D α₁ α₂)]
  have hd :=
    ((hasDerivAt_gibbsDensity_pi c D α₁ α₂ θ).const_mul (gibbsZ c D π α₁ α₂)).fun_mul hL_d
  rw [hd.deriv, deriv_gibbsDensity_pi c D α₁ α₂ θ,
    gibbsZ_mul_gibbsDensity_eq_exp c D α₁ α₂ θ, ← Real.exp_add,
    show (4 * c / D) * (α₁ * Real.cos θ + α₂ * Real.sin θ) +
        -(4 * c / D) * (α₁ * Real.cos θ + α₂ * Real.sin θ) = 0 by ring,
    Real.exp_zero]

/-- The first homogeneous basis function `homogY0` solves `pertOp c D ρ₀ y θ = 0` when
`ρ₀ = gibbsDensity c D π α₁ α₂` is self-consistent. -/
theorem homogY0_solves_pertOp (c D α₁ α₂ : ℝ)
    (h1 : alpha1 (gibbsDensity c D π α₁ α₂) = α₁)
    (h2 : alpha2 (gibbsDensity c D π α₁ α₂) = α₂) (θ : ℝ) :
    pertOp c D (gibbsDensity c D π α₁ α₂) (homogY0 c D α₁ α₂) θ = 0 := by
  have hd1 : deriv (homogY0 c D α₁ α₂) = fun t ↦
      (gibbsZ c D π α₁ α₂ * Real.exp (-(4 * c / D) * α₁)) *
        deriv (gibbsDensity c D π α₁ α₂) t := funext (deriv_homogY0 c D α₁ α₂)
  rw [pertOp_apply, hd1, deriv_const_mul_field]; dsimp only
  rw [deriv_gibbsDensity_pi c D α₁ α₂ θ, deriv_deriv_gibbsDensity_pi c D α₁ α₂ θ,
    homogY0_apply, h1, h2]; ring

/-- The second homogeneous basis function `homogY1` solves `pertOp c D ρ₀ y θ = 0` when
`ρ₀ = gibbsDensity c D π α₁ α₂` is self-consistent. -/
theorem homogY1_solves_pertOp (c D α₁ α₂ : ℝ)
    (h1 : alpha1 (gibbsDensity c D π α₁ α₂) = α₁)
    (h2 : alpha2 (gibbsDensity c D π α₁ α₂) = α₂) (θ : ℝ) :
    pertOp c D (gibbsDensity c D π α₁ α₂) (homogY1 c D α₁ α₂) θ = 0 := by
  let L : ℝ → ℝ := fun t ↦
    ∫ θ₁ in (0 : ℝ)..t, Real.exp (-(4 * c / D) * (α₁ * Real.cos θ₁ + α₂ * Real.sin θ₁))
  let E : ℝ := Real.exp (-(4 * c / D) * (α₁ * Real.cos θ + α₂ * Real.sin θ))
  have hL_cont : Continuous fun θ₁ : ℝ ↦
      Real.exp (-(4 * c / D) * (α₁ * Real.cos θ₁ + α₂ * Real.sin θ₁)) := by fun_prop
  have hL_d : HasDerivAt L E θ :=
    intervalIntegral.integral_hasDerivAt_right (ci hL_cont 0 θ)
      (hL_cont.stronglyMeasurableAtFilter volume (𝓝 θ)) hL_cont.continuousAt
  have hy_d2 : deriv (deriv (homogY1 c D α₁ α₂)) θ =
      gibbsZ c D π α₁ α₂ * deriv (deriv (gibbsDensity c D π α₁ α₂)) θ * L θ +
        gibbsZ c D π α₁ α₂ * deriv (gibbsDensity c D π α₁ α₂) θ * E := by
    rw [show deriv (homogY1 c D α₁ α₂) =
        fun t ↦ gibbsZ c D π α₁ α₂ * deriv (gibbsDensity c D π α₁ α₂) t * L t + 1 from
      funext (deriv_homogY1 c D α₁ α₂)]
    have hρc2 : ContDiff ℝ 2 (gibbsDensity c D π α₁ α₂) := gibbsDensity_contDiff c D π α₁ α₂
    exact ((((hρc2.differentiable_deriv_two θ).hasDerivAt.const_mul
      (gibbsZ c D π α₁ α₂)).fun_mul hL_d).add_const 1).deriv
  have hexp : gibbsZ c D π α₁ α₂ * gibbsDensity c D π α₁ α₂ θ * E = 1 := by
    dsimp only [E]
    rw [gibbsZ_mul_gibbsDensity_eq_exp c D α₁ α₂ θ, ← Real.exp_add,
      show (4 * c / D) * (α₁ * Real.cos θ + α₂ * Real.sin θ) +
          -(4 * c / D) * (α₁ * Real.cos θ + α₂ * Real.sin θ) = 0 by ring,
      Real.exp_zero]
  have hL_eq : (∫ θ₁ in (0 : ℝ)..θ,
      Real.exp (-(4 * c / D) * (α₁ * Real.cos θ₁ + α₂ * Real.sin θ₁))) = L θ := rfl
  have hZE : gibbsZ c D π α₁ α₂ * (gibbsDensity c D π α₁ α₂ θ * (4 * c / D) *
      (α₂ * Real.cos θ - α₁ * Real.sin θ)) * E =
      (4 * c / D) * (α₂ * Real.cos θ - α₁ * Real.sin θ) := by
    calc gibbsZ c D π α₁ α₂ * (gibbsDensity c D π α₁ α₂ θ * (4 * c / D) *
          (α₂ * Real.cos θ - α₁ * Real.sin θ)) * E
        = (gibbsZ c D π α₁ α₂ * gibbsDensity c D π α₁ α₂ θ * E) *
          ((4 * c / D) * (α₂ * Real.cos θ - α₁ * Real.sin θ)) := by ring
      _ = (4 * c / D) * (α₂ * Real.cos θ - α₁ * Real.sin θ) := by rw [hexp, one_mul]
  rw [pertOp_apply, hy_d2, deriv_homogY1 c D α₁ α₂ θ, homogY1_apply, hL_eq,
    deriv_gibbsDensity_pi c D α₁ α₂ θ, deriv_deriv_gibbsDensity_pi c D α₁ α₂ θ, h1, h2, hZE]
  ring

/-- Exact Wronskian identity `y₁ y₀' - y₀ y₁' = - y₀` for the homogeneous basis. -/
theorem wronskian_homogY1_homogY0 (c D α₁ α₂ θ : ℝ) :
    homogY1 c D α₁ α₂ θ * deriv (homogY0 c D α₁ α₂) θ -
        homogY0 c D α₁ α₂ θ * deriv (homogY1 c D α₁ α₂) θ =
      -homogY0 c D α₁ α₂ θ := by
  rw [deriv_homogY0, deriv_homogY1, homogY1_apply, homogY0_apply]; ring

/-- Variation-of-parameters verification: for any positive `C^2` profile `ρ₀` and continuous
source `g`, `y = pertSolution ρ₀ g c₀tilde c₁` solves
`-y''(θ) + (ρ₀'(θ) / ρ₀(θ)) y'(θ) + (ρ₀' / ρ₀)'(θ) y(θ) + g(θ) = 0`. -/
theorem pertSolution_solves_ode {ρ₀ g : ℝ → ℝ} (hρ₀_cd : ContDiff ℝ 2 ρ₀)
    (hρ₀_pos : ∀ t, 0 < ρ₀ t) (hg : Continuous g) (c₀tilde c₁ θ : ℝ) :
    -deriv (deriv (pertSolution ρ₀ g c₀tilde c₁)) θ +
        (deriv ρ₀ θ / ρ₀ θ) * deriv (pertSolution ρ₀ g c₀tilde c₁) θ +
        deriv (fun t ↦ deriv ρ₀ t / ρ₀ t) θ * pertSolution ρ₀ g c₀tilde c₁ θ + g θ = 0 := by
  let H : ℝ → ℝ := fun t ↦ ∫ θ₁ in (0 : ℝ)..t, (ρ₀ θ₁)⁻¹
  let G : ℝ → ℝ := fun t ↦ ∫ θ₂ in (0 : ℝ)..t, g θ₂
  let J : ℝ → ℝ := fun t ↦ ∫ θ₂ in (0 : ℝ)..t, g θ₂ * H θ₂
  let Q : ℝ → ℝ := fun t ↦ c₀tilde + c₁ * H t + H t * G t - J t
  have hinv_cont : Continuous fun t ↦ (ρ₀ t)⁻¹ := hρ₀_cd.continuous.inv₀ fun t ↦ (hρ₀_pos t).ne'
  have hH_d : ∀ t, HasDerivAt H (ρ₀ t)⁻¹ t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (ci hinv_cont 0 t)
      (hinv_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hinv_cont.continuousAt
  have hG_d : ∀ t, HasDerivAt G (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (ci hg 0 t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun t ↦ (hH_d t).continuousAt
  have hJ_cont : Continuous fun t ↦ g t * H t := hg.mul hH_cont
  have hJ_d : ∀ t, HasDerivAt J (g t * H t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (ci hJ_cont 0 t)
      (hJ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hJ_cont.continuousAt
  have hQ_d : ∀ t, HasDerivAt Q ((c₁ + G t) * (ρ₀ t)⁻¹) t := fun t ↦
    ((((hasDerivAt_const t c₀tilde).fun_add ((hH_d t).const_mul c₁)).fun_add
      ((hH_d t).fun_mul (hG_d t))).fun_sub (hJ_d t)).congr_deriv (by ring)
  have hy_eq : pertSolution ρ₀ g c₀tilde c₁ = fun t ↦ ρ₀ t * Q t := by
    ext t; rw [pertSolution_apply]
  have hy_d1 : deriv (pertSolution ρ₀ g c₀tilde c₁) =
      fun t ↦ (deriv ρ₀ t / ρ₀ t) * pertSolution ρ₀ g c₀tilde c₁ t + (c₁ + G t) := by
    ext t; have hne : ρ₀ t ≠ 0 := (hρ₀_pos t).ne'
    rw [hy_eq, ((hρ₀_cd.differentiable (by decide) t).hasDerivAt.fun_mul (hQ_d t)).deriv]
    field_simp
  have hratio_d : DifferentiableAt ℝ (fun t ↦ deriv ρ₀ t / ρ₀ t) θ :=
    (hρ₀_cd.differentiable_deriv_two θ).div (hρ₀_cd.differentiable (by decide) θ) (hρ₀_pos θ).ne'
  have hy_d1_at : DifferentiableAt ℝ (pertSolution ρ₀ g c₀tilde c₁) θ := by
    rw [hy_eq]; exact (hρ₀_cd.differentiable (by decide) θ).mul (hQ_d θ).differentiableAt
  have hy_d2 : deriv (deriv (pertSolution ρ₀ g c₀tilde c₁)) θ =
      deriv (fun t ↦ deriv ρ₀ t / ρ₀ t) θ * pertSolution ρ₀ g c₀tilde c₁ θ +
        (deriv ρ₀ θ / ρ₀ θ) * deriv (pertSolution ρ₀ g c₀tilde c₁) θ + g θ := by
    have hval := congrFun hy_d1 θ; rw [hy_d1]
    exact (((hratio_d.hasDerivAt.fun_mul hy_d1_at.hasDerivAt).fun_add
      ((hasDerivAt_const θ c₁).fun_add (hG_d θ))).congr_deriv (by rw [hval]; ring)).deriv
  linarith

/-- Specialization of `pertSolution_solves_ode` to a self-consistent stationary Gibbs density:
`pertOp c D ρ₀ (pertSolution ρ₀ g c₀tilde c₁) θ + g θ = 0`. -/
theorem pertSolution_solves_pertOp (c D α₁ α₂ : ℝ)
    (h1 : alpha1 (gibbsDensity c D π α₁ α₂) = α₁)
    (h2 : alpha2 (gibbsDensity c D π α₁ α₂) = α₂)
    {g : ℝ → ℝ} (hg : Continuous g) (c₀tilde c₁ θ : ℝ) :
    pertOp c D (gibbsDensity c D π α₁ α₂)
        (pertSolution (gibbsDensity c D π α₁ α₂) g c₀tilde c₁) θ + g θ = 0 := by
  let ρ₀ := gibbsDensity c D π α₁ α₂
  have hρ₀_cd : ContDiff ℝ 2 ρ₀ := gibbsDensity_contDiff c D π α₁ α₂
  have hode := pertSolution_solves_ode hρ₀_cd (gibbsDensity_pos c D π α₁ α₂) hg c₀tilde c₁ θ
  have hratio : (fun t ↦ deriv ρ₀ t / ρ₀ t) =
      fun t ↦ (4 * c / D) * (α₂ * Real.cos t - α₁ * Real.sin t) := by
    ext t; have hne : gibbsDensity c D π α₁ α₂ t ≠ 0 := (gibbsDensity_pos c D π α₁ α₂ t).ne'
    rw [deriv_gibbsDensity_pi c D α₁ α₂ t]; dsimp only [ρ₀]; field_simp
  have hratio_d : deriv (fun t ↦ deriv ρ₀ t / ρ₀ t) θ =
      -(4 * c / D) * (α₁ * Real.cos θ + α₂ * Real.sin θ) := by
    rw [hratio]
    exact ((((Real.hasDerivAt_cos θ).const_mul α₂).fun_sub
      ((Real.hasDerivAt_sin θ).const_mul α₁)).const_mul (4 * c / D)).congr_deriv
      (by ring) |>.deriv
  have hratio_v : deriv ρ₀ θ / ρ₀ θ = (4 * c / D) * (α₂ * Real.cos θ - α₁ * Real.sin θ) :=
    congrFun hratio θ
  rw [pertOp_apply, h1, h2]; rw [hratio_v, hratio_d] at hode; linarith

private lemma pertOp_sub_const_mul {c D a b : ℝ} {ρ₀ u v : ℝ → ℝ} {θ : ℝ}
    (hu1 : Differentiable ℝ u) (hu2 : DifferentiableAt ℝ (deriv u) θ)
    (hv1 : Differentiable ℝ v) (hv2 : DifferentiableAt ℝ (deriv v) θ) :
    pertOp c D ρ₀ (fun t ↦ a * u t - b * v t) θ =
      a * pertOp c D ρ₀ u θ - b * pertOp c D ρ₀ v θ := by
  have hd1 : deriv (fun t ↦ a * u t - b * v t) = fun t ↦ a * deriv u t - b * deriv v t :=
    funext fun t ↦
      (((hu1 t).hasDerivAt.const_mul a).fun_sub ((hv1 t).hasDerivAt.const_mul b)).deriv
  have hd2 : deriv (deriv (fun t ↦ a * u t - b * v t)) θ =
      a * deriv (deriv u) θ - b * deriv (deriv v) θ := by
    rw [hd1]; exact ((hu2.hasDerivAt.const_mul a).fun_sub (hv2.hasDerivAt.const_mul b)).deriv
  rw [pertOp_apply, pertOp_apply, pertOp_apply, hd2, congrFun hd1 θ]; ring

/-- Disproof of the literal particular solution formula with fixed upper integration limits
`2 * π`: since both integrals are constants in `θ`, the resulting expression lies in the span of
the homogeneous basis `homogY0`, `homogY1`, so `pertOp ... + g ≠ 0` whenever `g ≠ 0` (even for
continuous, `2π`-periodic, zero-mean `g`). -/
theorem erratum_particularRho1_limits :
    ¬ (∀ (c D α₁ α₂ : ℝ) (g : ℝ → ℝ) (θ : ℝ),
      0 < c → 0 < D →
      alpha1 (gibbsDensity c D π α₁ α₂) = α₁ →
      alpha2 (gibbsDensity c D π α₁ α₂) = α₂ →
      Continuous g → Function.Periodic g (2 * π) → (∫ t in (0 : ℝ)..(2 * π), g t = 0) →
      let yP : ℝ → ℝ := fun t ↦
        homogY1 c D α₁ α₂ t * (∫ θ₁ in (0 : ℝ)..(2 * π), g θ₁) -
          homogY0 c D α₁ α₂ t *
            (∫ θ₁ in (0 : ℝ)..(2 * π), homogY1 c D α₁ α₂ θ₁ * g θ₁ / homogY0 c D α₁ α₂ θ₁)
      pertOp c D (gibbsDensity c D π α₁ α₂) yP θ + g θ = 0) := by
  intro hall
  obtain ⟨r, _, ha1, ha2⟩ := selfConsistent_witness_one_one
  let A : ℝ := ∫ θ₁ in (0 : ℝ)..(2 * π), Real.sin θ₁
  let B : ℝ :=
    ∫ θ₁ in (0 : ℝ)..(2 * π), homogY1 1 1 r 0 θ₁ * Real.sin θ₁ / homogY0 1 1 r 0 θ₁
  let L : ℝ → ℝ := fun s ↦
    ∫ θ₁ in (0 : ℝ)..s, Real.exp (-(4 * 1 / 1) * (r * Real.cos θ₁ + 0 * Real.sin θ₁))
  have hc : Continuous fun θ₁ : ℝ ↦
      Real.exp (-(4 * 1 / 1) * (r * Real.cos θ₁ + 0 * Real.sin θ₁)) := by fun_prop
  have hLd : ∀ s, HasDerivAt L
      (Real.exp (-(4 * 1 / 1) * (r * Real.cos s + 0 * Real.sin s))) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (ci hc 0 s)
      (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt
  have hρc2 : ContDiff ℝ 2 (gibbsDensity 1 1 π r 0) := gibbsDensity_contDiff 1 1 π r 0
  have h1d : Differentiable ℝ (homogY1 1 1 r 0) := fun s ↦ by
    rw [show homogY1 1 1 r 0 = fun u ↦ gibbsZ 1 1 π r 0 * gibbsDensity 1 1 π r 0 u * L u from
      funext (homogY1_apply 1 1 r 0)]
    exact (((hasDerivAt_gibbsDensity_pi 1 1 r 0 s).const_mul _).differentiableAt).mul
      (hLd s).differentiableAt
  have h0d : Differentiable ℝ (homogY0 1 1 r 0) := fun s ↦ by
    rw [show homogY0 1 1 r 0 = fun u ↦ gibbsZ 1 1 π r 0 * gibbsDensity 1 1 π r 0 u *
        Real.exp (-(4 * 1 / 1) * r) from funext (homogY0_apply 1 1 r 0)]
    exact ((hasDerivAt_gibbsDensity_pi 1 1 r 0 s).const_mul _).differentiableAt.mul_const _
  have h1dd : DifferentiableAt ℝ (deriv (homogY1 1 1 r 0)) (π / 2) := by
    rw [show deriv (homogY1 1 1 r 0) = fun s ↦
        gibbsZ 1 1 π r 0 * deriv (gibbsDensity 1 1 π r 0) s * L s + 1 from
      funext (deriv_homogY1 1 1 r 0)]
    exact (((hρc2.differentiable_deriv_two (π / 2)).const_mul _).mul
      (hLd (π / 2)).differentiableAt).add_const 1
  have h0dd : DifferentiableAt ℝ (deriv (homogY0 1 1 r 0)) (π / 2) := by
    rw [show deriv (homogY0 1 1 r 0) = fun s ↦
        gibbsZ 1 1 π r 0 * Real.exp (-(4 * 1 / 1) * r) * deriv (gibbsDensity 1 1 π r 0) s from
      funext (deriv_homogY0 1 1 r 0)]
    exact (hρc2.differentiable_deriv_two (π / 2)).const_mul _
  have hhom : pertOp 1 1 (gibbsDensity 1 1 π r 0)
      (fun t ↦ A * homogY1 1 1 r 0 t - B * homogY0 1 1 r 0 t) (π / 2) = 0 := by
    rw [pertOp_sub_const_mul h1d h1dd h0d h0dd, homogY1_solves_pertOp 1 1 r 0 ha1 ha2 (π / 2),
      homogY0_solves_pertOp 1 1 r 0 ha1 ha2 (π / 2)]; ring
  have hmean : ∫ t in (0 : ℝ)..(2 * π), Real.sin t = 0 := by
    rw [integral_sin, Real.cos_two_pi, Real.cos_zero, sub_self]
  have hfalse := hall 1 1 r 0 Real.sin (π / 2) zero_lt_one zero_lt_one ha1 ha2 Real.continuous_sin
    Real.sin_add_two_pi hmean
  dsimp only at hfalse
  rw [show (fun t ↦ homogY1 1 1 r 0 t * A - homogY0 1 1 r 0 t * B) =
      fun t ↦ A * homogY1 1 1 r 0 t - B * homogY0 1 1 r 0 t from funext fun _ ↦ by ring,
    hhom, zero_add, Real.sin_pi_div_two] at hfalse
  exact one_ne_zero hfalse

/-- Exact periodicity integration constant `c₁` eliminating secular growth of `pertSolution` at
`θ = 2π`. -/
@[nolint defsWithUnderscore]
def c1Exact (ρ₀ g : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * π), g θ * ∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹) /
      (∫ θ in (0 : ℝ)..(2 * π), (ρ₀ θ)⁻¹) -
    ∫ θ in (0 : ℝ)..(2 * π), g θ

/-- Unfolding of `c1Exact`. -/
@[simp] theorem c1Exact_apply (ρ₀ g : ℝ → ℝ) :
    c1Exact ρ₀ g =
      (∫ θ in (0 : ℝ)..(2 * π), g θ * ∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹) /
          (∫ θ in (0 : ℝ)..(2 * π), (ρ₀ θ)⁻¹) -
        ∫ θ in (0 : ℝ)..(2 * π), g θ := by rfl

/-- Boundary periodicity characterization: for positive continuous `2π`-periodic `ρ₀`,
`pertSolution ρ₀ g c₀tilde c₁ (2 * π) = pertSolution ρ₀ g c₀tilde c₁ 0 ↔ c₁ = c1Exact ρ₀ g`. -/
theorem pertSolution_periodic_bc_iff {ρ₀ : ℝ → ℝ} (g : ℝ → ℝ)
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ θ, 0 < ρ₀ θ)
    (hρ₀_per : Function.Periodic ρ₀ (2 * π)) (c₀tilde c₁ : ℝ) :
    pertSolution ρ₀ g c₀tilde c₁ (2 * π) = pertSolution ρ₀ g c₀tilde c₁ 0 ↔
      c₁ = c1Exact ρ₀ g := by
  have hinv_cont : Continuous fun θ ↦ (ρ₀ θ)⁻¹ := hρ₀_cont.inv₀ fun θ ↦ (hρ₀_pos θ).ne'
  have hH_pos : 0 < ∫ θ in (0 : ℝ)..(2 * π), (ρ₀ θ)⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos (ci hinv_cont 0 (2 * π))
      (fun θ ↦ inv_pos.mpr (hρ₀_pos θ)) Real.two_pi_pos
  have hp := hρ₀_per 0; rw [zero_add] at hp
  simp only [pertSolution_apply, intervalIntegral.integral_same, mul_zero, add_zero, sub_zero, hp]
  rw [mul_left_cancel_iff_of_pos (hρ₀_pos 0), c1Exact_apply]
  set H : ℝ := ∫ θ₁ in (0 : ℝ)..(2 * π), (ρ₀ θ₁)⁻¹
  set G : ℝ := ∫ θ₂ in (0 : ℝ)..(2 * π), g θ₂
  set J : ℝ := ∫ θ₂ in (0 : ℝ)..(2 * π), g θ₂ * ∫ θ₁ in (0 : ℝ)..θ₂, (ρ₀ θ₁)⁻¹
  have hH_ne : H ≠ 0 := hH_pos.ne'
  constructor
  · intro h
    have hlin : c₁ * H = J - H * G := by linarith
    calc c₁ = (c₁ * H) / H := (mul_div_cancel_right₀ c₁ hH_ne).symm
      _ = (J - H * G) / H := by rw [hlin]
      _ = J / H - G := by field_simp
  · intro hc1; rw [hc1]; field_simp; ring

/-- Disproof of the literal `c₁` constant formula carrying a spurious `exp(-4c α₁ / D)` factor:
on `ρ₀ = gibbsDensity 1 1 π r 0` (`0 < r`) and `g = Real.sin`, `∫ g H < 0` and `exp(-4 r) ≠ 1`, so
the literal formula fails to satisfy `y(2π) = y(0)`. -/
theorem erratum_c1Constant_factor :
    ¬ (∀ (c D α₁ α₂ : ℝ) (g : ℝ → ℝ) (c₀tilde : ℝ),
      0 < c → 0 < D →
      alpha1 (gibbsDensity c D π α₁ α₂) = α₁ →
      alpha2 (gibbsDensity c D π α₁ α₂) = α₂ →
      Continuous g → Function.Periodic g (2 * π) → (∫ θ in (0 : ℝ)..(2 * π), g θ = 0) →
      let ρ₀ := gibbsDensity c D π α₁ α₂
      let c₁ : ℝ := Real.exp (-(4 * c / D) * α₁) *
          ((∫ θ in (0 : ℝ)..(2 * π), g θ * ∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹) /
            (∫ θ in (0 : ℝ)..(2 * π), (ρ₀ θ)⁻¹)) -
        ∫ θ in (0 : ℝ)..(2 * π), g θ
      pertSolution ρ₀ g c₀tilde c₁ (2 * π) = pertSolution ρ₀ g c₀tilde c₁ 0) := by
  intro hall
  obtain ⟨r, ⟨hr_pos, _⟩, ha1, ha2⟩ := selfConsistent_witness_one_one
  let ρ₀ := gibbsDensity 1 1 π r 0
  have hρ₀_cont : Continuous ρ₀ := (gibbsDensity_contDiff 1 1 π r 0 (n := 0)).continuous
  have hmean : ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ = 0 := by
    rw [integral_sin, Real.cos_two_pi, Real.cos_zero, sub_self]
  have hfalse := hall 1 1 r 0 Real.sin 0 zero_lt_one zero_lt_one ha1 ha2 Real.continuous_sin
    Real.sin_add_two_pi hmean
  dsimp only at hfalse
  rw [pertSolution_periodic_bc_iff Real.sin hρ₀_cont (gibbsDensity_pos 1 1 π r 0)
      (gibbsDensity_periodic 1 1 π r 0) 0 _, c1Exact_apply] at hfalse
  let H : ℝ := ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * ∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹
  let Hfn : ℝ → ℝ := fun θ ↦ ∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹
  have hinv_cont : Continuous fun θ ↦ (ρ₀ θ)⁻¹ :=
    hρ₀_cont.inv₀ fun θ ↦ (gibbsDensity_pos 1 1 π r 0 θ).ne'
  have hH_d : ∀ θ, HasDerivAt Hfn (ρ₀ θ)⁻¹ θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (ci hinv_cont 0 θ)
      (hinv_cont.stronglyMeasurableAtFilter volume (𝓝 θ)) hinv_cont.continuousAt
  have hJ_neg : H < 0 := by
    dsimp only [H]
    have hhd : ∀ θ, HasDerivAt (fun t ↦ -Real.cos t * Hfn t)
        (Real.sin θ * Hfn θ - Real.cos θ * (ρ₀ θ)⁻¹) θ := fun θ ↦
      (((Real.hasDerivAt_cos θ).fun_neg.congr_deriv (neg_neg _)).fun_mul (hH_d θ)).congr_deriv
        (by ring)
    have hH_cont : Continuous Hfn := continuous_iff_continuousAt.mpr fun t ↦ (hH_d t).continuousAt
    have h1i := ci (by fun_prop : Continuous fun θ ↦ Real.sin θ * Hfn θ) 0 (2 * π)
    have h2i := ci (by fun_prop : Continuous fun θ ↦ Real.cos θ * (ρ₀ θ)⁻¹) 0 (2 * π)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hhd θ) (h1i.sub h2i)
    have hbd : -Real.cos (2 * π) * Hfn (2 * π) - -Real.cos 0 * Hfn 0 =
        -∫ θ in (0 : ℝ)..(2 * π), (ρ₀ θ)⁻¹ := by
      simp only [Hfn, Real.cos_two_pi, Real.cos_zero, intervalIntegral.integral_same, mul_zero,
        sub_zero]; ring
    rw [hbd, intervalIntegral.integral_sub h1i h2i] at hftc
    have hpos : 0 < ∫ θ in (0 : ℝ)..(2 * π), (1 - Real.cos θ) * (ρ₀ θ)⁻¹ := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (ci (by fun_prop) 0 (2 * π))
        (fun θ hθ ↦ mul_pos ?_ (inv_pos.mpr (gibbsDensity_pos 1 1 π r 0 θ))) Real.two_pi_pos
      have hlt : Real.cos θ < 1 := by
        by_contra! hge
        obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff θ).mp (le_antisymm (Real.cos_le_one θ) hge)
        have hki0 : (0 : ℤ) < k := by
          exact_mod_cast (by nlinarith [hθ.1, Real.two_pi_pos] : (0 : ℝ) < k)
        have hki1 : k < (1 : ℤ) := by
          exact_mod_cast (by nlinarith [hθ.2, Real.two_pi_pos] : (k : ℝ) < 1)
        omega
      linarith
    have hid : ∫ θ in (0 : ℝ)..(2 * π), (1 - Real.cos θ) * (ρ₀ θ)⁻¹ =
        (∫ θ in (0 : ℝ)..(2 * π), (ρ₀ θ)⁻¹) - ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * (ρ₀ θ)⁻¹ := by
      rw [show (fun θ ↦ (1 - Real.cos θ) * (ρ₀ θ)⁻¹) =
          fun θ ↦ (ρ₀ θ)⁻¹ - Real.cos θ * (ρ₀ θ)⁻¹ from funext fun θ ↦ by ring,
        intervalIntegral.integral_sub (ci hinv_cont 0 (2 * π)) h2i]
    linarith
  have hH_pos : 0 < ∫ θ in (0 : ℝ)..(2 * π), (ρ₀ θ)⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos (ci hinv_cont 0 (2 * π))
      (fun θ ↦ inv_pos.mpr (gibbsDensity_pos 1 1 π r 0 θ)) Real.two_pi_pos
  have hexp_lt : Real.exp (-(4 * 1 / 1) * r) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hquot_neg : H / (∫ θ in (0 : ℝ)..(2 * π), (ρ₀ θ)⁻¹) < 0 :=
    div_neg_of_neg_of_pos hJ_neg hH_pos
  change Real.exp (-(4 * 1 / 1) * r) * (H / (∫ θ in (0 : ℝ)..(2 * π), (ρ₀ θ)⁻¹)) -
      ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ =
    H / (∫ θ in (0 : ℝ)..(2 * π), (ρ₀ θ)⁻¹) - ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ at hfalse
  nlinarith

/-- Existence and uniqueness of the additive constant `c₀tilde` enforcing the zero-mean
normalization `∫_0^{2π} pertSolution ρ₀ g c₀tilde c₁ θ dθ = 0`. -/
theorem existsUnique_c0tilde_zero_mean {ρ₀ g : ℝ → ℝ}
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ θ, 0 < ρ₀ θ) (hg : Continuous g) (c₁ : ℝ) :
    ∃! c₀tilde : ℝ, ∫ θ in (0 : ℝ)..(2 * π), pertSolution ρ₀ g c₀tilde c₁ θ = 0 := by
  have hinv_cont : Continuous fun θ ↦ (ρ₀ θ)⁻¹ := hρ₀_cont.inv₀ fun θ ↦ (hρ₀_pos θ).ne'
  have hH_cont : Continuous fun θ ↦ ∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹ :=
    intervalIntegral.continuous_primitive (fun a b ↦ ci hinv_cont a b) 0
  have hG_cont : Continuous fun θ ↦ ∫ θ₂ in (0 : ℝ)..θ, g θ₂ :=
    intervalIntegral.continuous_primitive (fun a b ↦ ci hg a b) 0
  have hJ_cont : Continuous fun θ ↦ ∫ θ₂ in (0 : ℝ)..θ, g θ₂ * ∫ θ₁ in (0 : ℝ)..θ₂, (ρ₀ θ₁)⁻¹ :=
    intervalIntegral.continuous_primitive (fun a b ↦ ci (hg.mul hH_cont) a b) 0
  have h0_cont : Continuous (pertSolution ρ₀ g 0 c₁) := by
    rw [show pertSolution ρ₀ g 0 c₁ = fun θ ↦ ρ₀ θ * (0 + c₁ * (∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹) +
        (∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹) * (∫ θ₂ in (0 : ℝ)..θ, g θ₂) -
        ∫ θ₂ in (0 : ℝ)..θ, g θ₂ * ∫ θ₁ in (0 : ℝ)..θ₂, (ρ₀ θ₁)⁻¹) from
      funext (pertSolution_apply ρ₀ g 0 c₁)]
    exact hρ₀_cont.mul (((continuous_const.add (continuous_const.mul hH_cont)).add
      (hH_cont.mul hG_cont)).sub hJ_cont)
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * π), ρ₀ θ :=
    intervalIntegral.intervalIntegral_pos_of_pos (ci hρ₀_cont 0 (2 * π)) hρ₀_pos Real.two_pi_pos
  have hint_split : ∀ c₀tilde,
      ∫ θ in (0 : ℝ)..(2 * π), pertSolution ρ₀ g c₀tilde c₁ θ =
        c₀tilde * (∫ θ in (0 : ℝ)..(2 * π), ρ₀ θ) +
          ∫ θ in (0 : ℝ)..(2 * π), pertSolution ρ₀ g 0 c₁ θ := fun c₀tilde ↦ by
    have heq : pertSolution ρ₀ g c₀tilde c₁ =
        fun θ ↦ c₀tilde * ρ₀ θ + pertSolution ρ₀ g 0 c₁ θ := by
      ext θ; simp only [pertSolution_apply]; ring
    rw [heq, intervalIntegral.integral_add ((ci hρ₀_cont 0 (2 * π)).const_mul c₀tilde)
        (ci h0_cont 0 (2 * π)), intervalIntegral.integral_const_mul]
  refine ⟨-(∫ θ in (0 : ℝ)..(2 * π), pertSolution ρ₀ g 0 c₁ θ) /
      (∫ θ in (0 : ℝ)..(2 * π), ρ₀ θ), ?_, ?_⟩
  · dsimp only; have hne : (∫ θ in (0 : ℝ)..(2 * π), ρ₀ θ) ≠ 0 := hint_pos.ne'
    rw [hint_split]; field_simp; ring
  · intro c₀tilde hc; rw [hint_split] at hc; exact eq_div_of_mul_eq hint_pos.ne' (by linarith)

/-- When `α₂ = 0`, `gibbsDensity c D π α₁ 0` is even around `θ = 0`. -/
theorem gibbsDensity_pi_even_of_alpha2_zero (c D α₁ θ : ℝ) :
    gibbsDensity c D π α₁ 0 (-θ) = gibbsDensity c D π α₁ 0 θ := by
  simp only [gibbsDensity_apply, Real.cos_sub_pi, Real.cos_neg, mul_zero, add_zero]

private lemma periodic_zero_mean_of_odd {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * π)) (hodd : ∀ θ, f (-θ) = -f θ) :
    ∫ θ in (0 : ℝ)..(2 * π), f θ = 0 := by
  have hshift : ∫ θ in (0 : ℝ)..(2 * π), f θ = ∫ θ in (-π)..π, f θ := by
    have hs := hper.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, show -π + 2 * π = π by ring] at hs; exact hs
  have hneg := intervalIntegral.integral_comp_neg (a := -π) (b := π) f
  rw [neg_neg] at hneg
  have hodd_int : ∫ θ in (-π)..π, f (-θ) = -∫ θ in (-π)..π, f θ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp [hodd θ]
  linarith

private lemma integral_zero_neg (f : ℝ → ℝ) (θ : ℝ) :
    ∫ t in (0 : ℝ)..(-θ), f t = -∫ t in (0 : ℝ)..θ, f (-t) := by
  rw [intervalIntegral.integral_symm (-θ) 0]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := θ) f
  rw [neg_zero] at h; rw [← h]

private lemma integral_add_two_pi {f : ℝ → ℝ} (hf : Continuous f) (θ : ℝ) :
    ∫ t in (0 : ℝ)..(θ + 2 * π), f t =
      (∫ t in (0 : ℝ)..(2 * π), f t) + ∫ t in (0 : ℝ)..θ, f (t + 2 * π) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ci hf 0 (2 * π))
      (ci hf (2 * π) (θ + 2 * π)),
    intervalIntegral.integral_comp_add_right f (2 * π) (a := 0) (b := θ), zero_add]

/-- Antisymmetry preservation: if `ρ₀` is continuous, strictly positive, `2π`-periodic, and even
(`ρ₀(-θ) = ρ₀(θ)`, e.g. `gibbsDensity c D π α₁ 0`), and `g` is continuous, `2π`-periodic, and odd
(`g(-θ) = -g(θ)`), then `f := pertSolution ρ₀ g 0 (c1Exact ρ₀ g)` is odd around `0`,
`2π`-periodic, antisymmetric around `π` (`f(2π - θ) = -f(θ)`), and automatically has zero mean
over `[0, 2π]`. -/
theorem pertSolution_odd_of_even_odd {ρ₀ g : ℝ → ℝ}
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ θ, 0 < ρ₀ θ)
    (hρ₀_per : Function.Periodic ρ₀ (2 * π)) (hρ₀_even : ∀ θ, ρ₀ (-θ) = ρ₀ θ)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * π))
    (hg_odd : ∀ θ, g (-θ) = -g θ) :
    let f := pertSolution ρ₀ g 0 (c1Exact ρ₀ g)
    (∀ θ, f (-θ) = -f θ) ∧
      Function.Periodic f (2 * π) ∧
      (∀ θ, f (2 * π - θ) = -f θ) ∧
      (∫ θ in (0 : ℝ)..(2 * π), f θ = 0) := by
  intro f
  let H : ℝ → ℝ := fun θ ↦ ∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹
  let G : ℝ → ℝ := fun θ ↦ ∫ θ₂ in (0 : ℝ)..θ, g θ₂
  let J : ℝ → ℝ := fun θ ↦ ∫ θ₂ in (0 : ℝ)..θ, g θ₂ * H θ₂
  have hH_odd : ∀ θ, H (-θ) = -H θ := fun θ ↦ by
    dsimp only [H]; rw [integral_zero_neg]; congr 1
    exact intervalIntegral.integral_congr fun θ₁ _ ↦ by simp [hρ₀_even θ₁]
  have hG_even : ∀ θ, G (-θ) = G θ := fun θ ↦ by
    dsimp only [G]; rw [integral_zero_neg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ₂ _ ↦ by simp [hg_odd θ₂]
  have hJ_odd : ∀ θ, J (-θ) = -J θ := fun θ ↦ by
    dsimp only [J]; rw [integral_zero_neg]; congr 1
    exact intervalIntegral.integral_congr fun θ₂ _ ↦ by simp [hg_odd θ₂, hH_odd θ₂]
  have hf_odd : ∀ θ, f (-θ) = -f θ := fun θ ↦ by
    dsimp only [f]; rw [pertSolution_apply, pertSolution_apply]
    change ρ₀ (-θ) * (0 + c1Exact ρ₀ g * H (-θ) + H (-θ) * G (-θ) - J (-θ)) =
      -(ρ₀ θ * (0 + c1Exact ρ₀ g * H θ + H θ * G θ - J θ))
    rw [hρ₀_even θ, hH_odd θ, hG_even θ, hJ_odd θ]; ring
  have hG_2pi : G (2 * π) = 0 := periodic_zero_mean_of_odd hg_per hg_odd
  have hinv_cont : Continuous fun θ ↦ (ρ₀ θ)⁻¹ := hρ₀_cont.inv₀ fun θ ↦ (hρ₀_pos θ).ne'
  have hH_cont : Continuous H :=
    intervalIntegral.continuous_primitive (fun a b ↦ ci hinv_cont a b) 0
  have hH_per : ∀ θ, H (θ + 2 * π) = H (2 * π) + H θ := fun θ ↦ by
    dsimp only [H]; rw [integral_add_two_pi hinv_cont θ]; congr 1
    exact intervalIntegral.integral_congr fun u _ ↦ by simp [hρ₀_per u]
  have hG_per : ∀ θ, G (θ + 2 * π) = G θ := fun θ ↦ by
    dsimp only [G]; rw [integral_add_two_pi hg_cont θ]
    change G (2 * π) + ∫ u in (0 : ℝ)..θ, g (u + 2 * π) = G θ
    rw [hG_2pi, zero_add]; exact intervalIntegral.integral_congr fun u _ ↦ by simp [hg_per u]
  have hJ_per : ∀ θ, J (θ + 2 * π) = J (2 * π) + H (2 * π) * G θ + J θ := fun θ ↦ by
    have hgH : Continuous fun u ↦ g u * H u := hg_cont.mul hH_cont
    dsimp only [J]; rw [integral_add_two_pi hgH θ]
    have hid : (fun u ↦ g (u + 2 * π) * H (u + 2 * π)) = fun u ↦ H (2 * π) * g u + g u * H u := by
      ext u; rw [hg_per u, hH_per u]; ring
    rw [hid, intervalIntegral.integral_add ((ci hg_cont 0 θ).const_mul _) (ci hgH 0 θ),
      intervalIntegral.integral_const_mul]
    change J (2 * π) + (H (2 * π) * G θ + J θ) = _; ring
  have hH_pos : 0 < H (2 * π) :=
    intervalIntegral.intervalIntegral_pos_of_pos (ci hinv_cont 0 (2 * π))
      (fun θ ↦ inv_pos.mpr (hρ₀_pos θ)) Real.two_pi_pos
  have hc1_eq : c1Exact ρ₀ g * H (2 * π) = J (2 * π) := by
    rw [c1Exact_apply]; change (J (2 * π) / H (2 * π) - G (2 * π)) * H (2 * π) = J (2 * π)
    rw [hG_2pi, sub_zero, div_mul_cancel₀ _ hH_pos.ne']
  have hf_per : Function.Periodic f (2 * π) := fun θ ↦ by
    dsimp only [f]; rw [pertSolution_apply, pertSolution_apply]
    change ρ₀ (θ + 2 * π) * (0 + c1Exact ρ₀ g * H (θ + 2 * π) +
        H (θ + 2 * π) * G (θ + 2 * π) - J (θ + 2 * π)) =
      ρ₀ θ * (0 + c1Exact ρ₀ g * H θ + H θ * G θ - J θ)
    rw [hρ₀_per θ, hH_per θ, hG_per θ, hJ_per θ]
    have halg : c1Exact ρ₀ g * (H (2 * π) + H θ) + (H (2 * π) + H θ) * G θ -
        (J (2 * π) + H (2 * π) * G θ + J θ) = c1Exact ρ₀ g * H θ + H θ * G θ - J θ := by linarith
    rw [zero_add, zero_add, halg]
  have hf_pi : ∀ θ, f (2 * π - θ) = -f θ := fun θ ↦ by
    rw [show 2 * π - θ = -θ + 2 * π by ring, hf_per (-θ), hf_odd θ]
  exact ⟨hf_odd, hf_per, hf_pi, periodic_zero_mean_of_odd hf_per hf_odd⟩

end Papers.arxiv_2406_15561
