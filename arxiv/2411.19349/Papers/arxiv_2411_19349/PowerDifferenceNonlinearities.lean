module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Nikolay A. Kudryashov,
   "Exact solutions and reductions of nonlinear Schr\"odinger equations with delay",
   arXiv:2411.19349 (v1), https://arxiv.org/abs/2411.19349v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19349.Defs
public import Papers.arxiv_2411_19349.Transformations
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Power-Difference and Factorized Delay Nonlinearities

This module formalizes Section 5.2 (items `1°`–`2°`) of `arXiv:2411.19349v1`, treating nonlinear
Schrödinger equations with constant delay `τ` whose potentials take power-difference forms
`F(|u|, |ū|) = f(|u|^p - c |ū|^p)`, factorized forms `f((|u|^p - c₁ |ū|^p) g(|u|, |ū|))`,
cubic factorizations `b(|u| - c₁ |ū|)(|u| - c₂ |ū|)`, and general quadratic potentials
`b₁ |u|² + b₂ |u| |ū| + b₃ |ū|²`.

## Main declarations

- `Papers.arxiv_2411_19349.powDiffPot`, `expTravelRate`, `expTravelWaveNum`,
  `expTravelTimeRate`, `expTravelAmp`, `expTravelPhase`, `powDiffPot_expTravel_isDelayNlsSol`,
  `cubicPow1DiffPot`, `cubicPow1DiffPot_expTravel_isDelayNlsSol`, `cubicPow2DiffPot`,
  `cubicPow2DiffPot_expTravel_isDelayNlsSol`: exponential traveling waves for
  `F(|u|, |ū|) = f(|u|^p - c |ū|^p)` (`c > 0`) and cubic specializations (Section 5.2, `1°`).
- `Papers.arxiv_2411_19349.factorPowDiffPot`, `factorPowDiffPot_expTravel_isDelayNlsSol`,
  `factorCubicPot`, `factorCubicPot_expTravel_first_isDelayNlsSol`,
  `factorCubicPot_expTravel_second_isDelayNlsSol`, `quadDelayPot`,
  `quadDelayPot_eq_factorCubicPot_of_disc_nonneg`, `quadDelayPot_pos_roots_of_disc_nonneg`,
  `quadDelayPot_expTravel_solutions_of_pos_roots`: factorized potentials, two-branch cubic
  solutions, and quadratic discriminant reduction (Section 5.2, `2°`).

## Source correspondence

- `main.tex` (`arXiv:2411.19349v1`), Section 5.2 (`1°`–`2°`,
  `\label{equ06aa}`–`\label{equ06xy}`, lines 808–855).

## Formalization Notes

- Section 5.2, `2°` (line 854): writes `b₁² - 4 b₁ b₂ ≥ 0` for the discriminant of
  `b₁ |u|² + b₂ |u| |ū| + b₃ |ū|²` instead of `b₂² - 4 b₁ b₃ ≥ 0` (plus `b₂ / b₁ < 0`,
  `b₃ / b₁ > 0` for positive roots `c₁, c₂ > 0`).
-/

open scoped Topology

@[expose] public section

namespace Papers.arxiv_2411_19349

/-! ### Private calculus helpers for exponential traveling waves -/

private lemma hasDerivAt_lin2 (a b c x : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y + b + c) a x := by
  simpa using (((hasDerivAt_id x).const_mul a).add_const b).add_const c

private lemma deriv_lin2 (a b c x : ℝ) : deriv (fun y : ℝ ↦ a * y + b + c) x = a :=
  (hasDerivAt_lin2 a b c x).deriv

private lemma differentiableAt_lin2 (a b c x : ℝ) :
    DifferentiableAt ℝ (fun y : ℝ ↦ a * y + b + c) x :=
  (hasDerivAt_lin2 a b c x).differentiableAt

private lemma hasDerivAt_exp_lin (C a b x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ C * Real.exp (a * y + b)) (C * a * Real.exp (a * x + b)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ C * Real.exp (a * y + b))
      (C * (Real.exp (a * x + b) * (a * 1))) x := by
    simpa using (((hasDerivAt_id x).const_mul a).add_const b).exp.const_mul C
  convert h1 using 1; ring

private lemma deriv_exp_lin (C a b x : ℝ) :
    deriv (fun y : ℝ ↦ C * Real.exp (a * y + b)) x = C * a * Real.exp (a * x + b) :=
  (hasDerivAt_exp_lin C a b x).deriv

private lemma differentiableAt_exp_lin (C a b x : ℝ) :
    DifferentiableAt ℝ (fun y : ℝ ↦ C * Real.exp (a * y + b)) x :=
  (hasDerivAt_exp_lin C a b x).differentiableAt

private lemma exp_rpow_ratio_zero {p c τ : ℝ} (hc : 0 < c) (hp : p ≠ 0) (hτ : τ ≠ 0)
    (A₀ C₂ x t : ℝ) (hA₀ : 0 < A₀) :
    (A₀ * Real.exp (C₂ * x + (Real.log c / (p * τ)) * t)) ^ p -
      c * (A₀ * Real.exp (C₂ * x + (Real.log c / (p * τ)) * (t - τ))) ^ p = 0 := by
  set lam := Real.log c / (p * τ)
  have h1 : A₀ * Real.exp (C₂ * x + lam * t) = Real.exp (Real.log A₀ + C₂ * x + lam * t) := by
    conv_rhs => rw [add_assoc, Real.exp_add, Real.exp_add, Real.exp_log hA₀]
    rw [Real.exp_add]
  have h2 : A₀ * Real.exp (C₂ * x + lam * (t - τ)) =
      Real.exp (Real.log A₀ + C₂ * x + lam * (t - τ)) := by
    conv_rhs => rw [add_assoc, Real.exp_add, Real.exp_add, Real.exp_log hA₀]
    rw [Real.exp_add]
  rw [h1, h2, ← Real.exp_mul, ← Real.exp_mul]
  have hexp_eq : (Real.log A₀ + C₂ * x + lam * t) * p =
      Real.log c + (Real.log A₀ + C₂ * x + lam * (t - τ)) * p := by
    dsimp only [lam]; field_simp [hp, hτ]; ring
  rw [hexp_eq, Real.exp_add, Real.exp_log hc, sub_self]

private lemma expTravel_polar_system {k τ C₁ C₂ C₃ lam f₀ : ℝ}
    (hk : k ≠ 0) (hC₂ : C₂ ≠ 0) {F : ℝ → ℝ → ℝ}
    (hF : ∀ x t : ℝ,
      F (C₁ * Real.exp (C₂ * x + lam * t)) (C₁ * Real.exp (C₂ * x + lam * (t - τ))) *
        (C₁ * Real.exp (C₂ * x + lam * t)) = f₀ * (C₁ * Real.exp (C₂ * x + lam * t))) :
    IsPolarSystemSol k τ F
      (fun x t ↦ C₁ * Real.exp (C₂ * x + lam * t))
      (fun x t ↦ (-lam / (2 * k * C₂)) * x +
        (k * C₂ ^ 2 - lam ^ 2 / (4 * k * C₂ ^ 2) + f₀) * t + C₃) := by
  rw [isPolarSystemSol_def, isPolarSystemSolOn_def]
  intro x t _
  set A := -lam / (2 * k * C₂)
  set B := k * C₂ ^ 2 - lam ^ 2 / (4 * k * C₂ ^ 2) + f₀
  have hrt : DifferentiableAt ℝ (fun s ↦ C₁ * Real.exp (C₂ * x + lam * s)) t := by
    simpa [add_assoc, add_left_comm, add_comm] using
      differentiableAt_exp_lin C₁ lam (C₂ * x) t
  have hφt : DifferentiableAt ℝ (fun s ↦ A * x + B * s + C₃) t := by
    simpa [add_assoc, add_left_comm, add_comm] using differentiableAt_lin2 B (A * x) C₃ t
  have hrx : DifferentiableAt ℝ (fun y ↦ C₁ * Real.exp (C₂ * y + lam * t)) x :=
    differentiableAt_exp_lin C₁ C₂ (lam * t) x
  have hrdx_eq : (fun y ↦ rdx (fun z s ↦ C₁ * Real.exp (C₂ * z + lam * s)) y t) =
      fun y ↦ C₁ * C₂ * Real.exp (C₂ * y + lam * t) := by
    ext y; rw [rdx_apply]; exact deriv_exp_lin C₁ C₂ (lam * t) y
  have hrxx : DifferentiableAt ℝ
      (fun y ↦ rdx (fun z s ↦ C₁ * Real.exp (C₂ * z + lam * s)) y t) x := by
    rw [hrdx_eq]; exact differentiableAt_exp_lin (C₁ * C₂) C₂ (lam * t) x
  have hφx : DifferentiableAt ℝ (fun y ↦ A * y + B * t + C₃) x :=
    differentiableAt_lin2 A (B * t) C₃ x
  have hφdx_eq : (fun y ↦ rdx (fun z s ↦ A * z + B * s + C₃) y t) = fun _ ↦ A := by
    ext y; rw [rdx_apply]; exact deriv_lin2 A (B * t) C₃ y
  have hφxx : DifferentiableAt ℝ (fun y ↦ rdx (fun z s ↦ A * z + B * s + C₃) y t) x := by
    rw [hφdx_eq]; exact differentiableAt_const A
  have hrdt_v : rdt (fun z s ↦ C₁ * Real.exp (C₂ * z + lam * s)) x t =
      C₁ * lam * Real.exp (C₂ * x + lam * t) := by
    rw [rdt_apply]
    simpa [add_assoc, add_left_comm, add_comm] using deriv_exp_lin C₁ lam (C₂ * x) t
  have hrdx_v : rdx (fun z s ↦ C₁ * Real.exp (C₂ * z + lam * s)) x t =
      C₁ * C₂ * Real.exp (C₂ * x + lam * t) := congr_fun hrdx_eq x
  have hrdxx_v : rdxx (fun z s ↦ C₁ * Real.exp (C₂ * z + lam * s)) x t =
      C₁ * C₂ ^ 2 * Real.exp (C₂ * x + lam * t) := by
    rw [rdxx_apply, hrdx_eq]; convert deriv_exp_lin (C₁ * C₂) C₂ (lam * t) x using 1; ring
  have hφdt_v : rdt (fun z s ↦ A * z + B * s + C₃) x t = B := by
    rw [rdt_apply]; simp [add_comm]
  have hφdx_v : rdx (fun z s ↦ A * z + B * s + C₃) x t = A := congr_fun hφdx_eq x
  have hφdxx_v : rdxx (fun z s ↦ A * z + B * s + C₃) x t = 0 := by
    rw [rdxx_apply, hφdx_eq, deriv_const']
  refine ⟨hrt, hφt, hrx, hrxx, hφx, hφxx, ?_, ?_⟩
  · rw [polarRealSystemRes1_apply, hφdt_v, hrdxx_v, hφdx_v, hF x t]
    dsimp only [A, B]; field_simp [hk, hC₂]; ring
  · rw [polarRealSystemRes2_apply, hrdt_v, hrdx_v, hφdx_v, hφdxx_v]
    dsimp only [A]; field_simp [hk, hC₂]; ring

/-! ### Section 5.2 ($1^\circ$): Power-difference potentials `F(|u|, |ū|) = f(|u|^p - c |ū|^p)` -/

/-- Power-difference potential `F(|u|, |ū|) = f(|u|^p - c |ū|^p)`. -/
noncomputable def powDiffPot (p c : ℝ) (f : ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ :=
  f (z₁ ^ p - c * z₂ ^ p)

@[simp, grind =]
theorem powDiffPot_apply (p c : ℝ) (f : ℝ → ℝ) (z₁ z₂ : ℝ) :
    powDiffPot p c f z₁ z₂ = f (z₁ ^ p - c * z₂ ^ p) := rfl

/-- Temporal exponential rate `λ = ln c / (p τ)`. -/
noncomputable def expTravelRate (p τ c : ℝ) : ℝ :=
  Real.log c / (p * τ)

/-- Spatial wavenumber `A = -λ / (2 k C₂)`. -/
noncomputable def expTravelWaveNum (k p τ c C₂ : ℝ) : ℝ :=
  -expTravelRate p τ c / (2 * k * C₂)

/-- Temporal phase frequency `B = k C₂² - λ² / (4 k C₂²) + f₀`. -/
noncomputable def expTravelTimeRate (k p τ c C₂ f₀ : ℝ) : ℝ :=
  k * C₂ ^ 2 - (expTravelRate p τ c) ^ 2 / (4 * k * C₂ ^ 2) + f₀

/-- Exponential traveling-wave amplitude `r(x, t) = C₁ exp(C₂ x + λ t)`. -/
noncomputable def expTravelAmp (C₁ C₂ lam x t : ℝ) : ℝ :=
  C₁ * Real.exp (C₂ * x + lam * t)

/-- Linear phase `φ(x, t) = A x + B t + C₃`. -/
noncomputable def expTravelPhase (A B C₃ x t : ℝ) : ℝ :=
  A * x + B * t + C₃

/-- Exponential traveling waves `\label{equ02}`, `\label{equ07aa}`–`\label{equ07ab}` solve the
delay nonlinear Schrödinger equation globally on `ℝ × ℝ` for `F(|u|, |ū|) = f(|u|^p - c |ū|^p)`
(`c > 0`, `p ≠ 0`, `τ ≠ 0`, `k ≠ 0`, `C₂ ≠ 0`). -/
theorem powDiffPot_expTravel_isDelayNlsSol {k τ p c C₁ C₂ C₃ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hp : p ≠ 0) (hc : 0 < c) (hC₂ : C₂ ≠ 0) (f : ℝ → ℝ) :
    IsDelayNlsSol k τ (powDiffPot p c f)
      (polarAnsatz
        (expTravelAmp C₁ C₂ (expTravelRate p τ c))
        (expTravelPhase (expTravelWaveNum k p τ c C₂)
          (expTravelTimeRate k p τ c C₂ (f 0)) C₃)) := by
  have hpol : IsPolarSystemSol k τ (fun _ _ ↦ f 0)
      (expTravelAmp C₁ C₂ (expTravelRate p τ c))
      (expTravelPhase (expTravelWaveNum k p τ c C₂)
        (expTravelTimeRate k p τ c C₂ (f 0)) C₃) :=
    expTravel_polar_system hk hC₂ fun _ _ ↦ rfl
  rw [isPolarSystemSol_def, isPolarSystemSolOn_def] at hpol
  rw [isDelayNlsSol_def, isDelayNlsSolOn_def]
  intro x t _
  set r := expTravelAmp C₁ C₂ (expTravelRate p τ c)
  set φ := expTravelPhase (expTravelWaveNum k p τ c C₂)
    (expTravelTimeRate k p τ c C₂ (f 0)) C₃
  have hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y :=
    Filter.Eventually.of_forall fun y ↦ (hpol y t trivial).2.2.1
  have hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y :=
    Filter.Eventually.of_forall fun y ↦ (hpol y t trivial).2.2.2.2.1
  obtain ⟨hrt, hφt, hrx0, hrxx, hφx0, hφxx, hres1, hres2⟩ := hpol x t trivial
  have hpol_id := polar_lhs_identity k τ (fun _ _ ↦ f 0) hrt hφt hrx hφx hrxx hφxx
  rw [hres1, hres2] at hpol_id
  simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_mul] at hpol_id
  refine ⟨differentiableAt_polarAnsatz_time hrt hφt,
    differentiableAt_polarAnsatz_space hrx0 hφx0,
    differentiableAt_dx_polarAnsatz_space hrx hφx hrxx hφxx, ?_⟩
  by_cases hC₁ : C₁ = 0
  · have hu0 : polarAnsatz r φ x t = 0 := by simp [r, expTravelAmp, hC₁]
    rw [hu0, mul_zero, add_zero] at hpol_id
    rw [delayNlsResidual_apply, hu0, mul_zero, add_zero, hpol_id]
  · have hA₀ : 0 < |C₁| := abs_pos.mpr hC₁
    have hn1 : ‖polarAnsatz r φ x t‖ =
        |C₁| * Real.exp (C₂ * x + (Real.log c / (p * τ)) * t) := by
      rw [norm_polarAnsatz]
      simp [r, expTravelAmp, expTravelRate, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hn2 : ‖polarAnsatz r φ x (t - τ)‖ =
        |C₁| * Real.exp (C₂ * x + (Real.log c / (p * τ)) * (t - τ)) := by
      rw [norm_polarAnsatz]
      simp [r, expTravelAmp, expTravelRate, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpot : powDiffPot p c f ‖polarAnsatz r φ x t‖ ‖polarAnsatz r φ x (t - τ)‖ = f 0 := by
      rw [powDiffPot_apply, hn1, hn2, exp_rpow_ratio_zero hc hp hτ |C₁| C₂ x t hA₀]
    rw [delayNlsResidual_apply, hpot, hpol_id]

/-- Cubic potential `F(|u|, |ū|) = b (|u| - c |ū|)²` (`f(z) = b z²`, `p = 1`). -/
def cubicPow1DiffPot (b c z₁ z₂ : ℝ) : ℝ :=
  b * (z₁ - c * z₂) ^ 2

@[simp, grind =]
theorem cubicPow1DiffPot_apply (b c z₁ z₂ : ℝ) :
    cubicPow1DiffPot b c z₁ z₂ = b * (z₁ - c * z₂) ^ 2 := rfl

theorem cubicPow1DiffPot_expTravel_isDelayNlsSol {k τ b c C₁ C₂ C₃ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hc : 0 < c) (hC₂ : C₂ ≠ 0) :
    IsDelayNlsSol k τ (cubicPow1DiffPot b c)
      (polarAnsatz
        (expTravelAmp C₁ C₂ (expTravelRate 1 τ c))
        (expTravelPhase (expTravelWaveNum k 1 τ c C₂)
          (expTravelTimeRate k 1 τ c C₂ 0) C₃)) := by
  have hbase := powDiffPot_expTravel_isDelayNlsSol (p := 1) (C₁ := C₁) (C₃ := C₃)
    hk hτ one_ne_zero hc hC₂ (fun z ↦ b * z ^ 2)
  have heq : powDiffPot 1 c (fun z ↦ b * z ^ 2) = cubicPow1DiffPot b c := by
    ext z₁ z₂; simp [Real.rpow_one]
  have h0 : b * (0 : ℝ) ^ 2 = 0 := by ring
  rwa [heq, h0] at hbase

/-- Cubic potential `F(|u|, |ū|) = b (|u|² - c |ū|²)` (`f(z) = b z`, `p = 2`). -/
def cubicPow2DiffPot (b c z₁ z₂ : ℝ) : ℝ :=
  b * (z₁ ^ 2 - c * z₂ ^ 2)

@[simp, grind =]
theorem cubicPow2DiffPot_apply (b c z₁ z₂ : ℝ) :
    cubicPow2DiffPot b c z₁ z₂ = b * (z₁ ^ 2 - c * z₂ ^ 2) := rfl

theorem cubicPow2DiffPot_expTravel_isDelayNlsSol {k τ b c C₁ C₂ C₃ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hc : 0 < c) (hC₂ : C₂ ≠ 0) :
    IsDelayNlsSol k τ (cubicPow2DiffPot b c)
      (polarAnsatz
        (expTravelAmp C₁ C₂ (expTravelRate 2 τ c))
        (expTravelPhase (expTravelWaveNum k 2 τ c C₂)
          (expTravelTimeRate k 2 τ c C₂ 0) C₃)) := by
  have hbase := powDiffPot_expTravel_isDelayNlsSol (p := 2) (C₁ := C₁) (C₃ := C₃)
    hk hτ two_ne_zero hc hC₂ (fun z ↦ b * z)
  have heq : powDiffPot 2 c (fun z ↦ b * z) = cubicPow2DiffPot b c := by
    ext z₁ z₂; simp
  have h0 : b * (0 : ℝ) = 0 := by ring
  rwa [heq, h0] at hbase

/-! ### Section 5.2 ($2^\circ$): Factorized potentials `\label{equ06aa*}`–`\label{equ06xy}` -/

/-- Factorized power-difference potential `F(|u|, |ū|) = f((|u|^p - c₁ |ū|^p) g(|u|, |ū|))`. -/
noncomputable def factorPowDiffPot (p c₁ : ℝ) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ :=
  f ((z₁ ^ p - c₁ * z₂ ^ p) * g z₁ z₂)

@[simp, grind =]
theorem factorPowDiffPot_apply (p c₁ : ℝ) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    factorPowDiffPot p c₁ f g z₁ z₂ = f ((z₁ ^ p - c₁ * z₂ ^ p) * g z₁ z₂) := rfl

/-- For `c₁ > 0` (in particular `c₁ ≠ 1`), `\label{equ07aa}`–`\label{equ07ab}`
solves `\label{eq01}`, `\label{equ06aa*}` globally on `ℝ × ℝ`. -/
theorem factorPowDiffPot_expTravel_isDelayNlsSol {k τ p c₁ C₁ C₂ C₃ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hp : p ≠ 0) (hc₁ : 0 < c₁) (hC₂ : C₂ ≠ 0)
    (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) :
    IsDelayNlsSol k τ (factorPowDiffPot p c₁ f g)
      (polarAnsatz
        (expTravelAmp C₁ C₂ (expTravelRate p τ c₁))
        (expTravelPhase (expTravelWaveNum k p τ c₁ C₂)
          (expTravelTimeRate k p τ c₁ C₂ (f 0)) C₃)) := by
  have hbase := powDiffPot_expTravel_isDelayNlsSol (C₁ := C₁) (C₃ := C₃) hk hτ hp hc₁ hC₂ f
  rw [isDelayNlsSol_def, isDelayNlsSolOn_def] at hbase ⊢
  intro x t _
  obtain ⟨ht, hx, hxx, hres⟩ := hbase x t trivial
  refine ⟨ht, hx, hxx, ?_⟩
  set r := expTravelAmp C₁ C₂ (expTravelRate p τ c₁)
  set φ := expTravelPhase (expTravelWaveNum k p τ c₁ C₂)
    (expTravelTimeRate k p τ c₁ C₂ (f 0)) C₃
  by_cases hC₁ : C₁ = 0
  · have hu0 : polarAnsatz r φ x t = 0 := by simp [r, expTravelAmp, hC₁]
    rw [delayNlsResidual_apply, hu0, mul_zero]
    rw [delayNlsResidual_apply, hu0, mul_zero] at hres
    exact hres
  · have hn1 : ‖polarAnsatz r φ x t‖ =
        |C₁| * Real.exp (C₂ * x + (Real.log c₁ / (p * τ)) * t) := by
      rw [norm_polarAnsatz]
      simp [r, expTravelAmp, expTravelRate, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hn2 : ‖polarAnsatz r φ x (t - τ)‖ =
        |C₁| * Real.exp (C₂ * x + (Real.log c₁ / (p * τ)) * (t - τ)) := by
      rw [norm_polarAnsatz]
      simp [r, expTravelAmp, expTravelRate, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpot : factorPowDiffPot p c₁ f g ‖polarAnsatz r φ x t‖ ‖polarAnsatz r φ x (t - τ)‖ =
        powDiffPot p c₁ f ‖polarAnsatz r φ x t‖ ‖polarAnsatz r φ x (t - τ)‖ := by
      rw [factorPowDiffPot_apply, powDiffPot_apply, hn1, hn2,
        exp_rpow_ratio_zero hc₁ hp hτ |C₁| C₂ x t (abs_pos.mpr hC₁), zero_mul]
    rw [delayNlsResidual_apply, hpot, ← delayNlsResidual_apply]
    exact hres

/-- Factorized cubic potential `F(|u|, |ū|) = b (|u| - c₁ |ū|) (|u| - c₂ |ū|)`.
-/
def factorCubicPot (b c₁ c₂ z₁ z₂ : ℝ) : ℝ :=
  b * (z₁ - c₁ * z₂) * (z₁ - c₂ * z₂)

@[simp, grind =]
theorem factorCubicPot_apply (b c₁ c₂ z₁ z₂ : ℝ) :
    factorCubicPot b c₁ c₂ z₁ z₂ = b * (z₁ - c₁ * z₂) * (z₁ - c₂ * z₂) := rfl

/-- First exponential traveling-wave branch (`c = c₁ > 0`) for `\label{equ06xy}`. -/
theorem factorCubicPot_expTravel_first_isDelayNlsSol {k τ b c₁ c₂ C₁ C₂ C₃ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hc₁ : 0 < c₁) (hC₂ : C₂ ≠ 0) :
    IsDelayNlsSol k τ (factorCubicPot b c₁ c₂)
      (polarAnsatz
        (expTravelAmp C₁ C₂ (expTravelRate 1 τ c₁))
        (expTravelPhase (expTravelWaveNum k 1 τ c₁ C₂)
          (expTravelTimeRate k 1 τ c₁ C₂ 0) C₃)) := by
  have hbase := factorPowDiffPot_expTravel_isDelayNlsSol (p := 1) (c₁ := c₁) (C₁ := C₁) (C₃ := C₃)
    hk hτ one_ne_zero hc₁ hC₂ (fun z ↦ b * z) (fun v w ↦ v - c₂ * w)
  have heq : factorPowDiffPot 1 c₁ (fun z ↦ b * z) (fun v w ↦ v - c₂ * w) =
      factorCubicPot b c₁ c₂ := by
    ext z₁ z₂
    simp only [factorPowDiffPot_apply, factorCubicPot_apply, Real.rpow_one]
    ring
  have h0 : b * (0 : ℝ) = 0 := by ring
  rwa [heq, h0] at hbase

/-- Second exponential traveling-wave branch (`c = c₂ > 0`) for `\label{equ06xy}`. -/
theorem factorCubicPot_expTravel_second_isDelayNlsSol {k τ b c₁ c₂ C₁ C₂ C₃ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hc₂ : 0 < c₂) (hC₂ : C₂ ≠ 0) :
    IsDelayNlsSol k τ (factorCubicPot b c₁ c₂)
      (polarAnsatz
        (expTravelAmp C₁ C₂ (expTravelRate 1 τ c₂))
        (expTravelPhase (expTravelWaveNum k 1 τ c₂ C₂)
          (expTravelTimeRate k 1 τ c₂ C₂ 0) C₃)) := by
  have hcomm : factorCubicPot b c₁ c₂ = factorCubicPot b c₂ c₁ := by
    ext z₁ z₂; simp only [factorCubicPot_apply]; ring
  rw [hcomm]
  exact factorCubicPot_expTravel_first_isDelayNlsSol hk hτ hc₂ hC₂

/-- General quadratic delay potential `F(|u|, |ū|) = b₁ |u|² + b₂ |u| |ū| + b₃ |ū|²`. -/
def quadDelayPot (b₁ b₂ b₃ z₁ z₂ : ℝ) : ℝ :=
  b₁ * z₁ ^ 2 + b₂ * z₁ * z₂ + b₃ * z₂ ^ 2

@[simp, grind =]
theorem quadDelayPot_apply (b₁ b₂ b₃ z₁ z₂ : ℝ) :
    quadDelayPot b₁ b₂ b₃ z₁ z₂ = b₁ * z₁ ^ 2 + b₂ * z₁ * z₂ + b₃ * z₂ ^ 2 := rfl

/-- When `b₁ ≠ 0` and the quadratic discriminant `b₂² - 4 b₁ b₃ ≥ 0`, `quadDelayPot b₁ b₂ b₃`
factors over `ℝ` into `factorCubicPot b₁ c₁ c₂`. -/
theorem quadDelayPot_eq_factorCubicPot_of_disc_nonneg {b₁ b₂ b₃ : ℝ}
    (hb₁ : b₁ ≠ 0) (hdisc : 0 ≤ b₂ ^ 2 - 4 * b₁ * b₃) :
    quadDelayPot b₁ b₂ b₃ =
      factorCubicPot b₁
        ((-b₂ + Real.sqrt (b₂ ^ 2 - 4 * b₁ * b₃)) / (2 * b₁))
        ((-b₂ - Real.sqrt (b₂ ^ 2 - 4 * b₁ * b₃)) / (2 * b₁)) := by
  ext z₁ z₂
  set s := Real.sqrt (b₂ ^ 2 - 4 * b₁ * b₃)
  set c₁ := (-b₂ + s) / (2 * b₁)
  set c₂ := (-b₂ - s) / (2 * b₁)
  have hsq : s ^ 2 = b₂ ^ 2 - 4 * b₁ * b₃ := Real.sq_sqrt hdisc
  have hnum : (-b₂ + s) * (-b₂ - s) = 4 * b₁ * b₃ := by linear_combination -hsq
  have hadd : b₁ * (c₁ + c₂) = -b₂ := by dsimp only [c₁, c₂]; field_simp [hb₁]; ring
  have hmul : b₁ * (c₁ * c₂) = b₃ := by
    have h1 : b₁ * (c₁ * c₂) = ((-b₂ + s) * (-b₂ - s)) / (4 * b₁) := by
      dsimp only [c₁, c₂]; field_simp [hb₁]; ring
    rw [h1, hnum]; field_simp [hb₁]
  simp only [quadDelayPot_apply, factorCubicPot_apply]
  have hexp : b₁ * (z₁ - c₁ * z₂) * (z₁ - c₂ * z₂) =
      b₁ * z₁ ^ 2 - (b₁ * (c₁ + c₂)) * z₁ * z₂ + (b₁ * (c₁ * c₂)) * z₂ ^ 2 := by ring
  rw [hexp, hadd, hmul]; ring

/-- When `b₁ ≠ 0`, `b₂² - 4 b₁ b₃ ≥ 0`, `b₂ / b₁ < 0`, and `b₃ / b₁ > 0`, both real roots `c₁, c₂`
of `b₁ c² + b₂ c + b₃ = 0` are strictly positive. -/
theorem quadDelayPot_pos_roots_of_disc_nonneg {b₁ b₂ b₃ : ℝ}
    (hb₁ : b₁ ≠ 0) (hdisc : 0 ≤ b₂ ^ 2 - 4 * b₁ * b₃)
    (hsum : b₂ / b₁ < 0) (hprod : 0 < b₃ / b₁) :
    0 < (-b₂ + Real.sqrt (b₂ ^ 2 - 4 * b₁ * b₃)) / (2 * b₁) ∧
      0 < (-b₂ - Real.sqrt (b₂ ^ 2 - 4 * b₁ * b₃)) / (2 * b₁) := by
  set s := Real.sqrt (b₂ ^ 2 - 4 * b₁ * b₃)
  set c₁ := (-b₂ + s) / (2 * b₁)
  set c₂ := (-b₂ - s) / (2 * b₁)
  have hsq : s ^ 2 = b₂ ^ 2 - 4 * b₁ * b₃ := Real.sq_sqrt hdisc
  have hnum : (-b₂ + s) * (-b₂ - s) = 4 * b₁ * b₃ := by linear_combination -hsq
  have hadd : c₁ + c₂ = -(b₂ / b₁) := by dsimp only [c₁, c₂]; field_simp [hb₁]; ring
  have hmul : c₁ * c₂ = b₃ / b₁ := by
    have h1 : c₁ * c₂ = ((-b₂ + s) * (-b₂ - s)) / (4 * b₁ ^ 2) := by
      dsimp only [c₁, c₂]; ring
    rw [h1, hnum]; field_simp [hb₁]
  have hpos_sum : 0 < c₁ + c₂ := by linarith
  have hpos_prod : 0 < c₁ * c₂ := by linarith
  refine ⟨?_, ?_⟩
  · by_contra hc₁le
    have hc₁ : c₁ ≤ 0 := not_lt.mp hc₁le
    have hc₂ : 0 < c₂ := by linarith
    have : c₁ * c₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc₁ hc₂.le
    linarith
  · by_contra hc₂le
    have hc₂ : c₂ ≤ 0 := not_lt.mp hc₂le
    have hc₁ : 0 < c₁ := by linarith
    have : c₁ * c₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₁.le hc₂
    linarith

/-- Under `b₁ ≠ 0`, `b₂² - 4 b₁ b₃ ≥ 0`, `b₂ / b₁ < 0`, and `b₃ / b₁ > 0`, the general quadratic
delay Schrödinger equation admits two explicit global exponential traveling-wave solutions. -/
theorem quadDelayPot_expTravel_solutions_of_pos_roots {k τ b₁ b₂ b₃ C₁ C₂ C₃ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hb₁ : b₁ ≠ 0) (hdisc : 0 ≤ b₂ ^ 2 - 4 * b₁ * b₃)
    (hsum : b₂ / b₁ < 0) (hprod : 0 < b₃ / b₁) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      IsDelayNlsSol k τ (quadDelayPot b₁ b₂ b₃)
        (polarAnsatz
          (expTravelAmp C₁ C₂ (expTravelRate 1 τ c₁))
          (expTravelPhase (expTravelWaveNum k 1 τ c₁ C₂)
            (expTravelTimeRate k 1 τ c₁ C₂ 0) C₃)) ∧
      IsDelayNlsSol k τ (quadDelayPot b₁ b₂ b₃)
        (polarAnsatz
          (expTravelAmp C₁ C₂ (expTravelRate 1 τ c₂))
          (expTravelPhase (expTravelWaveNum k 1 τ c₂ C₂)
            (expTravelTimeRate k 1 τ c₂ C₂ 0) C₃)) := by
  obtain ⟨hc₁, hc₂⟩ := quadDelayPot_pos_roots_of_disc_nonneg hb₁ hdisc hsum hprod
  refine ⟨_, _, hc₁, hc₂, ?_, ?_⟩
  · rw [quadDelayPot_eq_factorCubicPot_of_disc_nonneg hb₁ hdisc]
    exact factorCubicPot_expTravel_first_isDelayNlsSol hk hτ hc₁ hC₂
  · rw [quadDelayPot_eq_factorCubicPot_of_disc_nonneg hb₁ hdisc]
    exact factorCubicPot_expTravel_second_isDelayNlsSol hk hτ hc₂ hC₂

/-- Vieta sum and product identities for the roots of `b₁ c² + b₂ c + b₃ = 0`. -/
theorem quadDelayPot_roots_vieta {b₁ b₂ b₃ : ℝ}
    (hb₁ : b₁ ≠ 0) (hdisc : 0 ≤ b₂ ^ 2 - 4 * b₁ * b₃) :
    ((-b₂ + Real.sqrt (b₂ ^ 2 - 4 * b₁ * b₃)) / (2 * b₁)) +
        ((-b₂ - Real.sqrt (b₂ ^ 2 - 4 * b₁ * b₃)) / (2 * b₁)) = -(b₂ / b₁) ∧
      ((-b₂ + Real.sqrt (b₂ ^ 2 - 4 * b₁ * b₃)) / (2 * b₁)) *
        ((-b₂ - Real.sqrt (b₂ ^ 2 - 4 * b₁ * b₃)) / (2 * b₁)) = b₃ / b₁ := by
  set s := Real.sqrt (b₂ ^ 2 - 4 * b₁ * b₃)
  have hsq : s ^ 2 = b₂ ^ 2 - 4 * b₁ * b₃ := Real.sq_sqrt hdisc
  have hnum : (-b₂ + s) * (-b₂ - s) = 4 * b₁ * b₃ := by linear_combination -hsq
  refine ⟨by field_simp [hb₁]; ring, ?_⟩
  have h1 : ((-b₂ + s) / (2 * b₁)) * ((-b₂ - s) / (2 * b₁)) =
      ((-b₂ + s) * (-b₂ - s)) / (4 * b₁ ^ 2) := by ring
  rw [h1, hnum]; field_simp [hb₁]

end Papers.arxiv_2411_19349
