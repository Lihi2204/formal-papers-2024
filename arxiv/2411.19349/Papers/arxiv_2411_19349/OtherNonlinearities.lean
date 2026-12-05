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
public import Papers.arxiv_2411_19349.PowerDifferenceNonlinearities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Weakly Nonlinear and General-Potential Delay Schrödinger Equations

This module formalizes Section 5.1 (items `1°`–`6°`) of `arXiv:2411.19349v1` and re-exports the
Section 5.2 power-difference and factorized polynomial results from
`Papers.arxiv_2411_19349.PowerDifferenceNonlinearities` (together with the `c₁ = 1` periodic
wave branch for `\label{equ06aa*}`).

## Main declarations

- `Papers.arxiv_2411_19349.delayNlsResidual_zero_delay_of_diag_const`: degeneration at `τ = 0` to
  a linear Schrödinger equation when `F(|u|, |u|) = const`.
- `Papers.arxiv_2411_19349.diffPot`, `linearAmp`, `linearPhase`,
  `diffPot_linear_isPolarSystemSol`, `diffPot_linear_isDelayNlsSolOn`, `cubicDiffPot`,
  `cubicDiffPot_linear_isDelayNlsSolOn`: linear polar solutions for `F(|u|, |ū|) = f(|u| - |ū|)`
  and the cubic specialization `b(|u| - |ū|)²` (Section 5.1, `1°`).
- `Papers.arxiv_2411_19349.periodicWaveFreq`, `periodicWaveWaveNum`, `periodicWaveTimeRate`,
  `periodicWaveAmp`, `periodicWavePhase`, `diffPot_periodicWave_isPolarSystemSol`,
  `diffPot_periodicWave_isDelayNlsSol`: periodic-amplitude traveling wave superpositions for
  `f(|u| - |ū|)` (Section 5.1, `2°`).
- `Papers.arxiv_2411_19349.genDiffPot`, `genDiffPot_periodicWave_isDelayNlsSol`,
  `genDiffPot_linear_isDelayNlsSolOn_of_eq`, `cubicSqDiffPot`,
  `cubicSqDiffPot_periodicWave_isDelayNlsSol`: generalized difference potentials
  `f(g(|u|) - g(|ū|))` and cubic `b(|u|² - |ū|²)` (Section 5.1, `3°`).
- `Papers.arxiv_2411_19349.ratioPot`, `IsRatioSepIntermSystem`, `IsRatioSepOdeSystem`,
  `ratioSepTimeAmp`, `ratioSepTimePhase`, `IsRatioSpatialOdeSystem`, `ratioSepSpaceAmp`,
  `ratioSepSpacePhase`, `ratioSepSpace_biquadratic_iff`, `ratioPot_expSep_isDelayNlsSol`,
  `IsRatioRiccatiSystem`, `ratioSpatialOde_riccati_iff`, `ratioRiccati_abel_relation`:
  multiplicative-additive separation, exponential solutions, biquadratic dispersion, and
  Riccati/Abel reduction for `F(|u|, |ū|) = f(|ū| / |u|)` (Section 5.1, `4°`).
- `Papers.arxiv_2411_19349.ratioPot_periodicWave_isDelayNlsSol`, `genRatioPot`,
  `genRatioPot_periodicWave_isDelayNlsSolOn`, `genRatioPot_periodicWave_isDelayNlsSol`,
  `genRatioPot_expSep_isDelayNlsSol_of_const_time`: periodic waves for `f(|ū| / |u|)` and
  generalized ratio potentials `f(g(|ū|) / g(|u|))` (Section 5.1, `5°`–`6°`).
- `Papers.arxiv_2411_19349.factorPowDiffPot_periodicWave_isDelayNlsSol`: the `c₁ = 1` periodic
  wave branch for `\label{equ06aa*}` (Section 5.2, `2°`).

## Source correspondence

- `main.tex` (`arXiv:2411.19349v1`), Section 5.1 (`1°`–`6°`,
  `\label{equ06xyz}`–`\label{equ07yy}`, lines 642–806) and Section 5.2 (`1°`–`2°`,
  `\label{equ06aa}`–`\label{equ06xy}`, lines 808–855).

## Formalization Notes

- Section 5.1, `3°` (`\label{equ07z}`, line 698): claims `f(g(|u|) - g(|ū|))` admits `\eqref{equ07}`
  for arbitrary `g(w)`, whereas `g(r) - g(r - 2 k C₁ C₂ τ)` equals `2 k C₁ C₂ τ` only under
  compatibility (e.g., `C₁ C₂ τ = 0` or unit-slope affine `g`), while
  `\eqref{equ07x}`–`\eqref{equ07y}` holds for all `f, g`.
- Section 5.1, `6°` (lines 804–805): states "arbitrary constants" for "arbitrary functions" and
  refers to `$3^\circ$ and $4^\circ$" instead of `$4^\circ$ and $5^\circ$`; `\eqref{equ13}` with
  `f(e^{C₂ τ})` also requires `g(|ū|) / g(|u|) = e^{C₂ τ}` (such as `C₂ = 0`).
-/

open scoped Topology

@[expose] public section

namespace Papers.arxiv_2411_19349

/-! ### Private calculus and wave helpers -/

private lemma hasDerivAt_lin (a b x : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

private lemma deriv_lin (a b x : ℝ) : deriv (fun y : ℝ ↦ a * y + b) x = a :=
  (hasDerivAt_lin a b x).deriv

private lemma differentiableAt_lin (a b x : ℝ) : DifferentiableAt ℝ (fun y : ℝ ↦ a * y + b) x :=
  (hasDerivAt_lin a b x).differentiableAt

private lemma hasDerivAt_lin2 (a b c x : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y + b + c) a x := by
  simpa using (((hasDerivAt_id x).const_mul a).add_const b).add_const c

private lemma deriv_lin2 (a b c x : ℝ) : deriv (fun y : ℝ ↦ a * y + b + c) x = a :=
  (hasDerivAt_lin2 a b c x).deriv

private lemma differentiableAt_lin2 (a b c x : ℝ) :
    DifferentiableAt ℝ (fun y : ℝ ↦ a * y + b + c) x :=
  (hasDerivAt_lin2 a b c x).differentiableAt

private lemma hasDerivAt_exp_lin (C a b x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ C * Real.exp (a * y + b)) (C * a * Real.exp (a * x + b)) x := by
  have h1 := ((hasDerivAt_lin a b x).exp).const_mul C
  convert h1 using 1; ring

private lemma deriv_exp_lin (C a b x : ℝ) :
    deriv (fun y : ℝ ↦ C * Real.exp (a * y + b)) x = C * a * Real.exp (a * x + b) :=
  (hasDerivAt_exp_lin C a b x).deriv

private lemma differentiableAt_exp_lin (C a b x : ℝ) :
    DifferentiableAt ℝ (fun y : ℝ ↦ C * Real.exp (a * y + b)) x :=
  (hasDerivAt_exp_lin C a b x).differentiableAt

private lemma hasDerivAt_sin_lin2 (C a b c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ C * Real.sin (a * y + b + c))
      (C * a * Real.cos (a * x + b + c)) x := by
  have h1 := ((hasDerivAt_lin2 a b c x).sin).const_mul C
  convert h1 using 1; ring

private lemma deriv_sin_lin2 (C a b c x : ℝ) :
    deriv (fun y : ℝ ↦ C * Real.sin (a * y + b + c)) x = C * a * Real.cos (a * x + b + c) :=
  (hasDerivAt_sin_lin2 C a b c x).deriv

private lemma differentiableAt_sin_lin2 (C a b c x : ℝ) :
    DifferentiableAt ℝ (fun y : ℝ ↦ C * Real.sin (a * y + b + c)) x :=
  (hasDerivAt_sin_lin2 C a b c x).differentiableAt

private lemma hasDerivAt_cos_lin2 (C a b c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ C * Real.cos (a * y + b + c))
      (-C * a * Real.sin (a * x + b + c)) x := by
  have h1 := ((hasDerivAt_lin2 a b c x).cos).const_mul C
  convert h1 using 1; ring

private lemma deriv_cos_lin2 (C a b c x : ℝ) :
    deriv (fun y : ℝ ↦ C * Real.cos (a * y + b + c)) x = -C * a * Real.sin (a * x + b + c) :=
  (hasDerivAt_cos_lin2 C a b c x).deriv

private lemma differentiableAt_cos_lin2 (C a b c x : ℝ) :
    DifferentiableAt ℝ (fun y : ℝ ↦ C * Real.cos (a * y + b + c)) x :=
  (hasDerivAt_cos_lin2 C a b c x).differentiableAt

private lemma sin_periodic_shift {τ : ℝ} (hτ : τ ≠ 0) (C₁ C₂ C₃ : ℝ) (n : ℤ) (x t : ℝ) :
    C₁ * Real.sin (C₂ * x + (2 * Real.pi * (n : ℝ) / τ) * (t - τ) + C₃) =
      C₁ * Real.sin (C₂ * x + (2 * Real.pi * (n : ℝ) / τ) * t + C₃) := by
  have harg : C₂ * x + (2 * Real.pi * (n : ℝ) / τ) * (t - τ) + C₃ =
      (C₂ * x + (2 * Real.pi * (n : ℝ) / τ) * t + C₃) - (n : ℝ) * (2 * Real.pi) := by
    field_simp [hτ]; ring
  rw [harg, Real.sin_sub_int_mul_two_pi]

private lemma periodicWave_polar_system {k τ C₁ C₂ C₃ C₄ f₀ : ℝ}
    (hk : k ≠ 0) (_hτ : τ ≠ 0) (hC₂ : C₂ ≠ 0) (n : ℤ) {F : ℝ → ℝ → ℝ}
    (hF : ∀ x t : ℝ,
      F (C₁ * Real.sin (C₂ * x + (2 * Real.pi * (n : ℝ) / τ) * t + C₃))
          (C₁ * Real.sin (C₂ * x + (2 * Real.pi * (n : ℝ) / τ) * (t - τ) + C₃)) *
        (C₁ * Real.sin (C₂ * x + (2 * Real.pi * (n : ℝ) / τ) * t + C₃)) =
      f₀ * (C₁ * Real.sin (C₂ * x + (2 * Real.pi * (n : ℝ) / τ) * t + C₃))) :
    IsPolarSystemSol k τ F
      (fun x t ↦ C₁ * Real.sin (C₂ * x + (2 * Real.pi * (n : ℝ) / τ) * t + C₃))
      (fun x t ↦ (-(2 * Real.pi * (n : ℝ) / τ) / (2 * k * C₂)) * x +
        (-k * C₂ ^ 2 - (2 * Real.pi * (n : ℝ) / τ) ^ 2 / (4 * k * C₂ ^ 2) + f₀) * t + C₄) := by
  rw [isPolarSystemSol_def, isPolarSystemSolOn_def]
  intro x t _
  set β := 2 * Real.pi * (n : ℝ) / τ
  set A := -β / (2 * k * C₂)
  set B := -k * C₂ ^ 2 - β ^ 2 / (4 * k * C₂ ^ 2) + f₀
  have hrt : DifferentiableAt ℝ (fun s ↦ C₁ * Real.sin (C₂ * x + β * s + C₃)) t := by
    simpa [add_assoc, add_left_comm, add_comm] using
      differentiableAt_sin_lin2 C₁ β (C₂ * x) C₃ t
  have hφt : DifferentiableAt ℝ (fun s ↦ A * x + B * s + C₄) t := by
    simpa [add_assoc, add_left_comm, add_comm] using differentiableAt_lin2 B (A * x) C₄ t
  have hrx : DifferentiableAt ℝ (fun y ↦ C₁ * Real.sin (C₂ * y + β * t + C₃)) x :=
    differentiableAt_sin_lin2 C₁ C₂ (β * t) C₃ x
  have hrdx_eq : (fun y ↦ rdx (fun z s ↦ C₁ * Real.sin (C₂ * z + β * s + C₃)) y t) =
      fun y ↦ C₁ * C₂ * Real.cos (C₂ * y + β * t + C₃) := by
    ext y; rw [rdx_apply]; exact deriv_sin_lin2 C₁ C₂ (β * t) C₃ y
  have hrxx : DifferentiableAt ℝ
      (fun y ↦ rdx (fun z s ↦ C₁ * Real.sin (C₂ * z + β * s + C₃)) y t) x := by
    rw [hrdx_eq]; exact differentiableAt_cos_lin2 (C₁ * C₂) C₂ (β * t) C₃ x
  have hφx : DifferentiableAt ℝ (fun y ↦ A * y + B * t + C₄) x :=
    differentiableAt_lin2 A (B * t) C₄ x
  have hφdx_eq : (fun y ↦ rdx (fun z s ↦ A * z + B * s + C₄) y t) = fun _ ↦ A := by
    ext y; rw [rdx_apply]; exact deriv_lin2 A (B * t) C₄ y
  have hφxx : DifferentiableAt ℝ (fun y ↦ rdx (fun z s ↦ A * z + B * s + C₄) y t) x := by
    rw [hφdx_eq]; exact differentiableAt_const A
  have hrdt_v : rdt (fun z s ↦ C₁ * Real.sin (C₂ * z + β * s + C₃)) x t =
      C₁ * β * Real.cos (C₂ * x + β * t + C₃) := by
    rw [rdt_apply]
    simpa [add_assoc, add_left_comm, add_comm] using deriv_sin_lin2 C₁ β (C₂ * x) C₃ t
  have hrdx_v : rdx (fun z s ↦ C₁ * Real.sin (C₂ * z + β * s + C₃)) x t =
      C₁ * C₂ * Real.cos (C₂ * x + β * t + C₃) := congr_fun hrdx_eq x
  have hrdxx_v : rdxx (fun z s ↦ C₁ * Real.sin (C₂ * z + β * s + C₃)) x t =
      -C₁ * C₂ ^ 2 * Real.sin (C₂ * x + β * t + C₃) := by
    rw [rdxx_apply, hrdx_eq]; convert deriv_cos_lin2 (C₁ * C₂) C₂ (β * t) C₃ x using 1; ring
  have hφdt_v : rdt (fun z s ↦ A * z + B * s + C₄) x t = B := by
    rw [rdt_apply]; simp [add_comm]
  have hφdx_v : rdx (fun z s ↦ A * z + B * s + C₄) x t = A := congr_fun hφdx_eq x
  have hφdxx_v : rdxx (fun z s ↦ A * z + B * s + C₄) x t = 0 := by
    rw [rdxx_apply, hφdx_eq, deriv_const']
  refine ⟨hrt, hφt, hrx, hrxx, hφx, hφxx, ?_, ?_⟩
  · rw [polarRealSystemRes1_apply, hφdt_v, hrdxx_v, hφdx_v, hF x t]
    dsimp only [A, B]; field_simp [hk, hC₂]; ring
  · rw [polarRealSystemRes2_apply, hrdt_v, hrdx_v, hφdx_v, hφdxx_v]
    dsimp only [A]; field_simp [hk, hC₂]; ring

private lemma isDelayNlsSol_of_polar_and_pot_eq {k τ : ℝ} {F : ℝ → ℝ → ℝ} {r φ : ℝ → ℝ → ℝ}
    (hpol : IsPolarSystemSol k τ F r φ)
    (hpot : ∀ x t : ℝ,
      (F ‖polarAnsatz r φ x t‖ ‖polarAnsatz r φ x (t - τ)‖ : ℂ) * polarAnsatz r φ x t =
        (F (r x t) (r x (t - τ)) : ℂ) * polarAnsatz r φ x t) :
    IsDelayNlsSol k τ F (polarAnsatz r φ) := by
  rw [isPolarSystemSol_def, isPolarSystemSolOn_def] at hpol
  rw [isDelayNlsSol_def, isDelayNlsSolOn_def]
  intro x t _
  have hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y :=
    Filter.Eventually.of_forall fun y ↦ (hpol y t trivial).2.2.1
  have hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y :=
    Filter.Eventually.of_forall fun y ↦ (hpol y t trivial).2.2.2.2.1
  obtain ⟨hrt, hφt, hrx0, hrxx, hφx0, hφxx, hres1, hres2⟩ := hpol x t trivial
  refine ⟨differentiableAt_polarAnsatz_time hrt hφt,
    differentiableAt_polarAnsatz_space hrx0 hφx0,
    differentiableAt_dx_polarAnsatz_space hrx hφx hrxx hφxx, ?_⟩
  rw [delayNlsResidual_apply, hpot x t,
    polar_lhs_identity k τ F hrt hφt hrx hφx hrxx hφxx, hres1, hres2]
  simp

private lemma isDelayNlsSolOn_of_polar_and_nonneg {k τ : ℝ} {F : ℝ → ℝ → ℝ} {r φ : ℝ → ℝ → ℝ}
    (hpol : IsPolarSystemSol k τ F r φ) (D : Set (ℝ × ℝ))
    (hnonneg : ∀ x t : ℝ, (x, t) ∈ D → 0 ≤ r x t ∧ 0 ≤ r x (t - τ)) :
    IsDelayNlsSolOn k τ F D (polarAnsatz r φ) := by
  rw [isPolarSystemSol_def, isPolarSystemSolOn_def] at hpol
  rw [isDelayNlsSolOn_def]
  intro x t hxt
  have hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y :=
    Filter.Eventually.of_forall fun y ↦ (hpol y t trivial).2.2.1
  have hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y :=
    Filter.Eventually.of_forall fun y ↦ (hpol y t trivial).2.2.2.2.1
  obtain ⟨hrt, hφt, hrx0, hrxx, hφx0, hφxx, hres1, hres2⟩ := hpol x t trivial
  refine ⟨differentiableAt_polarAnsatz_time hrt hφt,
    differentiableAt_polarAnsatz_space hrx0 hφx0,
    differentiableAt_dx_polarAnsatz_space hrx hφx hrxx hφxx, ?_⟩
  rw [delayNlsResidual_polarAnsatz_of_nonneg k τ F hrt hφt hrx hφx hrxx hφxx
    (hnonneg x t hxt).1 (hnonneg x t hxt).2, hres1, hres2]
  simp

/-! ### Section 5.1: Weakly nonlinear Schrödinger equations with delay -/

/-- When `F(|u|, |u|) = c`, setting `τ = 0` degenerates the delay nonlinear
Schrödinger residual into the linear Schrödinger residual `i u_t + k u_{xx} + c u`. -/
theorem delayNlsResidual_zero_delay_of_diag_const {k c : ℝ} {F : ℝ → ℝ → ℝ}
    (hdiag : ∀ z : ℝ, 0 ≤ z → F z z = c) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    delayNlsResidual k 0 F u x t =
      Complex.I * dt u x t + (k : ℂ) * dxx u x t + (c : ℂ) * u x t := by
  rw [delayNlsResidual_apply, sub_zero, hdiag ‖u x t‖ (norm_nonneg _)]

/-! #### Section 5.1 ($1^\circ$): Difference potentials `F(|u|, |ū|) = f(|u| - |ū|)` -/

/-- Amplitude-difference potential `F(|u|, |ū|) = f(|u| - |ū|)`. -/
def diffPot (f : ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ :=
  f (z₁ - z₂)

@[simp, grind =]
theorem diffPot_apply (f : ℝ → ℝ) (z₁ z₂ : ℝ) : diffPot f z₁ z₂ = f (z₁ - z₂) := rfl

theorem diffPot_diag (f : ℝ → ℝ) (z : ℝ) : diffPot f z z = f 0 := by
  rw [diffPot_apply, sub_self]

/-- Linear amplitude profile `r(x, t) = C₁ x + 2 k C₁ C₂ t + C₃`. -/
def linearAmp (k C₁ C₂ C₃ x t : ℝ) : ℝ :=
  C₁ * x + 2 * k * C₁ * C₂ * t + C₃

@[simp, grind =]
theorem linearAmp_apply (k C₁ C₂ C₃ x t : ℝ) :
    linearAmp k C₁ C₂ C₃ x t = C₁ * x + 2 * k * C₁ * C₂ * t + C₃ := rfl

/-- Linear phase profile `φ(x, t) = -C₂ x + (f(2 k C₁ C₂ τ) - k C₂²) t + C₄`. -/
def linearPhase (k τ : ℝ) (f : ℝ → ℝ) (C₁ C₂ C₄ x t : ℝ) : ℝ :=
  -C₂ * x + (f (2 * k * C₁ * C₂ * τ) - k * C₂ ^ 2) * t + C₄

@[simp, grind =]
theorem linearPhase_apply (k τ : ℝ) (f : ℝ → ℝ) (C₁ C₂ C₄ x t : ℝ) :
    linearPhase k τ f C₁ C₂ C₄ x t =
      -C₂ * x + (f (2 * k * C₁ * C₂ * τ) - k * C₂ ^ 2) * t + C₄ := rfl

/-- The linear amplitude and phase `\label{equ07}` solve the polar system `\label{eq04}` globally
for `F(|u|, |ū|) = f(|u| - |ū|)`. -/
theorem diffPot_linear_isPolarSystemSol (k τ : ℝ) (f : ℝ → ℝ) (C₁ C₂ C₃ C₄ : ℝ) :
    IsPolarSystemSol k τ (diffPot f) (linearAmp k C₁ C₂ C₃) (linearPhase k τ f C₁ C₂ C₄) := by
  rw [isPolarSystemSol_def, isPolarSystemSolOn_def]
  intro x t _
  have hrt : DifferentiableAt ℝ (fun s ↦ linearAmp k C₁ C₂ C₃ x s) t := by
    simpa [linearAmp_apply, add_assoc, add_left_comm, add_comm] using
      differentiableAt_lin (2 * k * C₁ * C₂) (C₁ * x + C₃) t
  have hφt : DifferentiableAt ℝ (fun s ↦ linearPhase k τ f C₁ C₂ C₄ x s) t := by
    simpa [linearPhase_apply, add_assoc, add_left_comm, add_comm] using
      differentiableAt_lin (f (2 * k * C₁ * C₂ * τ) - k * C₂ ^ 2) (-C₂ * x + C₄) t
  have hrx : DifferentiableAt ℝ (fun y ↦ linearAmp k C₁ C₂ C₃ y t) x :=
    differentiableAt_lin2 C₁ (2 * k * C₁ * C₂ * t) C₃ x
  have hrdx_eq : (fun y ↦ rdx (linearAmp k C₁ C₂ C₃) y t) = fun _ ↦ C₁ := by
    ext y; rw [rdx_apply]; exact deriv_lin2 C₁ (2 * k * C₁ * C₂ * t) C₃ y
  have hrxx : DifferentiableAt ℝ (fun y ↦ rdx (linearAmp k C₁ C₂ C₃) y t) x := by
    rw [hrdx_eq]; exact differentiableAt_const C₁
  have hφx : DifferentiableAt ℝ (fun y ↦ linearPhase k τ f C₁ C₂ C₄ y t) x :=
    differentiableAt_lin2 (-C₂) ((f (2 * k * C₁ * C₂ * τ) - k * C₂ ^ 2) * t) C₄ x
  have hφdx_eq : (fun y ↦ rdx (linearPhase k τ f C₁ C₂ C₄) y t) = fun _ ↦ -C₂ := by
    ext y; rw [rdx_apply]; exact deriv_lin2 (-C₂) _ C₄ y
  have hφxx : DifferentiableAt ℝ (fun y ↦ rdx (linearPhase k τ f C₁ C₂ C₄) y t) x := by
    rw [hφdx_eq]; exact differentiableAt_const (-C₂)
  have hrdt_v : rdt (linearAmp k C₁ C₂ C₃) x t = 2 * k * C₁ * C₂ := by
    rw [rdt_apply]; simp [linearAmp_apply, add_comm]
  have hrdx_v : rdx (linearAmp k C₁ C₂ C₃) x t = C₁ := congr_fun hrdx_eq x
  have hrdxx_v : rdxx (linearAmp k C₁ C₂ C₃) x t = 0 := by rw [rdxx_apply, hrdx_eq, deriv_const']
  have hφdt_v : rdt (linearPhase k τ f C₁ C₂ C₄) x t =
      f (2 * k * C₁ * C₂ * τ) - k * C₂ ^ 2 := by
    rw [rdt_apply]; simp [linearPhase_apply, add_comm]
  have hφdx_v : rdx (linearPhase k τ f C₁ C₂ C₄) x t = -C₂ := congr_fun hφdx_eq x
  have hφdxx_v : rdxx (linearPhase k τ f C₁ C₂ C₄) x t = 0 := by
    rw [rdxx_apply, hφdx_eq, deriv_const']
  have hdiff : linearAmp k C₁ C₂ C₃ x t - linearAmp k C₁ C₂ C₃ x (t - τ) =
      2 * k * C₁ * C₂ * τ := by simp only [linearAmp_apply]; ring
  refine ⟨hrt, hφt, hrx, hrxx, hφx, hφxx, ?_, ?_⟩
  · rw [polarRealSystemRes1_apply, diffPot_apply, hdiff, hφdt_v, hrdxx_v, hφdx_v]; ring
  · rw [polarRealSystemRes2_apply, hrdt_v, hrdx_v, hφdx_v, hφdxx_v]; ring

/-- On the domain where `r(x, t) ≥ 0` and `r(x, t - τ) ≥ 0`, `polarAnsatz` with `\label{equ07}`
solves the delay nonlinear Schrödinger equation `\label{eq01}`, `\label{equ06}`. -/
theorem diffPot_linear_isDelayNlsSolOn (k τ : ℝ) (f : ℝ → ℝ) (C₁ C₂ C₃ C₄ : ℝ) :
    IsDelayNlsSolOn k τ (diffPot f)
      { p : ℝ × ℝ | 0 ≤ linearAmp k C₁ C₂ C₃ p.1 p.2 ∧
        0 ≤ linearAmp k C₁ C₂ C₃ p.1 (p.2 - τ) }
      (polarAnsatz (linearAmp k C₁ C₂ C₃) (linearPhase k τ f C₁ C₂ C₄)) :=
  isDelayNlsSolOn_of_polar_and_nonneg (diffPot_linear_isPolarSystemSol k τ f C₁ C₂ C₃ C₄) _
    fun _ _ hxt ↦ hxt

/-- Cubic amplitude-difference potential `F(|u|, |ū|) = b (|u| - |ū|)²` (`f(z) = b z²`). -/
def cubicDiffPot (b z₁ z₂ : ℝ) : ℝ :=
  b * (z₁ - z₂) ^ 2

@[simp, grind =]
theorem cubicDiffPot_apply (b z₁ z₂ : ℝ) : cubicDiffPot b z₁ z₂ = b * (z₁ - z₂) ^ 2 := rfl

theorem cubicDiffPot_linear_isDelayNlsSolOn (k τ b C₁ C₂ C₃ C₄ : ℝ) :
    IsDelayNlsSolOn k τ (cubicDiffPot b)
      { p : ℝ × ℝ | 0 ≤ linearAmp k C₁ C₂ C₃ p.1 p.2 ∧
        0 ≤ linearAmp k C₁ C₂ C₃ p.1 (p.2 - τ) }
      (polarAnsatz (linearAmp k C₁ C₂ C₃)
        (linearPhase k τ (fun z ↦ b * z ^ 2) C₁ C₂ C₄)) :=
  diffPot_linear_isDelayNlsSolOn k τ (fun z ↦ b * z ^ 2) C₁ C₂ C₃ C₄

/-! #### Section 5.1 ($2^\circ$): Periodic-amplitude wave superpositions -/

/-- Discrete temporal frequency `β_n = 2 π n / τ`. -/
noncomputable def periodicWaveFreq (τ : ℝ) (n : ℤ) : ℝ :=
  2 * Real.pi * (n : ℝ) / τ

/-- Spatial wavenumber `A_n = -β_n / (2 k C₂)`. -/
noncomputable def periodicWaveWaveNum (k τ C₂ : ℝ) (n : ℤ) : ℝ :=
  -periodicWaveFreq τ n / (2 * k * C₂)

/-- Phase frequency `B_n = -k C₂² - β_n² / (4 k C₂²) + f₀`. -/
noncomputable def periodicWaveTimeRate (k τ C₂ f₀ : ℝ) (n : ℤ) : ℝ :=
  -k * C₂ ^ 2 - (periodicWaveFreq τ n) ^ 2 / (4 * k * C₂ ^ 2) + f₀

/-- Periodic-amplitude envelope `r(x, t) = C₁ sin(C₂ x + β_n t + C₃)`. -/
noncomputable def periodicWaveAmp (τ C₁ C₂ C₃ : ℝ) (n : ℤ) (x t : ℝ) : ℝ :=
  C₁ * Real.sin (C₂ * x + periodicWaveFreq τ n * t + C₃)

/-- Linear wave phase `φ(x, t) = A_n x + B_n t + C₄`. -/
noncomputable def periodicWavePhase (k τ C₂ C₄ f₀ : ℝ) (n : ℤ) (x t : ℝ) : ℝ :=
  periodicWaveWaveNum k τ C₂ n * x + periodicWaveTimeRate k τ C₂ f₀ n * t + C₄

/-- Periodic-amplitude waves `\label{equ07x}`–`\label{equ07y}` solve the polar system globally for
`F(|u|, |ū|) = f(|u| - |ū|)`. -/
theorem diffPot_periodicWave_isPolarSystemSol {k τ C₁ C₂ C₃ C₄ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hC₂ : C₂ ≠ 0) (f : ℝ → ℝ) (n : ℤ) :
    IsPolarSystemSol k τ (diffPot f)
      (periodicWaveAmp τ C₁ C₂ C₃ n) (periodicWavePhase k τ C₂ C₄ (f 0) n) :=
  periodicWave_polar_system hk hτ hC₂ n fun x t ↦ by
    rw [diffPot_apply, sin_periodic_shift hτ, sub_self]

/-- Periodic-amplitude waves `\label{equ02}`, `\label{equ07x}`–`\label{equ07y}` solve the delay
nonlinear Schrödinger equation globally on `ℝ × ℝ` for `F(|u|, |ū|) = f(|u| - |ū|)`. -/
theorem diffPot_periodicWave_isDelayNlsSol {k τ C₁ C₂ C₃ C₄ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hC₂ : C₂ ≠ 0) (f : ℝ → ℝ) (n : ℤ) :
    IsDelayNlsSol k τ (diffPot f)
      (polarAnsatz (periodicWaveAmp τ C₁ C₂ C₃ n) (periodicWavePhase k τ C₂ C₄ (f 0) n)) :=
  isDelayNlsSol_of_polar_and_pot_eq (diffPot_periodicWave_isPolarSystemSol hk hτ hC₂ f n)
    fun x t ↦ by
      have hshift := sin_periodic_shift hτ C₁ C₂ C₃ n x t
      rw [diffPot_apply, diffPot_apply, norm_polarAnsatz, norm_polarAnsatz]
      dsimp only [periodicWaveAmp, periodicWaveFreq]
      rw [hshift, sub_self, sub_self]

/-! #### Section 5.1 ($3^\circ$): Generalized difference potentials `f(g(|u|) - g(|ū|))` -/

/-- Generalized difference potential `F(|u|, |ū|) = f(g(|u|) - g(|ū|))`. -/
def genDiffPot (f g : ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ :=
  f (g z₁ - g z₂)

@[simp, grind =]
theorem genDiffPot_apply (f g : ℝ → ℝ) (z₁ z₂ : ℝ) : genDiffPot f g z₁ z₂ = f (g z₁ - g z₂) := rfl

theorem genDiffPot_diag (f g : ℝ → ℝ) (z : ℝ) : genDiffPot f g z z = f 0 := by
  rw [genDiffPot_apply, sub_self]

/-- For arbitrary `f` and `g`, `\label{equ07x}`–`\label{equ07y}` solves the delay
nonlinear Schrödinger equation with `F(|u|, |ū|) = f(g(|u|) - g(|ū|))` globally on `ℝ × ℝ`. -/
theorem genDiffPot_periodicWave_isDelayNlsSol {k τ C₁ C₂ C₃ C₄ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hC₂ : C₂ ≠ 0) (f g : ℝ → ℝ) (n : ℤ) :
    IsDelayNlsSol k τ (genDiffPot f g)
      (polarAnsatz (periodicWaveAmp τ C₁ C₂ C₃ n) (periodicWavePhase k τ C₂ C₄ (f 0) n)) := by
  have hpol : IsPolarSystemSol k τ (genDiffPot f g)
      (periodicWaveAmp τ C₁ C₂ C₃ n) (periodicWavePhase k τ C₂ C₄ (f 0) n) :=
    periodicWave_polar_system hk hτ hC₂ n fun x t ↦ by
      rw [genDiffPot_apply, sin_periodic_shift hτ, sub_self]
  exact isDelayNlsSol_of_polar_and_pot_eq hpol fun x t ↦ by
    have hshift := sin_periodic_shift hτ C₁ C₂ C₃ n x t
    rw [genDiffPot_apply, genDiffPot_apply, norm_polarAnsatz, norm_polarAnsatz]
    dsimp only [periodicWaveAmp, periodicWaveFreq]
    rw [hshift, sub_self, sub_self]

/-- Linear solution `\label{equ07}` solves `F(|u|, |ū|) = f(g(|u|) - g(|ū|))` on any domain `D`
where `r ≥ 0`, `r̄ ≥ 0`, and `g(r) - g(r̄) = 2 k C₁ C₂ τ` (in particular whenever `C₁ C₂ τ = 0` or
`g` is unit-slope affine). -/
theorem genDiffPot_linear_isDelayNlsSolOn_of_eq (k τ : ℝ) (f g : ℝ → ℝ) (C₁ C₂ C₃ C₄ : ℝ)
    (D : Set (ℝ × ℝ))
    (hnonneg : ∀ x t : ℝ, (x, t) ∈ D →
      0 ≤ linearAmp k C₁ C₂ C₃ x t ∧ 0 ≤ linearAmp k C₁ C₂ C₃ x (t - τ))
    (hg : ∀ x t : ℝ, (x, t) ∈ D →
      g (linearAmp k C₁ C₂ C₃ x t) - g (linearAmp k C₁ C₂ C₃ x (t - τ)) = 2 * k * C₁ * C₂ * τ) :
    IsDelayNlsSolOn k τ (genDiffPot f g) D
      (polarAnsatz (linearAmp k C₁ C₂ C₃) (linearPhase k τ f C₁ C₂ C₄)) := by
  have hlin := diffPot_linear_isPolarSystemSol k τ f C₁ C₂ C₃ C₄
  rw [isPolarSystemSol_def, isPolarSystemSolOn_def] at hlin
  rw [isDelayNlsSolOn_def]
  intro x t hxt
  have hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ linearAmp k C₁ C₂ C₃ z t) y :=
    Filter.Eventually.of_forall fun y ↦ (hlin y t trivial).2.2.1
  have hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ linearPhase k τ f C₁ C₂ C₄ z t) y :=
    Filter.Eventually.of_forall fun y ↦ (hlin y t trivial).2.2.2.2.1
  obtain ⟨hrt, hφt, hrx0, hrxx, hφx0, hφxx, hres1, hres2⟩ := hlin x t trivial
  have hdiff : linearAmp k C₁ C₂ C₃ x t - linearAmp k C₁ C₂ C₃ x (t - τ) =
      2 * k * C₁ * C₂ * τ := by simp only [linearAmp_apply]; ring
  refine ⟨differentiableAt_polarAnsatz_time hrt hφt,
    differentiableAt_polarAnsatz_space hrx0 hφx0,
    differentiableAt_dx_polarAnsatz_space hrx hφx hrxx hφxx, ?_⟩
  rw [delayNlsResidual_polarAnsatz_of_nonneg k τ (genDiffPot f g) hrt hφt hrx hφx hrxx hφxx
    (hnonneg x t hxt).1 (hnonneg x t hxt).2]
  have hpot : genDiffPot f g (linearAmp k C₁ C₂ C₃ x t) (linearAmp k C₁ C₂ C₃ x (t - τ)) =
      diffPot f (linearAmp k C₁ C₂ C₃ x t) (linearAmp k C₁ C₂ C₃ x (t - τ)) := by
    rw [genDiffPot_apply, diffPot_apply, hg x t hxt, hdiff]
  rw [polarRealSystemRes1_apply, hpot, ← polarRealSystemRes1_apply, hres1, hres2]; simp

/-- Cubic potential `F(|u|, |ū|) = b (|u|² - |ū|²)` (`f(z) = b z`, `g(w) = w²`). -/
def cubicSqDiffPot (b z₁ z₂ : ℝ) : ℝ :=
  b * (z₁ ^ 2 - z₂ ^ 2)

@[simp, grind =]
theorem cubicSqDiffPot_apply (b z₁ z₂ : ℝ) : cubicSqDiffPot b z₁ z₂ = b * (z₁ ^ 2 - z₂ ^ 2) := rfl

theorem cubicSqDiffPot_periodicWave_isDelayNlsSol {k τ b C₁ C₂ C₃ C₄ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hC₂ : C₂ ≠ 0) (n : ℤ) :
    IsDelayNlsSol k τ (cubicSqDiffPot b)
      (polarAnsatz (periodicWaveAmp τ C₁ C₂ C₃ n) (periodicWavePhase k τ C₂ C₄ 0 n)) := by
  have hpot : genDiffPot (fun z ↦ b * z) (fun w ↦ w ^ 2) = cubicSqDiffPot b := by
    ext z₁ z₂; simp [genDiffPot_apply, cubicSqDiffPot_apply]
  rw [← hpot]
  simpa using genDiffPot_periodicWave_isDelayNlsSol hk hτ hC₂ (fun z ↦ b * z) (fun w ↦ w ^ 2) n

/-! #### Section 5.1 ($4^\circ$): Ratio potentials `f(|ū| / |u|)` and multiplicative separation -/

/-- Amplitude-ratio potential `F(|u|, |ū|) = f(|ū| / |u|)`. -/
noncomputable def ratioPot (f : ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ :=
  f (z₂ / z₁)

@[simp, grind =]
theorem ratioPot_apply (f : ℝ → ℝ) (z₁ z₂ : ℝ) : ratioPot f z₁ z₂ = f (z₂ / z₁) := rfl

theorem ratioPot_diag (f : ℝ → ℝ) {z : ℝ} (hz : z ≠ 0) : ratioPot f z z = f 1 := by
  rw [ratioPot_apply, div_self hz]

/-- Intermediate functional-differential system `\label{equ10}` obtained by substituting
`r = a(x) b(t)` into `\label{eq04}` for `F(|u|, |ū|) = f(|ū| / |u|)`. -/
noncomputable def IsRatioSepIntermSystem (k τ : ℝ) (f : ℝ → ℝ) (a b c d : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, DifferentiableAt ℝ a x ∧ DifferentiableAt ℝ (deriv a) x ∧
    DifferentiableAt ℝ c x ∧ DifferentiableAt ℝ (deriv c) x) ∧
  (∀ t : ℝ, DifferentiableAt ℝ b t ∧ DifferentiableAt ℝ d t) ∧
  (∀ x t : ℝ,
    -deriv d t + k * deriv (deriv a) x / a x - k * (deriv c x) ^ 2 + f (b (t - τ) / b t) = 0 ∧
    deriv b t / b t + 2 * k * (deriv a x / a x) * deriv c x + k * deriv (deriv c) x = 0)

/-- Any nonvanishing solution of `\label{equ10}` yields a polar system solution `r = a(x) b(t)`,
`φ = c(x) + d(t)` for `F(|u|, |ū|) = f(|ū| / |u|)`. -/
theorem ratioPot_isPolarSystemSol_of_intermSystem {k τ : ℝ} {f : ℝ → ℝ} {a b c d : ℝ → ℝ}
    (ha : ∀ x : ℝ, a x ≠ 0) (hb : ∀ t : ℝ, b t ≠ 0)
    (hsys : IsRatioSepIntermSystem k τ f a b c d) :
    IsPolarSystemSol k τ (ratioPot f) (fun x t ↦ a x * b t) (fun x t ↦ c x + d t) := by
  rw [isPolarSystemSol_def, isPolarSystemSolOn_def]
  intro x t _
  obtain ⟨hax, haxx, hcx, hcxx⟩ := hsys.1 x
  obtain ⟨hbt, hdt⟩ := hsys.2.1 t
  obtain ⟨heq1, heq2⟩ := hsys.2.2 x t
  have hrdx_eq : (fun y ↦ rdx (fun z s ↦ a z * b s) y t) = fun y ↦ deriv a y * b t := by
    ext y; rw [rdx_apply, deriv_mul_const (hsys.1 y).1]
  have hφdx_eq : (fun y ↦ rdx (fun z s ↦ c z + d s) y t) = fun y ↦ deriv c y := by
    ext y; rw [rdx_apply, deriv_add_const (d t)]
  have hrdt_v : rdt (fun z s ↦ a z * b s) x t = a x * deriv b t := by
    rw [rdt_apply, deriv_const_mul _ hbt]
  have hrdx_v : rdx (fun z s ↦ a z * b s) x t = deriv a x * b t := congr_fun hrdx_eq x
  have hrdxx_v : rdxx (fun z s ↦ a z * b s) x t = deriv (deriv a) x * b t := by
    rw [rdxx_apply, hrdx_eq, deriv_mul_const haxx]
  have hφdt_v : rdt (fun z s ↦ c z + d s) x t = deriv d t := by
    rw [rdt_apply, deriv_const_add]
  have hφdx_v : rdx (fun z s ↦ c z + d s) x t = deriv c x := congr_fun hφdx_eq x
  have hφdxx_v : rdxx (fun z s ↦ c z + d s) x t = deriv (deriv c) x := by
    rw [rdxx_apply, hφdx_eq]
  have hratio : (a x * b (t - τ)) / (a x * b t) = b (t - τ) / b t :=
    mul_div_mul_left _ _ (ha x)
  refine ⟨hbt.const_mul _, hdt.const_add _, hax.mul_const _,
    by rw [hrdx_eq]; exact haxx.mul_const _, hcx.add_const _, by rw [hφdx_eq]; exact hcxx, ?_, ?_⟩
  · rw [polarRealSystemRes1_apply, ratioPot_apply, hratio, hφdt_v, hrdxx_v, hφdx_v]
    have hmul := congr_arg (fun z ↦ a x * b t * z) heq1
    rw [mul_zero] at hmul
    convert hmul using 1; field_simp [ha x, hb t]
  · rw [polarRealSystemRes2_apply, hrdt_v, hrdx_v, hφdx_v, hφdxx_v]
    have hmul := congr_arg (fun z ↦ a x * b t * z) heq2
    rw [mul_zero] at hmul
    convert hmul using 1; field_simp [ha x, hb t]

/-- Separated mixed ODE/DDE system `\label{equ12}` with separation constants `C₁, C₂`. -/
noncomputable def IsRatioSepOdeSystem (k τ C₁ C₂ : ℝ) (f : ℝ → ℝ) (a b c d : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, DifferentiableAt ℝ a x ∧ DifferentiableAt ℝ (deriv a) x ∧
    DifferentiableAt ℝ c x ∧ DifferentiableAt ℝ (deriv c) x ∧
    k * deriv (deriv a) x / a x - k * (deriv c x) ^ 2 = C₁ ∧
    2 * k * (deriv a x / a x) * deriv c x + k * deriv (deriv c) x = C₂) ∧
  (∀ t : ℝ, DifferentiableAt ℝ b t ∧ DifferentiableAt ℝ d t ∧
    deriv d t - f (b (t - τ) / b t) - C₁ = 0 ∧
    deriv b t / b t + C₂ = 0)

/-- Separated system `\label{equ12}` solves `\label{equ10}`. -/
theorem ratioPot_intermSystem_of_odeSystem {k τ C₁ C₂ : ℝ} {f : ℝ → ℝ} {a b c d : ℝ → ℝ}
    (hsep : IsRatioSepOdeSystem k τ C₁ C₂ f a b c d) :
    IsRatioSepIntermSystem k τ f a b c d := by
  refine ⟨fun x ↦ ?_, fun t ↦ ?_, fun x t ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4, _⟩ := hsep.1 x; exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, h2, _⟩ := hsep.2 t; exact ⟨h1, h2⟩
  · obtain ⟨_, _, _, _, ha1, ha2⟩ := hsep.1 x
    obtain ⟨_, _, hb1, hb2⟩ := hsep.2 t
    exact ⟨by linear_combination ha1 - hb1, by linear_combination ha2 + hb2⟩

/-- Explicit temporal solution `b(t) = C₃ exp(-C₂ t)`, `d(t) = (C₁ + f(exp(C₂ τ))) t + C₄`. -/
noncomputable def ratioSepTimeAmp (C₂ C₃ t : ℝ) : ℝ :=
  C₃ * Real.exp (-C₂ * t)

/-- Explicit temporal phase `d(t) = (C₁ + f(exp(C₂ τ))) t + C₄`. -/
noncomputable def ratioSepTimePhase (τ C₁ C₂ C₄ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (C₁ + f (Real.exp (C₂ * τ))) * t + C₄

/-- Verification that `\label{equ13}` solves the temporal equations of `\label{equ12}` for `C₃ ≠ 0`.
-/
theorem ratioSepTime_ode_sol {τ C₁ C₂ C₃ C₄ : ℝ} (hC₃ : C₃ ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (ratioSepTimeAmp C₂ C₃) t ∧
    DifferentiableAt ℝ (ratioSepTimePhase τ C₁ C₂ C₄ f) t ∧
    deriv (ratioSepTimePhase τ C₁ C₂ C₄ f) t -
      f (ratioSepTimeAmp C₂ C₃ (t - τ) / ratioSepTimeAmp C₂ C₃ t) - C₁ = 0 ∧
    deriv (ratioSepTimeAmp C₂ C₃) t / ratioSepTimeAmp C₂ C₃ t + C₂ = 0 := by
  have hb_diff : DifferentiableAt ℝ (ratioSepTimeAmp C₂ C₃) t :=
    differentiableAt_exp_lin C₃ (-C₂) 0 t |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [ratioSepTimeAmp])
  have hd_diff : DifferentiableAt ℝ (ratioSepTimePhase τ C₁ C₂ C₄ f) t :=
    differentiableAt_lin (C₁ + f (Real.exp (C₂ * τ))) C₄ t
  have hb_deriv : deriv (ratioSepTimeAmp C₂ C₃) t = -C₂ * ratioSepTimeAmp C₂ C₃ t := by
    have h1 := deriv_exp_lin C₃ (-C₂) 0 t
    have heq : (fun s ↦ C₃ * Real.exp (-C₂ * s + 0)) = ratioSepTimeAmp C₂ C₃ := by
      ext s; simp [ratioSepTimeAmp]
    rw [heq] at h1; rw [h1]; dsimp only [ratioSepTimeAmp]; ring
  have hd_deriv : deriv (ratioSepTimePhase τ C₁ C₂ C₄ f) t = C₁ + f (Real.exp (C₂ * τ)) :=
    deriv_lin _ _ t
  have hb_ne : ratioSepTimeAmp C₂ C₃ t ≠ 0 :=
    mul_ne_zero hC₃ (Real.exp_ne_zero _)
  have hratio : ratioSepTimeAmp C₂ C₃ (t - τ) / ratioSepTimeAmp C₂ C₃ t = Real.exp (C₂ * τ) := by
    dsimp only [ratioSepTimeAmp]
    rw [mul_div_mul_left _ _ hC₃, ← Real.exp_sub]
    congr 1; ring
  refine ⟨hb_diff, hd_diff, ?_, ?_⟩
  · rw [hd_deriv, hratio]; ring
  · rw [hb_deriv, mul_div_cancel_right₀ _ hb_ne]; ring

/-- Spatial second-order ODE system `\label{equ14}` for `(a(x), c(x))`. -/
noncomputable def IsRatioSpatialOdeSystem (k C₁ C₂ : ℝ) (a c : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, DifferentiableAt ℝ a x ∧ DifferentiableAt ℝ (deriv a) x ∧
    DifferentiableAt ℝ c x ∧ DifferentiableAt ℝ (deriv c) x ∧
    k * deriv (deriv a) x / a x - k * (deriv c x) ^ 2 = C₁ ∧
    2 * k * (deriv a x / a x) * deriv c x + k * deriv (deriv c) x = C₂

/-- Combining `\label{equ13}` with any solution of the spatial ODEs `\label{equ14}` yields a
solution of `\label{equ12}`. -/
theorem ratioPot_odeSystem_of_spatialOde {k τ C₁ C₂ C₃ C₄ : ℝ} (hC₃ : C₃ ≠ 0) (f : ℝ → ℝ)
    {a c : ℝ → ℝ} (hspat : IsRatioSpatialOdeSystem k C₁ C₂ a c) :
    IsRatioSepOdeSystem k τ C₁ C₂ f a (ratioSepTimeAmp C₂ C₃) c (ratioSepTimePhase τ C₁ C₂ C₄ f) :=
  ⟨hspat, fun t ↦ ratioSepTime_ode_sol hC₃ f t⟩

/-- Exponential spatial solution `a(x) = C₅ exp(β x)`, `c(x) = γ x + C₆` of `\label{equ14}`. -/
noncomputable def ratioSepSpaceAmp (β C₅ x : ℝ) : ℝ :=
  C₅ * Real.exp (β * x)

/-- Linear spatial phase `c(x) = γ x + C₆` of `\label{equ14}`. -/
noncomputable def ratioSepSpacePhase (γ C₆ x : ℝ) : ℝ :=
  γ * x + C₆

/-- Verification that `a(x) = C₅ exp(β x)`, `c(x) = γ x + C₆` solves `\label{equ14}` when
`k β² - k γ² = C₁` and `2 k β γ = C₂`. -/
theorem ratioSepSpace_exp_sol {k C₁ C₂ β γ C₅ C₆ : ℝ} (hC₅ : C₅ ≠ 0)
    (h1 : k * β ^ 2 - k * γ ^ 2 = C₁) (h2 : 2 * k * β * γ = C₂) :
    IsRatioSpatialOdeSystem k C₁ C₂ (ratioSepSpaceAmp β C₅) (ratioSepSpacePhase γ C₆) := by
  intro x
  have ha_eq : ratioSepSpaceAmp β C₅ = fun y ↦ C₅ * Real.exp (β * y + 0) := by
    ext y; simp [ratioSepSpaceAmp]
  have ha_diff : DifferentiableAt ℝ (ratioSepSpaceAmp β C₅) x := by
    rw [ha_eq]; exact differentiableAt_exp_lin C₅ β 0 x
  have had_eq : deriv (ratioSepSpaceAmp β C₅) = fun y ↦ C₅ * β * Real.exp (β * y + 0) := by
    ext y; rw [ha_eq]; exact deriv_exp_lin C₅ β 0 y
  have had_diff : DifferentiableAt ℝ (deriv (ratioSepSpaceAmp β C₅)) x := by
    rw [had_eq]; exact differentiableAt_exp_lin (C₅ * β) β 0 x
  have hadd_v : deriv (deriv (ratioSepSpaceAmp β C₅)) x = C₅ * β ^ 2 * Real.exp (β * x) := by
    rw [had_eq]; convert deriv_exp_lin (C₅ * β) β 0 x using 1; simp; ring
  have hc_diff : DifferentiableAt ℝ (ratioSepSpacePhase γ C₆) x :=
    differentiableAt_lin γ C₆ x
  have hcd_eq : deriv (ratioSepSpacePhase γ C₆) = fun _ ↦ γ := by
    ext y; exact deriv_lin γ C₆ y
  have hcd_diff : DifferentiableAt ℝ (deriv (ratioSepSpacePhase γ C₆)) x := by
    rw [hcd_eq]; exact differentiableAt_const γ
  have hcdd_v : deriv (deriv (ratioSepSpacePhase γ C₆)) x = 0 := by
    rw [hcd_eq, deriv_const']
  refine ⟨ha_diff, had_diff, hc_diff, hcd_diff, ?_, ?_⟩
  · rw [hadd_v, hcd_eq]; dsimp only [ratioSepSpaceAmp]
    have hdiv : C₅ * β ^ 2 * Real.exp (β * x) / (C₅ * Real.exp (β * x)) = β ^ 2 := by
      field_simp [hC₅, Real.exp_ne_zero (β * x)]
    calc k * (C₅ * β ^ 2 * Real.exp (β * x)) / (C₅ * Real.exp (β * x)) - k * γ ^ 2
        = k * (C₅ * β ^ 2 * Real.exp (β * x) / (C₅ * Real.exp (β * x))) - k * γ ^ 2 := by ring
      _ = k * β ^ 2 - k * γ ^ 2 := by rw [hdiv]
      _ = C₁ := h1
  · rw [had_eq, hcd_eq]; dsimp only [ratioSepSpaceAmp]; simp only [add_zero, deriv_const']
    have hdiv : C₅ * β * Real.exp (β * x) / (C₅ * Real.exp (β * x)) = β := by
      field_simp [hC₅, Real.exp_ne_zero (β * x)]
    calc 2 * k * (C₅ * β * Real.exp (β * x) / (C₅ * Real.exp (β * x))) * γ + k * 0
        = 2 * k * β * γ := by rw [hdiv]; ring
      _ = C₂ := h2

/-- Biquadratic equation `4 k² β⁴ - 4 k C₁ β² - C₂² = 0` for the spatial dispersion relation
`k β² - k γ² = C₁`, `2 k β γ = C₂` when `k ≠ 0` and `β ≠ 0`. -/
theorem ratioSepSpace_biquadratic_iff {k C₁ C₂ β : ℝ} (hk : k ≠ 0) (hβ : β ≠ 0) :
    (∃ γ : ℝ, k * β ^ 2 - k * γ ^ 2 = C₁ ∧ 2 * k * β * γ = C₂) ↔
      4 * k ^ 2 * β ^ 4 - 4 * k * C₁ * β ^ 2 - C₂ ^ 2 = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, h1, h2⟩
    have hγ : γ = C₂ / (2 * k * β) := by
      apply eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero two_ne_zero hk) hβ)
      linarith
    rw [hγ] at h1
    have hmul := congr_arg (fun z ↦ 4 * k * β ^ 2 * z) h1
    field_simp [hk, hβ] at hmul; linear_combination hmul
  · intro hbiq
    refine ⟨C₂ / (2 * k * β), ?_, ?_⟩
    · field_simp [hk, hβ]; linear_combination hbiq
    · field_simp [hk, hβ]

/-- Explicit elementary global solution of `\label{eq01}`, `\label{equ08}`
(`F(|u|, |ū|) = f(|ū|/|u|)`) obtained by combining `\label{equ09}`, and the exponential spatial
solution (`C₃ > 0`, `C₅ > 0`). -/
theorem ratioPot_expSep_isDelayNlsSol {k τ C₁ C₂ C₃ C₄ C₅ C₆ β γ : ℝ}
    (hC₃ : 0 < C₃) (hC₅ : 0 < C₅)
    (h1 : k * β ^ 2 - k * γ ^ 2 = C₁) (h2 : 2 * k * β * γ = C₂) (f : ℝ → ℝ) :
    IsDelayNlsSol k τ (ratioPot f)
      (polarAnsatz
        (fun x t ↦ ratioSepSpaceAmp β C₅ x * ratioSepTimeAmp C₂ C₃ t)
        (fun x t ↦ ratioSepSpacePhase γ C₆ x + ratioSepTimePhase τ C₁ C₂ C₄ f t)) := by
  have ha : ∀ x : ℝ, 0 < ratioSepSpaceAmp β C₅ x := fun x ↦ mul_pos hC₅ (Real.exp_pos _)
  have hb : ∀ t : ℝ, 0 < ratioSepTimeAmp C₂ C₃ t := fun t ↦ mul_pos hC₃ (Real.exp_pos _)
  have hpol := ratioPot_isPolarSystemSol_of_intermSystem
    (c := ratioSepSpacePhase γ C₆) (d := ratioSepTimePhase τ C₁ C₂ C₄ f)
    (fun x ↦ (ha x).ne') (fun t ↦ (hb t).ne')
    (ratioPot_intermSystem_of_odeSystem
      (ratioPot_odeSystem_of_spatialOde (τ := τ) (C₄ := C₄) hC₃.ne' f
        (a := ratioSepSpaceAmp β C₅) (c := ratioSepSpacePhase γ C₆)
        (ratioSepSpace_exp_sol hC₅.ne' h1 h2)))
  rw [isDelayNlsSol_def]
  exact isDelayNlsSolOn_of_polar_and_nonneg hpol Set.univ fun x t _ ↦
    ⟨mul_nonneg (ha x).le (hb t).le, mul_nonneg (ha x).le (hb (t - τ)).le⟩

/-- Autonomous Riccati-type first-order system for `ξ = a'/a`, `η = c'` reducing `\label{equ14}`.
-/
noncomputable def IsRatioRiccatiSystem (k C₁ C₂ : ℝ) (ξ η : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, DifferentiableAt ℝ ξ x ∧ DifferentiableAt ℝ η x ∧
    k * (deriv ξ x + ξ x ^ 2 - η x ^ 2) = C₁ ∧
    k * (2 * ξ x * η x + deriv η x) = C₂

/-- Equivalence between `\label{equ14}` (for differentiable, nonvanishing `a` and
differentiable `c`) and the autonomous Riccati system for `ξ = a'/a`, `η = c'`. -/
theorem ratioSpatialOde_riccati_iff {k C₁ C₂ : ℝ} {a c : ℝ → ℝ}
    (ha : ∀ x : ℝ, a x ≠ 0) (had : ∀ x : ℝ, DifferentiableAt ℝ a x)
    (hcd : ∀ x : ℝ, DifferentiableAt ℝ c x) :
    IsRatioSpatialOdeSystem k C₁ C₂ a c ↔
      IsRatioRiccatiSystem k C₁ C₂ (fun x ↦ deriv a x / a x) (fun x ↦ deriv c x) := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨ha1, ha2, _, hc2, heq1, heq2⟩ := h x
    have hξ : HasDerivAt (fun y ↦ deriv a y / a y)
        ((deriv (deriv a) x * a x - deriv a x * deriv a x) / (a x) ^ 2) x :=
      ha2.hasDerivAt.div ha1.hasDerivAt (ha x)
    have hξ_v : k * (deriv (fun y ↦ deriv a y / a y) x + (deriv a x / a x) ^ 2) =
        k * deriv (deriv a) x / a x := by
      rw [hξ.deriv]; field_simp [ha x]; ring
    refine ⟨hξ.differentiableAt, hc2, ?_, ?_⟩
    · dsimp only; rw [← heq1, ← hξ_v]; ring
    · dsimp only; rw [← heq2]; ring
  · obtain ⟨hξ, hη, heq1, heq2⟩ := h x
    have hprod : (fun y ↦ (deriv a y / a y) * a y) = deriv a := by
      ext y; exact div_mul_cancel₀ _ (ha y)
    have ha2 : DifferentiableAt ℝ (deriv a) x := by
      rw [← hprod]; exact hξ.mul (had x)
    have hξ : HasDerivAt (fun y ↦ deriv a y / a y)
        ((deriv (deriv a) x * a x - deriv a x * deriv a x) / (a x) ^ 2) x :=
      ha2.hasDerivAt.div (had x).hasDerivAt (ha x)
    have hξ_v : k * (deriv (fun y ↦ deriv a y / a y) x + (deriv a x / a x) ^ 2) =
        k * deriv (deriv a) x / a x := by
      rw [hξ.deriv]; field_simp [ha x]; ring
    refine ⟨had x, ha2, hcd x, hη, ?_, ?_⟩
    · dsimp only at heq1; rw [← heq1, ← hξ_v]; ring
    · dsimp only at heq2; rw [← heq2]; ring

/-- Eliminating `x` from `IsRatioRiccatiSystem` yields the first-order Abel-type ODE relation
`(C₁ - k (ξ² - η²)) η' = (C₂ - 2 k ξ η) ξ'`. -/
theorem ratioRiccati_abel_relation {k C₁ C₂ : ℝ} {ξ η : ℝ → ℝ}
    (hric : IsRatioRiccatiSystem k C₁ C₂ ξ η) (x : ℝ) :
    (C₁ - k * (ξ x ^ 2 - η x ^ 2)) * deriv η x = (C₂ - 2 * k * ξ x * η x) * deriv ξ x := by
  obtain ⟨_, _, heq1, heq2⟩ := hric x
  linear_combination (deriv η x) * heq1.symm - (deriv ξ x) * heq2.symm

/-! #### Section 5.1 ($5^\circ$): Periodic-amplitude wave superpositions -/

/-- Periodic-amplitude waves `\label{equ07xx}`–`\label{equ07yy}` solve the polar system globally for
`F(|u|, |ū|) = f(|ū| / |u|)`. -/
theorem ratioPot_periodicWave_isPolarSystemSol {k τ C₁ C₂ C₃ C₄ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hC₂ : C₂ ≠ 0) (f : ℝ → ℝ) (n : ℤ) :
    IsPolarSystemSol k τ (ratioPot f)
      (periodicWaveAmp τ C₁ C₂ C₃ n) (periodicWavePhase k τ C₂ C₄ (f 1) n) :=
  periodicWave_polar_system hk hτ hC₂ n fun x t ↦ by
    have hshift := sin_periodic_shift hτ C₁ C₂ C₃ n x t
    rw [ratioPot_apply, hshift]
    by_cases hr : C₁ * Real.sin (C₂ * x + (2 * Real.pi * (n : ℝ) / τ) * t + C₃) = 0
    · simp [hr]
    · rw [div_self hr]

/-- Periodic-amplitude waves `\label{equ02}`, `\label{equ07xx}`–`\label{equ07yy}` solve the delay
nonlinear Schrödinger equation globally on `ℝ × ℝ` for `F(|u|, |ū|) = f(|ū| / |u|)`. -/
theorem ratioPot_periodicWave_isDelayNlsSol {k τ C₁ C₂ C₃ C₄ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hC₂ : C₂ ≠ 0) (f : ℝ → ℝ) (n : ℤ) :
    IsDelayNlsSol k τ (ratioPot f)
      (polarAnsatz (periodicWaveAmp τ C₁ C₂ C₃ n) (periodicWavePhase k τ C₂ C₄ (f 1) n)) :=
  isDelayNlsSol_of_polar_and_pot_eq (ratioPot_periodicWave_isPolarSystemSol hk hτ hC₂ f n)
    fun x t ↦ by
      have hshift := sin_periodic_shift hτ C₁ C₂ C₃ n x t
      rw [ratioPot_apply, ratioPot_apply, norm_polarAnsatz, norm_polarAnsatz]
      dsimp only [periodicWaveAmp, periodicWaveFreq]
      rw [hshift]
      by_cases hr : C₁ * Real.sin (C₂ * x + (2 * Real.pi * (n : ℝ) / τ) * t + C₃) = 0
      · simp [hr]
      · rw [div_self (abs_ne_zero.mpr hr), div_self hr]

/-! #### Section 5.1 ($6^\circ$): Generalized ratio potentials `f(g(|ū|) / g(|u|))` -/

/-- Generalized ratio potential `F(|u|, |ū|) = f(g(|ū|) / g(|u|))`. -/
noncomputable def genRatioPot (f g : ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ :=
  f (g z₂ / g z₁)

@[simp, grind =]
theorem genRatioPot_apply (f g : ℝ → ℝ) (z₁ z₂ : ℝ) : genRatioPot f g z₁ z₂ = f (g z₂ / g z₁) := rfl

/-- On `{ (x, t) | g(|u(x, t)|) ≠ 0 }`, `\label{equ07xx}`–`\label{equ07yy}` solves
the delay nonlinear Schrödinger equation with `F(|u|, |ū|) = f(g(|ū|) / g(|u|))`. -/
theorem genRatioPot_periodicWave_isDelayNlsSolOn {k τ C₁ C₂ C₃ C₄ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hC₂ : C₂ ≠ 0) (f g : ℝ → ℝ) (n : ℤ) :
    IsDelayNlsSolOn k τ (genRatioPot f g)
      { p : ℝ × ℝ |
        g ‖polarAnsatz (periodicWaveAmp τ C₁ C₂ C₃ n)
          (periodicWavePhase k τ C₂ C₄ (f 1) n) p.1 p.2‖ ≠ 0 }
      (polarAnsatz (periodicWaveAmp τ C₁ C₂ C₃ n) (periodicWavePhase k τ C₂ C₄ (f 1) n)) := by
  have hconst : IsPolarSystemSol k τ (fun _ _ ↦ f 1)
      (periodicWaveAmp τ C₁ C₂ C₃ n) (periodicWavePhase k τ C₂ C₄ (f 1) n) :=
    periodicWave_polar_system hk hτ hC₂ n fun _ _ ↦ rfl
  rw [isPolarSystemSol_def, isPolarSystemSolOn_def] at hconst
  rw [isDelayNlsSolOn_def]
  intro x t hxt
  set r := periodicWaveAmp τ C₁ C₂ C₃ n
  set φ := periodicWavePhase k τ C₂ C₄ (f 1) n
  have hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y :=
    Filter.Eventually.of_forall fun y ↦ (hconst y t trivial).2.2.1
  have hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y :=
    Filter.Eventually.of_forall fun y ↦ (hconst y t trivial).2.2.2.2.1
  obtain ⟨hrt, hφt, hrx0, hrxx, hφx0, hφxx, hres1, hres2⟩ := hconst x t trivial
  have hnorm_eq : ‖polarAnsatz r φ x (t - τ)‖ = ‖polarAnsatz r φ x t‖ := by
    rw [norm_polarAnsatz, norm_polarAnsatz]
    dsimp only [r, periodicWaveAmp, periodicWaveFreq]
    rw [sin_periodic_shift hτ]
  have hpot : genRatioPot f g ‖polarAnsatz r φ x t‖ ‖polarAnsatz r φ x (t - τ)‖ = f 1 := by
    rw [genRatioPot_apply, hnorm_eq, div_self hxt]
  refine ⟨differentiableAt_polarAnsatz_time hrt hφt,
    differentiableAt_polarAnsatz_space hrx0 hφx0,
    differentiableAt_dx_polarAnsatz_space hrx hφx hrxx hφxx, ?_⟩
  rw [delayNlsResidual_apply, hpot,
    polar_lhs_identity k τ (fun _ _ ↦ f 1) hrt hφt hrx hφx hrxx hφxx, hres1, hres2]
  simp

/-- When `g(w) ≠ 0` for `w > 0`, `\label{equ07xx}`–`\label{equ07yy}` solves the
delay nonlinear Schrödinger equation with `F(|u|, |ū|) = f(g(|ū|) / g(|u|))` globally on `ℝ × ℝ`. -/
theorem genRatioPot_periodicWave_isDelayNlsSol {k τ C₁ C₂ C₃ C₄ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hC₂ : C₂ ≠ 0) (f g : ℝ → ℝ)
    (hg : ∀ w : ℝ, 0 < w → g w ≠ 0) (n : ℤ) :
    IsDelayNlsSol k τ (genRatioPot f g)
      (polarAnsatz (periodicWaveAmp τ C₁ C₂ C₃ n) (periodicWavePhase k τ C₂ C₄ (f 1) n)) := by
  rw [isDelayNlsSol_def, isDelayNlsSolOn_def]
  intro x t _
  set r := periodicWaveAmp τ C₁ C₂ C₃ n
  set φ := periodicWavePhase k τ C₂ C₄ (f 1) n
  by_cases h0 : polarAnsatz r φ x t = 0
  · have hconst : IsPolarSystemSol k τ (fun _ _ ↦ f 1) r φ :=
      periodicWave_polar_system hk hτ hC₂ n fun _ _ ↦ rfl
    rw [isPolarSystemSol_def, isPolarSystemSolOn_def] at hconst
    have hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y :=
      Filter.Eventually.of_forall fun y ↦ (hconst y t trivial).2.2.1
    have hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y :=
      Filter.Eventually.of_forall fun y ↦ (hconst y t trivial).2.2.2.2.1
    obtain ⟨hrt, hφt, hrx0, hrxx, hφx0, hφxx, hres1, hres2⟩ := hconst x t trivial
    refine ⟨differentiableAt_polarAnsatz_time hrt hφt,
      differentiableAt_polarAnsatz_space hrx0 hφx0,
      differentiableAt_dx_polarAnsatz_space hrx hφx hrxx hφxx, ?_⟩
    have hpol := polar_lhs_identity k τ (fun _ _ ↦ f 1) hrt hφt hrx hφx hrxx hφxx
    rw [hres1, hres2] at hpol
    simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_mul] at hpol
    rw [h0, mul_zero, add_zero] at hpol
    rw [delayNlsResidual_apply, h0, mul_zero, add_zero, hpol]
  · have hmem : g ‖polarAnsatz r φ x t‖ ≠ 0 := hg _ (norm_pos_iff.mpr h0)
    have hsol := genRatioPot_periodicWave_isDelayNlsSolOn (k := k) (τ := τ) (C₁ := C₁)
      (C₂ := C₂) (C₃ := C₃) (C₄ := C₄) hk hτ hC₂ f g n
    rw [isDelayNlsSolOn_def] at hsol
    exact hsol x t hmem

/-- When `C₂ = 0` (`b(t) = C₃` constant in time) and `g(w) ≠ 0` for `w > 0`, the exponential
separable ansatz from `4°` also solves `F(|u|, |ū|) = f(g(|ū|) / g(|u|))` globally on `ℝ × ℝ`. -/
theorem genRatioPot_expSep_isDelayNlsSol_of_const_time {k τ C₁ C₃ C₄ C₅ C₆ β γ : ℝ}
    (hC₃ : 0 < C₃) (hC₅ : 0 < C₅)
    (h1 : k * β ^ 2 - k * γ ^ 2 = C₁) (h2 : 2 * k * β * γ = 0)
    (f g : ℝ → ℝ) (hg : ∀ w : ℝ, 0 < w → g w ≠ 0) :
    IsDelayNlsSol k τ (genRatioPot f g)
      (polarAnsatz
        (fun x t ↦ ratioSepSpaceAmp β C₅ x * ratioSepTimeAmp 0 C₃ t)
        (fun x t ↦ ratioSepSpacePhase γ C₆ x + ratioSepTimePhase τ C₁ 0 C₄ f t)) := by
  have hbase := ratioPot_expSep_isDelayNlsSol (τ := τ) (C₄ := C₄) (C₆ := C₆) hC₃ hC₅ h1 h2 f
  rw [isDelayNlsSol_def, isDelayNlsSolOn_def] at hbase ⊢
  intro x t _
  obtain ⟨ht, hx, hxx, hres⟩ := hbase x t trivial
  refine ⟨ht, hx, hxx, ?_⟩
  set r := fun x t ↦ ratioSepSpaceAmp β C₅ x * ratioSepTimeAmp 0 C₃ t
  set φ := fun x t ↦ ratioSepSpacePhase γ C₆ x + ratioSepTimePhase τ C₁ 0 C₄ f t
  have hrpos : 0 < r x t := mul_pos (mul_pos hC₅ (Real.exp_pos _)) (mul_pos hC₃ (Real.exp_pos _))
  have hr_eq : r x (t - τ) = r x t := by simp [r, ratioSepTimeAmp]
  have hnorm_t : ‖polarAnsatz r φ x t‖ = r x t := norm_polarAnsatz_of_nonneg hrpos.le φ
  have hnorm_τ : ‖polarAnsatz r φ x (t - τ)‖ = r x t := by
    rw [norm_polarAnsatz_of_nonneg (hr_eq ▸ hrpos.le) φ, hr_eq]
  have hpot : genRatioPot f g ‖polarAnsatz r φ x t‖ ‖polarAnsatz r φ x (t - τ)‖ =
      ratioPot f ‖polarAnsatz r φ x t‖ ‖polarAnsatz r φ x (t - τ)‖ := by
    rw [genRatioPot_apply, ratioPot_apply, hnorm_t, hnorm_τ,
      div_self (hg (r x t) hrpos), div_self hrpos.ne']
  rw [delayNlsResidual_apply, hpot, ← delayNlsResidual_apply]
  exact hres

/-! #### Section 5.2 ($2^\circ$, `c₁ = 1` branch): Periodic waves for `\label{equ06aa*}` -/

/-- When `c₁ = 1`, `\label{equ07x}`–`\label{equ07y}` solves `\label{eq01}`,
`\label{equ06aa*}` globally on `ℝ × ℝ`. -/
theorem factorPowDiffPot_periodicWave_isDelayNlsSol {k τ p C₁ C₂ C₃ C₄ : ℝ}
    (hk : k ≠ 0) (hτ : τ ≠ 0) (hC₂ : C₂ ≠ 0) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (n : ℤ) :
    IsDelayNlsSol k τ (factorPowDiffPot p 1 f g)
      (polarAnsatz (periodicWaveAmp τ C₁ C₂ C₃ n) (periodicWavePhase k τ C₂ C₄ (f 0) n)) := by
  have hbase := diffPot_periodicWave_isDelayNlsSol (C₁ := C₁) (C₃ := C₃) (C₄ := C₄) hk hτ hC₂ f n
  rw [isDelayNlsSol_def, isDelayNlsSolOn_def] at hbase ⊢
  intro x t _
  obtain ⟨ht, hx, hxx, hres⟩ := hbase x t trivial
  refine ⟨ht, hx, hxx, ?_⟩
  set r := periodicWaveAmp τ C₁ C₂ C₃ n
  set φ := periodicWavePhase k τ C₂ C₄ (f 0) n
  have hshift := sin_periodic_shift hτ C₁ C₂ C₃ n x t
  have hnorm_eq : ‖polarAnsatz r φ x (t - τ)‖ = ‖polarAnsatz r φ x t‖ := by
    rw [norm_polarAnsatz, norm_polarAnsatz]
    dsimp only [r, periodicWaveAmp, periodicWaveFreq]
    rw [hshift]
  have hpot : factorPowDiffPot p 1 f g ‖polarAnsatz r φ x t‖ ‖polarAnsatz r φ x (t - τ)‖ =
      diffPot f ‖polarAnsatz r φ x t‖ ‖polarAnsatz r φ x (t - τ)‖ := by
    rw [factorPowDiffPot_apply, diffPot_apply, hnorm_eq, one_mul, sub_self, zero_mul, sub_self]
  rw [delayNlsResidual_apply, hpot, ← delayNlsResidual_apply]
  exact hres

end Papers.arxiv_2411_19349
