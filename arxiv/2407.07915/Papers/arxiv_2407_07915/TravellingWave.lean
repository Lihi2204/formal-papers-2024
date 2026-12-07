module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth M. Stokes, Tim Rogers, Richard James,
   "Speed and shape of population fronts with density-dependent diffusion", arXiv:2407.07915
   (v2), https://arxiv.org/abs/2407.07915v2, DOI: https://doi.org/10.1007/s11538-024-01381-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Travelling-Wave Reduction and Linear Speed Analysis for Density-Dependent FKPP

Formalizes the PDE-to-ODE travelling-wave reduction, phase-plane system, reduced `(u, v)` phase
ODE, and linear stability speed threshold `c_L = 2 * √(f'(0) * D(0))` for the Fisher–KPP equation
with density-dependent diffusion `∂_t u = ∂_x(D(u) ∂_x u) + f(u)`.

## Main declarations

* `logisticGrowth`, `unitLogistic`, `linearWaveSpeed`: growth functions and linear wavespeed.
* `IsDensityDiffPDE`, `IsTravellingWaveODE`, `IsPhasePlaneSystem`, `IsReducedPhaseODE`:
  PDE, travelling-wave ODE, coupled `(u, v)` system, and eliminated phase-plane ODE.
* `isTravellingWaveODE_iff_isDensityDiffPDE`, `isPhasePlaneSystem_iff_isTravellingWaveODE`,
  `isReducedPhaseODE_of_isPhasePlaneSystem`: exact equivalences along travelling waves.
* `linearisedMatrix`, `linearisedMatrix_charpoly_discrim_nonneg_iff`: linear stability threshold
  `c ≥ 2 * √(f'(0) * D(0))` at `(u, v) = (0, 0)`.

## Source correspondence

From `main.tex` (`arXiv:2407.07915v2`):
*  (line 73): `logisticGrowth`, `unitLogistic`, `linearWaveSpeed`,
  `const_diffusion_linearWaveSpeed`.
*  (line 88): `IsDensityDiffPDE`.
*  (line 104): `IsTravellingWaveODE`,
  `isTravellingWaveODE_iff_isDensityDiffPDE`.
*  (line 109): `IsPhasePlaneSystem`,
  `isPhasePlaneSystem_iff_isTravellingWaveODE`.
* Section  (lines 114–118): `linearisedMatrix`,
  `linearisedMatrix_charpoly_discrim_nonneg_iff`.
*  (line 136): `IsReducedPhaseODE`, `isReducedPhaseODE_of_isPhasePlaneSystem`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_07915

/-! ### Growth Functions and Linear Wavespeed -/

/-- Logistic reaction term `f(u) = r * u * (1 - u)` with intrinsic growth rate `r`. -/
def logisticGrowth (r u : ℝ) : ℝ := r * u * (1 - u)

/-- Definitional expansion of `logisticGrowth`. -/
theorem logisticGrowth_def (r u : ℝ) : logisticGrowth r u = r * u * (1 - u) := by
  unfold logisticGrowth; rfl

/-- Standard unit-rate logistic reaction term `f(u) = u * (1 - u)`. -/
def unitLogistic (u : ℝ) : ℝ := u * (1 - u)

/-- Definitional expansion of `unitLogistic`. -/
theorem unitLogistic_def (u : ℝ) : unitLogistic u = u * (1 - u) := by
  unfold unitLogistic; rfl

/-- Evaluation of `unitLogistic` at `0`. -/
@[simp, grind =]
theorem unitLogistic_zero : unitLogistic 0 = 0 := by simp [unitLogistic]

/-- Evaluation of `unitLogistic` at `1`. -/
@[simp, grind =]
theorem unitLogistic_one : unitLogistic 1 = 0 := by simp [unitLogistic]

/-- Derivative of `unitLogistic` at `u` is `1 - 2 * u`. -/
theorem hasDerivAt_unitLogistic (u : ℝ) : HasDerivAt unitLogistic (1 - 2 * u) u := by
  unfold unitLogistic
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have h2 := (hasDerivAt_id u).fun_mul h1
  simp only [id_eq] at h2
  convert h2 using 1
  ring

/-- Derivative of `unitLogistic` at `u`. -/
@[simp]
theorem deriv_unitLogistic (u : ℝ) : deriv unitLogistic u = 1 - 2 * u :=
  (hasDerivAt_unitLogistic u).deriv

/-- Derivative of `logisticGrowth r` at `u` is `r * (1 - 2 * u)`. -/
theorem hasDerivAt_logisticGrowth (r u : ℝ) :
    HasDerivAt (logisticGrowth r) (r * (1 - 2 * u)) u := by
  unfold logisticGrowth
  have h1 : HasDerivAt (fun x : ℝ ↦ r * x) (r * 1) u :=
    (hasDerivAt_id u).const_mul r
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have h3 := h1.fun_mul h2
  convert h3 using 1
  ring

/-- Derivative of `logisticGrowth r` at `u`. -/
@[simp]
theorem deriv_logisticGrowth (r u : ℝ) : deriv (logisticGrowth r) u = r * (1 - 2 * u) :=
  (hasDerivAt_logisticGrowth r u).deriv

/-- Minimal linear wavespeed `c_L = 2 * √(f'(0) * D(0))` from linear stability at `u = 0`. -/
def linearWaveSpeed (D₀ f'₀ : ℝ) : ℝ := 2 * Real.sqrt (f'₀ * D₀)

/-- Definitional expansion of `linearWaveSpeed`. -/
theorem linearWaveSpeed_def (D₀ f'₀ : ℝ) : linearWaveSpeed D₀ f'₀ = 2 * Real.sqrt (f'₀ * D₀) := by
  unfold linearWaveSpeed; rfl

/-- For constant diffusion `D` and logistic growth `r * u * (1 - u)`, the linear wavespeed is
`2 * √(r * D)`. -/
theorem const_diffusion_linearWaveSpeed (D r : ℝ) :
    linearWaveSpeed D (deriv (logisticGrowth r) 0) = 2 * Real.sqrt (r * D) := by
  simp [linearWaveSpeed]

/-! ### PDE, Travelling-Wave ODE, and Phase-Plane Systems -/

/-- The density-dependent Fisher–KPP reaction-diffusion PDE
`∂_t u = ∂_x (D(u) ∂_x u) + f(u)` on `ℝ × ℝ`. -/
def IsDensityDiffPDE (D f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun τ ↦ u x τ) t =
      deriv (fun ξ ↦ D (u ξ t) * deriv (fun y ↦ u y t) ξ) x + f (u x t)

/-- The travelling-wave second-order ODE
`D(U(z)) U''(z) + D'(U(z)) (U'(z))^2 + c U'(z) + f(U(z)) = 0` on a domain `S ⊆ ℝ`. -/
def IsTravellingWaveODE (D f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) (S : Set ℝ := Set.univ) : Prop :=
  ∀ z ∈ S,
    D (U z) * deriv (deriv U) z + deriv D (U z) * (deriv U z) ^ 2 + c * deriv U z + f (U z) = 0

/-- Definitional expansion of `IsTravellingWaveODE`. -/
theorem isTravellingWaveODE_def (D f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) (S : Set ℝ := Set.univ) :
    IsTravellingWaveODE D f c U S ↔
      ∀ z ∈ S,
        D (U z) * deriv (deriv U) z + deriv D (U z) * (deriv U z) ^ 2 +
          c * deriv U z + f (U z) = 0 := by
  unfold IsTravellingWaveODE; rfl

/-- Helper computing the spatial derivative of a travelling wave `x ↦ U (x - c * t)`. -/
private lemma deriv_travellingWave_space {U : ℝ → ℝ} (hU₁ : Differentiable ℝ U) (c x t : ℝ) :
    deriv (fun y ↦ U (y - c * t)) x = deriv U (x - c * t) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y - c * t) (1 - 0) x :=
    (hasDerivAt_id x).sub (hasDerivAt_const x (c * t))
  have h2 : HasDerivAt (fun y : ℝ ↦ U (y - c * t)) (deriv U (x - c * t) * (1 - 0)) x :=
    (hU₁ (x - c * t)).hasDerivAt.comp x h1
  simpa using h2.deriv

/-- Helper computing the time derivative of a travelling wave `t ↦ U (x - c * t)`. -/
private lemma deriv_travellingWave_time {U : ℝ → ℝ} (hU₁ : Differentiable ℝ U) (c x t : ℝ) :
    deriv (fun τ ↦ U (x - c * τ)) t = -c * deriv U (x - c * t) := by
  have hmul : HasDerivAt (fun τ : ℝ ↦ c * τ) (c * 1) t :=
    (hasDerivAt_id t).const_mul c
  have h1 : HasDerivAt (fun τ : ℝ ↦ x - c * τ) (0 - c * 1) t :=
    (hasDerivAt_const t x).sub hmul
  have h2 : HasDerivAt (fun τ ↦ U (x - c * τ)) (deriv U (x - c * t) * (0 - c * 1)) t :=
    (hU₁ (x - c * t)).hasDerivAt.comp t h1
  rw [h2.deriv]
  ring

/-- Helper computing the spatial flux derivative of a travelling wave `U (x - c * t)`. -/
private lemma deriv_travellingWave_flux {D U : ℝ → ℝ} (hD : Differentiable ℝ D)
    (hU₁ : Differentiable ℝ U) (hU₂ : Differentiable ℝ (deriv U)) (c x t : ℝ) :
    deriv (fun ξ ↦ D (U (ξ - c * t)) * deriv (fun y ↦ U (y - c * t)) ξ) x =
      D (U (x - c * t)) * deriv (deriv U) (x - c * t) +
        deriv D (U (x - c * t)) * (deriv U (x - c * t)) ^ 2 := by
  have hfn : (fun ξ ↦ D (U (ξ - c * t)) * deriv (fun y ↦ U (y - c * t)) ξ) =
      (fun ξ ↦ D (U (ξ - c * t)) * deriv U (ξ - c * t)) := by
    ext ξ; rw [deriv_travellingWave_space hU₁ c ξ t]
  rw [hfn]
  have hshift : HasDerivAt (fun ξ : ℝ ↦ ξ - c * t) (1 - 0) x :=
    (hasDerivAt_id x).sub (hasDerivAt_const x (c * t))
  have hU_at : HasDerivAt (fun ξ : ℝ ↦ U (ξ - c * t)) (deriv U (x - c * t) * (1 - 0)) x :=
    (hU₁ (x - c * t)).hasDerivAt.comp x hshift
  have hDU : HasDerivAt (fun ξ : ℝ ↦ D (U (ξ - c * t)))
      (deriv D (U (x - c * t)) * (deriv U (x - c * t) * (1 - 0))) x :=
    (hD (U (x - c * t))).hasDerivAt.comp x hU_at
  have hdU : HasDerivAt (fun ξ : ℝ ↦ deriv U (ξ - c * t))
      (deriv (deriv U) (x - c * t) * (1 - 0)) x :=
    HasDerivAt.comp (h₂ := deriv U) x (hU₂ (x - c * t)).hasDerivAt hshift
  rw [(hDU.fun_mul hdU).deriv]
  ring

/-- **PDE-to-ODE reduction**: a smooth travelling-wave profile `u(x, t) = U(x - c * t)` solves
the density-dependent FKPP PDE if and only if `U` solves the travelling-wave ODE on `ℝ`. -/
theorem isTravellingWaveODE_iff_isDensityDiffPDE {D f U : ℝ → ℝ} (hD : Differentiable ℝ D)
    (hU₁ : Differentiable ℝ U) (hU₂ : Differentiable ℝ (deriv U)) (c : ℝ) :
    IsTravellingWaveODE D f c U ↔ IsDensityDiffPDE D f (fun x t ↦ U (x - c * t)) := by
  constructor
  · intro hODE x t
    rw [deriv_travellingWave_time hU₁ c x t, deriv_travellingWave_flux hD hU₁ hU₂ c x t]
    have hz := hODE (x - c * t) (Set.mem_univ _)
    linarith
  · intro hPDE z _
    have h0 := hPDE z 0
    rw [deriv_travellingWave_time hU₁ c z 0, deriv_travellingWave_flux hD hU₁ hU₂ c z 0] at h0
    simp only [mul_zero, sub_zero] at h0
    linarith

/-- Coupled first-order phase-plane ODE system with `V = -U'`:
`U'(z) = -V(z)` and `V'(z) = (V(z)^2 D'(U(z)) - c V(z) + f(U(z))) / D(U(z))`. -/
def IsPhasePlaneSystem (D f : ℝ → ℝ) (c : ℝ) (U V : ℝ → ℝ) (S : Set ℝ := Set.univ) : Prop :=
  ∀ z ∈ S,
    deriv U z = -V z ∧
      deriv V z = (V z ^ 2 * deriv D (U z) - c * V z + f (U z)) / D (U z)

/-- **Phase-plane system equivalence**: when `V = -U'` and `D(U(z)) ≠ 0`, the coupled first-order
system is equivalent to the second-order travelling-wave ODE. -/
theorem isPhasePlaneSystem_iff_isTravellingWaveODE {D f U : ℝ → ℝ}
    (hU₂ : Differentiable ℝ (deriv U)) (c : ℝ) {S : Set ℝ} (hD_ne : ∀ z ∈ S, D (U z) ≠ 0) :
    IsPhasePlaneSystem D f c U (fun z ↦ -deriv U z) S ↔ IsTravellingWaveODE D f c U S := by
  constructor
  · intro hSys z hz
    obtain ⟨_, hv⟩ := hSys z hz
    have hdv : deriv (fun w ↦ -deriv U w) z = -deriv (deriv U) z :=
      ((hU₂ z).hasDerivAt.neg).deriv
    rw [hdv] at hv
    have hD := hD_ne z hz
    have hmul := (eq_div_iff hD).mp hv
    linarith [show (-deriv U z) ^ 2 = (deriv U z) ^ 2 by ring]
  · intro hODE z hz
    refine ⟨by simp, ?_⟩
    have hdv : deriv (fun w ↦ -deriv U w) z = -deriv (deriv U) z :=
      ((hU₂ z).hasDerivAt.neg).deriv
    rw [hdv]
    have hD := hD_ne z hz
    rw [eq_div_iff hD]
    have hz_ode := hODE z hz
    linarith [show (-deriv U z) ^ 2 = (deriv U z) ^ 2 by ring]

/-- Eliminated phase-plane ODE for `V(u)` as a function of density `u`:
`V(u) * d/du [D(u) * V(u)] - c * V(u) + f(u) = 0`. -/
def IsReducedPhaseODE (D f : ℝ → ℝ) (c : ℝ) (V : ℝ → ℝ) (S : Set ℝ := Set.Ioo 0 1) : Prop :=
  ∀ u ∈ S, V u * deriv (fun w ↦ D w * V w) u - c * V u + f u = 0

/-- Definitional expansion of `IsReducedPhaseODE`. -/
theorem isReducedPhaseODE_def (D f : ℝ → ℝ) (c : ℝ) (V : ℝ → ℝ) (S : Set ℝ := Set.Ioo 0 1) :
    IsReducedPhaseODE D f c V S ↔
      ∀ u ∈ S, V u * deriv (fun w ↦ D w * V w) u - c * V u + f u = 0 := by
  unfold IsReducedPhaseODE; rfl

/-- **Elimination of the travelling-wave coordinate `z`**: if `(U, z ↦ V (U z))` solves the
coupled phase-plane system with `D(U(z)) ≠ 0`, then `V` solves the reduced phase-plane ODE at
`u = U(z)`. -/
theorem isReducedPhaseODE_of_isPhasePlaneSystem {D f U V : ℝ → ℝ}
    (hD : Differentiable ℝ D) (hV : Differentiable ℝ V) (hU : Differentiable ℝ U)
    (c : ℝ) {S : Set ℝ} (hD_ne : ∀ z ∈ S, D (U z) ≠ 0)
    (hSys : IsPhasePlaneSystem D f c U (fun z ↦ V (U z)) S) :
    ∀ z ∈ S, V (U z) * deriv (fun w ↦ D w * V w) (U z) - c * V (U z) + f (U z) = 0 := by
  intro z hz
  obtain ⟨hu, hv⟩ := hSys z hz
  have hcomp : deriv (fun w ↦ V (U w)) z = deriv V (U z) * deriv U z :=
    ((hV (U z)).hasDerivAt.comp z (hU z).hasDerivAt).deriv
  rw [hu] at hcomp
  have hprod : deriv (fun w ↦ D w * V w) (U z) =
      deriv D (U z) * V (U z) + D (U z) * deriv V (U z) :=
    ((hD (U z)).hasDerivAt.fun_mul (hV (U z)).hasDerivAt).deriv
  have hD0 := hD_ne z hz
  have hv_mul := (eq_div_iff hD0).mp (hcomp.symm.trans hv)
  rw [hprod]
  linear_combination -hv_mul

/-! ### Linearisation Near `(u, v) = (0, 0)` -/

/-- Linearised `2 × 2` system matrix `(1 / D₀) * !![0, -D₀; f'₀, -c]` at `(u, v) = (0, 0)`. -/
def linearisedMatrix (D₀ f'₀ c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i.1, j.1 with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => f'₀ / D₀
    | _, _ => -c / D₀

/-- Trace of `linearisedMatrix D₀ f'₀ c` is `-c / D₀`. -/
theorem trace_linearisedMatrix (D₀ f'₀ c : ℝ) :
    Matrix.trace (linearisedMatrix D₀ f'₀ c) = -c / D₀ := by
  simp [Matrix.trace, Fin.sum_univ_two, linearisedMatrix]

/-- Determinant of `linearisedMatrix D₀ f'₀ c` is `f'₀ / D₀`. -/
theorem det_linearisedMatrix (D₀ f'₀ c : ℝ) :
    Matrix.det (linearisedMatrix D₀ f'₀ c) = f'₀ / D₀ := by
  simp [Matrix.det_fin_two, linearisedMatrix]

/-- Discriminant `(tr A)^2 - 4 * det A` of the characteristic polynomial of `linearisedMatrix`. -/
def linearisedDiscrim (D₀ f'₀ c : ℝ) : ℝ :=
  (Matrix.trace (linearisedMatrix D₀ f'₀ c)) ^ 2 - 4 * Matrix.det (linearisedMatrix D₀ f'₀ c)

/-- **Linear wavespeed threshold**: for `D₀ > 0`, `f'₀ ≥ 0`, and `c ≥ 0`, the characteristic
polynomial of `linearisedMatrix D₀ f'₀ c` has non-negative discriminant (real non-oscillatory
eigenvalues) if and only if `c ≥ linearWaveSpeed D₀ f'₀ = 2 * √(f'₀ * D₀)`. -/
theorem linearisedMatrix_charpoly_discrim_nonneg_iff {D₀ f'₀ c : ℝ}
    (hD₀ : 0 < D₀) (hf'₀ : 0 ≤ f'₀) (hc : 0 ≤ c) :
    0 ≤ linearisedDiscrim D₀ f'₀ c ↔ linearWaveSpeed D₀ f'₀ ≤ c := by
  unfold linearisedDiscrim linearWaveSpeed
  rw [trace_linearisedMatrix, det_linearisedMatrix]
  have hD₀_ne : D₀ ≠ 0 := hD₀.ne'
  have hD₀_sq : 0 < D₀ ^ 2 := sq_pos_of_pos hD₀
  have hdisc : (-c / D₀) ^ 2 - 4 * (f'₀ / D₀) = (c ^ 2 - 4 * (f'₀ * D₀)) / D₀ ^ 2 := by
    field_simp [hD₀_ne]
  rw [hdisc, div_nonneg_iff]
  have hpos_iff : 0 ≤ c ^ 2 - 4 * (f'₀ * D₀) ↔ 2 * Real.sqrt (f'₀ * D₀) ≤ c := by
    have hsq : (2 * Real.sqrt (f'₀ * D₀)) ^ 2 = 4 * (f'₀ * D₀) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hf'₀ hD₀.le)]
      ring
    constructor
    · intro h
      have hle : (2 * Real.sqrt (f'₀ * D₀)) ^ 2 ≤ c ^ 2 := by linarith
      nlinarith [Real.sqrt_nonneg (f'₀ * D₀)]
    · intro h
      have hle : (2 * Real.sqrt (f'₀ * D₀)) ^ 2 ≤ c ^ 2 := by
        nlinarith [Real.sqrt_nonneg (f'₀ * D₀)]
      linarith
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact hpos_iff.mp h1
    · linarith
  · intro h
    exact Or.inl ⟨hpos_iff.mpr h, hD₀_sq.le⟩

end Papers.arxiv_2407_07915
