module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio del Amo, George Datseris, Mark
   Holland, "Limitations of the Generalized Pareto Distribution-based estimators for the local
   dimension", arXiv:2411.14297 (v1), https://arxiv.org/abs/2411.14297v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14297.Basic
public import PaperLib.Analysis.ODE.AutonomousFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuous Dynamical Systems: Extremal Index Ambiguity, Lorenz 63, and Lorenz 96

Formalizes Sections 4.1–4.3 (`Continuous Systems`) of Ignacio del Amo, George Datseris, and Mark
Holland, *"Limitations of the Generalized Pareto Distribution-based estimators for the local
dimension"* (`arXiv:2411.14297v1`).

## Main declarations
- Section 4.1: `meanClusterSize`, `meanClusterDuration`,
  `meanClusterDuration_eq_meanClusterSize_mul`, `sqrtQuantile`,
  `one_sub_sqrtQuantile_mul_eq_sqrt`.
- Section 4.2: `lorenz63VecField`, `lorenz63Sigma`, `lorenz63Rho`, `lorenz63Beta`,
  `contDiff_lorenz63VecField`, equilibria (`lorenz63VecField_zero`, `lorenz63VecField_posEq`,
  `lorenz63VecField_negEq`, `lorenz63VecField_eq_zero_iff`), phase-space divergence
  `trace_fderiv_lorenz63VecField`, Lyapunov function `lorenz63Lyapunov`, and global forward ODE
  existence and uniqueness `existsUnique_globalForward_lorenz63`.
- Section 4.3: `lorenz96VecField`, `lorenz96DefaultN`, `lorenz96DefaultF`,
  `contDiff_lorenz96VecField`, cyclic advection orthogonality `lorenz96_advection_orthogonal`,
  energy dissipation bound `lorenz96_energy_deriv_le`, and global forward ODE existence and
  uniqueness `existsUnique_globalForward_lorenz96`.

## Source correspondence
- `MAIN.tex` Section 4.1 (`Extremal index estimates`, lines 404–443), Eq. `(14)`.
- `MAIN.tex` Section 4.2 (`Lorenz 63`, lines 445–475), Eq. `(15)`.
- `MAIN.tex` Section 4.3 (`Lorenz 96`, lines 477–490), Eq. `(16)`.

## Formalization Notes
None in Sections 4.1–4.3.
-/

namespace Papers.arxiv_2411_14297

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

public section

/-! ### Section 4.1: Extremal index estimates -/

section ExtremalIndexEstimates

/-- Mean cluster size $\langle i_c \rangle = \theta^{-1}$ inferred from an extremal index
$\theta$. -/
@[expose]
noncomputable def meanClusterSize (θ : ℝ) : ℝ :=
  θ⁻¹

/-- Definitional unfolding of `meanClusterSize`. -/
lemma meanClusterSize_def (θ : ℝ) :
    meanClusterSize θ = θ⁻¹ :=
  rfl

/-- Mean cluster size decreases monotonically on `(0, ∞)` as `θ` increases. -/
theorem meanClusterSize_antitoneOn : AntitoneOn meanClusterSize (Ioi (0 : ℝ)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  rw [meanClusterSize_def, meanClusterSize_def]
  exact inv_anti₀ hθ₁ hle

/-- Mean cluster size strictly decreases on `(0, ∞)` as `θ` increases. -/
theorem meanClusterSize_strictAntiOn : StrictAntiOn meanClusterSize (Ioi (0 : ℝ)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [meanClusterSize_def, meanClusterSize_def]
  exact inv_strictAnti₀ hθ₁ hlt

/-- Mean temporal cluster duration $\langle t_c \rangle = \Delta t / \theta$ for sampling step
$\Delta t$ and extremal index $\theta$. -/
@[expose]
noncomputable def meanClusterDuration (Δt θ : ℝ) : ℝ :=
  Δt / θ

/-- Definitional unfolding of `meanClusterDuration`. -/
lemma meanClusterDuration_def (Δt θ : ℝ) :
    meanClusterDuration Δt θ = Δt / θ :=
  rfl

/-- Cluster duration identity
$\langle t_c \rangle = \langle i_c \rangle \Delta t = \Delta t / \theta$. -/
theorem meanClusterDuration_eq_meanClusterSize_mul (Δt θ : ℝ) :
    meanClusterDuration Δt θ = meanClusterSize θ * Δt := by
  rw [meanClusterDuration_def, meanClusterSize_def, div_eq_inv_mul]

/-- Mean cluster duration is monotone in the sampling time step `Δt` when `0 ≤ θ`. -/
theorem meanClusterDuration_mono_dt {θ : ℝ} (hθ : 0 ≤ θ) {Δt₁ Δt₂ : ℝ} (hΔ : Δt₁ ≤ Δt₂) :
    meanClusterDuration Δt₁ θ ≤ meanClusterDuration Δt₂ θ := by
  rw [meanClusterDuration_def, meanClusterDuration_def]
  exact div_le_div_of_nonneg_right hΔ hθ

/-- Mean cluster duration is strictly increasing in `Δt` when `0 < θ`. -/
theorem meanClusterDuration_strictMono_dt {θ : ℝ} (hθ : 0 < θ) {Δt₁ Δt₂ : ℝ} (hΔ : Δt₁ < Δt₂) :
    meanClusterDuration Δt₁ θ < meanClusterDuration Δt₂ θ := by
  rw [meanClusterDuration_def, meanClusterDuration_def]
  exact div_lt_div_of_pos_right hΔ hθ

/-- Mean cluster duration decreases monotonically in `θ > 0` for `Δt ≥ 0`. -/
theorem meanClusterDuration_antitone_theta {Δt : ℝ} (hΔ : 0 ≤ Δt) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hle : θ₁ ≤ θ₂) :
    meanClusterDuration Δt θ₂ ≤ meanClusterDuration Δt θ₁ := by
  rw [meanClusterDuration_eq_meanClusterSize_mul, meanClusterDuration_eq_meanClusterSize_mul]
  exact mul_le_mul_of_nonneg_right (meanClusterSize_antitoneOn hθ₁ (hθ₁.trans_le hle) hle) hΔ

/-- Adaptive quantile $q(t_l, \Delta t) = 1 - 1 / \sqrt{t_l / \Delta t}$ selecting
approximately $\sqrt{N}$ extremes out of $N \approx t_l / \Delta t$ samples. -/
@[expose]
noncomputable def sqrtQuantile (tl Δt : ℝ) : ℝ :=
  1 - 1 / Real.sqrt (tl / Δt)

/-- Definitional unfolding of `sqrtQuantile`. -/
lemma sqrtQuantile_def (tl Δt : ℝ) :
    sqrtQuantile tl Δt = 1 - 1 / Real.sqrt (tl / Δt) :=
  rfl

/-- Out of $N = t_l / \Delta t$ points, the adaptive quantile `sqrtQuantile tl Δt` leaves
$(1 - q)(t_l / \Delta t) = \sqrt{t_l / \Delta t}$ points as extremes when `0 < tl` and
`0 < Δt`. -/
theorem one_sub_sqrtQuantile_mul_eq_sqrt {tl Δt : ℝ} (htl : 0 < tl) (hΔt : 0 < Δt) :
    (1 - sqrtQuantile tl Δt) * (tl / Δt) = Real.sqrt (tl / Δt) := by
  have hN : 0 < tl / Δt := div_pos htl hΔt
  have hsqrt_ne : Real.sqrt (tl / Δt) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  rw [sqrtQuantile_def, sub_sub_cancel, one_div]
  calc (Real.sqrt (tl / Δt))⁻¹ * (tl / Δt)
      = (Real.sqrt (tl / Δt))⁻¹ * (Real.sqrt (tl / Δt) * Real.sqrt (tl / Δt)) := by
        rw [Real.mul_self_sqrt hN.le]
    _ = Real.sqrt (tl / Δt) := by
        rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]

/-- For positive `tl` and `Δt`, `sqrtQuantile tl Δt < 1`. -/
theorem sqrtQuantile_lt_one {tl Δt : ℝ} (htl : 0 < tl) (hΔt : 0 < Δt) :
    sqrtQuantile tl Δt < 1 := by
  have hpos : 0 < 1 / Real.sqrt (tl / Δt) := one_div_pos.mpr (Real.sqrt_pos.mpr (div_pos htl hΔt))
  rw [sqrtQuantile_def]
  linarith

/-- Whenever `0 < Δt ≤ tl`, `0 ≤ sqrtQuantile tl Δt`. -/
theorem sqrtQuantile_nonneg {tl Δt : ℝ} (hΔt : 0 < Δt) (hle : Δt ≤ tl) :
    0 ≤ sqrtQuantile tl Δt := by
  have hone : 1 ≤ tl / Δt := (one_le_div hΔt).mpr hle
  have hsqrt : 1 ≤ Real.sqrt (tl / Δt) := Real.one_le_sqrt.mpr hone
  rw [sqrtQuantile_def, sub_nonneg]
  exact (div_le_one (zero_lt_one.trans_le hsqrt)).mpr hsqrt

/-- For fixed `Δt > 0`, `sqrtQuantile tl Δt` increases monotonically with trajectory length
`tl > 0`. -/
theorem sqrtQuantile_mono_tl {Δt : ℝ} (hΔt : 0 < Δt) {tl₁ tl₂ : ℝ} (htl₁ : 0 < tl₁)
    (hle : tl₁ ≤ tl₂) : sqrtQuantile tl₁ Δt ≤ sqrtQuantile tl₂ Δt := by
  rw [sqrtQuantile_def, sqrtQuantile_def]
  refine sub_le_sub_left ?_ 1
  refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (div_pos htl₁ hΔt)) ?_
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hle hΔt.le)

/-- For fixed `tl > 0`, `sqrtQuantile tl Δt` decreases monotonically as sampling step `Δt > 0`
increases. -/
theorem sqrtQuantile_antitone_dt {tl : ℝ} (htl : 0 < tl) {Δt₁ Δt₂ : ℝ} (hΔ₁ : 0 < Δt₁)
    (hle : Δt₁ ≤ Δt₂) : sqrtQuantile tl Δt₂ ≤ sqrtQuantile tl Δt₁ := by
  rw [sqrtQuantile_def, sqrtQuantile_def]
  refine sub_le_sub_left ?_ 1
  refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (div_pos htl (hΔ₁.trans_le hle))) ?_
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left htl.le hΔ₁ hle)

end ExtremalIndexEstimates

/-! ### Section 4.2: Lorenz 63 -/

section Lorenz63

/-- Classical Lorenz 63 Prandtl number $\sigma = 10$. -/
@[expose]
def lorenz63Sigma : ℝ :=
  10

/-- Classical Lorenz 63 Rayleigh number $\rho = 28$. -/
@[expose]
def lorenz63Rho : ℝ :=
  28

/-- Classical Lorenz 63 geometric factor $\beta = 8/3$. -/
@[expose]
noncomputable def lorenz63Beta : ℝ :=
  8 / 3

/-- The Lorenz 63 vector field on $\mathbb{R}^3$:
$\dot{x}_0 = \sigma (x_1 - x_0)$, $\dot{x}_1 = x_0 (\rho - x_2) - x_1$,
$\dot{x}_2 = x_0 x_1 - \beta x_2$. -/
@[expose]
def lorenz63VecField (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2]

/-- Definitional unfolding of `lorenz63VecField`. -/
lemma lorenz63VecField_def (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63VecField σ ρ β x =
      WithLp.toLp 2 ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2] :=
  rfl

@[simp]
lemma lorenz63VecField_apply_zero (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63VecField σ ρ β x 0 = σ * (x 1 - x 0) :=
  rfl

@[simp]
lemma lorenz63VecField_apply_one (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63VecField σ ρ β x 1 = x 0 * (ρ - x 2) - x 1 :=
  rfl

@[simp]
lemma lorenz63VecField_apply_two (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63VecField σ ρ β x 2 = x 0 * x 1 - β * x 2 :=
  rfl

/-- The Lorenz 63 vector field is $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_lorenz63VecField (σ ρ β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (lorenz63VecField σ ρ β) := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.of_le le_top
  fin_cases i
  · exact contDiff_const.mul ((hp 1).sub (hp 0))
  · exact ((hp 0).mul (contDiff_const.sub (hp 2))).sub (hp 1)
  · exact ((hp 0).mul (hp 1)).sub (contDiff_const.mul (hp 2))

/-- The origin is an equilibrium of the Lorenz 63 system for all parameter values. -/
theorem lorenz63VecField_zero (σ ρ β : ℝ) :
    lorenz63VecField σ ρ β 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The positive symmetric Lorenz equilibrium
$(\sqrt{\beta(\rho - 1)}, \sqrt{\beta(\rho - 1)}, \rho - 1)$. -/
@[expose]
noncomputable def lorenz63PosEq (ρ β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt (β * (ρ - 1)), Real.sqrt (β * (ρ - 1)), ρ - 1]

/-- The negative symmetric Lorenz equilibrium
$(-\sqrt{\beta(\rho - 1)}, -\sqrt{\beta(\rho - 1)}, \rho - 1)$. -/
@[expose]
noncomputable def lorenz63NegEq (ρ β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sqrt (β * (ρ - 1)), -Real.sqrt (β * (ρ - 1)), ρ - 1]

@[simp]
lemma lorenz63PosEq_apply_zero (ρ β : ℝ) :
    lorenz63PosEq ρ β 0 = Real.sqrt (β * (ρ - 1)) :=
  rfl

@[simp]
lemma lorenz63PosEq_apply_one (ρ β : ℝ) :
    lorenz63PosEq ρ β 1 = Real.sqrt (β * (ρ - 1)) :=
  rfl

@[simp]
lemma lorenz63PosEq_apply_two (ρ β : ℝ) :
    lorenz63PosEq ρ β 2 = ρ - 1 :=
  rfl

@[simp]
lemma lorenz63NegEq_apply_zero (ρ β : ℝ) :
    lorenz63NegEq ρ β 0 = -Real.sqrt (β * (ρ - 1)) :=
  rfl

@[simp]
lemma lorenz63NegEq_apply_one (ρ β : ℝ) :
    lorenz63NegEq ρ β 1 = -Real.sqrt (β * (ρ - 1)) :=
  rfl

@[simp]
lemma lorenz63NegEq_apply_two (ρ β : ℝ) :
    lorenz63NegEq ρ β 2 = ρ - 1 :=
  rfl

/-- For `0 ≤ β` and `1 ≤ ρ`, `lorenz63PosEq ρ β` is an equilibrium of `lorenz63VecField`. -/
theorem lorenz63VecField_posEq {σ ρ β : ℝ} (hβ : 0 ≤ β) (hρ : 1 ≤ ρ) :
    lorenz63VecField σ ρ β (lorenz63PosEq ρ β) = 0 := by
  ext i
  have hnonneg : 0 ≤ β * (ρ - 1) := mul_nonneg hβ (sub_nonneg.mpr hρ)
  fin_cases i
  · simp
  · simp
  · simp [Real.mul_self_sqrt hnonneg]

/-- For `0 ≤ β` and `1 ≤ ρ`, `lorenz63NegEq ρ β` is an equilibrium of `lorenz63VecField`. -/
theorem lorenz63VecField_negEq {σ ρ β : ℝ} (hβ : 0 ≤ β) (hρ : 1 ≤ ρ) :
    lorenz63VecField σ ρ β (lorenz63NegEq ρ β) = 0 := by
  ext i
  have hnonneg : 0 ≤ β * (ρ - 1) := mul_nonneg hβ (sub_nonneg.mpr hρ)
  fin_cases i
  · simp
  · simp
  · simp [Real.mul_self_sqrt hnonneg]

/-- Complete classification of Lorenz 63 equilibria when `σ ≠ 0` and `0 < β`. -/
theorem lorenz63VecField_eq_zero_iff {σ ρ β : ℝ} (hσ : σ ≠ 0) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63VecField σ ρ β x = 0 ↔
      x = 0 ∨ (1 ≤ ρ ∧ (x = lorenz63PosEq ρ β ∨ x = lorenz63NegEq ρ β)) := by
  constructor
  · intro hx
    have h0 : σ * (x 1 - x 0) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hx
      simpa using this
    have h1 : x 0 * (ρ - x 2) - x 1 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hx
      simpa using this
    have h2 : x 0 * x 1 - β * x 2 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hx
      simpa using this
    have hx10 : x 1 = x 0 := by
      have : x 1 - x 0 = 0 := (mul_eq_zero.mp h0).resolve_left hσ
      linarith
    by_cases hx0 : x 0 = 0
    · left
      have hx1 : x 1 = 0 := by linarith
      have hx2 : x 2 = 0 := by
        have hbx2 : β * x 2 = 0 := by
          rw [hx0, zero_mul, zero_sub, neg_eq_zero] at h2
          exact h2
        exact (mul_eq_zero.mp hbx2).resolve_left hβ.ne'
      ext i
      fin_cases i <;> simp [hx0, hx1, hx2]
    · right
      have hfac : x 0 * (ρ - 1 - x 2) = 0 := by
        calc x 0 * (ρ - 1 - x 2)
            = x 0 * (ρ - x 2) - x 1 + (x 1 - x 0) := by ring
          _ = 0 := by rw [h1, hx10]; ring
      have hx2 : x 2 = ρ - 1 := by
        have : ρ - 1 - x 2 = 0 := (mul_eq_zero.mp hfac).resolve_left hx0
        linarith
      have hsq : x 0 ^ 2 = β * (ρ - 1) := by
        calc x 0 ^ 2 = x 0 * x 1 := by rw [hx10, sq]
          _ = β * x 2 := by linarith
          _ = β * (ρ - 1) := by rw [hx2]
      have hnonneg : 0 ≤ β * (ρ - 1) := hsq ▸ sq_nonneg (x 0)
      have hρ : 1 ≤ ρ := by
        have : 0 ≤ ρ - 1 := nonneg_of_mul_nonneg_right hnonneg hβ
        linarith
      refine ⟨hρ, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (by rw [hsq, Real.sq_sqrt hnonneg] : x 0 ^ 2 = (Real.sqrt (β * (ρ - 1))) ^ 2) with
        hpos | hneg
      · left
        ext i
        fin_cases i <;> simp [hpos, hx10, hx2]
      · right
        ext i
        fin_cases i <;> simp [hneg, hx10, hx2]
  · rintro (rfl | ⟨hρ, rfl | rfl⟩)
    · exact lorenz63VecField_zero σ ρ β
    · exact lorenz63VecField_posEq hβ.le hρ
    · exact lorenz63VecField_negEq hβ.le hρ

/-- Explicit Fréchet derivative of the Lorenz 63 vector field at `x`. -/
@[expose]
noncomputable def lorenz63FDeriv (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let p := fun i : Fin 3 ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![σ • (p 1 - p 0), (ρ - x 2) • p 0 - p 1 - x 0 • p 2, x 1 • p 0 + x 0 • p 1 - β • p 2])

/-- Fréchet differentiability of `lorenz63VecField` with explicit derivative `lorenz63FDeriv`. -/
theorem hasFDerivAt_lorenz63VecField (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (lorenz63VecField σ ρ β) (lorenz63FDeriv σ ρ β x) x := by
  let p := fun i : Fin 3 ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) (p i) x :=
    fun i ↦ (p i).hasFDerivAt
  have hpi : HasFDerivAt (fun y ↦ EuclideanSpace.equiv (Fin 3) ℝ (lorenz63VecField σ ρ β y))
      (ContinuousLinearMap.pi
        ![σ • (p 1 - p 0), (ρ - x 2) • p 0 - p 1 - x 0 • p 2, x 1 • p 0 + x 0 • p 1 - β • p 2])
      x := by
    rw [hasFDerivAt_pi]
    intro i
    match i with
    | 0 =>
      have hsm := ((hp 1).sub (hp 0)).const_smul σ
      refine hsm.congr_fderiv ?_
      ext h
      simp [p]
    | 1 =>
      have hmul := (hp 0).smul ((hasFDerivAt_const ρ x).sub (hp 2))
      have hsub := hmul.sub (hp 1)
      refine hsub.congr_fderiv ?_
      ext h
      simp [p]
      ring
    | 2 =>
      have hmul := (hp 0).smul (hp 1)
      have hsub := hmul.sub ((hp 2).const_smul β)
      refine hsub.congr_fderiv ?_
      ext h
      simp [p]
      ring
  have hcomp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  refine hcomp.congr_fderiv rfl

/-- Constant negative divergence of the Lorenz 63 flow:
$\mathrm{div}\, v(x) = -(\sigma + 1 + \beta)$. -/
theorem trace_fderiv_lorenz63VecField (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        (fderiv ℝ (lorenz63VecField σ ρ β) x).toLinearMap =
      -(σ + 1 + β) := by
  rw [(hasFDerivAt_lorenz63VecField σ ρ β x).fderiv]
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hdiag : ∀ i : Fin 3,
      (lorenz63FDeriv σ ρ β x (EuclideanSpace.single i 1)) i =
        (![σ • (EuclideanSpace.proj (𝕜 := ℝ) 1 - EuclideanSpace.proj (𝕜 := ℝ) 0),
          (ρ - x 2) • EuclideanSpace.proj (𝕜 := ℝ) 0 - EuclideanSpace.proj (𝕜 := ℝ) 1 -
            x 0 • EuclideanSpace.proj (𝕜 := ℝ) 2,
          x 1 • EuclideanSpace.proj (𝕜 := ℝ) 0 + x 0 • EuclideanSpace.proj (𝕜 := ℝ) 1 -
            β • EuclideanSpace.proj (𝕜 := ℝ) 2] :
          Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) i (EuclideanSpace.single i 1) :=
    fun _ ↦ rfl
  simp only [Fin.sum_univ_three, hdiag, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, sub_apply, smul_apply, smul_eq_mul]
  change (σ * (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) 1 -
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) 0)) +
    ((ρ - x 2) * EuclideanSpace.single (1 : Fin 3) (1 : ℝ) 0 -
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) 1 -
      x 0 * EuclideanSpace.single (1 : Fin 3) (1 : ℝ) 2) +
    (x 1 * EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 0 +
      x 0 * EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 1 -
      β * EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 2) = -(σ + 1 + β)
  simp
  ring

/-- The standard Lorenz trapping Lyapunov function
$V(x) = x_0^2 + x_1^2 + (x_2 - \rho - \sigma)^2$. -/
@[expose]
def lorenz63Lyapunov (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + (x 2 - ρ - σ) ^ 2

/-- Definitional unfolding of `lorenz63Lyapunov`. -/
lemma lorenz63Lyapunov_def (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Lyapunov σ ρ x = x 0 ^ 2 + x 1 ^ 2 + (x 2 - ρ - σ) ^ 2 :=
  rfl

lemma lorenz63Lyapunov_eq_dist_sq (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Lyapunov σ ρ x = ‖x - WithLp.toLp 2 ![0, 0, ρ + σ]‖ ^ 2 := by
  rw [lorenz63Lyapunov_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  change x 0 ^ 2 + x 1 ^ 2 + (x 2 - ρ - σ) ^ 2 =
    (x 0 - 0) ^ 2 + (x 1 - 0) ^ 2 + (x 2 - (ρ + σ)) ^ 2
  ring

private lemma hasDerivWithinAt_lorenz63Lyapunov {σ ρ β : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (lorenz63VecField σ ρ β (γ s)) S s) :
    HasDerivWithinAt (fun r ↦ lorenz63Lyapunov σ ρ (γ r))
      (2 * γ s 0 * (σ * (γ s 1 - γ s 0)) + 2 * γ s 1 * (γ s 0 * (ρ - γ s 2) - γ s 1) +
        2 * (γ s 2 - ρ - σ) * (γ s 0 * γ s 1 - β * γ s 2))
      S s := by
  have hc : ∀ i : Fin 3,
      HasDerivWithinAt (fun r ↦ γ r i) (lorenz63VecField σ ρ β (γ s) i) S s := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s hγ
  have h0 : HasDerivWithinAt (fun r ↦ γ r 0 ^ 2)
      (2 * γ s 0 * (σ * (γ s 1 - γ s 0))) S s := by
    have hd := (hc 0).fun_pow 2
    simpa [lorenz63VecField_apply_zero, mul_assoc] using hd
  have h1 : HasDerivWithinAt (fun r ↦ γ r 1 ^ 2)
      (2 * γ s 1 * (γ s 0 * (ρ - γ s 2) - γ s 1)) S s := by
    have hd := (hc 1).fun_pow 2
    simpa [lorenz63VecField_apply_one, mul_assoc] using hd
  have h2 : HasDerivWithinAt (fun r ↦ (γ r 2 - ρ - σ) ^ 2)
      (2 * (γ s 2 - ρ - σ) * (γ s 0 * γ s 1 - β * γ s 2)) S s := by
    have hlin : HasDerivWithinAt (fun r ↦ γ r 2 - ρ - σ)
        (lorenz63VecField σ ρ β (γ s) 2) S s :=
      ((hc 2).sub_const ρ).sub_const σ
    have hd := hlin.fun_pow 2
    simpa [lorenz63VecField_apply_two, mul_assoc] using hd
  exact (h0.add h1).add h2

private lemma lorenz63Lyapunov_deriv_le {σ ρ β : ℝ} (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin 3)) :
    2 * x 0 * (σ * (x 1 - x 0)) + 2 * x 1 * (x 0 * (ρ - x 2) - x 1) +
        2 * (x 2 - ρ - σ) * (x 0 * x 1 - β * x 2) ≤
      -(min (2 * σ) (min 2 β)) * lorenz63Lyapunov σ ρ x + β * (ρ + σ) ^ 2 := by
  set m := min (2 * σ) (min 2 β)
  have hm0 : m ≤ 2 * σ := min_le_left _ _
  have hm1 : m ≤ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : m ≤ β := (min_le_right _ _).trans (min_le_right _ _)
  have hid :
      2 * x 0 * (σ * (x 1 - x 0)) + 2 * x 1 * (x 0 * (ρ - x 2) - x 1) +
          2 * (x 2 - ρ - σ) * (x 0 * x 1 - β * x 2) =
        -(2 * σ * x 0 ^ 2 + 2 * x 1 ^ 2 + β * (x 2 - ρ - σ) ^ 2) - β * x 2 ^ 2 +
          β * (ρ + σ) ^ 2 := by
    ring
  rw [hid, lorenz63Lyapunov_def]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2 - ρ - σ), sq_nonneg (x 2)]

/-- Global forward ODE existence and uniqueness on `[0, ∞)` for the Lorenz 63 system when
`0 < σ` and `0 < β`, proved via compact trapping of the Lyapunov ball
`lorenz63Lyapunov σ ρ x ≤ max (lorenz63Lyapunov σ ρ x₀) (β * (ρ + σ) ^ 2 / min (2 * σ) (min 2 β))`.
-/
theorem existsUnique_globalForward_lorenz63 {σ ρ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        lorenz63Lyapunov σ ρ (γ t) ≤
          max (lorenz63Lyapunov σ ρ x₀) (β * (ρ + σ) ^ 2 / min (2 * σ) (min 2 β)) ∧
        HasDerivAt γ (lorenz63VecField σ ρ β (γ t)) t) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 3), δ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (lorenz63VecField σ ρ β (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  let c₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, ρ + σ]
  let m : ℝ := min (2 * σ) (min 2 β)
  have hm_pos : 0 < m := lt_min (by positivity) (lt_min (by norm_num) hβ)
  let B : ℝ := max (lorenz63Lyapunov σ ρ x₀) (β * (ρ + σ) ^ 2 / m)
  have hV_nonneg : ∀ x, 0 ≤ lorenz63Lyapunov σ ρ x := fun x ↦ by
    rw [lorenz63Lyapunov_def]
    positivity
  have hB_nonneg : 0 ≤ B := (hV_nonneg x₀).trans (le_max_left _ _)
  let K : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall c₀ (Real.sqrt B)
  have hK : IsCompact K := isCompact_closedBall c₀ (Real.sqrt B)
  have hmem_K_iff : ∀ x, x ∈ K ↔ lorenz63Lyapunov σ ρ x ≤ B := fun x ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, lorenz63Lyapunov_eq_dist_sq]
    rw [← Real.sqrt_le_sqrt_iff hB_nonneg, Real.sqrt_sq (norm_nonneg _)]
  have hv_c1 : ContDiffOn ℝ 1 (lorenz63VecField σ ρ β) Set.univ :=
    ((contDiff_lorenz63VecField σ ρ β).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T,
        γ t ∈ Set.univ ∧ HasDerivWithinAt γ (lorenz63VecField σ ρ β (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    rw [hmem_K_iff]
    let y : ℝ → ℝ := fun r ↦ lorenz63Lyapunov σ ρ (γ r)
    let y' : ℝ → ℝ := fun s ↦
      2 * γ s 0 * (σ * (γ s 1 - γ s 0)) + 2 * γ s 1 * (γ s 0 * (ρ - γ s 2) - γ s 1) +
        2 * (γ s 2 - ρ - σ) * (γ s 0 * γ s 1 - β * γ s 2)
    have hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s := fun s hs ↦
      hasDerivWithinAt_lorenz63Lyapunov ((hγ s hs).2.mono (Ici_subset_Ici.mpr hs.1))
    have hy_cont : ContinuousOn y (Ico 0 T) := fun s hs ↦
      ((hasDerivWithinAt_lorenz63Lyapunov (hγ s hs).2).continuousWithinAt).mono
        Ico_subset_Ici_self
    have hy0 : y 0 ≤ B := by
      change lorenz63Lyapunov σ ρ (γ 0) ≤ B
      rw [hγ0]
      exact le_max_left _ _
    have hdec : ∀ s ∈ Ico 0 T, B < y s → y' s ≤ 0 := fun s _ hgt ↦ by
      have hbound := lorenz63Lyapunov_deriv_le (σ := σ) (ρ := ρ) hβ (γ s)
      have hm_gt : β * (ρ + σ) ^ 2 / m < lorenz63Lyapunov σ ρ (γ s) :=
        (le_max_right _ _).trans_lt hgt
      have hmul : β * (ρ + σ) ^ 2 < m * lorenz63Lyapunov σ ρ (γ s) := by
        rw [div_lt_iff₀ hm_pos] at hm_gt
        linarith
      change 2 * γ s 0 * (σ * (γ s 1 - γ s 0)) + 2 * γ s 1 * (γ s 0 * (ρ - γ s 2) - γ s 1) +
        2 * (γ s 2 - ρ - σ) * (γ s 0 * γ s 1 - β * γ s 2) ≤ 0
      linarith
    exact ODE.le_of_hasDerivWithinAt_nonpos_of_gt hy_cont hyd hy0 hdec t ht
  obtain ⟨γ, hγ0, hγ, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ hv_c1 (mem_univ x₀) hK
      (subset_univ K) htrap
  refine ⟨γ, hγ0, fun t ht ↦ ?_, fun δ hδ0 hδ ↦ ?_⟩
  · have hmem := hγ t ht
    exact ⟨(hmem_K_iff (γ t)).mp hmem.2.1, hmem.2.2⟩
  · exact huniq δ hδ0 (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩)

end Lorenz63

/-! ### Section 4.3: Lorenz 96 -/

section Lorenz96

/-- Default Lorenz 96 dimension $n = 4$. -/
@[expose]
def lorenz96DefaultN : ℕ :=
  4

/-- Default Lorenz 96 forcing parameter $F = 32$. -/
@[expose]
def lorenz96DefaultF : ℝ :=
  32

/-- The $n$-dimensional Lorenz 96 vector field with cyclic boundary conditions on `Fin n`:
$\dot{x}_j = x_{j-1}(x_{j+1} - x_{j-2}) - x_j + F$. -/
@[expose]
def lorenz96VecField (n : ℕ) [NeZero n] (F : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ x (j - 1) * (x (j + 1) - x (j - 2)) - x j + F

/-- Definitional unfolding of `lorenz96VecField`. -/
lemma lorenz96VecField_def (n : ℕ) [NeZero n] (F : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lorenz96VecField n F x =
      WithLp.toLp 2 fun j : Fin n ↦ x (j - 1) * (x (j + 1) - x (j - 2)) - x j + F :=
  rfl

@[simp]
lemma lorenz96VecField_apply (n : ℕ) [NeZero n] (F : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    lorenz96VecField n F x j = x (j - 1) * (x (j + 1) - x (j - 2)) - x j + F :=
  rfl

/-- The Lorenz 96 vector field is $C^\infty$ on $\mathbb{R}^n$. -/
theorem contDiff_lorenz96VecField (n : ℕ) [NeZero n] (F : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (lorenz96VecField n F) := by
  rw [contDiff_euclidean]
  intro j
  have hp : ∀ k : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.of_le le_top
  exact (((hp (j - 1)).mul ((hp (j + 1)).sub (hp (j - 2)))).sub (hp j)).add contDiff_const

/-- Cyclic advection orthogonality of the quadratic term in Lorenz 96:
$\sum_{j \in \mathrm{Fin}\, n} x_j x_{j-1} (x_{j+1} - x_{j-2}) = 0$. -/
theorem lorenz96_advection_orthogonal (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, x j * (x (j - 1) * (x (j + 1) - x (j - 2))) = 0 := by
  have hsplit : ∑ j : Fin n, x j * (x (j - 1) * (x (j + 1) - x (j - 2))) =
      (∑ j : Fin n, x j * (x (j - 1) * x (j + 1))) -
        (∑ j : Fin n, x j * (x (j - 1) * x (j - 2))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hshift : ∑ j : Fin n, x j * (x (j - 1) * x (j - 2)) =
      ∑ j : Fin n, x j * (x (j - 1) * x (j + 1)) := by
    refine Fintype.sum_equiv (Equiv.addRight (-1 : Fin n)) _ _ fun j ↦ ?_
    rw [Equiv.coe_addRight]
    have h0 : j + (-1 : Fin n) = j - 1 := (sub_eq_add_neg j 1).symm
    have h1 : j + (-1 : Fin n) + 1 = j := neg_add_cancel_right j 1
    have h2 : j + (-1 : Fin n) - 1 = j - 2 := by
      rw [← sub_eq_add_neg, sub_sub]
      congr 1
      exact Fin.ext (by simp [Fin.val_add])
    dsimp only
    rw [h2, h1, h0]
    ring
  rw [hsplit, hshift, sub_self]

/-- Energy dissipation bound for Lorenz 96:
$\sum_j x_j \dot{x}_j \le -\frac{1}{2} \|x\|^2 + \frac{n F^2}{2}$. -/
theorem lorenz96_energy_deriv_le (n : ℕ) [NeZero n] (F : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, x j * lorenz96VecField n F x j ≤ -(1 / 2 : ℝ) * ‖x‖ ^ 2 + (n * F ^ 2) / 2 := by
  have hsplit : ∑ j : Fin n, x j * lorenz96VecField n F x j =
      (∑ j : Fin n, x j * (x (j - 1) * (x (j + 1) - x (j - 2)))) +
        ∑ j : Fin n, (-(x j ^ 2) + F * x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lorenz96VecField_apply]
    ring
  rw [hsplit, lorenz96_advection_orthogonal, zero_add]
  have hpt : ∀ j : Fin n, -(x j ^ 2) + F * x j ≤ -(1 / 2 : ℝ) * x j ^ 2 + F ^ 2 / 2 := fun j ↦ by
    nlinarith [sq_nonneg (x j - F)]
  calc ∑ j : Fin n, (-(x j ^ 2) + F * x j)
      ≤ ∑ j : Fin n, (-(1 / 2 : ℝ) * x j ^ 2 + F ^ 2 / 2) :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ = -(1 / 2 : ℝ) * ∑ j : Fin n, x j ^ 2 + ∑ _j : Fin n, (F ^ 2 / 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = -(1 / 2 : ℝ) * ‖x‖ ^ 2 + (n * F ^ 2) / 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

private lemma hasDerivWithinAt_norm_sq_euclidean {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (v (γ s)) S s) :
    HasDerivWithinAt (fun r ↦ ‖γ r‖ ^ 2) (2 * ∑ j : Fin n, γ s j * v (γ s) j) S s := by
  have hsq : ∀ r, ‖γ r‖ ^ 2 = ∑ j : Fin n, γ r j ^ 2 := fun r ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  simp_rw [hsq]
  have hterm : ∀ j : Fin n,
      HasDerivWithinAt (fun r ↦ γ r j ^ 2) (2 * (γ s j * v (γ s) j)) S s := fun j ↦ by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt s hγ
    simpa [mul_assoc] using hc.fun_pow 2
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  simpa only [← Finset.mul_sum] using hsum

/-- Global forward ODE existence and uniqueness on `[0, ∞)` for the $n$-dimensional Lorenz 96
system, proved via compact trapping of the ball `‖x‖ ^ 2 ≤ max (‖x₀‖ ^ 2) (n * F ^ 2)`. -/
theorem existsUnique_globalForward_lorenz96 (n : ℕ) [NeZero n] (F : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        ‖γ t‖ ^ 2 ≤ max (‖x₀‖ ^ 2) ((n : ℝ) * F ^ 2) ∧
        HasDerivAt γ (lorenz96VecField n F (γ t)) t) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin n), δ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (lorenz96VecField n F (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  let B : ℝ := max (‖x₀‖ ^ 2) ((n : ℝ) * F ^ 2)
  have hB_nonneg : 0 ≤ B := (sq_nonneg _).trans (le_max_left _ _)
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (Real.sqrt B)
  have hK : IsCompact K := isCompact_closedBall 0 (Real.sqrt B)
  have hmem_K_iff : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ K ↔ ‖x‖ ^ 2 ≤ B := fun x ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [← Real.sqrt_le_sqrt_iff hB_nonneg, Real.sqrt_sq (norm_nonneg _)]
  have hv_c1 : ContDiffOn ℝ 1 (lorenz96VecField n F) Set.univ :=
    ((contDiff_lorenz96VecField n F).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T,
        γ t ∈ Set.univ ∧ HasDerivWithinAt γ (lorenz96VecField n F (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    rw [hmem_K_iff]
    let y : ℝ → ℝ := fun r ↦ ‖γ r‖ ^ 2
    let y' : ℝ → ℝ := fun s ↦ 2 * ∑ j : Fin n, γ s j * lorenz96VecField n F (γ s) j
    have hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s := fun s hs ↦
      hasDerivWithinAt_norm_sq_euclidean ((hγ s hs).2.mono (Ici_subset_Ici.mpr hs.1))
    have hy_cont : ContinuousOn y (Ico 0 T) := fun s hs ↦
      ((hasDerivWithinAt_norm_sq_euclidean (hγ s hs).2).continuousWithinAt).mono
        Ico_subset_Ici_self
    have hy0 : y 0 ≤ B := by
      change ‖γ 0‖ ^ 2 ≤ B
      rw [hγ0]
      exact le_max_left _ _
    have hdec : ∀ s ∈ Ico 0 T, B < y s → y' s ≤ 0 := fun s _ hgt ↦ by
      have hbound := lorenz96_energy_deriv_le n F (γ s)
      have hnF_lt : (n : ℝ) * F ^ 2 < ‖γ s‖ ^ 2 := (le_max_right _ _).trans_lt hgt
      change 2 * ∑ j : Fin n, γ s j * lorenz96VecField n F (γ s) j ≤ 0
      linarith
    exact ODE.le_of_hasDerivWithinAt_nonpos_of_gt hy_cont hyd hy0 hdec t ht
  obtain ⟨γ, hγ0, hγ, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ hv_c1 (mem_univ x₀) hK
      (subset_univ K) htrap
  refine ⟨γ, hγ0, fun t ht ↦ ?_, fun δ hδ0 hδ ↦ ?_⟩
  · have hmem := hγ t ht
    exact ⟨(hmem_K_iff (γ t)).mp hmem.2.1, hmem.2.2⟩
  · exact huniq δ hδ0 (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩)

end Lorenz96

end

end Papers.arxiv_2411_14297
