module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2402_19181.VectorCalculus

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Autonomous CR3BP Limit, Jacobi Integral, and Periodic-Orbit Work Vanishing

This module formalizes the autonomous Circular Restricted Three-Body Problem (CR3BP) obtained as
the `m → 0` limit of the Hill Restricted Four-Body Problem (HR4BP), conservation of the rotating
Jacobi mechanical energy, vanishing work of Coriolis and autonomous CR3BP forces over periodic
orbits, and the equilateral Lagrange point `L₄` (`arXiv:2402.19181`).

## Main declarations

- **CR3BP potential and dynamics**: `cr3bpPrimaryVec1`, `cr3bpPrimaryVec2`, `cr3bpPotential`,
  `cr3bpGradPotential`, `hasFDerivAt_cr3bpPotential`, `cr3bpAccel`, `cr3bpVectorField`,
  `IsCr3bpSolution`.
- **Jacobi integral and periodic-orbit work vanishing**: `cr3bpJacobiEnergy`,
  `hasDerivAt_cr3bpJacobiEnergy_of_accel`, `hasDerivAt_cr3bpJacobiEnergy_zero`,
  `cr3bpJacobiEnergy_eq_initial`, `integral_cr3bpAccel_dot_vel_eq_zero`,
  `integral_coriolis_add_cr3bpAccel_dot_vel_eq_zero`.
- **Equilateral equilibrium benchmark**: `lagrangePointL4`,
  `norm_cr3bpPrimaryVec1_lagrangePointL4`, `norm_cr3bpPrimaryVec2_lagrangePointL4`,
  `cr3bpGradPotential_lagrangePointL4`, `cr3bpAccel_lagrangePointL4_zero`,
  `isCr3bpSolution_lagrangePointL4`.

## Source correspondence

- `2_1_H4EM.tex`: `\label{eqn:HR4BPEOMV}`,
  autonomous CR3BP limit as `m → 0` (line 97).
- `3_1_EHEM.tex`: unperturbed CR3BP acceleration `f(X)` and
  vanishing Melnikov work of `g₁ = 2 Ω × r' + 2 f` (`\label{eqn:HR4BPgk}`, lines 13-26, 54).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

/-! ### Autonomous CR3BP formulation, Jacobi integral, and periodic-orbit work vanishing -/

/-- Relative position vector `r + μ • iHat` from the primary of mass `1 - μ` to the test body in
the autonomous CR3BP. -/
def cr3bpPrimaryVec1 (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  r + μ • iHat

lemma cr3bpPrimaryVec1_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpPrimaryVec1 μ r = r + μ • iHat := by
  rfl

@[simp]
lemma cr3bpPrimaryVec1_apply_zero (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpPrimaryVec1 μ r 0 = r 0 + μ := by
  simp [cr3bpPrimaryVec1]

@[simp]
lemma cr3bpPrimaryVec1_apply_one (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpPrimaryVec1 μ r 1 = r 1 := by
  simp [cr3bpPrimaryVec1]

@[simp]
lemma cr3bpPrimaryVec1_apply_two (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpPrimaryVec1 μ r 2 = r 2 := by
  simp [cr3bpPrimaryVec1]

/-- Relative position vector `r - (1 - μ) • iHat` from the primary of mass `μ` to the test body in
the autonomous CR3BP. -/
def cr3bpPrimaryVec2 (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  r - (1 - μ) • iHat

lemma cr3bpPrimaryVec2_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpPrimaryVec2 μ r = r - (1 - μ) • iHat := by
  rfl

@[simp]
lemma cr3bpPrimaryVec2_apply_zero (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpPrimaryVec2 μ r 0 = r 0 - (1 - μ) := by
  simp [cr3bpPrimaryVec2]

@[simp]
lemma cr3bpPrimaryVec2_apply_one (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpPrimaryVec2 μ r 1 = r 1 := by
  simp [cr3bpPrimaryVec2]

@[simp]
lemma cr3bpPrimaryVec2_apply_two (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpPrimaryVec2 μ r 2 = r 2 := by
  simp [cr3bpPrimaryVec2]

@[simp]
lemma cr3bpPrimaryVec1_sub_cr3bpPrimaryVec2 (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpPrimaryVec1 μ r - cr3bpPrimaryVec2 μ r = iHat := by
  ext i
  fin_cases i <;> simp

/-- Effective rotating-frame potential `(1 / 2) * (x² + y²) + (1 - μ) / R₁ + μ / R₂` of the
autonomous CR3BP. -/
def cr3bpPotential (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (r 0 ^ 2 + r 1 ^ 2) +
    (1 - μ) / ‖cr3bpPrimaryVec1 μ r‖ +
    μ / ‖cr3bpPrimaryVec2 μ r‖

lemma cr3bpPotential_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpPotential μ r =
      (1 / 2 : ℝ) * (r 0 ^ 2 + r 1 ^ 2) +
        (1 - μ) / ‖cr3bpPrimaryVec1 μ r‖ +
        μ / ‖cr3bpPrimaryVec2 μ r‖ := by
  rfl

/-- Euclidean gradient of the CR3BP effective potential `cr3bpPotential μ`. -/
def cr3bpGradPotential (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r 0, r 1, 0] -
    ((1 - μ) / ‖cr3bpPrimaryVec1 μ r‖ ^ 3) • cr3bpPrimaryVec1 μ r -
    (μ / ‖cr3bpPrimaryVec2 μ r‖ ^ 3) • cr3bpPrimaryVec2 μ r

lemma cr3bpGradPotential_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpGradPotential μ r =
      !₂[r 0, r 1, 0] -
        ((1 - μ) / ‖cr3bpPrimaryVec1 μ r‖ ^ 3) • cr3bpPrimaryVec1 μ r -
        (μ / ‖cr3bpPrimaryVec2 μ r‖ ^ 3) • cr3bpPrimaryVec2 μ r := by
  rfl

@[simp]
lemma cr3bpGradPotential_apply_zero (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpGradPotential μ r 0 =
      r 0 - ((1 - μ) / ‖cr3bpPrimaryVec1 μ r‖ ^ 3) * (r 0 + μ) -
        (μ / ‖cr3bpPrimaryVec2 μ r‖ ^ 3) * (r 0 - (1 - μ)) := by
  simp [cr3bpGradPotential]

@[simp]
lemma cr3bpGradPotential_apply_one (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpGradPotential μ r 1 =
      r 1 - ((1 - μ) / ‖cr3bpPrimaryVec1 μ r‖ ^ 3) * r 1 -
        (μ / ‖cr3bpPrimaryVec2 μ r‖ ^ 3) * r 1 := by
  simp [cr3bpGradPotential]

@[simp]
lemma cr3bpGradPotential_apply_two (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    cr3bpGradPotential μ r 2 =
      -((1 - μ) / ‖cr3bpPrimaryVec1 μ r‖ ^ 3) * r 2 -
        (μ / ‖cr3bpPrimaryVec2 μ r‖ ^ 3) * r 2 := by
  simp [cr3bpGradPotential]

private lemma hasFDerivAt_planar_centrifugal (r : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2))
      (innerSL ℝ !₂[r 0, r 1, 0]) r := by
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) r :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) r :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have hsq0 := (hasDerivAt_pow 2 (r 0)).comp_hasFDerivAt r hp0
  have hsq1 := (hasDerivAt_pow 2 (r 1)).comp_hasFDerivAt r hp1
  have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2))
      ((1 / 2 : ℝ) • ((((2 : ℕ) : ℝ) * r 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (((2 : ℕ) : ℝ) * r 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1)) r :=
    (hsq0.add hsq1).const_mul (1 / 2 : ℝ)
  have hder :
      (1 / 2 : ℝ) • ((((2 : ℕ) : ℝ) * r 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (((2 : ℕ) : ℝ) * r 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1) =
      innerSL ℝ !₂[r 0, r 1, 0] := by
    ext w
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
    dsimp
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
      smul_eq_mul, conj_trivial]
    ring
  exact hder ▸ hsum

/-- Away from the two primaries, `cr3bpPotential μ` is Fréchet-differentiable at `r` with
derivative `innerSL ℝ (cr3bpGradPotential μ r)`. -/
theorem hasFDerivAt_cr3bpPotential {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (h1 : cr3bpPrimaryVec1 μ r ≠ 0) (h2 : cr3bpPrimaryVec2 μ r ≠ 0) :
    HasFDerivAt (cr3bpPotential μ) (innerSL ℝ (cr3bpGradPotential μ r)) r := by
  have hg1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 - μ) / ‖cr3bpPrimaryVec1 μ x‖)
      ((1 - μ) • (-(‖cr3bpPrimaryVec1 μ r‖ ^ 3)⁻¹ • innerSL ℝ (cr3bpPrimaryVec1 μ r))) r := by
    have h := (hasFDerivAt_inv_norm_add_const h1).const_mul (1 - μ)
    have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 - μ) * ‖x + μ • iHat‖⁻¹) =
        fun x ↦ (1 - μ) / ‖cr3bpPrimaryVec1 μ x‖ :=
      funext fun x ↦ (div_eq_mul_inv (1 - μ) ‖cr3bpPrimaryVec1 μ x‖).symm
    exact hfun ▸ h
  have hg2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ μ / ‖cr3bpPrimaryVec2 μ x‖)
      (μ • (-(‖cr3bpPrimaryVec2 μ r‖ ^ 3)⁻¹ • innerSL ℝ (cr3bpPrimaryVec2 μ r))) r := by
    have h := (hasFDerivAt_inv_norm_sub_const h2).const_mul μ
    have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ μ * ‖x - (1 - μ) • iHat‖⁻¹) =
        fun x ↦ μ / ‖cr3bpPrimaryVec2 μ x‖ :=
      funext fun x ↦ (div_eq_mul_inv μ ‖cr3bpPrimaryVec2 μ x‖).symm
    exact hfun ▸ h
  have htot : HasFDerivAt (cr3bpPotential μ)
      (innerSL ℝ !₂[r 0, r 1, 0] +
        (1 - μ) • (-(‖cr3bpPrimaryVec1 μ r‖ ^ 3)⁻¹ • innerSL ℝ (cr3bpPrimaryVec1 μ r)) +
        μ • (-(‖cr3bpPrimaryVec2 μ r‖ ^ 3)⁻¹ • innerSL ℝ (cr3bpPrimaryVec2 μ r))) r :=
    ((hasFDerivAt_planar_centrifugal r).add hg1).add hg2
  have hder :
      innerSL ℝ !₂[r 0, r 1, 0] +
        (1 - μ) • (-(‖cr3bpPrimaryVec1 μ r‖ ^ 3)⁻¹ • innerSL ℝ (cr3bpPrimaryVec1 μ r)) +
        μ • (-(‖cr3bpPrimaryVec2 μ r‖ ^ 3)⁻¹ • innerSL ℝ (cr3bpPrimaryVec2 μ r)) =
      innerSL ℝ (cr3bpGradPotential μ r) := by
    ext w
    simp only [cr3bpGradPotential, map_sub, map_smul, sub_apply, add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  exact hder ▸ htot

/-- Autonomous CR3BP acceleration `-(2 : ℝ) • euclidCross omegaVec X.2 + cr3bpGradPotential μ X.1`
at state `X = (r, v)`. -/
def cr3bpAccel (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -(2 : ℝ) • euclidCross omegaVec X.2 + cr3bpGradPotential μ X.1

lemma cr3bpAccel_def (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpAccel μ X = -(2 : ℝ) • euclidCross omegaVec X.2 + cr3bpGradPotential μ X.1 := by
  rfl

@[simp]
lemma cr3bpAccel_apply_zero (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpAccel μ X 0 = 2 * X.2 1 + cr3bpGradPotential μ X.1 0 := by
  simp [cr3bpAccel, euclidCross_omegaVec]

@[simp]
lemma cr3bpAccel_apply_one (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpAccel μ X 1 = -(2 * X.2 0) + cr3bpGradPotential μ X.1 1 := by
  simp [cr3bpAccel, euclidCross_omegaVec]

@[simp]
lemma cr3bpAccel_apply_two (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpAccel μ X 2 = cr3bpGradPotential μ X.1 2 := by
  simp [cr3bpAccel, euclidCross_omegaVec]

/-- Because the Coriolis force is orthogonal to velocity, the instantaneous power of `cr3bpAccel`
equals `inner ℝ (cr3bpGradPotential μ r) v`. -/
@[simp]
lemma inner_cr3bpAccel_vel (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (cr3bpAccel μ (r, v)) v = inner ℝ (cr3bpGradPotential μ r) v := by
  simp [cr3bpAccel, inner_add_left, inner_smul_left]

/-- Six-dimensional autonomous CR3BP phase-space vector field `X ↦ (X.2, cr3bpAccel μ X)`. -/
def cr3bpVectorField (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (X.2, cr3bpAccel μ X)

lemma cr3bpVectorField_def (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpVectorField μ X = (X.2, cr3bpAccel μ X) := by
  rfl

@[simp]
lemma cr3bpVectorField_fst (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (cr3bpVectorField μ X).1 = X.2 := by
  rfl

@[simp]
lemma cr3bpVectorField_snd (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (cr3bpVectorField μ X).2 = cr3bpAccel μ X := by
  rfl

/-- Predicate that `(r, v)` is a collision-free global trajectory of the autonomous CR3BP. -/
def IsCr3bpSolution (μ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ τ, cr3bpPrimaryVec1 μ (r τ) ≠ 0 ∧ cr3bpPrimaryVec2 μ (r τ) ≠ 0 ∧
    HasDerivAt r (v τ) τ ∧ HasDerivAt v (cr3bpAccel μ (r τ, v τ)) τ

lemma isCr3bpSolution_def (μ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsCr3bpSolution μ r v ↔
      ∀ τ, cr3bpPrimaryVec1 μ (r τ) ≠ 0 ∧ cr3bpPrimaryVec2 μ (r τ) ≠ 0 ∧
        HasDerivAt r (v τ) τ ∧ HasDerivAt v (cr3bpAccel μ (r τ, v τ)) τ :=
  Iff.rfl

lemma IsCr3bpSolution.primaryVec1_ne_zero {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) (τ : ℝ) : cr3bpPrimaryVec1 μ (r τ) ≠ 0 :=
  (hsol τ).1

lemma IsCr3bpSolution.primaryVec2_ne_zero {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) (τ : ℝ) : cr3bpPrimaryVec2 μ (r τ) ≠ 0 :=
  (hsol τ).2.1

lemma IsCr3bpSolution.hasDerivAt_pos {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) (τ : ℝ) : HasDerivAt r (v τ) τ :=
  (hsol τ).2.2.1

lemma IsCr3bpSolution.hasDerivAt_vel {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) (τ : ℝ) : HasDerivAt v (cr3bpAccel μ (r τ, v τ)) τ :=
  (hsol τ).2.2.2

/-- Position along a CR3BP trajectory is continuous. -/
theorem IsCr3bpSolution.continuous_pos {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) : Continuous r :=
  Differentiable.continuous fun τ ↦ (hsol.hasDerivAt_pos τ).differentiableAt

/-- Velocity along a CR3BP trajectory is continuous. -/
theorem IsCr3bpSolution.continuous_vel {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) : Continuous v :=
  Differentiable.continuous fun τ ↦ (hsol.hasDerivAt_vel τ).differentiableAt

/-- Autonomous time-translation invariance of CR3BP trajectories. -/
theorem IsCr3bpSolution.comp_add_left {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) (s : ℝ) :
    IsCr3bpSolution μ (fun τ ↦ r (s + τ)) (fun τ ↦ v (s + τ)) := by
  intro τ
  have ht : HasDerivAt (fun t : ℝ ↦ s + t) 1 τ := (hasDerivAt_id' τ).const_add s
  refine ⟨hsol.primaryVec1_ne_zero (s + τ), hsol.primaryVec2_ne_zero (s + τ), ?_, ?_⟩
  · have h1 := (hsol.hasDerivAt_pos (s + τ)).scomp τ ht
    rwa [one_smul] at h1
  · have h2 := (hsol.hasDerivAt_vel (s + τ)).scomp τ ht
    rwa [one_smul] at h2

/-- If the position trajectory `r` of a CR3BP solution is `TStar`-periodic, then its velocity
trajectory `v` is also `TStar`-periodic. -/
theorem IsCr3bpSolution.periodic_vel {μ TStar : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) (hr : Function.Periodic r TStar) :
    Function.Periodic v TStar := by
  intro τ
  have ht : HasDerivAt (fun t : ℝ ↦ t + TStar) 1 τ := (hasDerivAt_id' τ).add_const TStar
  have hshift : HasDerivAt (fun t ↦ r (t + TStar)) (v (τ + TStar)) τ := by
    have h1 := (hsol.hasDerivAt_pos (τ + TStar)).scomp τ ht
    rwa [one_smul] at h1
  have hfun : (fun t ↦ r (t + TStar)) = r := funext hr
  rw [hfun] at hshift
  exact hshift.unique (hsol.hasDerivAt_pos τ)

/-- Rotating-frame Jacobi mechanical energy `(1 / 2) * ‖v‖² - cr3bpPotential μ r`. -/
def cr3bpJacobiEnergy (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ‖X.2‖ ^ 2 - cr3bpPotential μ X.1

lemma cr3bpJacobiEnergy_def (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpJacobiEnergy μ X = (1 / 2 : ℝ) * ‖X.2‖ ^ 2 - cr3bpPotential μ X.1 := by
  rfl

/-- Instantaneous rate of change of `cr3bpJacobiEnergy` along any differentiable state trajectory
`(r, v)` with acceleration `a τ` equals `inner ℝ (a τ - cr3bpAccel μ (r τ, v τ)) (v τ)`. -/
theorem hasDerivAt_cr3bpJacobiEnergy_of_accel {μ : ℝ}
    {r v a : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (h1 : cr3bpPrimaryVec1 μ (r τ) ≠ 0) (h2 : cr3bpPrimaryVec2 μ (r τ) ≠ 0)
    (hr : HasDerivAt r (v τ) τ) (hv : HasDerivAt v (a τ) τ) :
    HasDerivAt (fun t ↦ cr3bpJacobiEnergy μ (r t, v t))
      (inner ℝ (a τ - cr3bpAccel μ (r τ, v τ)) (v τ)) τ := by
  have hkin : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ‖v t‖ ^ 2) (inner ℝ (a τ) (v τ)) τ := by
    have hk := hv.norm_sq.const_mul (1 / 2 : ℝ)
    have hkd : (1 / 2 : ℝ) * (2 * inner ℝ (v τ) (a τ)) = inner ℝ (a τ) (v τ) := by
      rw [real_inner_comm]
      ring
    exact hkd ▸ hk
  have hpot : HasDerivAt (fun t ↦ cr3bpPotential μ (r t))
      (inner ℝ (cr3bpGradPotential μ (r τ)) (v τ)) τ := by
    have hp := (hasFDerivAt_cr3bpPotential h1 h2).comp_hasDerivAt τ hr
    have hpd : (innerSL ℝ (cr3bpGradPotential μ (r τ))) (v τ) =
        inner ℝ (cr3bpGradPotential μ (r τ)) (v τ) :=
      innerSL_apply_apply _ _ _
    exact hpd ▸ hp
  have hsub : HasDerivAt (fun t ↦ cr3bpJacobiEnergy μ (r t, v t))
      (inner ℝ (a τ) (v τ) - inner ℝ (cr3bpGradPotential μ (r τ)) (v τ)) τ :=
    hkin.sub hpot
  have hd : inner ℝ (a τ) (v τ) - inner ℝ (cr3bpGradPotential μ (r τ)) (v τ) =
      inner ℝ (a τ - cr3bpAccel μ (r τ, v τ)) (v τ) := by
    rw [inner_sub_left, inner_cr3bpAccel_vel]
  exact hd ▸ hsub

/-- Time derivative of `cr3bpJacobiEnergy` vanishes everywhere along any CR3BP solution. -/
theorem hasDerivAt_cr3bpJacobiEnergy_zero {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) (τ : ℝ) :
    HasDerivAt (fun t ↦ cr3bpJacobiEnergy μ (r t, v t)) 0 τ := by
  have h := hasDerivAt_cr3bpJacobiEnergy_of_accel (a := fun t ↦ cr3bpAccel μ (r t, v t))
    (hsol.primaryVec1_ne_zero τ) (hsol.primaryVec2_ne_zero τ)
    (hsol.hasDerivAt_pos τ) (hsol.hasDerivAt_vel τ)
  rwa [sub_self, inner_zero_left] at h

/-- Conservation of `cr3bpJacobiEnergy` along any CR3BP solution. -/
theorem cr3bpJacobiEnergy_eq_initial {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) (τ : ℝ) :
    cr3bpJacobiEnergy μ (r τ, v τ) = cr3bpJacobiEnergy μ (r 0, v 0) :=
  is_const_of_deriv_eq_zero
    (fun t ↦ (hasDerivAt_cr3bpJacobiEnergy_zero hsol t).differentiableAt)
    (fun t ↦ (hasDerivAt_cr3bpJacobiEnergy_zero hsol t).deriv) τ 0

private lemma continuous_cr3bpGradPotential_comp {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) :
    Continuous (fun t ↦ cr3bpGradPotential μ (r t)) := by
  have hr : Continuous r := hsol.continuous_pos
  have hc1 : Continuous (fun t ↦ cr3bpPrimaryVec1 μ (r t)) :=
    hr.add continuous_const
  have hc2 : Continuous (fun t ↦ cr3bpPrimaryVec2 μ (r t)) :=
    hr.sub continuous_const
  have hn1 : ∀ t, ‖cr3bpPrimaryVec1 μ (r t)‖ ^ 3 ≠ 0 :=
    fun t ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hsol.primaryVec1_ne_zero t))
  have hn2 : ∀ t, ‖cr3bpPrimaryVec2 μ (r t)‖ ^ 3 ≠ 0 :=
    fun t ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hsol.primaryVec2_ne_zero t))
  have hcent : Continuous (fun t ↦ (!₂[r t 0, r t 1, 0] : EuclideanSpace ℝ (Fin 3))) := by
    have hlin : (fun t ↦ (!₂[r t 0, r t 1, 0] : EuclideanSpace ℝ (Fin 3))) =
        fun t ↦ r t 0 • iHat + r t 1 • jHat := by
      ext t i
      fin_cases i <;> simp
    rw [hlin]
    exact (((PiLp.continuous_apply 2 _ 0).comp hr).smul continuous_const).add
      (((PiLp.continuous_apply 2 _ 1).comp hr).smul continuous_const)
  exact (hcent.sub (((continuous_const.div (hc1.norm.pow 3) hn1)).smul hc1)).sub
    (((continuous_const.div (hc2.norm.pow 3) hn2)).smul hc2)

/-- Along any `TStar`-periodic CR3BP trajectory, the work integral of `cr3bpAccel` over
`[0, a * TStar]` vanishes for every `a : ℕ` and phase shift `s : ℝ`. -/
theorem integral_cr3bpAccel_dot_vel_eq_zero {μ TStar : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) (hr : Function.Periodic r TStar) (a : ℕ) (s : ℝ) :
    ∫ τ in (0 : ℝ)..(a : ℝ) * TStar,
      inner ℝ (cr3bpAccel μ (r (s + τ), v (s + τ))) (v (s + τ)) = 0 := by
  have hshift : IsCr3bpSolution μ (fun τ ↦ r (s + τ)) (fun τ ↦ v (s + τ)) :=
    hsol.comp_add_left s
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) ((a : ℝ) * TStar),
      HasDerivAt (fun t ↦ cr3bpPotential μ (r (s + t)))
        (inner ℝ (cr3bpAccel μ (r (s + τ), v (s + τ))) (v (s + τ))) τ := by
    intro τ _
    rw [inner_cr3bpAccel_vel]
    have hp := (hasFDerivAt_cr3bpPotential (hshift.primaryVec1_ne_zero τ)
      (hshift.primaryVec2_ne_zero τ)).comp_hasDerivAt τ (hshift.hasDerivAt_pos τ)
    have hpd : (innerSL ℝ (cr3bpGradPotential μ (r (s + τ)))) (v (s + τ)) =
        inner ℝ (cr3bpGradPotential μ (r (s + τ))) (v (s + τ)) :=
      innerSL_apply_apply _ _ _
    exact hpd ▸ hp
  have hcont : Continuous (fun τ ↦
      inner ℝ (cr3bpAccel μ (r (s + τ), v (s + τ))) (v (s + τ))) := by
    simp_rw [inner_cr3bpAccel_vel]
    exact (continuous_cr3bpGradPotential_comp hshift).inner hshift.continuous_vel
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _),
    add_zero, hr.nat_mul a s, sub_self]

/-- Along any `TStar`-periodic CR3BP trajectory, any linear combination of the Coriolis cross
product `euclidCross omegaVec v` and the autonomous acceleration `cr3bpAccel` performs zero net
work over `[0, a * TStar]`. -/
theorem integral_coriolis_add_cr3bpAccel_dot_vel_eq_zero {μ TStar : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) (hr : Function.Periodic r TStar)
    (c₁ c₂ : ℝ) (a : ℕ) (s : ℝ) :
    ∫ τ in (0 : ℝ)..(a : ℝ) * TStar,
      inner ℝ (c₁ • euclidCross omegaVec (v (s + τ)) +
        c₂ • cr3bpAccel μ (r (s + τ), v (s + τ))) (v (s + τ)) = 0 := by
  have hfun : (fun τ ↦ inner ℝ (c₁ • euclidCross omegaVec (v (s + τ)) +
        c₂ • cr3bpAccel μ (r (s + τ), v (s + τ))) (v (s + τ))) =
      fun τ ↦ c₂ * inner ℝ (cr3bpAccel μ (r (s + τ), v (s + τ))) (v (s + τ)) := by
    ext τ
    simp [inner_add_left, inner_smul_left]
  rw [hfun, intervalIntegral.integral_const_mul, integral_cr3bpAccel_dot_vel_eq_zero hsol hr a s,
    mul_zero]

/-! ### Equilateral Lagrange point `L₄` benchmark -/

/-- Position vector `(1 / 2 - μ, √3 / 2, 0)` of the equilateral triangular Lagrange point `L₄` in
the rotating CR3BP frame. -/
def lagrangePointL4 (μ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / 2 - μ, Real.sqrt 3 / 2, 0]

lemma lagrangePointL4_def (μ : ℝ) :
    lagrangePointL4 μ = !₂[1 / 2 - μ, Real.sqrt 3 / 2, 0] := by
  rfl

@[simp]
lemma lagrangePointL4_apply_zero (μ : ℝ) : lagrangePointL4 μ 0 = 1 / 2 - μ := by rfl

@[simp]
lemma lagrangePointL4_apply_one (μ : ℝ) : lagrangePointL4 μ 1 = Real.sqrt 3 / 2 := by rfl

@[simp]
lemma lagrangePointL4_apply_two (μ : ℝ) : lagrangePointL4 μ 2 = 0 := by rfl

/-- Unit distance from the primary of mass `1 - μ` to the equilateral Lagrange point `L₄`. -/
@[simp]
theorem norm_cr3bpPrimaryVec1_lagrangePointL4 (μ : ℝ) :
    ‖cr3bpPrimaryVec1 μ (lagrangePointL4 μ)‖ = 1 := by
  have hsq : ‖cr3bpPrimaryVec1 μ (lagrangePointL4 μ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [cr3bpPrimaryVec1_apply_zero, cr3bpPrimaryVec1_apply_one,
      cr3bpPrimaryVec1_apply_two, lagrangePointL4_apply_zero, lagrangePointL4_apply_one,
      lagrangePointL4_apply_two, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
    ring
  nlinarith [norm_nonneg (cr3bpPrimaryVec1 μ (lagrangePointL4 μ))]

/-- Unit distance from the primary of mass `μ` to the equilateral Lagrange point `L₄`. -/
@[simp]
theorem norm_cr3bpPrimaryVec2_lagrangePointL4 (μ : ℝ) :
    ‖cr3bpPrimaryVec2 μ (lagrangePointL4 μ)‖ = 1 := by
  have hsq : ‖cr3bpPrimaryVec2 μ (lagrangePointL4 μ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [cr3bpPrimaryVec2_apply_zero, cr3bpPrimaryVec2_apply_one,
      cr3bpPrimaryVec2_apply_two, lagrangePointL4_apply_zero, lagrangePointL4_apply_one,
      lagrangePointL4_apply_two, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
    ring
  nlinarith [norm_nonneg (cr3bpPrimaryVec2 μ (lagrangePointL4 μ))]

theorem cr3bpPrimaryVec1_lagrangePointL4_ne_zero (μ : ℝ) :
    cr3bpPrimaryVec1 μ (lagrangePointL4 μ) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cr3bpPrimaryVec1_lagrangePointL4]
  exact one_ne_zero

theorem cr3bpPrimaryVec2_lagrangePointL4_ne_zero (μ : ℝ) :
    cr3bpPrimaryVec2 μ (lagrangePointL4 μ) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cr3bpPrimaryVec2_lagrangePointL4]
  exact one_ne_zero

/-- The gradient of the CR3BP effective potential vanishes identically at `lagrangePointL4 μ`. -/
@[simp]
theorem cr3bpGradPotential_lagrangePointL4 (μ : ℝ) :
    cr3bpGradPotential μ (lagrangePointL4 μ) = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Stationary equilibrium at `(lagrangePointL4 μ, 0)` has zero CR3BP acceleration. -/
@[simp]
theorem cr3bpAccel_lagrangePointL4_zero (μ : ℝ) :
    cr3bpAccel μ (lagrangePointL4 μ, 0) = 0 := by
  simp [cr3bpAccel]

@[simp]
lemma cr3bpVectorField_lagrangePointL4_zero (μ : ℝ) :
    cr3bpVectorField μ (lagrangePointL4 μ, 0) = 0 := by
  ext <;> simp

/-- Stationary trajectory at `lagrangePointL4 μ` is a valid global CR3BP solution for every `μ`. -/
theorem isCr3bpSolution_lagrangePointL4 (μ : ℝ) :
    IsCr3bpSolution μ (fun _ ↦ lagrangePointL4 μ) (fun _ ↦ 0) := by
  intro τ
  refine ⟨cr3bpPrimaryVec1_lagrangePointL4_ne_zero μ,
    cr3bpPrimaryVec2_lagrangePointL4_ne_zero μ, hasDerivAt_const τ (lagrangePointL4 μ), ?_⟩
  simpa using hasDerivAt_const τ (0 : EuclideanSpace ℝ (Fin 3))

end Papers.arxiv_2402_19181

end

end
