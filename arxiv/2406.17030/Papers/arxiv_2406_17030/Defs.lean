/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Shiu, Flavio Tonioni, Hung V. Tran,
   "Analytic bounds on late-time axion-scalar cosmologies", arXiv:2406.17030 (v2),
   https://arxiv.org/abs/2406.17030. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Core Definitions for Late-Time Axion-Scalar Cosmologies

Defines the physical FLRW cosmological equations, kinetic and potential energies, slow-roll
parameter `ε`, autonomous phase-space coordinates `(x, w, y, f)` and rescaled coordinates
`(x, w, y)`, convex-hull minimal-norm coupling vector `c_∞`, coordinate extrema, and left-inverse
quantities from Shiu–Tonioni–Tran (`arXiv:2406.17030v2`).

## Main declarations

* `gammaBound`, `kineticEnergy`, `potentialEnergy`, `flrwEps`: physical FLRW quantities.
* `IsPhysicalFLRW`: physical multi-scalar/axion FLRW Klein–Gordon and Friedmann system.
* `autX`, `autW`, `autY`, `autF`, `autC`, `autL`: map from physical to autonomous variables.
* `IsAutonomousSol`, `IsRescaledSol`: constrained autonomous ODE systems.
* `xiAut`, `coordMin`, `coordMax`, `chMinimal`, `couplingMatrix`: geometric invariants.

## Source correspondence

* `main.tex` (`arXiv:2406.17030v2`):
  - Section 2 (`sec.: bounds cosmic acceleration`, eqs. 206, 211, 230, 232, 234, 247).
  - Appendix A (`app: late-time scalar-axion cosmologies`, eqs. 719–746, 809–813, 950, 992, 1072).

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2406_17030

section PhysicalFLRW

/-- The dimension-dependent critical coupling norm `Γ(d) = 2 * √((d - 1) / (d - 2))`
(Section 2 of `arXiv:2406.17030v2`). -/
noncomputable def gammaBound (d : ℝ) : ℝ :=
  2 * Real.sqrt ((d - 1) / (d - 2))

/-- Definitional equation for `gammaBound`. -/
theorem gammaBound_def (d : ℝ) :
    gammaBound d = 2 * Real.sqrt ((d - 1) / (d - 2)) :=
  rfl

/-- Positivity of `gammaBound d` for `d > 2`. -/
theorem gammaBound_pos {d : ℝ} (hd : 2 < d) : 0 < gammaBound d := by
  rw [gammaBound_def]
  have h1 : 0 < (d - 1) / (d - 2) := div_pos (by linarith) (by linarith)
  exact mul_pos zero_lt_two (Real.sqrt_pos.mpr h1)

/-- Square of `gammaBound d` for `d > 2`. -/
theorem gammaBound_sq {d : ℝ} (hd : 2 < d) :
    (gammaBound d) ^ 2 = 4 * ((d - 1) / (d - 2)) := by
  rw [gammaBound_def, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
  ring

/-- Multi-field kinetic energy `T[φ, ζ]` with canonical scalars `φ` and kinetically coupled
axions `ζ` (eq. 206). -/
noncomputable def kineticEnergy {n p : ℕ} (κ : ℝ)
    (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (φ_t φ'_t : EuclideanSpace ℝ (Fin n)) (ζ'_t : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖φ'_t‖ ^ 2 +
    (1 / 2 : ℝ) * ∑ r : Fin p, Real.exp (-κ * ⟪lam r, φ_t⟫) * (ζ'_t r) ^ 2

/-- Definitional equation for `kineticEnergy`. -/
theorem kineticEnergy_def {n p : ℕ} (κ : ℝ) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (φ_t φ'_t : EuclideanSpace ℝ (Fin n)) (ζ'_t : Fin p → ℝ) :
    kineticEnergy κ lam φ_t φ'_t ζ'_t =
      (1 / 2 : ℝ) * ‖φ'_t‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ r : Fin p, Real.exp (-κ * ⟪lam r, φ_t⟫) * (ζ'_t r) ^ 2 :=
  rfl

/-- Nonnegativity of `kineticEnergy`. -/
theorem kineticEnergy_nonneg {n p : ℕ} (κ : ℝ) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (φ_t φ'_t : EuclideanSpace ℝ (Fin n)) (ζ'_t : Fin p → ℝ) :
    0 ≤ kineticEnergy κ lam φ_t φ'_t ζ'_t := by
  rw [kineticEnergy_def]
  have hsum : 0 ≤ ∑ r : Fin p, Real.exp (-κ * ⟪lam r, φ_t⟫) * (ζ'_t r) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  linarith [sq_nonneg ‖φ'_t‖]

/-- Multi-exponential scalar potential `V[φ] = ∑ i, Λ_i * exp(-κ * ⟪γ_i, φ⟫)` (eq. 211). -/
noncomputable def potentialEnergy {n m : ℕ} (κ : ℝ) (Λ : Fin m → ℝ)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) (φ_t : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, Λ i * Real.exp (-κ * ⟪γ i, φ_t⟫)

/-- Definitional equation for `potentialEnergy`. -/
theorem potentialEnergy_def {n m : ℕ} (κ : ℝ) (Λ : Fin m → ℝ)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) (φ_t : EuclideanSpace ℝ (Fin n)) :
    potentialEnergy κ Λ γ φ_t = ∑ i : Fin m, Λ i * Real.exp (-κ * ⟪γ i, φ_t⟫) :=
  rfl

/-- Nonnegativity of `potentialEnergy` when `Λ i ≥ 0`. -/
theorem potentialEnergy_nonneg {n m : ℕ} {κ : ℝ} {Λ : Fin m → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) (φ_t : EuclideanSpace ℝ (Fin n)) :
    0 ≤ potentialEnergy κ Λ γ φ_t := by
  rw [potentialEnergy_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΛ i) (Real.exp_pos _).le

/-- Positivity of `potentialEnergy` when `m > 0` and `Λ i > 0`. -/
theorem potentialEnergy_pos {n m : ℕ} (hm : 0 < m) {κ : ℝ} {Λ : Fin m → ℝ}
    (hΛ : ∀ i, 0 < Λ i) (γ : Fin m → EuclideanSpace ℝ (Fin n))
    (φ_t : EuclideanSpace ℝ (Fin n)) :
    0 < potentialEnergy κ Λ γ φ_t := by
  rw [potentialEnergy_def]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hΛ i) (Real.exp_pos _)) Finset.univ_nonempty

/-- The cosmological slow-roll parameter `ε(t) = -H'(t) / H(t)^2` on `[t₀, ∞)`. -/
noncomputable def flrwEps (t₀ : ℝ) (H : ℝ → ℝ) (t : ℝ) : ℝ :=
  -derivWithin H (Ici t₀) t / (H t) ^ 2

/-- Definitional equation for `flrwEps`. -/
theorem flrwEps_def (t₀ : ℝ) (H : ℝ → ℝ) (t : ℝ) :
    flrwEps t₀ H t = -derivWithin H (Ici t₀) t / (H t) ^ 2 :=
  rfl

/-- Physical FLRW axion-scalar cosmological solution on `[t₀, ∞)` (Section 2, eqs. 230, 232, 234).
The parameters satisfy `d > 2`, `κ > 0`, `Λ i > 0`, `H t > 0` on `[t₀, ∞)`, and `(H, φ, ζ)`
are twice differentiable on `[t₀, ∞)` (for `φ, ζ`) and differentiable on `[t₀, ∞)` (for `H`),
solving the axion Klein–Gordon equation, scalar Klein–Gordon equation, and Friedmann equation. -/
noncomputable def IsPhysicalFLRW {n m p : ℕ} (d κ : ℝ) (Λ : Fin m → ℝ)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (H : ℝ → ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin n)) (ζ : ℝ → Fin p → ℝ) : Prop :=
  2 < d ∧ 0 < κ ∧ (∀ i, 0 < Λ i) ∧
    (∀ t ∈ Ici t₀, 0 < H t) ∧
    DifferentiableOn ℝ H (Ici t₀) ∧
    (∀ a : Fin n, DifferentiableOn ℝ (fun t ↦ φ t a) (Ici t₀) ∧
      DifferentiableOn ℝ (fun t ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t) (Ici t₀)) ∧
    (∀ r : Fin p, DifferentiableOn ℝ (fun t ↦ ζ t r) (Ici t₀) ∧
      DifferentiableOn ℝ (fun t ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t) (Ici t₀)) ∧
    ∀ t ∈ Ici t₀,
      let φ' : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t)
      let φ'' : Fin n → ℝ := fun a ↦
        derivWithin (fun u ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) u) (Ici t₀) t
      let ζ' : Fin p → ℝ := fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t
      let ζ'' : Fin p → ℝ := fun r ↦
        derivWithin (fun u ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) u) (Ici t₀) t
      (∀ r : Fin p,
        ζ'' r - κ * ζ' r * ⟪lam r, φ'⟫ + (d - 1) * H t * ζ' r = 0) ∧
      (∀ a : Fin n,
        φ'' a + (1 / 2 : ℝ) * κ * ∑ r : Fin p,
            lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' r) ^ 2 +
          (d - 1) * H t * φ' a -
          κ * ∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫) = 0) ∧
      (H t) ^ 2 = (2 * κ ^ 2 / ((d - 1) * (d - 2))) *
        (kineticEnergy κ lam (φ t) φ' ζ' + potentialEnergy κ Λ γ (φ t))

/-- Characterization of `IsPhysicalFLRW`. -/
theorem isPhysicalFLRW_iff {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ} :
    IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ ↔
      2 < d ∧ 0 < κ ∧ (∀ i, 0 < Λ i) ∧
      (∀ t ∈ Ici t₀, 0 < H t) ∧
      DifferentiableOn ℝ H (Ici t₀) ∧
      (∀ a : Fin n, DifferentiableOn ℝ (fun t ↦ φ t a) (Ici t₀) ∧
        DifferentiableOn ℝ (fun t ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t) (Ici t₀)) ∧
      (∀ r : Fin p, DifferentiableOn ℝ (fun t ↦ ζ t r) (Ici t₀) ∧
        DifferentiableOn ℝ (fun t ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t) (Ici t₀)) ∧
      ∀ t ∈ Ici t₀,
        let φ' : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t)
        let φ'' : Fin n → ℝ := fun a ↦
          derivWithin (fun u ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) u) (Ici t₀) t
        let ζ' : Fin p → ℝ := fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t
        let ζ'' : Fin p → ℝ := fun r ↦
          derivWithin (fun u ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) u) (Ici t₀) t
        (∀ r : Fin p,
          ζ'' r - κ * ζ' r * ⟪lam r, φ'⟫ + (d - 1) * H t * ζ' r = 0) ∧
        (∀ a : Fin n,
          φ'' a + (1 / 2 : ℝ) * κ * ∑ r : Fin p,
              lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' r) ^ 2 +
            (d - 1) * H t * φ' a -
            κ * ∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫) = 0) ∧
        (H t) ^ 2 = (2 * κ ^ 2 / ((d - 1) * (d - 2))) *
          (kineticEnergy κ lam (φ t) φ' ζ' + potentialEnergy κ Λ γ (φ t)) :=
  Iff.rfl

end PhysicalFLRW

section AutonomousSystem

/-- Rescaled potential coupling vectors `c_i = (1/2) √((d - 2)/(d - 1)) γ_i` (Appendix A). -/
noncomputable def autC {n m : ℕ} (d : ℝ) (γ : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  ((1 / 2 : ℝ) * Real.sqrt (d - 2) / Real.sqrt (d - 1)) • γ i

/-- Rescaled axion coupling vectors `l_r = (1/2) √((d - 2)/(d - 1)) λ_r` (Appendix A). -/
noncomputable def autL {n p : ℕ} (d : ℝ) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (r : Fin p) : EuclideanSpace ℝ (Fin n) :=
  ((1 / 2 : ℝ) * Real.sqrt (d - 2) / Real.sqrt (d - 1)) • lam r

/-- Definitional equation for `autC`. -/
theorem autC_def {n m : ℕ} (d : ℝ) (γ : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    autC d γ i = ((1 / 2 : ℝ) * Real.sqrt (d - 2) / Real.sqrt (d - 1)) • γ i :=
  rfl

/-- Definitional equation for `autL`. -/
theorem autL_def {n p : ℕ} (d : ℝ) (lam : Fin p → EuclideanSpace ℝ (Fin n)) (r : Fin p) :
    autL d lam r = ((1 / 2 : ℝ) * Real.sqrt (d - 2) / Real.sqrt (d - 1)) • lam r :=
  rfl

/-- Scaling relation `autC d γ i = (gammaBound d)⁻¹ • γ i` for `d > 2`. -/
theorem autC_eq_inv_gammaBound_smul {n m : ℕ} {d : ℝ} (hd : 2 < d)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    autC d γ i = (gammaBound d)⁻¹ • γ i := by
  rw [autC_def, gammaBound_def]
  congr 1
  have h1 : 0 < d - 1 := by linarith
  have h2 : 0 < d - 2 := by linarith
  rw [Real.sqrt_div h1.le]
  field_simp

/-- Scaling relation `autL d lam r = (gammaBound d)⁻¹ • lam r` for `d > 2`. -/
theorem autL_eq_inv_gammaBound_smul {n p : ℕ} {d : ℝ} (hd : 2 < d)
    (lam : Fin p → EuclideanSpace ℝ (Fin n)) (r : Fin p) :
    autL d lam r = (gammaBound d)⁻¹ • lam r := by
  rw [autL_def, gammaBound_def]
  congr 1
  have h1 : 0 < d - 1 := by linarith
  have h2 : 0 < d - 2 := by linarith
  rw [Real.sqrt_div h1.le]
  field_simp

/-- Autonomous scalar kinetic variable `x(t)` from physical variables `(H, φ')` (Appendix A). -/
noncomputable def autX {n : ℕ} (d κ t₀ : ℝ) (H : ℝ → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun a ↦
    (κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) *
      derivWithin (fun s ↦ φ s a) (Ici t₀) t)

/-- Autonomous axion kinetic variable `w(t)` from physical variables `(H, φ, ζ')` (Appendix A). -/
noncomputable def autW {n p : ℕ} (d κ t₀ : ℝ)
    (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (H : ℝ → ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin n)) (ζ : ℝ → Fin p → ℝ)
    (t : ℝ) (r : Fin p) : ℝ :=
  (κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) *
    derivWithin (fun s ↦ ζ s r) (Ici t₀) t *
    Real.exp (-(1 / 2 : ℝ) * κ * ⟪lam r, φ t⟫)

/-- Autonomous potential variable `y(t)` from physical variables `(H, φ)` (Appendix A). -/
noncomputable def autY {n m : ℕ} (d κ : ℝ) (Λ : Fin m → ℝ)
    (γ : Fin m → EuclideanSpace ℝ (Fin n))
    (H : ℝ → ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (i : Fin m) : ℝ :=
  (κ * Real.sqrt 2 / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) *
    Real.sqrt (Λ i * Real.exp (-κ * ⟪γ i, φ t⟫))

/-- Autonomous friction variable `f(t) = (d - 1) * H(t)` (Appendix A). -/
noncomputable def autF (d : ℝ) (H : ℝ → ℝ) (t : ℝ) : ℝ :=
  (d - 1) * H t

/-- Definitional equation for `autX`. -/
theorem autX_def {n : ℕ} (d κ t₀ : ℝ) (H : ℝ → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    autX d κ t₀ H φ t = WithLp.toLp 2 (fun a ↦
      (κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) *
        derivWithin (fun s ↦ φ s a) (Ici t₀) t) :=
  rfl

/-- Coordinate-wise evaluation for `autX`. -/
@[simp]
theorem autX_apply {n : ℕ} (d κ t₀ : ℝ) (H : ℝ → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (a : Fin n) :
    autX d κ t₀ H φ t a =
      (κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) *
        derivWithin (fun s ↦ φ s a) (Ici t₀) t :=
  rfl

/-- Definitional equation for `autW`. -/
theorem autW_def {n p : ℕ} (d κ t₀ : ℝ) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (H : ℝ → ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin n)) (ζ : ℝ → Fin p → ℝ)
    (t : ℝ) (r : Fin p) :
    autW d κ t₀ lam H φ ζ t r =
      (κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) *
        derivWithin (fun s ↦ ζ s r) (Ici t₀) t *
        Real.exp (-(1 / 2 : ℝ) * κ * ⟪lam r, φ t⟫) :=
  rfl

/-- Definitional equation for `autY`. -/
theorem autY_def {n m : ℕ} (d κ : ℝ) (Λ : Fin m → ℝ)
    (γ : Fin m → EuclideanSpace ℝ (Fin n))
    (H : ℝ → ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin m) :
    autY d κ Λ γ H φ t i =
      (κ * Real.sqrt 2 / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) *
        Real.sqrt (Λ i * Real.exp (-κ * ⟪γ i, φ t⟫)) :=
  rfl

/-- Definitional equation for `autF`. -/
theorem autF_def (d : ℝ) (H : ℝ → ℝ) (t : ℝ) :
    autF d H t = (d - 1) * H t :=
  rfl

/-- Positivity of `autY` whenever `2 < d`, `0 < κ`, `0 < Λ i`, and `0 < H t`. -/
theorem autY_pos {n m : ℕ} {d κ : ℝ} (hd : 2 < d) (hκ : 0 < κ) {Λ : Fin m → ℝ}
    (hΛ : ∀ i, 0 < Λ i) (γ : Fin m → EuclideanSpace ℝ (Fin n))
    {H : ℝ → ℝ} (φ : ℝ → EuclideanSpace ℝ (Fin n)) {t : ℝ} (hH : 0 < H t) (i : Fin m) :
    0 < autY d κ Λ γ H φ t i := by
  rw [autY_def]
  have h1 : 0 < Real.sqrt (d - 1) := Real.sqrt_pos.mpr (by linarith)
  have h2 : 0 < Real.sqrt (d - 2) := Real.sqrt_pos.mpr (by linarith)
  have h3 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h4 : 0 < Real.sqrt (Λ i * Real.exp (-κ * ⟪γ i, φ t⟫)) :=
    Real.sqrt_pos.mpr (mul_pos (hΛ i) (Real.exp_pos _))
  positivity

/-- Kinetic energy fraction `ξ = ‖x‖^2 + ∑ r, (w r)^2` (Appendix A). -/
noncomputable def xiAut {n p : ℕ} (x : EuclideanSpace ℝ (Fin n)) (w : Fin p → ℝ) : ℝ :=
  ‖x‖ ^ 2 + ∑ r : Fin p, (w r) ^ 2

/-- Definitional equation for `xiAut`. -/
theorem xiAut_def {n p : ℕ} (x : EuclideanSpace ℝ (Fin n)) (w : Fin p → ℝ) :
    xiAut x w = ‖x‖ ^ 2 + ∑ r : Fin p, (w r) ^ 2 :=
  rfl

/-- Nonnegativity of `xiAut`. -/
theorem xiAut_nonneg {n p : ℕ} (x : EuclideanSpace ℝ (Fin n)) (w : Fin p → ℝ) :
    0 ≤ xiAut x w := by
  rw [xiAut_def]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Constrained autonomous ODE system `(x, w, y, f)` on `[t₀, ∞)` (eqs. 735–737, 743–744). -/
def IsAutonomousSol {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (l : Fin p → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (w : ℝ → Fin p → ℝ)
    (y : ℝ → Fin m → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici t₀,
    let ySq : ℝ := ∑ i : Fin m, (y t i) ^ 2
    HasDerivWithinAt x
      (f t • (-ySq • x t + ∑ i : Fin m, (y t i) ^ 2 • c i -
        ∑ r : Fin p, (w t r) ^ 2 • l r)) (Ici t₀) t ∧
    (∀ r : Fin p, HasDerivWithinAt (fun s ↦ w s r)
      ((-ySq + ⟪l r, x t⟫) * w t r * f t) (Ici t₀) t) ∧
    (∀ i : Fin m, HasDerivWithinAt (fun s ↦ y s i)
      ((1 - ySq - ⟪c i, x t⟫) * y t i * f t) (Ici t₀) t) ∧
    HasDerivWithinAt f (-xiAut (x t) (w t) * (f t) ^ 2) (Ici t₀) t ∧
    xiAut (x t) (w t) + ySq = 1

/-- Characterization of `IsAutonomousSol`. -/
theorem isAutonomousSol_iff {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ} :
    IsAutonomousSol c l t₀ x w y f ↔
      ∀ t ∈ Ici t₀,
        let ySq : ℝ := ∑ i : Fin m, (y t i) ^ 2
        HasDerivWithinAt x
          (f t • (-ySq • x t + ∑ i : Fin m, (y t i) ^ 2 • c i -
            ∑ r : Fin p, (w t r) ^ 2 • l r)) (Ici t₀) t ∧
        (∀ r : Fin p, HasDerivWithinAt (fun s ↦ w s r)
          ((-ySq + ⟪l r, x t⟫) * w t r * f t) (Ici t₀) t) ∧
        (∀ i : Fin m, HasDerivWithinAt (fun s ↦ y s i)
          ((1 - ySq - ⟪c i, x t⟫) * y t i * f t) (Ici t₀) t) ∧
        HasDerivWithinAt f (-xiAut (x t) (w t) * (f t) ^ 2) (Ici t₀) t ∧
        xiAut (x t) (w t) + ySq = 1 :=
  Iff.rfl

/-- Time-reparametrized `f`-free autonomous ODE system `(x, w, y)` on `[t₀, ∞)` (eq. 804). -/
def IsRescaledSol {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (l : Fin p → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (w : ℝ → Fin p → ℝ)
    (y : ℝ → Fin m → ℝ) : Prop :=
  ∀ t ∈ Ici t₀,
    let ySq : ℝ := ∑ i : Fin m, (y t i) ^ 2
    HasDerivWithinAt x
      (-ySq • x t + ∑ i : Fin m, (y t i) ^ 2 • c i -
        ∑ r : Fin p, (w t r) ^ 2 • l r) (Ici t₀) t ∧
    (∀ r : Fin p, HasDerivWithinAt (fun s ↦ w s r)
      ((-ySq + ⟪l r, x t⟫) * w t r) (Ici t₀) t) ∧
    (∀ i : Fin m, HasDerivWithinAt (fun s ↦ y s i)
      ((1 - ySq - ⟪c i, x t⟫) * y t i) (Ici t₀) t) ∧
    xiAut (x t) (w t) + ySq = 1

/-- Characterization of `IsRescaledSol`. -/
theorem isRescaledSol_iff {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} :
    IsRescaledSol c l t₀ x w y ↔
      ∀ t ∈ Ici t₀,
        let ySq : ℝ := ∑ i : Fin m, (y t i) ^ 2
        HasDerivWithinAt x
          (-ySq • x t + ∑ i : Fin m, (y t i) ^ 2 • c i -
            ∑ r : Fin p, (w t r) ^ 2 • l r) (Ici t₀) t ∧
        (∀ r : Fin p, HasDerivWithinAt (fun s ↦ w s r)
          ((-ySq + ⟪l r, x t⟫) * w t r) (Ici t₀) t) ∧
        (∀ i : Fin m, HasDerivWithinAt (fun s ↦ y s i)
          ((1 - ySq - ⟪c i, x t⟫) * y t i) (Ici t₀) t) ∧
        xiAut (x t) (w t) + ySq = 1 :=
  Iff.rfl

/-- Derivative of `x` in `IsRescaledSol`. -/
theorem IsRescaledSol.hasDerivWithinAt_x {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (h : IsRescaledSol c l t₀ x w y) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt x
      (-(∑ i : Fin m, (y t i) ^ 2) • x t + ∑ i : Fin m, (y t i) ^ 2 • c i -
        ∑ r : Fin p, (w t r) ^ 2 • l r) (Ici t₀) t :=
  (h t ht).1

/-- Derivative of `w · r` in `IsRescaledSol`. -/
theorem IsRescaledSol.hasDerivWithinAt_w {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (h : IsRescaledSol c l t₀ x w y) {t : ℝ} (ht : t ∈ Ici t₀) (r : Fin p) :
    HasDerivWithinAt (fun s ↦ w s r)
      ((-(∑ i : Fin m, (y t i) ^ 2) + ⟪l r, x t⟫) * w t r) (Ici t₀) t :=
  (h t ht).2.1 r

/-- Derivative of `y · i` in `IsRescaledSol`. -/
theorem IsRescaledSol.hasDerivWithinAt_y {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (h : IsRescaledSol c l t₀ x w y) {t : ℝ} (ht : t ∈ Ici t₀) (i : Fin m) :
    HasDerivWithinAt (fun s ↦ y s i)
      ((1 - ∑ j : Fin m, (y t j) ^ 2 - ⟪c i, x t⟫) * y t i) (Ici t₀) t :=
  (h t ht).2.2.1 i

/-- Sphere constraint `ξ + y^2 = 1` in `IsRescaledSol`. -/
theorem IsRescaledSol.sphere {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (h : IsRescaledSol c l t₀ x w y) {t : ℝ} (ht : t ∈ Ici t₀) :
    xiAut (x t) (w t) + ∑ i : Fin m, (y t i) ^ 2 = 1 :=
  (h t ht).2.2.2

/-- Coordinate-wise minimum `min_i v_i a` over a nonempty finite family of coupling vectors. -/
noncomputable def coordMin {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n))
    (a : Fin n) : ℝ :=
  if hk : 0 < k then
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i a)
  else 0

/-- Coordinate-wise maximum `max_i v_i a` over a nonempty finite family of coupling vectors. -/
noncomputable def coordMax {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n))
    (a : Fin n) : ℝ :=
  if hk : 0 < k then
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i a)
  else 0

/-- `coordMin v a ≤ v i a` for every index `i`. -/
theorem coordMin_le {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin k) (a : Fin n) :
    coordMin v a ≤ v i a := by
  have hk : 0 < k := i.pos
  rw [coordMin, dite_eq_left hk]
  exact Finset.inf'_le (fun j ↦ v j a) (Finset.mem_univ i)

/-- `v i a ≤ coordMax v a` for every index `i`. -/
theorem le_coordMax {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin k) (a : Fin n) :
    v i a ≤ coordMax v a := by
  have hk : 0 < k := i.pos
  rw [coordMax, dite_eq_left hk]
  exact Finset.le_sup' (fun j ↦ v j a) (Finset.mem_univ i)

/-- `r ≤ coordMin v a` whenever `r ≤ v i a` for all `i`. -/
theorem le_coordMin_iff {n k : ℕ} (hk : 0 < k) (v : Fin k → EuclideanSpace ℝ (Fin n))
    (a : Fin n) (r : ℝ) :
    r ≤ coordMin v a ↔ ∀ i : Fin k, r ≤ v i a := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [coordMin, dite_eq_left hk, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_const]

/-- `coordMax v a ≤ r` whenever `v i a ≤ r` for all `i`. -/
theorem coordMax_le_iff {n k : ℕ} (hk : 0 < k) (v : Fin k → EuclideanSpace ℝ (Fin n))
    (a : Fin n) (r : ℝ) :
    coordMax v a ≤ r ↔ ∀ i : Fin k, v i a ≤ r := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [coordMax, dite_eq_left hk, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_const]

/-- Coupling vector `coordMin v` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordMinVec {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (coordMin v)

/-- Coupling vector `coordMax v` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordMaxVec {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (coordMax v)

@[simp]
theorem coordMinVec_apply {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    coordMinVec v a = coordMin v a :=
  rfl

@[simp]
theorem coordMaxVec_apply {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    coordMaxVec v a = coordMax v a :=
  rfl

/-- `coordMin` scales positively under `c • v i`. -/
theorem coordMin_smul {n k : ℕ} (hk : 0 < k) {α : ℝ} (hα : 0 ≤ α)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    coordMin (fun i ↦ α • v i) a = α * coordMin v a := by
  apply le_antisymm
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    rw [coordMin, dite_eq_left hk]
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin k)),
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ v j a) = v i a :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ v j a)
    obtain ⟨i, _, hi⟩ := hex
    have hmin : coordMin v a = v i a := by rw [coordMin, dite_eq_left hk]; exact hi
    rw [hmin]
    have h0 : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α * v j a) ≤ α * v i a :=
      Finset.inf'_le (fun j ↦ α * v j a) (Finset.mem_univ i)
    simpa only [PiLp.smul_apply, smul_eq_mul] using h0
  · rw [le_coordMin_iff hk]
    intro i
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (coordMin_le v i a) hα

/-- `coordMax` scales positively under `c • v i`. -/
theorem coordMax_smul {n k : ℕ} (hk : 0 < k) {α : ℝ} (hα : 0 ≤ α)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    coordMax (fun i ↦ α • v i) a = α * coordMax v a := by
  apply le_antisymm
  · rw [coordMax_le_iff hk]
    intro i
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_coordMax v i a) hα
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin k)),
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ v j a) = v i a :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ v j a)
    obtain ⟨i, _, hi⟩ := hex
    have hmax : coordMax v a = v i a := by rw [coordMax, dite_eq_left hk]; exact hi
    rw [hmax]
    simpa only [PiLp.smul_apply, smul_eq_mul] using
      le_coordMax (fun j ↦ α • v j) i a

/-- Coupling matrix associated to a finite family of coupling vectors in `ℝ^n`. -/
def couplingMatrix {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of (fun i a ↦ v i a)

@[simp]
theorem couplingMatrix_apply {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n))
    (i : Fin k) (a : Fin n) :
    couplingMatrix v i a = v i a :=
  rfl

/-- Minimal-norm vector `c_∞` (or `γ_∞`) in the convex hull of a nonempty finite family
`c : Fin m → EuclideanSpace ℝ (Fin n)`, defined via the Hilbert projection theorem; defaults to
`0` when `m = 0`. -/
noncomputable def chMinimal {n m : ℕ}
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if hm : 0 < m then
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let K : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (Set.range c)
    have hne : K.Nonempty := (Set.range_nonempty c).convexHull
    have hcomp : IsCompact K := (Set.finite_range c).isCompact_convexHull ℝ
    Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete
      (convex_convexHull ℝ (Set.range c)) 0)
  else 0

/-- Membership of `chMinimal c` in `convexHull ℝ (Set.range c)` for `m > 0`. -/
theorem chMinimal_mem {n m : ℕ} (hm : 0 < m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    chMinimal c ∈ convexHull ℝ (Set.range c) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [chMinimal, dite_eq_left hm]
  exact (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex
    (Set.range_nonempty c).convexHull
    ((Set.finite_range c).isCompact_convexHull ℝ).isComplete
    (convex_convexHull ℝ (Set.range c)) 0)).1

/-- Minimal-norm property of `chMinimal c` for `m > 0`. -/
theorem chMinimal_norm_eq_iInf {n m : ℕ} (hm : 0 < m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    ‖chMinimal c‖ = ⨅ w : convexHull ℝ (Set.range c), ‖(w : EuclideanSpace ℝ (Fin n))‖ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [chMinimal, dite_eq_left hm]
  have hspec := (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex
    (Set.range_nonempty c).convexHull
    ((Set.finite_range c).isCompact_convexHull ℝ).isComplete
    (convex_convexHull ℝ (Set.range c)) 0)).2
  simpa only [zero_sub, norm_neg] using hspec

/-- Variational inequality `‖chMinimal c‖^2 ≤ ⟪w, chMinimal c⟫` for every `w` in the convex hull,
and in particular `‖chMinimal c‖^2 ≤ ⟪c i, chMinimal c⟫`. -/
theorem norm_sq_chMinimal_le_inner {n m : ℕ} (hm : 0 < m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ convexHull ℝ (Set.range c)) :
    ‖chMinimal c‖ ^ 2 ≤ ⟪w, chMinimal c⟫ := by
  let v := chMinimal c
  have hmem : v ∈ convexHull ℝ (Set.range c) := chMinimal_mem hm c
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin n)) - v‖ =
      ⨅ u : convexHull ℝ (Set.range c),
        ‖(0 : EuclideanSpace ℝ (Fin n)) - (u : EuclideanSpace ℝ (Fin n))‖ := by
    simpa only [zero_sub, norm_neg] using chMinimal_norm_eq_iInf hm c
  have hiff :=
    (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ (Set.range c)) hmem).mp hnorm
  have hle : ⟪(0 : EuclideanSpace ℝ (Fin n)) - v, w - v⟫ ≤ 0 := hiff w hw
  rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm] at hle
  exact sub_nonneg.mp hle

/-- Positive scalar homogeneity of `chMinimal` for `α > 0`. -/
theorem chMinimal_smul {n m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 0 < α)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    chMinimal (fun i ↦ α • c i) = α • chMinimal c := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let v := chMinimal c
  let v' := chMinimal (fun i ↦ α • c i)
  have hK_mem : v ∈ convexHull ℝ (Set.range c) := chMinimal_mem hm c
  have hrange : Set.range (fun i ↦ α • c i) = α • Set.range c := by
    ext x; simp [Set.mem_smul_set]
  have hmem_scaled : α • v ∈ convexHull ℝ (Set.range (fun i ↦ α • c i)) := by
    rw [hrange, convexHull_smul]
    exact Set.smul_mem_smul_set hK_mem
  have hinner_scaled : ∀ w ∈ convexHull ℝ (Set.range (fun i ↦ α • c i)),
      ⟪(0 : EuclideanSpace ℝ (Fin n)) - α • v, w - α • v⟫ ≤ 0 := by
    intro w hw
    rw [hrange, convexHull_smul] at hw
    rcases Set.mem_smul_set.mp hw with ⟨u, hu, rfl⟩
    rw [zero_sub, inner_neg_left, neg_nonpos, ← smul_sub, real_inner_smul_left,
      real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    have h1 : 0 ≤ ⟪u, v⟫ - ‖v‖ ^ 2 := sub_nonneg.mpr (norm_sq_chMinimal_le_inner hm c hu)
    exact mul_nonneg hα.le (mul_nonneg hα.le h1)
  have hmin_scaled : ‖α • v‖ =
      ⨅ w : convexHull ℝ (Set.range (fun i ↦ α • c i)), ‖(w : EuclideanSpace ℝ (Fin n))‖ := by
    have h0 := (norm_eq_iInf_iff_real_inner_le_zero
      (convex_convexHull ℝ (Set.range (fun i ↦ α • c i))) hmem_scaled).mpr hinner_scaled
    simpa only [zero_sub, norm_neg] using h0
  have hmem_orig : v' ∈ convexHull ℝ (Set.range (fun i ↦ α • c i)) := chMinimal_mem hm _
  have hnorm_eq : ‖v'‖ = ‖α • v‖ := by
    rw [chMinimal_norm_eq_iInf hm _, hmin_scaled]
  have h1 : ‖α • v‖ ^ 2 ≤ ⟪v', α • v⟫ := by
    have hle := hinner_scaled v' hmem_orig
    rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm] at hle
    exact sub_nonneg.mp hle
  have hsq : ‖v' - α • v‖ ^ 2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real, hnorm_eq]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Bound `‖x‖ ≤ 1`, `|w r| ≤ 1`, `|y i| ≤ 1`, and `xiAut x w ≤ 1` from the sphere condition. -/
theorem norm_le_one_of_xiAut_add_sq_eq_one {n m p : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {w : Fin p → ℝ} {y : Fin m → ℝ}
    (hsph : xiAut x w + ∑ i : Fin m, (y i) ^ 2 = 1) :
    ‖x‖ ≤ 1 ∧ (∀ r, |w r| ≤ 1) ∧ (∀ i, |y i| ≤ 1) ∧ xiAut x w ≤ 1 := by
  have hy : 0 ≤ ∑ i : Fin m, (y i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw : 0 ≤ ∑ r : Fin p, (w r) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have hxi : xiAut x w ≤ 1 := by linarith
  have hx_sq : ‖x‖ ^ 2 ≤ 1 := by rw [xiAut_def] at hxi; linarith
  have hx1 : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  refine ⟨hx1, fun r ↦ ?_, fun i ↦ ?_, hxi⟩
  · have hr_sq : (w r) ^ 2 ≤ ∑ r' : Fin p, (w r') ^ 2 :=
      Finset.single_le_sum (fun r' _ ↦ sq_nonneg (w r')) (Finset.mem_univ r)
    have hwr : (w r) ^ 2 ≤ 1 ^ 2 := by rw [xiAut_def] at hxi; linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hwr zero_le_one)
  · have hi_sq : (y i) ^ 2 ≤ ∑ j : Fin m, (y j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)
    have hyi : (y i) ^ 2 ≤ 1 ^ 2 := by
      have h0 : 0 ≤ xiAut x w := xiAut_nonneg x w
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hyi zero_le_one)

end AutonomousSystem

section AlignmentDefs

/-- `q^r = min_i (c_i · lInv_{·, r})` for a left inverse matrix `lInv` of `l` (eq. 950). -/
noncomputable def alignMinProj {n m p : ℕ}
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (lInv : Matrix (Fin n) (Fin p) ℝ)
    (r : Fin p) : ℝ :=
  if hm : 0 < m then
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ ∑ a : Fin n, c i a * lInv a r)
  else 0

/-- `Q^r = max_i (c_i · lInv_{·, r})` for a left inverse matrix `lInv` of `l` (eq. 950). -/
noncomputable def alignMaxProj {n m p : ℕ}
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (lInv : Matrix (Fin n) (Fin p) ℝ)
    (r : Fin p) : ℝ :=
  if hm : 0 < m then
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ ∑ a : Fin n, c i a * lInv a r)
  else 0

/-- Aligned upper vector `C_tilde` (physical `Γ_tilde`) with components
`C_tilde_a = ∑ r, Q^r * l_{r, a}` (lines 389, 447, 992). -/
noncomputable def alignUpperVec {n m p : ℕ}
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (l : Fin p → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun a ↦ ∑ r : Fin p, alignMaxProj c lInv r * l r a)

@[simp]
theorem alignUpperVec_apply {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (l : Fin p → EuclideanSpace ℝ (Fin n)) (lInv : Matrix (Fin n) (Fin p) ℝ) (a : Fin n) :
    alignUpperVec c l lInv a = ∑ r : Fin p, alignMaxProj c lInv r * l r a :=
  rfl

/-- `alignMinProj c lInv r ≤ ∑ a, c i a * lInv a r` for all `i`. -/
theorem alignMinProj_le {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (i : Fin m) (r : Fin p) :
    alignMinProj c lInv r ≤ ∑ a : Fin n, c i a * lInv a r := by
  rw [alignMinProj, dite_eq_left i.pos]
  exact Finset.inf'_le (fun j ↦ ∑ a : Fin n, c j a * lInv a r) (Finset.mem_univ i)

/-- `∑ a, c i a * lInv a r ≤ alignMaxProj c lInv r` for all `i`. -/
theorem le_alignMaxProj {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (i : Fin m) (r : Fin p) :
    ∑ a : Fin n, c i a * lInv a r ≤ alignMaxProj c lInv r := by
  rw [alignMaxProj, dite_eq_left i.pos]
  exact Finset.le_sup' (fun j ↦ ∑ a : Fin n, c j a * lInv a r) (Finset.mem_univ i)

/-- Nonnegativity of `alignMaxProj` when `alignMinProj c lInv r ≥ 0` and `0 < m`. -/
theorem alignMaxProj_nonneg_of_alignMinProj_nonneg {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {lInv : Matrix (Fin n) (Fin p) ℝ} {r : Fin p}
    (hq : 0 ≤ alignMinProj c lInv r) :
    0 ≤ alignMaxProj c lInv r :=
  hq.trans ((alignMinProj_le c lInv ⟨0, hm⟩ r).trans (le_alignMaxProj c lInv ⟨0, hm⟩ r))

/-- Invariance of `alignUpperVec` under shared positive rescaling `c ↦ α • c`, `l ↦ α • l`,
`lInv ↦ α⁻¹ • lInv`. -/
theorem alignUpperVec_smul {n m p : ℕ} (hm : 0 < m) {α : ℝ} (hα : 0 < α)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (l : Fin p → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) :
    alignUpperVec (fun i ↦ α • c i) (fun r ↦ α • l r) (α⁻¹ • lInv) =
      α • alignUpperVec c l lInv := by
  ext a
  simp only [alignUpperVec_apply, PiLp.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin m, ∀ r : Fin p,
      (∑ b : Fin n, (α • c i) b * (α⁻¹ • lInv) b r) = ∑ b : Fin n, c i b * lInv b r := by
    intro i r
    simp only [PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by field_simp
  have hQ : ∀ r : Fin p,
      alignMaxProj (fun i ↦ α • c i) (α⁻¹ • lInv) r = alignMaxProj c lInv r := by
    intro r
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    apply le_antisymm
    · rw [alignMaxProj, dite_eq_left hm, Finset.sup'_le_iff]
      intro i _
      rw [hterm i r]
      exact le_alignMaxProj c lInv i r
    · rw [alignMaxProj, dite_eq_left hm, Finset.sup'_le_iff]
      intro i _
      rw [← hterm i r]
      exact le_alignMaxProj (fun j ↦ α • c j) (α⁻¹ • lInv) i r
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hQ r]
  ring

/-- `c i a ≤ alignUpperVec c l lInv a` whenever `l` has nonnegative entries,
`lInv * couplingMatrix l = 1`, and `m > 0`. -/
theorem coupling_le_alignUpperVec {n m p : ℕ}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} (hl_nonneg : ∀ r a, 0 ≤ l r a)
    {lInv : Matrix (Fin n) (Fin p) ℝ} (hlInv : lInv * couplingMatrix l = 1)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (a : Fin n) :
    c i a ≤ alignUpperVec c l lInv a := by
  have hid : ∑ r : Fin p, (∑ b : Fin n, c i b * lInv b r) * l r a = c i a := by
    calc ∑ r : Fin p, (∑ b : Fin n, c i b * lInv b r) * l r a
      _ = ∑ r : Fin p, ∑ b : Fin n, c i b * (lInv b r * l r a) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _
      _ = ∑ b : Fin n, c i b * ∑ r : Fin p, lInv b r * l r a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
      _ = ∑ b : Fin n, c i b * (if b = a then 1 else 0) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M b a) hlInv
        simp only [Matrix.mul_apply, couplingMatrix_apply, Matrix.one_apply] at hmul
        rw [hmul]
      _ = c i a := by simp
  rw [← hid, alignUpperVec_apply]
  exact Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_right (le_alignMaxProj c lInv i r) (hl_nonneg r a)

/-- `coordMax c a ≤ alignUpperVec c l lInv a` when `m > 0`, `l ≥ 0`, and `lInv * l = 1`. -/
theorem coordMax_le_alignUpperVec {n m p : ℕ} (hm : 0 < m)
    {l : Fin p → EuclideanSpace ℝ (Fin n)} (hl_nonneg : ∀ r a, 0 ≤ l r a)
    {lInv : Matrix (Fin n) (Fin p) ℝ} (hlInv : lInv * couplingMatrix l = 1)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    coordMax c a ≤ alignUpperVec c l lInv a := by
  rw [coordMax_le_iff hm]
  intro i
  exact coupling_le_alignUpperVec hl_nonneg hlInv c i a

end AlignmentDefs

end Papers.arxiv_2406_17030
