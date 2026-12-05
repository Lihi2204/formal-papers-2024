/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Shiu, Flavio Tonioni, Hung V. Tran,
   "Analytic bounds on late-time axion-scalar cosmologies", arXiv:2406.17030 (v1),
   https://arxiv.org/abs/2406.17030. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2406_17030.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp

/-!
# Physical-to-Autonomous Bridge and `O(n)` Rotation Invariance

Derives the FLRW acceleration equation `H'(t) = -(2 * κ^2 / (d - 2)) * T`, the algebraic relation
`ε = (d - 1) * ξ` and its universal bounds `0 ≤ ε ≤ d - 1`, the full bridge
`IsPhysicalFLRW → IsAutonomousSol`, and `O(n)` rotation invariance of the kinetic energy,
potential energy, physical equations of motion, and convex-hull minimal coupling norm.

## Main declarations

* `hasDerivWithinAt_H_eq_neg_kineticEnergy`, `derivWithin_H_eq_neg_kineticEnergy`:
  acceleration equation `H'(t) = -(2 * κ^2 / (d - 2)) * T[φ, ζ]`.
* `flrwEps_eq_mul_xiAut`, `flrwEps_nonneg_le_sub_one`:
  `ε(t) = (d - 1) * ξ(t)` and `0 ≤ ε(t) ≤ d - 1`.
* `isAutonomousSol_of_isPhysicalFLRW`:
  converts any `IsPhysicalFLRW` solution into an `IsAutonomousSol` solution.
* `orthAction`, `orthAction_apply`, `orthAction_inner`, `orthAction_norm`:
  orthogonal group `Matrix.orthogonalGroup (Fin n) ℝ` action on `EuclideanSpace ℝ (Fin n)`.
* `kineticEnergy_orthAction`, `potentialEnergy_orthAction`,
  `isPhysicalFLRW_orthAction`, `chMinimal_orthAction_norm`:
  basis invariance of the theory under `O(n)` rotations.

## Source correspondence

* `main.tex` (`arXiv:2406.17030v1`):
  - Section 2 (`sec.: bounds cosmic acceleration`, eqs. 239, 241, line 247).
  - Appendix A (`app: late-time scalar-axion cosmologies`, eqs. 735–745).

## Formalization Notes

None in this module (note that eq. 230 prints `∑_{a=1}^m λ_{ra} φ̇^a` where `m` is a harmless typo
for `n`, already typed with `Fin n` via `⟪lam r, φ'⟫` in `Defs.lean`).
-/

public section

open Filter Set
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2406_17030

section AccelerationAndAutonomous

private lemma differentiableWithinAt_inner_const {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ t : ℝ}
    (hφ : ∀ a : Fin n, DifferentiableOn ℝ (fun s ↦ φ s a) (Ici t₀)) (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ ⟪v, φ s⟫)
      (⟪v, WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t)⟫) (Ici t₀) t := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ a : Fin n, φ s a * v a)
      (∑ a : Fin n, derivWithin (fun s ↦ φ s a) (Ici t₀) t * v a) (Ici t₀) t := by
    refine HasDerivWithinAt.fun_sum fun a _ ↦ ?_
    exact ((hφ a t ht).hasDerivWithinAt).mul_const (v a)
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) ?_
  · dsimp only
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
  · rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, PiLp.toLp_apply]

private lemma flrw_hasDerivWithinAt_H_sq {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ (H s) ^ 2)
      (-2 * (d - 1) * (2 * κ ^ 2 / ((d - 1) * (d - 2))) * H t *
        kineticEnergy κ lam (φ t)
          (WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t))
          (fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t)) (Ici t₀) t := by
  rcases hsol with ⟨hd, hκ, -, -, -, hφd, hζd, heq⟩
  let φ' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    WithLp.toLp 2 (fun a ↦ derivWithin (fun u ↦ φ u a) (Ici t₀) s)
  let φ'' : ℝ → Fin n → ℝ := fun s a ↦
    derivWithin (fun u ↦ derivWithin (fun v ↦ φ v a) (Ici t₀) u) (Ici t₀) s
  let ζ' : ℝ → Fin p → ℝ := fun s r ↦ derivWithin (fun u ↦ ζ u r) (Ici t₀) s
  let ζ'' : ℝ → Fin p → ℝ := fun s r ↦
    derivWithin (fun u ↦ derivWithin (fun v ↦ ζ v r) (Ici t₀) u) (Ici t₀) s
  have hT_deriv : HasDerivWithinAt
      (fun s ↦ kineticEnergy κ lam (φ s) (φ' s) (ζ' s))
      (∑ a : Fin n, φ' t a * φ'' t a +
        ∑ r : Fin p, (-κ / 2 * ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2 +
          Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r * ζ'' t r))) (Ici t₀) t := by
    have h1 : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖φ' s‖ ^ 2)
        (∑ a : Fin n, φ' t a * φ'' t a) (Ici t₀) t := by
      have hsq : HasDerivWithinAt (fun s ↦ ∑ a : Fin n, (φ' s a) ^ 2)
          (∑ a : Fin n, 2 * φ' t a * φ'' t a) (Ici t₀) t := by
        refine HasDerivWithinAt.fun_sum fun a _ ↦ ?_
        have hda : HasDerivWithinAt (fun s ↦ φ' s a) (φ'' t a) (Ici t₀) t :=
          ((hφd a).2 t ht).hasDerivWithinAt
        exact (hda.pow 2).congr_deriv (by ring)
      have hhalf : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ∑ a : Fin n, (φ' s a) ^ 2)
          (∑ a : Fin n, φ' t a * φ'' t a) (Ici t₀) t := by
        refine (hsq.const_mul (1 / 2 : ℝ)).congr_deriv ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      refine hhalf.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) ?_
      · dsimp only; rw [EuclideanSpace.real_norm_sq_eq]
      · rw [EuclideanSpace.real_norm_sq_eq]
    have h2 : HasDerivWithinAt
        (fun s ↦ (1 / 2 : ℝ) * ∑ r : Fin p, Real.exp (-κ * ⟪lam r, φ s⟫) * (ζ' s r) ^ 2)
        (∑ r : Fin p, (-κ / 2 * ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2 +
          Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r * ζ'' t r))) (Ici t₀) t := by
      have hsum : HasDerivWithinAt
          (fun s ↦ ∑ r : Fin p, Real.exp (-κ * ⟪lam r, φ s⟫) * (ζ' s r) ^ 2)
          (∑ r : Fin p, ((-κ * ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫)) * (ζ' t r) ^ 2 +
            Real.exp (-κ * ⟪lam r, φ t⟫) * (2 * ζ' t r * ζ'' t r))) (Ici t₀) t := by
        refine HasDerivWithinAt.fun_sum fun r _ ↦ ?_
        have hlin : HasDerivWithinAt (fun s ↦ -κ * ⟪lam r, φ s⟫)
            (-κ * ⟪lam r, φ' t⟫) (Ici t₀) t :=
          (differentiableWithinAt_inner_const (lam r) (fun a ↦ (hφd a).1) ht).const_mul (-κ)
        have hexp : HasDerivWithinAt (fun s ↦ Real.exp (-κ * ⟪lam r, φ s⟫))
            (-κ * ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫)) (Ici t₀) t :=
          (hlin.exp).congr_deriv (by ring)
        have hzeta : HasDerivWithinAt (fun s ↦ (ζ' s r) ^ 2)
            (2 * ζ' t r * ζ'' t r) (Ici t₀) t := by
          have hdz : HasDerivWithinAt (fun s ↦ ζ' s r) (ζ'' t r) (Ici t₀) t :=
            ((hζd r).2 t ht).hasDerivWithinAt
          exact (hdz.pow 2).congr_deriv (by ring)
        exact hexp.mul hzeta
      refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) ?_
    · change kineticEnergy κ lam (φ s) (φ' s) (ζ' s) =
        (1 / 2 : ℝ) * ‖φ' s‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ r : Fin p, Real.exp (-κ * ⟪lam r, φ s⟫) * (ζ' s r) ^ 2
      rw [kineticEnergy_def]
    · change kineticEnergy κ lam (φ t) (φ' t) (ζ' t) =
        (1 / 2 : ℝ) * ‖φ' t‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ r : Fin p, Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2
      rw [kineticEnergy_def]
  have hV_deriv : HasDerivWithinAt (fun s ↦ potentialEnergy κ Λ γ (φ s))
      (-κ * ∑ i : Fin m, ⟪γ i, φ' t⟫ * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫)) (Ici t₀) t := by
    have hsum : HasDerivWithinAt
        (fun s ↦ ∑ i : Fin m, Λ i * Real.exp (-κ * ⟪γ i, φ s⟫))
        (∑ i : Fin m, Λ i * (-κ * ⟪γ i, φ' t⟫ * Real.exp (-κ * ⟪γ i, φ t⟫))) (Ici t₀) t := by
      refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
      have hlin : HasDerivWithinAt (fun s ↦ -κ * ⟪γ i, φ s⟫) (-κ * ⟪γ i, φ' t⟫) (Ici t₀) t :=
        (differentiableWithinAt_inner_const (γ i) (fun a ↦ (hφd a).1) ht).const_mul (-κ)
      exact ((hlin.exp).const_mul (Λ i)).congr_deriv (by ring)
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) ?_ |>.congr_deriv ?_
    · change potentialEnergy κ Λ γ (φ s) = ∑ i : Fin m, Λ i * Real.exp (-κ * ⟪γ i, φ s⟫)
      rw [potentialEnergy_def]
    · rw [potentialEnergy_def]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨hax, hsc, _⟩ := heq t ht
  have hcomb : (∑ a : Fin n, φ' t a * φ'' t a +
      ∑ r : Fin p, (-κ / 2 * ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2 +
        Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r * ζ'' t r))) +
      (-κ * ∑ i : Fin m, ⟪γ i, φ' t⟫ * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫)) =
      -(d - 1) * H t * (2 * kineticEnergy κ lam (φ t) (φ' t) (ζ' t)) := by
    have hax_sub : ∀ r : Fin p, ζ'' t r = κ * ζ' t r * ⟪lam r, φ' t⟫ - (d - 1) * H t * ζ' t r :=
      fun r ↦ by linarith [hax r]
    have hsc_sub : ∀ a : Fin n, φ'' t a =
        -(1 / 2 : ℝ) * κ * ∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2 -
        (d - 1) * H t * φ' t a +
        κ * ∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫) := fun a ↦ by linarith [hsc a]
    have hinner_lam : ∑ a : Fin n, φ' t a *
        (∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) =
        ∑ r : Fin p, ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hi : ⟪lam r, φ' t⟫ = ∑ a : Fin n, φ' t a * lam r a := by
        rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
      rw [hi, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hinner_gam : ∑ a : Fin n, φ' t a *
        (∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫)) =
        ∑ i : Fin m, ⟪γ i, φ' t⟫ * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ⟪γ i, φ' t⟫ = ∑ a : Fin n, φ' t a * γ i a := by
        rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
      rw [hi, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hnorm_sq : ∑ a : Fin n, φ' t a * φ' t a = ‖φ' t‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ (pow_two _).symm
    have hA : ∑ a : Fin n, φ' t a * (-(1 / 2 : ℝ) * κ *
          (∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) -
          (d - 1) * H t * φ' t a +
          κ * (∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫))) =
        -(1 / 2 : ℝ) * κ * (∑ a : Fin n, φ' t a *
          ∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) -
        (d - 1) * H t * (∑ a : Fin n, φ' t a * φ' t a) +
        κ * (∑ a : Fin n, φ' t a *
          ∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫)) := by
      calc ∑ a : Fin n, φ' t a * (-(1 / 2 : ℝ) * κ *
            (∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) -
            (d - 1) * H t * φ' t a +
            κ * (∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫)))
        _ = ∑ a : Fin n, (-(1 / 2 : ℝ) * κ * (φ' t a *
              ∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) -
            (d - 1) * H t * (φ' t a * φ' t a) +
            κ * (φ' t a * ∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫))) :=
          Finset.sum_congr rfl fun a _ ↦ by ring
        _ = -(1 / 2 : ℝ) * κ * (∑ a : Fin n, φ' t a *
              ∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) -
            (d - 1) * H t * (∑ a : Fin n, φ' t a * φ' t a) +
            κ * (∑ a : Fin n, φ' t a *
              ∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum]
    have hR : ∑ r : Fin p, (-κ / 2 * ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2 +
          Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r *
            (κ * ζ' t r * ⟪lam r, φ' t⟫ - (d - 1) * H t * ζ' t r))) =
        (1 / 2 : ℝ) * κ *
          (∑ r : Fin p, ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) -
        (d - 1) * H t * (∑ r : Fin p, Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) := by
      calc ∑ r : Fin p, (-κ / 2 * ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2 +
            Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r *
              (κ * ζ' t r * ⟪lam r, φ' t⟫ - (d - 1) * H t * ζ' t r)))
        _ = ∑ r : Fin p, ((1 / 2 : ℝ) * κ * (⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫) *
              (ζ' t r) ^ 2) -
            (d - 1) * H t * (Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2)) :=
          Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (1 / 2 : ℝ) * κ *
              (∑ r : Fin p, ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) -
            (d - 1) * H t * (∑ r : Fin p, Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc (∑ a : Fin n, φ' t a * φ'' t a +
        ∑ r : Fin p, (-κ / 2 * ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2 +
          Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r * ζ'' t r))) +
        (-κ * ∑ i : Fin m, ⟪γ i, φ' t⟫ * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫))
      _ = ∑ a : Fin n, φ' t a * (-(1 / 2 : ℝ) * κ *
            (∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) -
            (d - 1) * H t * φ' t a +
            κ * (∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫))) +
          ∑ r : Fin p, (-κ / 2 * ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2 +
            Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r *
              (κ * ζ' t r * ⟪lam r, φ' t⟫ - (d - 1) * H t * ζ' t r))) -
          κ * ∑ i : Fin m, ⟪γ i, φ' t⟫ * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫) := by
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [hsc_sub a]
          · refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [hax_sub r]
        · ring
      _ = (-(1 / 2 : ℝ) * κ * (∑ a : Fin n, φ' t a *
            ∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) -
          (d - 1) * H t * (∑ a : Fin n, φ' t a * φ' t a) +
          κ * (∑ a : Fin n, φ' t a *
            ∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫))) +
          ((1 / 2 : ℝ) * κ *
            (∑ r : Fin p, ⟪lam r, φ' t⟫ * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2) -
          (d - 1) * H t * (∑ r : Fin p, Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ' t r) ^ 2)) -
          κ * ∑ i : Fin m, ⟪γ i, φ' t⟫ * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫) := by
        rw [hA, hR]
      _ = -(d - 1) * H t * (2 * kineticEnergy κ lam (φ t) (φ' t) (ζ' t)) := by
        rw [hinner_lam, hinner_gam, hnorm_sq, kineticEnergy_def]; ring
  have hrhs_deriv : HasDerivWithinAt
      (fun s ↦ (2 * κ ^ 2 / ((d - 1) * (d - 2))) *
        (kineticEnergy κ lam (φ s) (φ' s) (ζ' s) + potentialEnergy κ Λ γ (φ s)))
      (-2 * (d - 1) * (2 * κ ^ 2 / ((d - 1) * (d - 2))) * H t *
        kineticEnergy κ lam (φ t) (φ' t) (ζ' t)) (Ici t₀) t := by
    refine ((hT_deriv.add hV_deriv).const_mul _).congr_deriv ?_
    rw [hcomb]; ring
  exact hrhs_deriv.congr (fun s hs ↦ (heq s hs).2.2) (heq t ht).2.2

/-- **Acceleration equation (eq. 239)**: `HasDerivWithinAt H (-2 * κ^2 / (d - 2) * T) (Ici t₀) t`
for any physical FLRW solution `IsPhysicalFLRW`. -/
theorem hasDerivWithinAt_H_eq_neg_kineticEnergy {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt H
      (-(2 * κ ^ 2 / (d - 2)) * kineticEnergy κ lam (φ t)
        (WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t))
        (fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t)) (Ici t₀) t := by
  have hsq := flrw_hasDerivWithinAt_H_sq hsol ht
  rcases hsol with ⟨hd, -, -, hHpos, hHd, -, -, -⟩
  have hH' := (hHd t ht).hasDerivWithinAt
  have hsq2 : HasDerivWithinAt (fun s ↦ (H s) ^ 2)
      (2 * H t * derivWithin H (Ici t₀) t) (Ici t₀) t :=
    (hH'.pow 2).congr_deriv (by ring)
  have huniq : UniqueDiffWithinAt ℝ (Ici t₀) t := uniqueDiffOn_Ici t₀ t ht
  have heq_deriv : 2 * H t * derivWithin H (Ici t₀) t =
      -2 * (d - 1) * (2 * κ ^ 2 / ((d - 1) * (d - 2))) * H t *
        kineticEnergy κ lam (φ t)
          (WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t))
          (fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t) :=
    huniq.eq_deriv _ hsq2 hsq
  have hHt : H t ≠ 0 := (hHpos t ht).ne'
  have hd1 : d - 1 ≠ 0 := by linarith
  have hH'_eq : derivWithin H (Ici t₀) t = -(2 * κ ^ 2 / (d - 2)) * kineticEnergy κ lam (φ t)
      (WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t))
      (fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t) := by
    apply mul_left_cancel₀ (show 2 * H t ≠ 0 by positivity)
    calc 2 * H t * derivWithin H (Ici t₀) t
      _ = -2 * (d - 1) * (2 * κ ^ 2 / ((d - 1) * (d - 2))) * H t *
            kineticEnergy κ lam (φ t)
              (WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t))
              (fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t) := heq_deriv
      _ = 2 * H t * (-(2 * κ ^ 2 / (d - 2)) * kineticEnergy κ lam (φ t)
              (WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t))
              (fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t)) := by
          field_simp [hd1]
  exact hH'_eq ▸ hH'

/-- Pointwise `derivWithin` form of the acceleration equation (eq. 239). -/
theorem derivWithin_H_eq_neg_kineticEnergy {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) {t : ℝ} (ht : t ∈ Ici t₀) :
    derivWithin H (Ici t₀) t =
      -(2 * κ ^ 2 / (d - 2)) * kineticEnergy κ lam (φ t)
        (WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t))
        (fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t) :=
  (hasDerivWithinAt_H_eq_neg_kineticEnergy hsol ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

private lemma xiAut_eq_kineticEnergy {n p : ℕ} {d κ t₀ : ℝ} (hd : 2 < d)
    {lam : Fin p → EuclideanSpace ℝ (Fin n)} {H : ℝ → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ} {t : ℝ} (hHt : 0 < H t) :
    xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) =
      (2 * κ ^ 2 / ((d - 1) * (d - 2) * (H t) ^ 2)) *
        kineticEnergy κ lam (φ t)
          (WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t))
          (fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t) := by
  have hd1 : 0 < d - 1 := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hs1 : (Real.sqrt (d - 1)) ^ 2 = d - 1 := Real.sq_sqrt hd1.le
  have hs2 : (Real.sqrt (d - 2)) ^ 2 = d - 2 := Real.sq_sqrt hd2.le
  have hHt_ne : H t ≠ 0 := hHt.ne'
  rw [xiAut_def, EuclideanSpace.real_norm_sq_eq, kineticEnergy_def]
  simp only [autX_apply, autW_def]
  have hx_eq : ∑ a : Fin n,
      ((κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) *
        derivWithin (fun s ↦ φ s a) (Ici t₀) t) ^ 2 =
      (κ ^ 2 / ((d - 1) * (d - 2) * (H t) ^ 2)) *
        ‖WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [mul_pow, ← Finset.mul_sum]
    congr 1
    rw [div_pow, mul_pow, mul_pow, hs1, hs2]
  have hw_eq : ∑ r : Fin p,
      ((κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) *
        derivWithin (fun s ↦ ζ s r) (Ici t₀) t *
        Real.exp (-(1 / 2 : ℝ) * κ * ⟪lam r, φ t⟫)) ^ 2 =
      (κ ^ 2 / ((d - 1) * (d - 2) * (H t) ^ 2)) *
        ∑ r : Fin p, Real.exp (-κ * ⟪lam r, φ t⟫) *
          (derivWithin (fun s ↦ ζ s r) (Ici t₀) t) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp_sq : (Real.exp (-(1 / 2 : ℝ) * κ * ⟪lam r, φ t⟫)) ^ 2 =
        Real.exp (-κ * ⟪lam r, φ t⟫) := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hcoeff : (κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) ^ 2 =
        κ ^ 2 / ((d - 1) * (d - 2) * (H t) ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, hs1, hs2]
    calc ((κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) *
          derivWithin (fun s ↦ ζ s r) (Ici t₀) t *
          Real.exp (-(1 / 2 : ℝ) * κ * ⟪lam r, φ t⟫)) ^ 2
      _ = (κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) ^ 2 *
          (Real.exp (-(1 / 2 : ℝ) * κ * ⟪lam r, φ t⟫)) ^ 2 *
          (derivWithin (fun s ↦ ζ s r) (Ici t₀) t) ^ 2 := by ring
      _ = (κ ^ 2 / ((d - 1) * (d - 2) * (H t) ^ 2)) *
          (Real.exp (-κ * ⟪lam r, φ t⟫) * (derivWithin (fun s ↦ ζ s r) (Ici t₀) t) ^ 2) := by
          rw [hcoeff, hexp_sq]; ring
  rw [hx_eq, hw_eq]
  ring

/-- **Slow-roll relation `ε = (d - 1) * ξ`**: relates the physical FLRW slow-roll parameter
`flrwEps` to the autonomous kinetic fraction `xiAut`. -/
theorem flrwEps_eq_mul_xiAut {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) {t : ℝ} (ht : t ∈ Ici t₀) :
    flrwEps t₀ H t = (d - 1) * xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) := by
  have hd : 2 < d := hsol.1
  have hHt : 0 < H t := hsol.2.2.2.1 t ht
  rw [flrwEps_def, derivWithin_H_eq_neg_kineticEnergy hsol ht, xiAut_eq_kineticEnergy hd hHt]
  have hd1 : d - 1 ≠ 0 := by linarith
  have hd2 : d - 2 ≠ 0 := by linarith
  have hHne : H t ≠ 0 := hHt.ne'
  field_simp [hd1, hd2, hHne]

/-- **Sphere constraint from physical Friedmann equation**: `xiAut + ∑ i, y_i^2 = 1`. -/
theorem xiAut_add_autY_sq_eq_one {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) {t : ℝ} (ht : t ∈ Ici t₀) :
    xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) +
      ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2 = 1 := by
  rcases hsol with ⟨hd, hκ, hΛ, hHpos, -, -, -, heq⟩
  have hHt : 0 < H t := hHpos t ht
  have hfried := (heq t ht).2.2
  have hy_eq : ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2 =
      (2 * κ ^ 2 / ((d - 1) * (d - 2) * (H t) ^ 2)) * potentialEnergy κ Λ γ (φ t) := by
    rw [potentialEnergy_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [autY_def]
    have hd1 : 0 < d - 1 := by linarith
    have hd2 : 0 < d - 2 := by linarith
    have hs1 : (Real.sqrt (d - 1)) ^ 2 = d - 1 := Real.sq_sqrt hd1.le
    have hs2 : (Real.sqrt (d - 2)) ^ 2 = d - 2 := Real.sq_sqrt hd2.le
    have hs2_num : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_lt_two.le
    have harg : 0 ≤ Λ i * Real.exp (-κ * ⟪γ i, φ t⟫) :=
      mul_nonneg (hΛ i).le (Real.exp_pos _).le
    rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, hs1, hs2, hs2_num, Real.sq_sqrt harg]
    ring
  rw [xiAut_eq_kineticEnergy hd hHt, hy_eq]
  have hHt_sq : (H t) ^ 2 ≠ 0 := pow_ne_zero 2 hHt.ne'
  have hd1 : d - 1 ≠ 0 := by linarith
  have hd2 : d - 2 ≠ 0 := by linarith
  have hsum_eq : (2 * κ ^ 2 / ((d - 1) * (d - 2) * (H t) ^ 2)) *
        kineticEnergy κ lam (φ t)
          (WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t))
          (fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t) +
      (2 * κ ^ 2 / ((d - 1) * (d - 2) * (H t) ^ 2)) * potentialEnergy κ Λ γ (φ t) =
      ((2 * κ ^ 2 / ((d - 1) * (d - 2))) *
          (kineticEnergy κ lam (φ t)
            (WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t))
            (fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t) +
          potentialEnergy κ Λ γ (φ t))) / (H t) ^ 2 := by
    field_simp [hd1, hd2, hHt.ne']
  rw [hsum_eq, ← hfried, div_self hHt_sq]

/-- **Universal slow-roll bounds `0 ≤ ε(t) ≤ d - 1` (line 241)** for any physical FLRW
solution with positive-exponential potentials. -/
theorem flrwEps_nonneg_le_sub_one {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) {t : ℝ} (ht : t ∈ Ici t₀) :
    0 ≤ flrwEps t₀ H t ∧ flrwEps t₀ H t ≤ d - 1 := by
  have hd : 1 < d := by linarith [hsol.1]
  rw [flrwEps_eq_mul_xiAut hsol ht]
  have hxi0 : 0 ≤ xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) := xiAut_nonneg _ _
  have hxi1 : xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) ≤ 1 :=
    (norm_le_one_of_xiAut_add_sq_eq_one (xiAut_add_autY_sq_eq_one hsol ht)).2.2.2
  exact ⟨mul_nonneg (by linarith) hxi0, by nlinarith⟩

/-- **Physical-to-autonomous reduction (eqs. 735–745)**: every `IsPhysicalFLRW` solution defines
an `IsAutonomousSol` for `(autC d γ, autL d lam)` via `(autX, autW, autY, autF)`. -/
theorem isAutonomousSol_of_isPhysicalFLRW {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) :
    IsAutonomousSol (autC d γ) (autL d lam) t₀ (autX d κ t₀ H φ)
      (autW d κ t₀ lam H φ ζ) (autY d κ Λ γ H φ) (autF d H) := by
  intro t ht
  rcases hsol with ⟨hd, hκ, hΛ, hHpos, hHd, hφd, hζd, heq⟩
  have hsol_orig : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ :=
    ⟨hd, hκ, hΛ, hHpos, hHd, hφd, hζd, heq⟩
  have hHt : 0 < H t := hHpos t ht
  have hHne : H t ≠ 0 := hHt.ne'
  have hd1 : 0 < d - 1 := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hs1pos : 0 < Real.sqrt (d - 1) := Real.sqrt_pos.mpr hd1
  have hs2pos : 0 < Real.sqrt (d - 2) := Real.sqrt_pos.mpr hd2
  have hs1ne : Real.sqrt (d - 1) ≠ 0 := hs1pos.ne'
  have hs2ne : Real.sqrt (d - 2) ≠ 0 := hs2pos.ne'
  have hH_deriv : HasDerivWithinAt H
      (-(2 * κ ^ 2 / (d - 2)) * kineticEnergy κ lam (φ t)
        (WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t))
        (fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t)) (Ici t₀) t :=
    hasDerivWithinAt_H_eq_neg_kineticEnergy hsol_orig ht
  have hHsph : xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) +
      ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2 = 1 :=
    xiAut_add_autY_sq_eq_one hsol_orig ht
  have hH_xi : HasDerivWithinAt H
      (-xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) * (d - 1) * (H t) ^ 2) (Ici t₀) t := by
    refine hH_deriv.congr_deriv ?_
    rw [xiAut_eq_kineticEnergy hd hHt]
    field_simp [hd1.ne', hd2.ne', hHne]
  have hHinv : HasDerivWithinAt (fun s ↦ (H s)⁻¹)
      (xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) * (d - 1)) (Ici t₀) t := by
    have hi := hH_xi.inv hHne
    refine hi.congr_deriv ?_
    field_simp [hHne]
  have hF_deriv : HasDerivWithinAt (autF d H)
      (-xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) * (autF d H t) ^ 2) (Ici t₀) t := by
    have hf := hH_xi.const_mul (d - 1)
    refine hf.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      change autF d H s = (d - 1) * H s; rw [autF_def]) (by rw [autF_def]) |>.congr_deriv ?_
    rw [autF_def]; ring
  have hHinv_ySq : HasDerivWithinAt (fun s ↦ (H s)⁻¹)
      ((1 - ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2) * (d - 1)) (Ici t₀) t := by
    refine hHinv.congr_deriv ?_
    have : xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) =
        1 - ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2 := by linarith [hHsph]
    rw [this]
  obtain ⟨hax, hsc, _⟩ := heq t ht
  let φ't : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t)
  let ζ't : Fin p → ℝ := fun r ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) t
  have hinner_phi_x : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪v, φ't⟫ = (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t / κ) *
        ⟪v, autX d κ t₀ H φ t⟫ := by
    intro v
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, autX_apply, φ't]
    field_simp [hκ.ne', hs1ne, hs2ne, hHne]
  have hy_deriv : ∀ i : Fin m, HasDerivWithinAt (fun s ↦ autY d κ Λ γ H φ s i)
      ((1 - ∑ j : Fin m, (autY d κ Λ γ H φ t j) ^ 2 -
        ⟪autC d γ i, autX d κ t₀ H φ t⟫) * autY d κ Λ γ H φ t i * autF d H t) (Ici t₀) t := by
    intro i
    have hE : HasDerivWithinAt (fun s ↦ Real.exp (-(1 / 2 : ℝ) * κ * ⟪γ i, φ s⟫))
        (-(1 / 2 : ℝ) * κ * ⟪γ i, φ't⟫ * Real.exp (-(1 / 2 : ℝ) * κ * ⟪γ i, φ t⟫))
        (Ici t₀) t := by
      have hlin := (differentiableWithinAt_inner_const (γ i)
        (fun a ↦ (hφd a).1) ht).const_mul (-(1 / 2 : ℝ) * κ)
      exact (hlin.exp).congr_deriv (by ring)
    have hprod := (hHinv_ySq.mul hE).const_mul
      ((κ * Real.sqrt 2 / (Real.sqrt (d - 1) * Real.sqrt (d - 2))) * Real.sqrt (Λ i))
    have hfun_eq : ∀ s : ℝ, autY d κ Λ γ H φ s i =
        (κ * Real.sqrt 2 / (Real.sqrt (d - 1) * Real.sqrt (d - 2))) * Real.sqrt (Λ i) *
          ((H s)⁻¹ * Real.exp (-(1 / 2 : ℝ) * κ * ⟪γ i, φ s⟫)) := by
      intro s
      rw [autY_def]
      have harg : Λ i * Real.exp (-κ * ⟪γ i, φ s⟫) =
          Λ i * (Real.exp (-(1 / 2 : ℝ) * κ * ⟪γ i, φ s⟫)) ^ 2 := by
        congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [harg, Real.sqrt_mul (hΛ i).le, Real.sqrt_sq (Real.exp_pos _).le]
      ring
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) (hfun_eq t)).congr_deriv
      ?_
    · exact hfun_eq s
    · have hinner_g' : ⟪γ i, φ't⟫ =
          (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t / κ) * ⟪γ i, autX d κ t₀ H φ t⟫ :=
        hinner_phi_x (γ i)
      rw [autY_def, autF_def, autC_def, inner_smul_left, hinner_g',
        real_inner_comm (autX _ _ _ _ _ _) (γ i)]
      have harg : Λ i * Real.exp (-κ * ⟪γ i, φ t⟫) =
          Λ i * (Real.exp (-(1 / 2 : ℝ) * κ * ⟪γ i, φ t⟫)) ^ 2 := by
        congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [harg, Real.sqrt_mul (hΛ i).le, Real.sqrt_sq (Real.exp_pos _).le]
      have hsqrt_sq : (Real.sqrt (-1 + d)) ^ 2 = d - 1 := by
        rw [show (-1 + d) = d - 1 by ring]; exact Real.sq_sqrt hd1.le
      simp only [conj_trivial, real_inner_comm (γ i) (autX _ _ _ _ _ _)]
      field_simp [hκ.ne', hs1ne, hs2ne, hHne]
      ring_nf
      rw [hsqrt_sq]
      ring
  have hw_deriv : ∀ r : Fin p, HasDerivWithinAt (fun s ↦ autW d κ t₀ lam H φ ζ s r)
      ((-∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2 +
        ⟪autL d lam r, autX d κ t₀ H φ t⟫) * autW d κ t₀ lam H φ ζ t r * autF d H t)
      (Ici t₀) t := by
    intro r
    have hζ1 : HasDerivWithinAt (fun s ↦ derivWithin (fun u ↦ ζ u r) (Ici t₀) s)
        (κ * ζ't r * ⟪lam r, φ't⟫ - (d - 1) * H t * ζ't r) (Ici t₀) t := by
      have hd_raw := ((hζd r).2 t ht).hasDerivWithinAt
      exact hd_raw.congr_deriv (by linarith [hax r])
    have hE : HasDerivWithinAt (fun s ↦ Real.exp (-(1 / 2 : ℝ) * κ * ⟪lam r, φ s⟫))
        (-(1 / 2 : ℝ) * κ * ⟪lam r, φ't⟫ * Real.exp (-(1 / 2 : ℝ) * κ * ⟪lam r, φ t⟫))
        (Ici t₀) t := by
      have hlin := (differentiableWithinAt_inner_const (lam r)
        (fun a ↦ (hφd a).1) ht).const_mul (-(1 / 2 : ℝ) * κ)
      exact (hlin.exp).congr_deriv (by ring)
    have hprod := ((hHinv_ySq.mul hζ1).mul hE).const_mul
      (κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2)))
    have hfun_eq : ∀ s : ℝ, autW d κ t₀ lam H φ ζ s r =
        κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2)) *
          (((H s)⁻¹ * derivWithin (fun u ↦ ζ u r) (Ici t₀) s) *
            Real.exp (-(1 / 2 : ℝ) * κ * ⟪lam r, φ s⟫)) := by
      intro s; rw [autW_def]; ring
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) (hfun_eq t)).congr_deriv
      ?_
    · exact hfun_eq s
    · have hinner_l' : ⟪lam r, φ't⟫ =
          (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t / κ) * ⟪lam r, autX d κ t₀ H φ t⟫ :=
        hinner_phi_x (lam r)
      rw [autW_def, autF_def, autL_def, inner_smul_left, hinner_l']
      have hsqrt_sq : (Real.sqrt (-1 + d)) ^ 2 = d - 1 := by
        rw [show (-1 + d) = d - 1 by ring]; exact Real.sq_sqrt hd1.le
      simp only [conj_trivial, Pi.mul_apply]
      field_simp [hκ.ne', hs1ne, hs2ne, hHne]
      dsimp only [ζ't]
      ring_nf
      rw [hsqrt_sq]
      ring
  have hx_coord : ∀ a : Fin n, HasDerivWithinAt (fun s ↦ autX d κ t₀ H φ s a)
      (autF d H t * (-(∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2) * autX d κ t₀ H φ t a +
        ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2 * autC d γ i a -
        ∑ r : Fin p, (autW d κ t₀ lam H φ ζ t r) ^ 2 * autL d lam r a)) (Ici t₀) t := by
    intro a
    have hφ_sec : derivWithin (fun u ↦ derivWithin (fun v ↦ φ v a) (Ici t₀) u) (Ici t₀) t =
        -(1 / 2 : ℝ) * κ * ∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ't r) ^ 2 -
        (d - 1) * H t * φ't a +
        κ * ∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫) := by
      linarith [hsc a]
    have hφ1 : HasDerivWithinAt (fun s ↦ derivWithin (fun u ↦ φ u a) (Ici t₀) s)
        (-(1 / 2 : ℝ) * κ * ∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ't r) ^ 2 -
        (d - 1) * H t * φ't a +
        κ * ∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫)) (Ici t₀) t :=
      (((hφd a).2 t ht).hasDerivWithinAt).congr_deriv hφ_sec
    have hprod := (hHinv_ySq.mul hφ1).const_mul
      (κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2)))
    have hfun_eq : ∀ s : ℝ, autX d κ t₀ H φ s a =
        κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2)) *
          ((H s)⁻¹ * derivWithin (fun u ↦ φ u a) (Ici t₀) s) := by
      intro s; rw [autX_apply]; ring
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) (hfun_eq t)).congr_deriv
      ?_
    · change autX d κ t₀ H φ s a = _; exact hfun_eq s
    · dsimp only
      have hw_sum : ∑ r : Fin p, (autW d κ t₀ lam H φ ζ t r) ^ 2 * autL d lam r a =
          ((κ ^ 2 * Real.sqrt (d - 2)) / (2 * (Real.sqrt (d - 1)) ^ 3 * (Real.sqrt (d - 2)) ^ 2 *
            (H t) ^ 2)) *
            ∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ't r) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [autW_def, autL_def, PiLp.smul_apply, smul_eq_mul]
        have hexp_sq : (Real.exp (-(1 / 2 : ℝ) * κ * ⟪lam r, φ t⟫)) ^ 2 =
            Real.exp (-κ * ⟪lam r, φ t⟫) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, hexp_sq]
        field_simp [hs1ne, hs2ne, hHne]
        ring
      have hy_sum : ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2 * autC d γ i a =
          ((κ ^ 2 * Real.sqrt (d - 2)) / ((Real.sqrt (d - 1)) ^ 3 * (Real.sqrt (d - 2)) ^ 2 *
            (H t) ^ 2)) *
            ∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [autY_def, autC_def, PiLp.smul_apply, smul_eq_mul]
        have harg : 0 ≤ Λ i * Real.exp (-κ * ⟪γ i, φ t⟫) :=
          mul_nonneg (hΛ i).le (Real.exp_pos _).le
        rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt zero_lt_two.le, Real.sq_sqrt harg]
        field_simp [hs1ne, hs2ne, hHne]
      rw [hw_sum, hy_sum, autF_def, autX_apply]
      have hsqrt_sq : (Real.sqrt (d - 1)) ^ 2 = d - 1 := Real.sq_sqrt hd1.le
      have hsqrt_sq2 : (Real.sqrt (d - 2)) ^ 2 = d - 2 := Real.sq_sqrt hd2.le
      have h1 : Real.sqrt (d - 1) ^ 3 = (Real.sqrt (d - 1)) ^ 2 * Real.sqrt (d - 1) := by ring
      have hx_mul : (d - 1) * H t * (-(∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2) *
            ((κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2) * H t)) * φ't a) +
          (κ ^ 2 * Real.sqrt (d - 2)) / ((Real.sqrt (d - 1)) ^ 3 * (Real.sqrt (d - 2)) ^ 2 *
            (H t) ^ 2) * ∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫) -
          (κ ^ 2 * Real.sqrt (d - 2)) / (2 * (Real.sqrt (d - 1)) ^ 3 * (Real.sqrt (d - 2)) ^ 2 *
            (H t) ^ 2) * ∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ't r) ^ 2) =
          κ / (Real.sqrt (d - 1) * Real.sqrt (d - 2)) *
            (((1 - ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2) * (d - 1)) * φ't a +
              (H t)⁻¹ * (-(1 / 2 : ℝ) * κ *
                  ∑ r : Fin p, lam r a * Real.exp (-κ * ⟪lam r, φ t⟫) * (ζ't r) ^ 2 -
                (d - 1) * H t * φ't a +
                κ * ∑ i : Fin m, γ i a * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫))) := by
        rw [h1, hsqrt_sq, hsqrt_sq2]
        field_simp [hs1ne, hs2ne, hHne, hd1.ne', hd2.ne']
        rw [hsqrt_sq2]
        ring
      exact hx_mul.symm
  have hx_vec : HasDerivWithinAt (autX d κ t₀ H φ)
      (autF d H t • (-(∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2) • autX d κ t₀ H φ t +
        ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2 • autC d γ i -
        ∑ r : Fin p, (autW d κ t₀ lam H φ ζ t r) ^ 2 • autL d lam r)) (Ici t₀) t := by
    let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
    have hpi : HasDerivWithinAt (fun s ↦ WithLp.toLp 2 (fun a ↦ autX d κ t₀ H φ s a))
        (e (fun a ↦ autF d H t *
          (-(∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2) * autX d κ t₀ H φ t a +
            ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2 * autC d γ i a -
            ∑ r : Fin p, (autW d κ t₀ lam H φ ζ t r) ^ 2 * autL d lam r a))) (Ici t₀) t := by
      have hfun : HasDerivWithinAt (fun s a ↦ autX d κ t₀ H φ s a)
          (fun a ↦ autF d H t *
            (-(∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2) * autX d κ t₀ H φ t a +
              ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2 * autC d γ i a -
              ∑ r : Fin p, (autW d κ t₀ lam H φ ζ t r) ^ 2 * autL d lam r a)) (Ici t₀) t :=
        hasDerivWithinAt_pi.mpr hx_coord
      exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hfun
    refine hpi.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) ?_ |>.congr_deriv ?_
    · ext a; rfl
    · ext a; rfl
    · ext a
      change (e fun a ↦ autF d H t *
          (-(∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2) * autX d κ t₀ H φ t a +
            ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2 * autC d γ i a -
            ∑ r : Fin p, (autW d κ t₀ lam H φ ζ t r) ^ 2 * autL d lam r a)) a =
        (autF d H t • (-(∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2) • autX d κ t₀ H φ t +
          ∑ i : Fin m, (autY d κ Λ γ H φ t i) ^ 2 • autC d γ i -
          ∑ r : Fin p, (autW d κ t₀ lam H φ ζ t r) ^ 2 • autL d lam r)) a
      simp only [e, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, PiLp.smul_apply,
        PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, Finset.sum_apply, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Pi.smul_apply]
  exact ⟨hx_vec, hw_deriv, hy_deriv, hF_deriv, hHsph⟩

end AccelerationAndAutonomous

section OrthogonalInvariance

/-- Action of an orthogonal matrix `Q ∈ O(n)` on `EuclideanSpace ℝ (Fin n)`. -/
def orthAction {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Q.1.mulVec v.ofLp)

/-- Coordinate evaluation of `orthAction`. -/
@[simp]
theorem orthAction_apply {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    orthAction Q v a = ∑ b : Fin n, Q.1 a b * v b := by
  simp only [orthAction, PiLp.toLp_apply, Matrix.mulVec, dotProduct]

/-- `orthAction` preserves inner products (line 247: `O(n)` invariance). -/
theorem orthAction_inner {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪orthAction Q u, orthAction Q v⟫ = ⟪u, v⟫ := by
  have hQtQ : (Q.1)ᵀ * Q.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin n) (R := ℝ)).mp Q.2
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, orthAction_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Q.1 a c * v c * (Q.1 a b * u b)
    _ = ∑ b : Fin n, ∑ c : Fin n, (∑ a : Fin n, Q.1 a b * Q.1 a c) * (v c * u b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ b : Fin n, ∑ c : Fin n, (if b = c then (1 : ℝ) else 0) * (v c * u b) := by
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M b c) hQtQ
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry
        rw [hentry]
    _ = ∑ b : Fin n, v b * u b := by
        refine Finset.sum_congr rfl fun b _ ↦ by simp

/-- `orthAction` preserves Euclidean norms. -/
theorem orthAction_norm {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖orthAction Q v‖ = ‖v‖ := by
  have hsq : ‖orthAction Q v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, orthAction_inner]
  nlinarith [norm_nonneg (orthAction Q v), norm_nonneg v]

/-- `orthAction` as a `LinearIsometryEquiv`. -/
def orthActionLIE {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := orthAction Q
  invFun := orthAction Q⁻¹
  map_add' u v := by
    ext a; simp only [orthAction_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    ext a; simp only [orthAction_apply, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
  left_inv v := by
    ext a
    simp only [orthAction_apply]
    have hQQ : (Q⁻¹).1 * Q.1 = 1 := by
      have hinv : (Q⁻¹).1 = (Q.1)ᵀ := by rw [Matrix.UnitaryGroup.inv_val]; rfl
      rw [hinv]
      exact (Matrix.mem_orthogonalGroup_iff' (n := Fin n) (R := ℝ)).mp Q.2
    calc ∑ b : Fin n, (Q⁻¹).1 a b * ∑ c : Fin n, Q.1 b c * v c
      _ = ∑ c : Fin n, (∑ b : Fin n, (Q⁻¹).1 a b * Q.1 b c) * v c := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ c : Fin n, (if a = c then (1 : ℝ) else 0) * v c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M a c) hQQ
          simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
          rw [hentry]
      _ = v a := by simp
  right_inv v := by
    ext a
    simp only [orthAction_apply]
    have hQQ : Q.1 * (Q⁻¹).1 = 1 := by
      have hinv : (Q⁻¹).1 = (Q.1)ᵀ := by rw [Matrix.UnitaryGroup.inv_val]; rfl
      rw [hinv]
      exact (Matrix.mem_orthogonalGroup_iff (n := Fin n) (R := ℝ)).mp Q.2
    calc ∑ b : Fin n, Q.1 a b * ∑ c : Fin n, (Q⁻¹).1 b c * v c
      _ = ∑ c : Fin n, (∑ b : Fin n, Q.1 a b * (Q⁻¹).1 b c) * v c := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ c : Fin n, (if a = c then (1 : ℝ) else 0) * v c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M a c) hQQ
          simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
          rw [hentry]
      _ = v a := by simp
  norm_map' v := orthAction_norm Q v

/-- **Invariance of `kineticEnergy` under `O(n)` rotation** (line 247). -/
theorem kineticEnergy_orthAction {n p : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) (κ : ℝ)
    (lam : Fin p → EuclideanSpace ℝ (Fin n)) (φ_t φ'_t : EuclideanSpace ℝ (Fin n))
    (ζ'_t : Fin p → ℝ) :
    kineticEnergy κ (fun r ↦ orthAction Q (lam r)) (orthAction Q φ_t) (orthAction Q φ'_t) ζ'_t =
      kineticEnergy κ lam φ_t φ'_t ζ'_t := by
  simp only [kineticEnergy_def, orthAction_norm, orthAction_inner]

/-- **Invariance of `potentialEnergy` under `O(n)` rotation** (line 247). -/
theorem potentialEnergy_orthAction {n m : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) (κ : ℝ)
    (Λ : Fin m → ℝ) (γ : Fin m → EuclideanSpace ℝ (Fin n)) (φ_t : EuclideanSpace ℝ (Fin n)) :
    potentialEnergy κ Λ (fun i ↦ orthAction Q (γ i)) (orthAction Q φ_t) =
      potentialEnergy κ Λ γ φ_t := by
  simp only [potentialEnergy_def, orthAction_inner]

/-- **Invariance of `IsPhysicalFLRW` under `O(n)` rotation** (line 247). -/
theorem isPhysicalFLRW_orthAction {n m p : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    {d κ : ℝ} {Λ : Fin m → ℝ} {γ : Fin m → EuclideanSpace ℝ (Fin n)}
    {lam : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} {H : ℝ → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) :
    IsPhysicalFLRW d κ Λ (fun i ↦ orthAction Q (γ i)) (fun r ↦ orthAction Q (lam r))
      t₀ H (fun t ↦ orthAction Q (φ t)) ζ := by
  rcases hsol with ⟨hd, hκ, hΛ, hHpos, hHd, hφd, hζd, heq⟩
  refine ⟨hd, hκ, hΛ, hHpos, hHd, fun a ↦ ⟨?_, ?_⟩, hζd, fun t ht ↦ ?_⟩
  · have hsum : (fun t ↦ orthAction Q (φ t) a) = fun t ↦ ∑ b : Fin n, Q.1 a b * φ t b := by
      ext t; exact orthAction_apply Q (φ t) a
    rw [hsum]
    exact DifferentiableOn.fun_sum fun b _ ↦ ((hφd b).1).const_mul (Q.1 a b)
  · have hderiv_eq : ∀ t ∈ Ici t₀,
        derivWithin (fun s ↦ orthAction Q (φ s) a) (Ici t₀) t =
          ∑ b : Fin n, Q.1 a b * derivWithin (fun s ↦ φ s b) (Ici t₀) t := by
      intro t ht
      have hhd : HasDerivWithinAt (fun s ↦ orthAction Q (φ s) a)
          (∑ b : Fin n, Q.1 a b * derivWithin (fun s ↦ φ s b) (Ici t₀) t) (Ici t₀) t := by
        refine (HasDerivWithinAt.fun_sum fun b _ ↦ ?_).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ (orthAction_apply Q (φ s) a).symm)
          (orthAction_apply Q (φ t) a).symm
        exact (((hφd b).1 t ht).hasDerivWithinAt).const_mul (Q.1 a b)
      exact hhd.derivWithin (uniqueDiffOn_Ici t₀ t ht)
    refine (DifferentiableOn.congr (f := fun t ↦ ∑ b : Fin n, Q.1 a b *
        derivWithin (fun s ↦ φ s b) (Ici t₀) t) ?_ hderiv_eq)
    exact DifferentiableOn.fun_sum fun b _ ↦ ((hφd b).2).const_mul (Q.1 a b)
  · have hderiv1 : ∀ a : Fin n,
        derivWithin (fun s ↦ orthAction Q (φ s) a) (Ici t₀) t =
          ∑ b : Fin n, Q.1 a b * derivWithin (fun s ↦ φ s b) (Ici t₀) t := by
      intro a
      have hhd : HasDerivWithinAt (fun s ↦ orthAction Q (φ s) a)
          (∑ b : Fin n, Q.1 a b * derivWithin (fun s ↦ φ s b) (Ici t₀) t) (Ici t₀) t := by
        refine (HasDerivWithinAt.fun_sum fun b _ ↦ ?_).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ (orthAction_apply Q (φ s) a).symm)
          (orthAction_apply Q (φ t) a).symm
        exact (((hφd b).1 t ht).hasDerivWithinAt).const_mul (Q.1 a b)
      exact hhd.derivWithin (uniqueDiffOn_Ici t₀ t ht)
    have hφ'_vec : WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ orthAction Q (φ s) a) (Ici t₀) t) =
        orthAction Q (WithLp.toLp 2 (fun b ↦ derivWithin (fun s ↦ φ s b) (Ici t₀) t)) := by
      ext a
      rw [PiLp.toLp_apply, hderiv1 a, orthAction_apply]
    obtain ⟨hax, hsc, hfr⟩ := heq t ht
    refine ⟨fun r ↦ ?_, fun a ↦ ?_, ?_⟩
    · dsimp only
      rw [hφ'_vec, orthAction_inner]
      exact hax r
    · have hderiv2 : ∀ a' : Fin n,
          derivWithin (fun u ↦ derivWithin (fun s ↦ orthAction Q (φ s) a') (Ici t₀) u) (Ici t₀) t =
            ∑ b : Fin n, Q.1 a' b *
              derivWithin (fun u ↦ derivWithin (fun s ↦ φ s b) (Ici t₀) u) (Ici t₀) t := by
        intro a'
        have hhd_s : ∀ s ∈ Ici t₀,
            derivWithin (fun u ↦ orthAction Q (φ u) a') (Ici t₀) s =
              ∑ b : Fin n, Q.1 a' b * derivWithin (fun u ↦ φ u b) (Ici t₀) s := by
          intro s hs
          have hhd : HasDerivWithinAt (fun u ↦ orthAction Q (φ u) a')
              (∑ b : Fin n, Q.1 a' b * derivWithin (fun u ↦ φ u b) (Ici t₀) s) (Ici t₀) s := by
            refine (HasDerivWithinAt.fun_sum fun b _ ↦ ?_).congr_of_eventuallyEq
              (Eventually.of_forall fun u ↦ (orthAction_apply Q (φ u) a').symm)
              (orthAction_apply Q (φ s) a').symm
            exact (((hφd b).1 s hs).hasDerivWithinAt).const_mul (Q.1 a' b)
          exact hhd.derivWithin (uniqueDiffOn_Ici t₀ s hs)
        have hsum_d : HasDerivWithinAt
            (fun u ↦ ∑ b : Fin n, Q.1 a' b * derivWithin (fun s ↦ φ s b) (Ici t₀) u)
            (∑ b : Fin n, Q.1 a' b *
              derivWithin (fun u ↦ derivWithin (fun s ↦ φ s b) (Ici t₀) u) (Ici t₀) t)
            (Ici t₀) t := by
          refine HasDerivWithinAt.fun_sum fun b _ ↦ ?_
          exact (((hφd b).2 t ht).hasDerivWithinAt).const_mul (Q.1 a' b)
        exact (hsum_d.congr hhd_s (hhd_s t ht)).derivWithin (uniqueDiffOn_Ici t₀ t ht)
      dsimp only
      rw [hderiv2 a, hderiv1 a]
      have hcomb : ∑ b : Fin n, Q.1 a b *
          (derivWithin (fun u ↦ derivWithin (fun s ↦ φ s b) (Ici t₀) u) (Ici t₀) t +
            (1 / 2 : ℝ) * κ * ∑ r : Fin p,
              lam r b * Real.exp (-κ * ⟪lam r, φ t⟫) *
                (derivWithin (fun s ↦ ζ s r) (Ici t₀) t) ^ 2 +
            (d - 1) * H t * derivWithin (fun s ↦ φ s b) (Ici t₀) t -
            κ * ∑ i : Fin m, γ i b * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫)) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by rw [hsc b, mul_zero]
      rw [← hcomb]
      simp only [orthAction_inner, orthAction_apply, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        · congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          calc (1 / 2 : ℝ) * κ * ((∑ x : Fin n, Q.1 a x * lam r x) *
                Real.exp (-κ * ⟪lam r, φ t⟫) * derivWithin (fun s ↦ ζ s r) (Ici t₀) t ^ 2)
            _ = ∑ x : Fin n, (1 / 2 : ℝ) * κ * (Q.1 a x * lam r x *
                  Real.exp (-κ * ⟪lam r, φ t⟫) * derivWithin (fun s ↦ ζ s r) (Ici t₀) t ^ 2) := by
                rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            _ = ∑ b : Fin n, Q.1 a b * ((1 / 2 : ℝ) * κ * (lam r b *
                  Real.exp (-κ * ⟪lam r, φ t⟫) * derivWithin (fun s ↦ ζ s r) (Ici t₀) t ^ 2)) :=
                Finset.sum_congr rfl fun b _ ↦ by ring
        · refine Finset.sum_congr rfl fun b _ ↦ by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc κ * ((∑ x : Fin n, Q.1 a x * γ i x) * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫))
          _ = ∑ x : Fin n, κ * (Q.1 a x * γ i x * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫)) := by
              rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          _ = ∑ b : Fin n, Q.1 a b * (κ * (γ i b * Λ i * Real.exp (-κ * ⟪γ i, φ t⟫))) :=
              Finset.sum_congr rfl fun b _ ↦ by ring
    · dsimp only
      rw [hφ'_vec, kineticEnergy_orthAction, potentialEnergy_orthAction]
      exact hfr

/-- **Invariance of `‖chMinimal γ‖` under `O(n)` rotation** (line 247). -/
theorem chMinimal_orthAction_norm {n m : ℕ} (hm : 0 < m)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) :
    ‖chMinimal (fun i ↦ orthAction Q (γ i))‖ = ‖chMinimal γ‖ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let L := orthActionLIE Q
  have hrange : Set.range (fun i ↦ orthAction Q (γ i)) = (L : _ → _) '' Set.range γ := by
    ext x; simp [L, orthActionLIE, Set.mem_image]
  have himg_hull : convexHull ℝ (Set.range (fun i ↦ orthAction Q (γ i))) =
      (L : _ → _) '' convexHull ℝ (Set.range γ) := by
    rw [hrange]
    exact (LinearMap.image_convexHull (L.toLinearIsometry.toLinearMap) (Set.range γ)).symm
  let v := chMinimal γ
  let v' := chMinimal (fun i ↦ orthAction Q (γ i))
  have hv_mem : L v ∈ convexHull ℝ (Set.range (fun i ↦ orthAction Q (γ i))) := by
    rw [himg_hull]; exact ⟨v, chMinimal_mem hm γ, rfl⟩
  have hv'_mem_img : L.symm v' ∈ convexHull ℝ (Set.range γ) := by
    have hv'_mem := chMinimal_mem hm (fun i ↦ orthAction Q (γ i))
    rw [himg_hull] at hv'_mem
    rcases hv'_mem with ⟨u, hu, hu_eq⟩
    have heq : L.symm v' = u := by
      have : v' = L u := hu_eq.symm
      rw [this, L.symm_apply_apply]
    rw [heq]
    exact hu
  have h1 : ‖v‖ ^ 2 ≤ ‖v'‖ ^ 2 := by
    have hvar := norm_sq_chMinimal_le_inner hm γ hv'_mem_img
    have hnorm_symm : ‖L.symm v'‖ = ‖v'‖ := L.symm.norm_map v'
    have hcs : ⟪L.symm v', v⟫ ≤ ‖L.symm v'‖ * ‖v‖ := real_inner_le_norm _ _
    have hle : ‖v‖ ^ 2 ≤ ‖v'‖ * ‖v‖ := by
      calc ‖v‖ ^ 2 ≤ ⟪L.symm v', v⟫ := hvar
        _ ≤ ‖L.symm v'‖ * ‖v‖ := hcs
        _ = ‖v'‖ * ‖v‖ := by rw [hnorm_symm]
    nlinarith [norm_nonneg v, norm_nonneg v']
  have h2 : ‖v'‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hvar := norm_sq_chMinimal_le_inner hm (fun i ↦ orthAction Q (γ i)) hv_mem
    have hnorm_L : ‖L v‖ = ‖v‖ := L.norm_map v
    have hcs : ⟪L v, v'⟫ ≤ ‖L v‖ * ‖v'‖ := real_inner_le_norm _ _
    have hle : ‖v'‖ ^ 2 ≤ ‖v‖ * ‖v'‖ := by
      calc ‖v'‖ ^ 2 ≤ ⟪L v, v'⟫ := hvar
        _ ≤ ‖L v‖ * ‖v'‖ := hcs
        _ = ‖v‖ * ‖v'‖ := by rw [hnorm_L]
    nlinarith [norm_nonneg v, norm_nonneg v']
  nlinarith [norm_nonneg v, norm_nonneg v']

end OrthogonalInvariance

end Papers.arxiv_2406_17030
