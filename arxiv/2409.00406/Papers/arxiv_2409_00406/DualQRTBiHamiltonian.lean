module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.DualSomosBasic
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Dual Somos-5 QRT Map and Noncommutative Duzhin–Kontsevich Symmetry

Formalization under standard Lean axioms of the QRT map, Volterra substitution, 4D dual QRT map,
and noncommutative Duzhin–Kontsevich ODE symmetry from Section 6 of Harrow and Hone,
*Casting more light in the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`).
(The symplectic 2-forms, bi-Hamiltonian Poisson pencil, Liouville integrability, commuting
Hamiltonian vector fields, and shadow orbit geometry of Section 6 are proved in
`DualQRTPoisson.lean`.)

## Main declarations

* `somos5QRTMap`, `qrtInvariantJ`, `qrtInvariantJ_somos5QRTMap`: the planar birational QRT map
  `\varphi` and its conserved biquadratic invariant `J`.
* `volterraSub`, `volterraSub_recurrence`, `volterraSub_orbit_eq_somos5QRTMap`,
  `qrtInvariantJ_volterraSub`, `qrtInvariantJ_volterraSub_somos5`: the Volterra ratio substitution
  linking Somos-5 (and dual Somos-5) orbits to the QRT recurrence and biquadratic invariant.
* `dualShadowV`, `volterraSub_dualNumber`, `dualShadowV_recurrence`, `dualQRTMap4D`,
  `somos5QRTMap_dualNumber_eq_dualQRTMap4D`: the shadow ratio sequence `v_n`, its linearized
  second-order recurrence, and the 4D component realization of `\varphi_{dual}`.
* `duzhinKontsevichMap`, `duzhinKontsevichFlow`, `duzhinKontsevich_leibniz`,
  `duzhinKontsevich_inner_derivation_symmetry`, `duzhinKontsevich_noncomm_witness`: noncommutative
  Duzhin–Kontsevich discrete symmetry of the associative-algebra ODE system, instantiated on
  genuinely non-commuting matrices in `Matrix (Fin 2) (Fin 2) ℚ`.

## Source correspondence

* `S5shadows.tex` `\label{s5qrt}`, `\label{flow}`
  (`S5shadows.tex:1075–1173`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00406

open DualNumber TrivSqZeroExt
open scoped Matrix

/-! ### 1. Base QRT map, Volterra substitution, and 4D dual QRT map -/

section DualQRTMap

variable {R : Type*}

/-- The birational Somos-5 QRT map `(w₁, w₂) ↦ (w₂, w₁⁻¹ (α + β w₂⁻¹))` over any commutative
ring `R` using `Ring.inverse`. -/
noncomputable def somos5QRTMap [CommRing R] (α β : R) (p : R × R) : R × R :=
  (p.2, Ring.inverse p.1 * (α + β * Ring.inverse p.2))

theorem somos5QRTMap_def [CommRing R] (α β : R) (p : R × R) :
    somos5QRTMap α β p = (p.2, Ring.inverse p.1 * (α + β * Ring.inverse p.2)) := by
  rfl

@[simp, grind =]
theorem somos5QRTMap_fst [CommRing R] (α β : R) (p : R × R) :
    (somos5QRTMap α β p).1 = p.2 := by
  rfl

@[simp, grind =]
theorem somos5QRTMap_snd [CommRing R] (α β : R) (p : R × R) :
    (somos5QRTMap α β p).2 = Ring.inverse p.1 * (α + β * Ring.inverse p.2) := by
  rfl

/-- Equivalent factored form `w₁⁻¹ w₂⁻¹ (α w₂ + β)` for the second component of `somos5QRTMap`
when `w₂` is a unit. -/
theorem somos5QRTMap_snd_eq_mul_inv [CommRing R] (α β : R) {p : R × R} (hu₂ : IsUnit p.2) :
    (somos5QRTMap α β p).2 = Ring.inverse p.1 * Ring.inverse p.2 * (α * p.2 + β) := by
  rw [somos5QRTMap_snd]
  calc Ring.inverse p.1 * (α + β * Ring.inverse p.2)
      = Ring.inverse p.1 * (α * (p.2 * Ring.inverse p.2) + β * Ring.inverse p.2) := by
          rw [Ring.mul_inverse_cancel _ hu₂, mul_one]
    _ = Ring.inverse p.1 * Ring.inverse p.2 * (α * p.2 + β) := by ring

/-- The planar biquadratic invariant `J(w₁, w₂) = w₁ + w₂ + α(w₁⁻¹ + w₂⁻¹) + β(w₁ w₂)⁻¹`
for the Somos-5 QRT map. -/
noncomputable def qrtInvariantJ [CommRing R] (α β : R) (p : R × R) : R :=
  p.1 + p.2 + α * (Ring.inverse p.1 + Ring.inverse p.2) + β * Ring.inverse (p.1 * p.2)

theorem qrtInvariantJ_def [CommRing R] (α β : R) (p : R × R) :
    qrtInvariantJ α β p =
      p.1 + p.2 + α * (Ring.inverse p.1 + Ring.inverse p.2) + β * Ring.inverse (p.1 * p.2) := by
  rfl

@[simp, grind =]
theorem qrtInvariantJ_apply [CommRing R] (α β : R) (p : R × R) :
    qrtInvariantJ α β p =
      p.1 + p.2 + α * (Ring.inverse p.1 + Ring.inverse p.2) + β * Ring.inverse (p.1 * p.2) := by
  rfl

/-- Conservation of the biquadratic invariant `qrtInvariantJ` under `somos5QRTMap` whenever
`p.1`, `p.2`, and `α * p.2 + β` are units. -/
theorem qrtInvariantJ_somos5QRTMap [CommRing R] (α β : R) {p : R × R}
    (hu₁ : IsUnit p.1) (hu₂ : IsUnit p.2) (hu₃ : IsUnit (α * p.2 + β)) :
    qrtInvariantJ α β (somos5QRTMap α β p) = qrtInvariantJ α β p := by
  set w₁ := p.1
  set w₂ := p.2
  set w₃ := (somos5QRTMap α β p).2
  have hw₃_eq : w₃ = Ring.inverse w₁ * Ring.inverse w₂ * (α * w₂ + β) :=
    somos5QRTMap_snd_eq_mul_inv α β hu₂
  have huw₃ : IsUnit w₃ := by
    rw [hw₃_eq]
    exact (hu₁.ringInverse.mul hu₂.ringInverse).mul hu₃
  have hrel : w₁ * w₂ * w₃ = α * w₂ + β := by
    rw [hw₃_eq]
    calc w₁ * w₂ * (Ring.inverse w₁ * Ring.inverse w₂ * (α * w₂ + β))
        = (w₁ * Ring.inverse w₁) * (w₂ * Ring.inverse w₂) * (α * w₂ + β) := by ring
      _ = α * w₂ + β := by
          rw [Ring.mul_inverse_cancel _ hu₁, Ring.mul_inverse_cancel _ hu₂, one_mul, one_mul]
  have h123 : IsUnit (w₁ * w₂ * w₃) := (hu₁.mul hu₂).mul huw₃
  apply h123.mul_right_cancel
  have hi1 : Ring.inverse w₁ * (w₁ * w₂ * w₃) = w₂ * w₃ := by
    calc Ring.inverse w₁ * (w₁ * w₂ * w₃) = (Ring.inverse w₁ * w₁) * (w₂ * w₃) := by ring
      _ = w₂ * w₃ := by rw [Ring.inverse_mul_cancel _ hu₁, one_mul]
  have hi2 : Ring.inverse w₂ * (w₁ * w₂ * w₃) = w₁ * w₃ := by
    calc Ring.inverse w₂ * (w₁ * w₂ * w₃) = (Ring.inverse w₂ * w₂) * (w₁ * w₃) := by ring
      _ = w₁ * w₃ := by rw [Ring.inverse_mul_cancel _ hu₂, one_mul]
  have hi3 : Ring.inverse w₃ * (w₁ * w₂ * w₃) = w₁ * w₂ := by
    calc Ring.inverse w₃ * (w₁ * w₂ * w₃) = (Ring.inverse w₃ * w₃) * (w₁ * w₂) := by ring
      _ = w₁ * w₂ := by rw [Ring.inverse_mul_cancel _ huw₃, one_mul]
  have hi12 : Ring.inverse (w₁ * w₂) * (w₁ * w₂ * w₃) = w₃ := by
    rw [← mul_assoc (Ring.inverse (w₁ * w₂)), Ring.inverse_mul_cancel _ (hu₁.mul hu₂), one_mul]
  have hi23 : Ring.inverse (w₂ * w₃) * (w₁ * w₂ * w₃) = w₁ := by
    calc Ring.inverse (w₂ * w₃) * (w₁ * w₂ * w₃)
        = (Ring.inverse (w₂ * w₃) * (w₂ * w₃)) * w₁ := by ring
      _ = w₁ := by rw [Ring.inverse_mul_cancel _ (hu₂.mul huw₃), one_mul]
  have hlhs : qrtInvariantJ α β (somos5QRTMap α β p) * (w₁ * w₂ * w₃) =
      w₂ * (w₁ * w₂ * w₃) + w₃ * (w₁ * w₂ * w₃) + α * (w₁ * w₃ + w₁ * w₂) + β * w₁ := by
    rw [qrtInvariantJ_apply, somos5QRTMap_fst]
    calc (w₂ + w₃ + α * (Ring.inverse w₂ + Ring.inverse w₃) + β * Ring.inverse (w₂ * w₃)) *
            (w₁ * w₂ * w₃)
        = w₂ * (w₁ * w₂ * w₃) + w₃ * (w₁ * w₂ * w₃) +
            α * (Ring.inverse w₂ * (w₁ * w₂ * w₃) + Ring.inverse w₃ * (w₁ * w₂ * w₃)) +
            β * (Ring.inverse (w₂ * w₃) * (w₁ * w₂ * w₃)) := by ring
      _ = _ := by rw [hi2, hi3, hi23]
  have hrhs : qrtInvariantJ α β p * (w₁ * w₂ * w₃) =
      w₁ * (w₁ * w₂ * w₃) + w₂ * (w₁ * w₂ * w₃) + α * (w₂ * w₃ + w₁ * w₃) + β * w₃ := by
    rw [qrtInvariantJ_apply]
    calc (w₁ + w₂ + α * (Ring.inverse w₁ + Ring.inverse w₂) + β * Ring.inverse (w₁ * w₂)) *
            (w₁ * w₂ * w₃)
        = w₁ * (w₁ * w₂ * w₃) + w₂ * (w₁ * w₂ * w₃) +
            α * (Ring.inverse w₁ * (w₁ * w₂ * w₃) + Ring.inverse w₂ * (w₁ * w₂ * w₃)) +
            β * (Ring.inverse (w₁ * w₂) * (w₁ * w₂ * w₃)) := by ring
      _ = _ := by rw [hi1, hi2, hi12]
  rw [hlhs, hrhs]
  linear_combination (w₃ - w₁) * hrel

/-- The Volterra ratio substitution `W_n = X_{n+2} X_{n-1} (X_{n+1} X_n)⁻¹` associating a
planar QRT sequence to a Somos-5 (or dual Somos-5) sequence. -/
noncomputable def volterraSub [CommRing R] (X : ℤ → R) (n : ℤ) : R :=
  X (n + 2) * X (n - 1) * Ring.inverse (X (n + 1) * X n)

theorem volterraSub_def [CommRing R] (X : ℤ → R) (n : ℤ) :
    volterraSub X n = X (n + 2) * X (n - 1) * Ring.inverse (X (n + 1) * X n) := by
  rfl

@[simp, grind =]
theorem volterraSub_apply [CommRing R] (X : ℤ → R) (n : ℤ) :
    volterraSub X n = X (n + 2) * X (n - 1) * Ring.inverse (X (n + 1) * X n) := by
  rfl

/-- Every entry of `volterraSub X` is a unit whenever every entry of `X` is a unit. -/
theorem isUnit_volterraSub [CommRing R] {X : ℤ → R} (hu : ∀ m : ℤ, IsUnit (X m)) (n : ℤ) :
    IsUnit (volterraSub X n) :=
  ((hu (n + 2)).mul (hu (n - 1))).mul (((hu (n + 1)).mul (hu n)).ringInverse)

/-- Second-order Volterra/QRT recurrence `W_{n+1} W_n W_{n-1} = α W_n + β` satisfied by
`volterraSub X` for any Somos-5 sequence `X` of units over a commutative ring `R` (covering both
base and dual Somos-5 sequences). -/
theorem volterraSub_recurrence [CommRing R] {α β : R} {X : ℤ → R} (hx : IsSomos5 α β X)
    (hu : ∀ m : ℤ, IsUnit (X m)) (n : ℤ) :
    volterraSub X (n + 1) * volterraSub X n * volterraSub X (n - 1) =
      α * volterraSub X n + β := by
  have h1 : IsUnit (X (n + 2) * X (n + 1)) := (hu (n + 2)).mul (hu (n + 1))
  have h0 : IsUnit (X (n + 1) * X n) := (hu (n + 1)).mul (hu n)
  have hm1 : IsUnit (X n * X (n - 1)) := (hu n).mul (hu (n - 1))
  apply (h1.mul h0 |>.mul hm1).mul_right_cancel
  have hs := hx (n - 2)
  have hs' : X (n - 2) * X (n + 3) = α * X (n - 1) * X (n + 2) + β * X n * X (n + 1) := by
    simpa only [show n - 2 + 5 = n + 3 by ring, show n - 2 + 1 = n - 1 by ring,
      show n - 2 + 4 = n + 2 by ring, show n - 2 + 2 = n by ring,
      show n - 2 + 3 = n + 1 by ring] using hs
  have hw1 : volterraSub X (n + 1) * (X (n + 2) * X (n + 1)) = X (n + 3) * X n := by
    rw [volterraSub_apply, show n + 1 + 2 = n + 3 by ring, show n + 1 - 1 = n by ring,
      show n + 1 + 1 = n + 2 by ring, mul_assoc, Ring.inverse_mul_cancel _ h1, mul_one]
  have hw0 : volterraSub X n * (X (n + 1) * X n) = X (n + 2) * X (n - 1) := by
    rw [volterraSub_apply, mul_assoc, Ring.inverse_mul_cancel _ h0, mul_one]
  have hwm1 : volterraSub X (n - 1) * (X n * X (n - 1)) = X (n + 1) * X (n - 2) := by
    rw [volterraSub_apply, show n - 1 + 2 = n + 1 by ring, show n - 1 - 1 = n - 2 by ring,
      show n - 1 + 1 = n by ring, mul_assoc, Ring.inverse_mul_cancel _ hm1, mul_one]
  calc
    (volterraSub X (n + 1) * volterraSub X n * volterraSub X (n - 1)) *
        (X (n + 2) * X (n + 1) * (X (n + 1) * X n) * (X n * X (n - 1)))
        = (volterraSub X (n + 1) * (X (n + 2) * X (n + 1))) *
            (volterraSub X n * (X (n + 1) * X n)) *
            (volterraSub X (n - 1) * (X n * X (n - 1))) := by ring
    _ = (X (n + 3) * X n) * (X (n + 2) * X (n - 1)) * (X (n + 1) * X (n - 2)) := by
          rw [hw1, hw0, hwm1]
    _ = (α * (X (n + 2) * X (n - 1)) + β * (X (n + 1) * X n)) *
          (X (n + 2) * X (n + 1)) * (X n * X (n - 1)) := by
          linear_combination (X (n + 2) * X (n + 1) * X n * X (n - 1)) * hs'
    _ = (α * volterraSub X n + β) *
          (X (n + 2) * X (n + 1) * (X (n + 1) * X n) * (X n * X (n - 1))) := by
          rw [← hw0]; ring

/-- Adjacent pairs `(W_{n-1}, W_n)` of `volterraSub X` evolve by `somos5QRTMap α β`. -/
theorem volterraSub_orbit_eq_somos5QRTMap [CommRing R] {α β : R} {X : ℤ → R}
    (hx : IsSomos5 α β X) (hu : ∀ m : ℤ, IsUnit (X m)) (n : ℤ) :
    (volterraSub X n, volterraSub X (n + 1)) =
      somos5QRTMap α β (volterraSub X (n - 1), volterraSub X n) := by
  ext
  · rfl
  · simp only [somos5QRTMap_snd]
    have hu_prev := isUnit_volterraSub hu (n - 1)
    have hu_curr := isUnit_volterraSub hu n
    have hrec := volterraSub_recurrence hx hu n
    apply (hu_prev.mul hu_curr).mul_right_cancel
    calc volterraSub X (n + 1) * (volterraSub X (n - 1) * volterraSub X n)
        = volterraSub X (n + 1) * volterraSub X n * volterraSub X (n - 1) := by ring
      _ = α * volterraSub X n + β := hrec
      _ = α * volterraSub X n + β * (Ring.inverse (volterraSub X n) * volterraSub X n) := by
            rw [Ring.inverse_mul_cancel _ hu_curr, mul_one]
      _ = (Ring.inverse (volterraSub X (n - 1)) * volterraSub X (n - 1)) *
            (α + β * Ring.inverse (volterraSub X n)) * volterraSub X n := by
            rw [Ring.inverse_mul_cancel _ hu_prev, one_mul]; ring
      _ = Ring.inverse (volterraSub X (n - 1)) * (α + β * Ring.inverse (volterraSub X n)) *
            (volterraSub X (n - 1) * volterraSub X n) := by ring

/-- Pure rational identity rewriting the 5-point invariant `somos5InvariantJ α β X (n - 2)` in
terms of the adjacent Volterra ratios `(volterraSub X (n - 1), volterraSub X n)`. -/
theorem qrtInvariantJ_volterraSub [CommRing R] (α β : R) {X : ℤ → R}
    (hu : ∀ m : ℤ, IsUnit (X m)) (n : ℤ) :
    qrtInvariantJ α β (volterraSub X (n - 1), volterraSub X n) =
      somos5InvariantJ α β X (n - 2) := by
  set W₁ := volterraSub X (n - 1)
  set W₂ := volterraSub X n
  have huW₁ : IsUnit W₁ := isUnit_volterraSub hu (n - 1)
  have huW₂ : IsUnit W₂ := isUnit_volterraSub hu n
  have h5 : IsUnit (fiveProd X (n - 2)) :=
    ((((hu (n - 2)).mul (hu (n - 2 + 1))).mul (hu (n - 2 + 2))).mul
      (hu (n - 2 + 3))).mul (hu (n - 2 + 4))
  have hf5 : fiveProd X (n - 2) =
      X (n - 2) * X (n - 1) * X n * X (n + 1) * X (n + 2) := by
    rw [fiveProd_def, show n - 2 + 1 = n - 1 by ring, show n - 2 + 2 = n by ring,
      show n - 2 + 3 = n + 1 by ring, show n - 2 + 4 = n + 2 by ring]
  have hw1_rel : W₁ * (X n * X (n - 1)) = X (n + 1) * X (n - 2) := by
    dsimp [W₁]
    rw [volterraSub_apply, show n - 1 + 2 = n + 1 by ring, show n - 1 - 1 = n - 2 by ring,
      show n - 1 + 1 = n by ring, mul_assoc,
      Ring.inverse_mul_cancel _ ((hu n).mul (hu (n - 1))), mul_one]
  have hw2_rel : W₂ * (X (n + 1) * X n) = X (n + 2) * X (n - 1) := by
    dsimp [W₂]
    rw [volterraSub_apply, mul_assoc,
      Ring.inverse_mul_cancel _ ((hu (n + 1)).mul (hu n)), mul_one]
  have huX : IsUnit ((X n * X (n - 1)) ^ 2 * (X (n + 1) * X n) ^ 2) :=
    (((hu n).mul (hu (n - 1))).pow 2).mul (((hu (n + 1)).mul (hu n)).pow 2)
  apply (huW₁.mul huW₂ |>.mul h5 |>.mul huX).mul_right_cancel
  have hJ : somos5InvariantJ α β X (n - 2) * fiveProd X (n - 2) =
      invariantJNum α β X (n - 2) := by
    rw [somos5InvariantJ_def, mul_assoc, Ring.inverse_mul_cancel _ h5, mul_one]
  have hiW₁ : Ring.inverse W₁ * (W₁ * W₂) = W₂ := by
    rw [← mul_assoc, Ring.inverse_mul_cancel _ huW₁, one_mul]
  have hiW₂ : Ring.inverse W₂ * (W₁ * W₂) = W₁ := by
    calc Ring.inverse W₂ * (W₁ * W₂) = (Ring.inverse W₂ * W₂) * W₁ := by ring
      _ = W₁ := by rw [Ring.inverse_mul_cancel _ huW₂, one_mul]
  have hiW₁₂ : Ring.inverse (W₁ * W₂) * (W₁ * W₂) = 1 :=
    Ring.inverse_mul_cancel _ (huW₁.mul huW₂)
  have hlhs : qrtInvariantJ α β (W₁, W₂) *
        (W₁ * W₂ * fiveProd X (n - 2) * ((X n * X (n - 1)) ^ 2 * (X (n + 1) * X n) ^ 2)) =
      ((W₁ * (X n * X (n - 1))) ^ 2 * (W₂ * (X (n + 1) * X n)) * (X (n + 1) * X n) +
        (W₁ * (X n * X (n - 1))) * (W₂ * (X (n + 1) * X n)) ^ 2 * (X n * X (n - 1)) +
        α * ((W₂ * (X (n + 1) * X n)) * (X n * X (n - 1)) ^ 2 * (X (n + 1) * X n) +
          (W₁ * (X n * X (n - 1))) * (X n * X (n - 1)) * (X (n + 1) * X n) ^ 2) +
        β * (X n * X (n - 1)) ^ 2 * (X (n + 1) * X n) ^ 2) * fiveProd X (n - 2) := by
    rw [qrtInvariantJ_apply]
    calc (W₁ + W₂ + α * (Ring.inverse W₁ + Ring.inverse W₂) + β * Ring.inverse (W₁ * W₂)) *
            (W₁ * W₂ * fiveProd X (n - 2) * ((X n * X (n - 1)) ^ 2 * (X (n + 1) * X n) ^ 2))
        = (W₁ * (W₁ * W₂) + W₂ * (W₁ * W₂) +
            α * (Ring.inverse W₁ * (W₁ * W₂) + Ring.inverse W₂ * (W₁ * W₂)) +
            β * (Ring.inverse (W₁ * W₂) * (W₁ * W₂))) *
            ((X n * X (n - 1)) ^ 2 * (X (n + 1) * X n) ^ 2) * fiveProd X (n - 2) := by ring
      _ = _ := by rw [hiW₁, hiW₂, hiW₁₂]; ring
  have hrhs : somos5InvariantJ α β X (n - 2) *
        (W₁ * W₂ * fiveProd X (n - 2) * ((X n * X (n - 1)) ^ 2 * (X (n + 1) * X n) ^ 2)) =
      (W₁ * (X n * X (n - 1))) * (W₂ * (X (n + 1) * X n)) *
        (X n * X (n - 1)) * (X (n + 1) * X n) * invariantJNum α β X (n - 2) := by
    calc somos5InvariantJ α β X (n - 2) *
            (W₁ * W₂ * fiveProd X (n - 2) * ((X n * X (n - 1)) ^ 2 * (X (n + 1) * X n) ^ 2))
        = W₁ * W₂ * (somos5InvariantJ α β X (n - 2) * fiveProd X (n - 2)) *
            ((X n * X (n - 1)) ^ 2 * (X (n + 1) * X n) ^ 2) := by ring
      _ = _ := by rw [hJ]; ring
  have hJnum : invariantJNum α β X (n - 2) =
      X (n - 2) ^ 2 * X (n + 1) ^ 2 * X (n + 2) +
        X (n - 2) * X (n - 1) ^ 2 * X (n + 2) ^ 2 +
        α * (X (n - 1) ^ 2 * X n ^ 2 * X (n + 2) +
          X (n - 2) * X n ^ 2 * X (n + 1) ^ 2) +
        β * X (n - 1) * X n ^ 3 * X (n + 1) := by
    rw [invariantJNum_def, show n - 2 + 1 = n - 1 by ring, show n - 2 + 2 = n by ring,
      show n - 2 + 3 = n + 1 by ring, show n - 2 + 4 = n + 2 by ring]
  rw [hlhs, hrhs, hw1_rel, hw2_rel, hf5, hJnum]
  ring

/-- Along any Somos-5 orbit of units, `qrtInvariantJ α β (W_{n-1}, W_n)` equals
`somos5InvariantJ α β X (n - 1)` (and is independent of `n`). -/
theorem qrtInvariantJ_volterraSub_somos5 [CommRing R] {α β : R} {X : ℤ → R}
    (hx : IsSomos5 α β X) (hu : ∀ m : ℤ, IsUnit (X m)) (n : ℤ) :
    qrtInvariantJ α β (volterraSub X (n - 1), volterraSub X n) =
      somos5InvariantJ α β X (n - 1) := by
  rw [qrtInvariantJ_volterraSub α β hu n, somos5InvariantJ_eq hx hu (n - 2) (n - 1)]

/-- The odd (`ε¹`) shadow ratio component `v_n` obtained from expanding
`W_n = X_{n+2} X_{n-1} (X_{n+1} X_n)⁻¹` for `X_m = x_m + ε y_m`. -/
noncomputable def dualShadowV [CommRing R] (x y : ℤ → R) (n : ℤ) : R :=
  x (n - 1) * y (n + 2) * Ring.inverse (x (n + 1) * x n) -
    x (n - 1) * x (n + 2) * y (n + 1) * Ring.inverse (x (n + 1) ^ 2 * x n) -
    x (n - 1) * x (n + 2) * y n * Ring.inverse (x (n + 1) * x n ^ 2) +
    x (n + 2) * y (n - 1) * Ring.inverse (x (n + 1) * x n)

theorem dualShadowV_def [CommRing R] (x y : ℤ → R) (n : ℤ) :
    dualShadowV x y n =
      x (n - 1) * y (n + 2) * Ring.inverse (x (n + 1) * x n) -
        x (n - 1) * x (n + 2) * y (n + 1) * Ring.inverse (x (n + 1) ^ 2 * x n) -
        x (n - 1) * x (n + 2) * y n * Ring.inverse (x (n + 1) * x n ^ 2) +
        x (n + 2) * y (n - 1) * Ring.inverse (x (n + 1) * x n) := by
  rfl

@[simp, grind =]
theorem dualShadowV_apply [CommRing R] (x y : ℤ → R) (n : ℤ) :
    dualShadowV x y n =
      x (n - 1) * y (n + 2) * Ring.inverse (x (n + 1) * x n) -
        x (n - 1) * x (n + 2) * y (n + 1) * Ring.inverse (x (n + 1) ^ 2 * x n) -
        x (n - 1) * x (n + 2) * y n * Ring.inverse (x (n + 1) * x n ^ 2) +
        x (n + 2) * y (n - 1) * Ring.inverse (x (n + 1) * x n) := by
  rfl

private lemma dualNumber_ringInverse_components [CommRing R] (z : DualNumber R)
    (hz : IsUnit z.fst) :
    IsUnit z ∧
      (Ring.inverse z).fst = Ring.inverse z.fst ∧
      (Ring.inverse z).snd = -(Ring.inverse z.fst ^ 2 * z.snd) := by
  have hz_eq : inl z.fst + inr z.snd = z := by ext <;> simp
  have hmul : z * dualUnitInv (Ring.inverse z.fst) z.snd = 1 := by
    have hm := mul_dualUnitInv (y := z.snd) (Ring.mul_inverse_cancel _ hz)
    rwa [hz_eq] at hm
  let u : (DualNumber R)ˣ :=
    ⟨z, dualUnitInv (Ring.inverse z.fst) z.snd, hmul, by rw [mul_comm]; exact hmul⟩
  have hinv : Ring.inverse z = dualUnitInv (Ring.inverse z.fst) z.snd := Ring.inverse_unit u
  exact ⟨⟨u, rfl⟩, by simp [hinv, dualUnitInv_def], by simp [hinv, dualUnitInv_def]⟩

/-- Even and odd components of `volterraSub X` over `DualNumber R`: the even part is
`volterraSub x` and the odd part is `dualShadowV x y`. -/
theorem volterraSub_dualNumber [CommRing R] (X : ℤ → DualNumber R) (n : ℤ)
    (hu₀ : IsUnit (X n).fst) (hu₁ : IsUnit (X (n + 1)).fst) :
    let x := fun m ↦ (X m).fst
    let y := fun m ↦ (X m).snd
    (volterraSub X n).fst = volterraSub x n ∧
      (volterraSub X n).snd = dualShadowV x y n := by
  intro x y
  have hprod_fst : (X (n + 1) * X n).fst = x (n + 1) * x n := rfl
  have hprod_unit : IsUnit (x (n + 1) * x n) := hu₁.mul hu₀
  obtain ⟨_, hinv_fst, hinv_snd⟩ :=
    dualNumber_ringInverse_components (X (n + 1) * X n) (hprod_fst ▸ hprod_unit)
  rw [hprod_fst] at hinv_fst hinv_snd
  refine ⟨?_, ?_⟩
  · rw [volterraSub_apply, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, hinv_fst,
      volterraSub_apply]
  · have hsq : IsUnit ((x (n + 1) * x n) ^ 2) := hprod_unit.pow 2
    apply hsq.mul_right_cancel
    have hi_a : Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n) ^ 2 = x (n + 1) * x n := by
      calc Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n) ^ 2
          = (Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n)) * (x (n + 1) * x n) := by ring
        _ = x (n + 1) * x n := by rw [Ring.inverse_mul_cancel _ hprod_unit, one_mul]
    have hi_sq : Ring.inverse (x (n + 1) * x n) ^ 2 * (x (n + 1) * x n) ^ 2 = 1 := by
      calc Ring.inverse (x (n + 1) * x n) ^ 2 * (x (n + 1) * x n) ^ 2
          = (Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n)) ^ 2 := by ring
        _ = 1 := by rw [Ring.inverse_mul_cancel _ hprod_unit, one_pow]
    have hi_b : Ring.inverse (x (n + 1) ^ 2 * x n) * (x (n + 1) * x n) ^ 2 = x n := by
      have hub : IsUnit (x (n + 1) ^ 2 * x n) := (hu₁.pow 2).mul hu₀
      calc Ring.inverse (x (n + 1) ^ 2 * x n) * (x (n + 1) * x n) ^ 2
          = (Ring.inverse (x (n + 1) ^ 2 * x n) * (x (n + 1) ^ 2 * x n)) * x n := by ring
        _ = x n := by rw [Ring.inverse_mul_cancel _ hub, one_mul]
    have hi_c : Ring.inverse (x (n + 1) * x n ^ 2) * (x (n + 1) * x n) ^ 2 = x (n + 1) := by
      have huc : IsUnit (x (n + 1) * x n ^ 2) := hu₁.mul (hu₀.pow 2)
      calc Ring.inverse (x (n + 1) * x n ^ 2) * (x (n + 1) * x n) ^ 2
          = (Ring.inverse (x (n + 1) * x n ^ 2) * (x (n + 1) * x n ^ 2)) * x (n + 1) := by ring
        _ = x (n + 1) := by rw [Ring.inverse_mul_cancel _ huc, one_mul]
    rw [volterraSub_apply, DualNumber.snd_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_mul,
      hinv_fst, hinv_snd, dualShadowV_apply]
    calc ((x (n + 2) * x (n - 1)) *
            -(Ring.inverse (x (n + 1) * x n) ^ 2 *
              (x (n + 1) * y n + y (n + 1) * x n)) +
          (x (n + 2) * y (n - 1) + y (n + 2) * x (n - 1)) *
            Ring.inverse (x (n + 1) * x n)) * (x (n + 1) * x n) ^ 2
        = -(x (n + 2) * x (n - 1) * (x (n + 1) * y n + y (n + 1) * x n)) *
            (Ring.inverse (x (n + 1) * x n) ^ 2 * (x (n + 1) * x n) ^ 2) +
          (x (n + 2) * y (n - 1) + y (n + 2) * x (n - 1)) *
            (Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n) ^ 2) := by ring
      _ = -(x (n + 2) * x (n - 1) * (x (n + 1) * y n + y (n + 1) * x n)) * 1 +
          (x (n + 2) * y (n - 1) + y (n + 2) * x (n - 1)) * (x (n + 1) * x n) := by
          rw [hi_sq, hi_a]
      _ = x (n - 1) * y (n + 2) * (Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n) ^ 2) -
          x (n - 1) * x (n + 2) * y (n + 1) *
            (Ring.inverse (x (n + 1) ^ 2 * x n) * (x (n + 1) * x n) ^ 2) -
          x (n - 1) * x (n + 2) * y n *
            (Ring.inverse (x (n + 1) * x n ^ 2) * (x (n + 1) * x n) ^ 2) +
          x (n + 2) * y (n - 1) *
            (Ring.inverse (x (n + 1) * x n) * (x (n + 1) * x n) ^ 2) := by
          rw [hi_a, hi_b, hi_c]; ring
      _ = _ := by ring

/-- Linearized second-order QRT recurrence satisfied by the shadow ratios `v_n = dualShadowV x y n`
along any dual Somos-5 solution `X_m = x_m + ε y_m` with unit even entries. -/
theorem dualShadowV_recurrence [CommRing R] {α β : DualNumber R} {X : ℤ → DualNumber R}
    (hX : IsDualSomos5 α β X) (hu : ∀ m : ℤ, IsUnit (X m).fst) (n : ℤ) :
    let x := fun m ↦ (X m).fst
    let y := fun m ↦ (X m).snd
    let w := volterraSub x
    let v := dualShadowV x y
    w (n - 1) * w n * v (n + 1) + w (n - 1) * w (n + 1) * v n + w n * w (n + 1) * v (n - 1) =
      α.fst * v n + α.snd * w n + β.snd := by
  intro x y w v
  have huX : ∀ m : ℤ, IsUnit (X m) := fun m ↦
    (dualNumber_ringInverse_components (X m) (hu m)).1
  have hrec := congrArg TrivSqZeroExt.snd (volterraSub_recurrence hX huX n)
  obtain ⟨hf_m1, hs_m1⟩ := volterraSub_dualNumber X (n - 1) (hu (n - 1))
    (by simpa only [sub_add_cancel] using hu n)
  obtain ⟨hf_0, hs_0⟩ := volterraSub_dualNumber X n (hu n) (hu (n + 1))
  obtain ⟨hf_1, hs_1⟩ := volterraSub_dualNumber X (n + 1) (hu (n + 1))
    (by simpa only [show n + 1 + 1 = n + 2 by ring] using hu (n + 2))
  simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_mul,
    hf_m1, hs_m1, hf_0, hs_0, hf_1, hs_1] at hrec
  dsimp only [w, v]
  linear_combination hrec

/-- The 4D component realization of the dual Somos-5 QRT map `φ_{dual}` in coordinates
`q = ![w₁, w₂, v₁, v₂]`, sending `(w₁, w₂, v₁, v₂) ↦ (w₂, w₃, v₂, v₃)`. -/
noncomputable def dualQRTMap4D [CommRing R] (α₀ β₀ α₁ β₁ : R) (q : Fin 4 → R) : Fin 4 → R :=
  let w₁ := q 0
  let w₂ := q 1
  let v₁ := q 2
  let v₂ := q 3
  let w₃ := Ring.inverse w₁ * Ring.inverse w₂ * (α₀ * w₂ + β₀)
  let v₃ := -Ring.inverse w₂ * w₃ * v₂ - Ring.inverse w₁ * w₃ * v₁ +
    Ring.inverse w₁ * Ring.inverse w₂ * (α₀ * v₂ + α₁ * w₂ + β₁)
  ![w₂, w₃, v₂, v₃]

theorem dualQRTMap4D_def [CommRing R] (α₀ β₀ α₁ β₁ : R) (q : Fin 4 → R) :
    dualQRTMap4D α₀ β₀ α₁ β₁ q =
      ![q 1,
        Ring.inverse (q 0) * Ring.inverse (q 1) * (α₀ * q 1 + β₀),
        q 3,
        -Ring.inverse (q 1) * (Ring.inverse (q 0) * Ring.inverse (q 1) * (α₀ * q 1 + β₀)) * q 3 -
          Ring.inverse (q 0) * (Ring.inverse (q 0) * Ring.inverse (q 1) * (α₀ * q 1 + β₀)) * q 2 +
          Ring.inverse (q 0) * Ring.inverse (q 1) * (α₀ * q 3 + α₁ * q 1 + β₁)] := by
  rfl

@[simp, grind =]
theorem dualQRTMap4D_apply_zero [CommRing R] (α₀ β₀ α₁ β₁ : R) (q : Fin 4 → R) :
    dualQRTMap4D α₀ β₀ α₁ β₁ q 0 = q 1 := by
  rfl

@[simp, grind =]
theorem dualQRTMap4D_apply_one [CommRing R] (α₀ β₀ α₁ β₁ : R) (q : Fin 4 → R) :
    dualQRTMap4D α₀ β₀ α₁ β₁ q 1 =
      Ring.inverse (q 0) * Ring.inverse (q 1) * (α₀ * q 1 + β₀) := by
  rfl

@[simp, grind =]
theorem dualQRTMap4D_apply_two [CommRing R] (α₀ β₀ α₁ β₁ : R) (q : Fin 4 → R) :
    dualQRTMap4D α₀ β₀ α₁ β₁ q 2 = q 3 := by
  rfl

@[simp, grind =]
theorem dualQRTMap4D_apply_three [CommRing R] (α₀ β₀ α₁ β₁ : R) (q : Fin 4 → R) :
    dualQRTMap4D α₀ β₀ α₁ β₁ q 3 =
      -Ring.inverse (q 1) * (Ring.inverse (q 0) * Ring.inverse (q 1) * (α₀ * q 1 + β₀)) * q 3 -
        Ring.inverse (q 0) * (Ring.inverse (q 0) * Ring.inverse (q 1) * (α₀ * q 1 + β₀)) * q 2 +
        Ring.inverse (q 0) * Ring.inverse (q 1) * (α₀ * q 3 + α₁ * q 1 + β₁) := by
  rfl

/-- Exact 1-to-1 correspondence between `somos5QRTMap` over `DualNumber R` and `dualQRTMap4D`
under `(w₁ + ε v₁, w₂ + ε v₂)` whenever `w₁, w₂` are units. -/
theorem somos5QRTMap_dualNumber_eq_dualQRTMap4D [CommRing R] (α₀ β₀ α₁ β₁ : R)
    (q : Fin 4 → R) (hu₀ : IsUnit (q 0)) (hu₁ : IsUnit (q 1)) :
    let q' := dualQRTMap4D α₀ β₀ α₁ β₁ q
    somos5QRTMap (inl α₀ + inr α₁ : DualNumber R) (inl β₀ + inr β₁)
        (inl (q 0) + inr (q 2), inl (q 1) + inr (q 3)) =
      (inl (q' 0) + inr (q' 2), inl (q' 1) + inr (q' 3)) := by
  intro q'
  obtain ⟨_, hi1_fst, hi1_snd⟩ :=
    dualNumber_ringInverse_components (inl (q 0) + inr (q 2)) (by simpa using hu₀)
  obtain ⟨_, hi2_fst, hi2_snd⟩ :=
    dualNumber_ringInverse_components (inl (q 1) + inr (q 3)) (by simpa using hu₁)
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
    add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    at hi1_fst hi1_snd hi2_fst hi2_snd
  ext
  · simp [q']
  · simp [q']
  · simp only [somos5QRTMap_snd, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, hi1_fst, hi2_fst, q',
      dualQRTMap4D_apply_one]
    calc Ring.inverse (q 0) * (α₀ + β₀ * Ring.inverse (q 1))
        = Ring.inverse (q 0) * (α₀ * (q 1 * Ring.inverse (q 1)) + β₀ * Ring.inverse (q 1)) := by
            rw [Ring.mul_inverse_cancel _ hu₁, mul_one]
      _ = Ring.inverse (q 0) * Ring.inverse (q 1) * (α₀ * q 1 + β₀) := by ring
  · simp only [somos5QRTMap_snd, DualNumber.snd_mul, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add,
      hi1_fst, hi1_snd, hi2_fst, hi2_snd, q', dualQRTMap4D_apply_three]
    have hcan : q 1 * Ring.inverse (q 1) = 1 := Ring.mul_inverse_cancel _ hu₁
    calc Ring.inverse (q 0) * (α₁ + (β₀ * -(Ring.inverse (q 1) ^ 2 * q 3) +
            β₁ * Ring.inverse (q 1))) +
          -(Ring.inverse (q 0) ^ 2 * q 2) * (α₀ + β₀ * Ring.inverse (q 1))
        = Ring.inverse (q 0) * (α₁ * (q 1 * Ring.inverse (q 1)) +
            (β₀ * -(Ring.inverse (q 1) ^ 2 * q 3) + β₁ * Ring.inverse (q 1))) +
          -(Ring.inverse (q 0) ^ 2 * q 2) *
            (α₀ * (q 1 * Ring.inverse (q 1)) + β₀ * Ring.inverse (q 1)) +
          Ring.inverse (q 0) * Ring.inverse (q 1) * α₀ * q 3 *
            (1 - q 1 * Ring.inverse (q 1)) := by
          rw [hcan, mul_one, mul_one, sub_self, mul_zero, add_zero]
      _ = _ := by ring

end DualQRTMap

/-! ### 2. Noncommutative Duzhin–Kontsevich ODE symmetry -/

section DuzhinKontsevich

variable {A : Type*} [Ring A]

/-- The noncommutative Duzhin–Kontsevich discrete map
`(W₁, W₂) ↦ (W₁ W₂ W₁⁻¹, (1 + W₂⁻¹) W₁⁻¹)` on pairs of units in any (not necessarily commutative)
associative ring `A`. -/
def duzhinKontsevichMap (W₁ W₂ : Aˣ) : A × A :=
  ((W₁ : A) * (W₂ : A) * ↑W₁⁻¹, (1 + (↑W₂⁻¹ : A)) * ↑W₁⁻¹)

theorem duzhinKontsevichMap_def (W₁ W₂ : Aˣ) :
    duzhinKontsevichMap W₁ W₂ = ((W₁ : A) * (W₂ : A) * ↑W₁⁻¹, (1 + (↑W₂⁻¹ : A)) * ↑W₁⁻¹) := by
  rfl

@[simp, grind =]
theorem duzhinKontsevichMap_fst (W₁ W₂ : Aˣ) :
    (duzhinKontsevichMap W₁ W₂).1 = (W₁ : A) * (W₂ : A) * ↑W₁⁻¹ := by
  rfl

@[simp, grind =]
theorem duzhinKontsevichMap_snd (W₁ W₂ : Aˣ) :
    (duzhinKontsevichMap W₁ W₂).2 = (1 + (↑W₂⁻¹ : A)) * ↑W₁⁻¹ := by
  rfl

/-- The noncommutative Duzhin–Kontsevich ODE vector field
`(W₁ W₂ - W₁ W₂⁻¹ - W₂⁻¹, -W₂ W₁ + W₂ W₁⁻¹ + W₁⁻¹)` on pairs of units in any associative ring `A`.
-/
def duzhinKontsevichFlow (W₁ W₂ : Aˣ) : A × A :=
  ((W₁ : A) * (W₂ : A) - (W₁ : A) * ↑W₂⁻¹ - ↑W₂⁻¹,
   -(W₂ : A) * (W₁ : A) + (W₂ : A) * ↑W₁⁻¹ + ↑W₁⁻¹)

theorem duzhinKontsevichFlow_def (W₁ W₂ : Aˣ) :
    duzhinKontsevichFlow W₁ W₂ =
      ((W₁ : A) * (W₂ : A) - (W₁ : A) * ↑W₂⁻¹ - ↑W₂⁻¹,
       -(W₂ : A) * (W₁ : A) + (W₂ : A) * ↑W₁⁻¹ + ↑W₁⁻¹) := by
  rfl

@[simp, grind =]
theorem duzhinKontsevichFlow_fst (W₁ W₂ : Aˣ) :
    (duzhinKontsevichFlow W₁ W₂).1 = (W₁ : A) * (W₂ : A) - (W₁ : A) * ↑W₂⁻¹ - ↑W₂⁻¹ := by
  rfl

@[simp, grind =]
theorem duzhinKontsevichFlow_snd (W₁ W₂ : Aˣ) :
    (duzhinKontsevichFlow W₁ W₂).2 = -(W₂ : A) * (W₁ : A) + (W₂ : A) * ↑W₁⁻¹ + ↑W₁⁻¹ := by
  rfl

private lemma leibniz_unit_inv {D : A → A}
    (hmul : ∀ a b : A, D (a * b) = D a * b + a * D b)
    (U : Aˣ) :
    D (↑U⁻¹ : A) = -(↑U⁻¹ : A) * D (U : A) * (↑U⁻¹ : A) := by
  have h1 : D 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, mul_one, one_mul] at h
    exact add_left_cancel (by rw [← h, add_zero])
  have hprod : D ((U : A) * (↑U⁻¹ : A)) = 0 := by rw [Units.mul_inv, h1]
  rw [hmul] at hprod
  have hsub : (U : A) * D (↑U⁻¹ : A) = -D (U : A) * (↑U⁻¹ : A) := by
    calc (U : A) * D (↑U⁻¹ : A)
        = (D (U : A) * (↑U⁻¹ : A) + (U : A) * D (↑U⁻¹ : A)) - D (U : A) * (↑U⁻¹ : A) := by abel
      _ = 0 - D (U : A) * (↑U⁻¹ : A) := by rw [hprod]
      _ = -D (U : A) * (↑U⁻¹ : A) := by simp
  calc D (↑U⁻¹ : A)
      = (↑U⁻¹ : A) * ((U : A) * D (↑U⁻¹ : A)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑U⁻¹ : A) * (-D (U : A) * (↑U⁻¹ : A)) := by rw [hsub]
    _ = -(↑U⁻¹ : A) * D (U : A) * (↑U⁻¹ : A) := by noncomm_ring

/-- Noncommutative Duzhin–Kontsevich discrete ODE symmetry over any associative ring `A`: for any
additive Leibniz map `D : A → A` (covering noncommutative derivations as well as time
differentiation on matrix- or operator-valued curves), if `(W₁, W₂)` satisfies the
Duzhin–Kontsevich ODE and `1 + W₂⁻¹` is a unit `U`, then the transformed unit pair
`(U₁, U₂) = (W₁ W₂ W₁⁻¹, U W₁⁻¹)` satisfies the exact same ODE. -/
theorem duzhinKontsevich_leibniz {D : A → A}
    (hadd : ∀ a b : A, D (a + b) = D a + D b)
    (hmul : ∀ a b : A, D (a * b) = D a * b + a * D b)
    (W₁ W₂ U : Aˣ) (hU : (U : A) = 1 + ↑W₂⁻¹)
    (hW₁ : D (W₁ : A) = (duzhinKontsevichFlow W₁ W₂).1)
    (hW₂ : D (W₂ : A) = (duzhinKontsevichFlow W₁ W₂).2) :
    let U₁ : Aˣ := W₁ * W₂ * W₁⁻¹
    let U₂ : Aˣ := U * W₁⁻¹
    D (U₁ : A) = (duzhinKontsevichFlow U₁ U₂).1 ∧
      D (U₂ : A) = (duzhinKontsevichFlow U₁ U₂).2 := by
  intro U₁ U₂
  have h1 : D 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, mul_one, one_mul] at h
    exact add_left_cancel (by rw [← h, add_zero])
  have hDW₁_inv : D (↑W₁⁻¹ : A) = -(↑W₁⁻¹ : A) * D (W₁ : A) * (↑W₁⁻¹ : A) :=
    leibniz_unit_inv hmul W₁
  have hDW₂_inv : D (↑W₂⁻¹ : A) = -(↑W₂⁻¹ : A) * D (W₂ : A) * (↑W₂⁻¹ : A) :=
    leibniz_unit_inv hmul W₂
  have hDU : D (U : A) = D (↑W₂⁻¹ : A) := by rw [hU, hadd, h1, zero_add]
  have hU₁_val : (U₁ : A) = (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) := rfl
  have hU₂_val : (U₂ : A) = (U : A) * (↑W₁⁻¹ : A) := rfl
  have hU₁_inv : (↑U₁⁻¹ : A) = (W₁ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) := by
    dsimp [U₁]
    rw [mul_inv_rev, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, mul_assoc]
  have hU₂_inv : (↑U₂⁻¹ : A) = (W₁ : A) * (↑U⁻¹ : A) := by
    dsimp [U₂]
    rw [mul_inv_rev, inv_inv, Units.val_mul]
  have hW₂_add_one : (W₂ : A) + 1 = (W₂ : A) * (U : A) := by
    rw [hU, mul_add, mul_one, Units.mul_inv]
  have hW₂U_inv : ((W₂ : A) + 1) * (↑U⁻¹ : A) = (W₂ : A) := by
    rw [hW₂_add_one, mul_assoc, Units.mul_inv, mul_one]
  rw [duzhinKontsevichFlow_fst] at hW₁
  rw [duzhinKontsevichFlow_snd] at hW₂
  refine ⟨?_, ?_⟩
  · rw [hU₁_val, hmul, hmul, hDW₁_inv, hW₁, hW₂, duzhinKontsevichFlow_fst,
      hU₁_val, hU₂_val, hU₂_inv, hU]
    have hrhs1 :
        (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * ((1 + (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A)) -
          (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * ((W₁ : A) * (↑U⁻¹ : A)) -
          (W₁ : A) * (↑U⁻¹ : A) =
        (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * ((1 + (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A)) -
          (W₁ : A) * (W₂ : A) := by
      have hmid :
          (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * ((W₁ : A) * (↑U⁻¹ : A)) +
            (W₁ : A) * (↑U⁻¹ : A) = (W₁ : A) * (W₂ : A) := by
        calc (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * ((W₁ : A) * (↑U⁻¹ : A)) +
                (W₁ : A) * (↑U⁻¹ : A)
            = ((W₁ : A) * (W₂ : A) * ((↑W₁⁻¹ : A) * (W₁ : A)) + (W₁ : A)) * (↑U⁻¹ : A) := by
                noncomm_ring
          _ = (W₁ : A) * (((W₂ : A) + 1) * (↑U⁻¹ : A)) := by
                rw [Units.inv_mul]; noncomm_ring
          _ = (W₁ : A) * (W₂ : A) := by rw [hW₂U_inv]
      calc (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * ((1 + (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A)) -
              (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * ((W₁ : A) * (↑U⁻¹ : A)) -
              (W₁ : A) * (↑U⁻¹ : A)
          = (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * ((1 + (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A)) -
              ((W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * ((W₁ : A) * (↑U⁻¹ : A)) +
                (W₁ : A) * (↑U⁻¹ : A)) := by abel
        _ = _ := by rw [hmid]
    rw [hrhs1]
    have h11 : (W₁ : A) * (↑W₁⁻¹ : A) = 1 := Units.mul_inv W₁
    have h11' : (↑W₁⁻¹ : A) * (W₁ : A) = 1 := Units.inv_mul W₁
    have h22 : (W₂ : A) * (↑W₂⁻¹ : A) = 1 := Units.mul_inv W₂
    have h22' : (↑W₂⁻¹ : A) * (W₂ : A) = 1 := Units.inv_mul W₂
    calc (((W₁ : A) * (W₂ : A) - (W₁ : A) * (↑W₂⁻¹ : A) - (↑W₂⁻¹ : A)) * (W₂ : A) +
            (W₁ : A) * (-(W₂ : A) * (W₁ : A) + (W₂ : A) * (↑W₁⁻¹ : A) + (↑W₁⁻¹ : A))) *
            (↑W₁⁻¹ : A) +
          (W₁ : A) * (W₂ : A) * (-(↑W₁⁻¹ : A) *
            ((W₁ : A) * (W₂ : A) - (W₁ : A) * (↑W₂⁻¹ : A) - (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A))
        = (W₁ : A) * (W₂ : A) * (W₂ : A) * (↑W₁⁻¹ : A) -
            (W₁ : A) * ((↑W₂⁻¹ : A) * (W₂ : A)) * (↑W₁⁻¹ : A) -
            ((↑W₂⁻¹ : A) * (W₂ : A)) * (↑W₁⁻¹ : A) -
            (W₁ : A) * (W₂ : A) * ((W₁ : A) * (↑W₁⁻¹ : A)) +
            (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * (↑W₁⁻¹ : A) +
            ((W₁ : A) * (↑W₁⁻¹ : A)) * (↑W₁⁻¹ : A) -
            (W₁ : A) * (W₂ : A) * ((↑W₁⁻¹ : A) * (W₁ : A)) * (W₂ : A) * (↑W₁⁻¹ : A) +
            (W₁ : A) * (W₂ : A) * ((↑W₁⁻¹ : A) * (W₁ : A)) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) +
            (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) := by noncomm_ring
      _ = (W₁ : A) * (W₂ : A) * (W₂ : A) * (↑W₁⁻¹ : A) -
            (W₁ : A) * 1 * (↑W₁⁻¹ : A) - 1 * (↑W₁⁻¹ : A) -
            (W₁ : A) * (W₂ : A) * 1 +
            (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * (↑W₁⁻¹ : A) +
            1 * (↑W₁⁻¹ : A) -
            (W₁ : A) * (W₂ : A) * 1 * (W₂ : A) * (↑W₁⁻¹ : A) +
            (W₁ : A) * (W₂ : A) * 1 * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) +
            (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) := by
            rw [h22', h11, h11']
      _ = (W₁ : A) * ((W₂ : A) * (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A) -
            (W₁ : A) * (↑W₁⁻¹ : A) -
            (W₁ : A) * (W₂ : A) +
            (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * (↑W₁⁻¹ : A) +
            (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) := by noncomm_ring
      _ = (W₁ : A) * 1 * (↑W₁⁻¹ : A) -
            (W₁ : A) * (↑W₁⁻¹ : A) -
            (W₁ : A) * (W₂ : A) +
            (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * (↑W₁⁻¹ : A) +
            (W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) := by rw [h22]
      _ = _ := by noncomm_ring
  · rw [hU₂_val, hmul, hDU, hDW₂_inv, hDW₁_inv, hW₁, hW₂, duzhinKontsevichFlow_snd,
      hU₁_val, hU₂_val, hU₁_inv, hU]
    have h11' : (↑W₁⁻¹ : A) * (W₁ : A) = 1 := Units.inv_mul W₁
    have h22' : (↑W₂⁻¹ : A) * (W₂ : A) = 1 := Units.inv_mul W₂
    have hlhs :
        (-(↑W₂⁻¹ : A) * (-(W₂ : A) * (W₁ : A) + (W₂ : A) * (↑W₁⁻¹ : A) + (↑W₁⁻¹ : A)) *
            (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A) +
          (1 + (↑W₂⁻¹ : A)) * (-(↑W₁⁻¹ : A) *
            ((W₁ : A) * (W₂ : A) - (W₁ : A) * (↑W₂⁻¹ : A) - (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A)) =
        (W₁ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) -
          (W₂ : A) * (↑W₁⁻¹ : A) +
          (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) -
          (↑W₂⁻¹ : A) * (W₂ : A) * (↑W₁⁻¹ : A) +
          (↑W₂⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) := by
      calc (-(↑W₂⁻¹ : A) * (-(W₂ : A) * (W₁ : A) + (W₂ : A) * (↑W₁⁻¹ : A) + (↑W₁⁻¹ : A)) *
              (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A) +
            (1 + (↑W₂⁻¹ : A)) * (-(↑W₁⁻¹ : A) *
              ((W₁ : A) * (W₂ : A) - (W₁ : A) * (↑W₂⁻¹ : A) - (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A))
          = ((↑W₂⁻¹ : A) * (W₂ : A)) * ((W₁ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A)) -
              ((↑W₂⁻¹ : A) * (W₂ : A)) * ((↑W₁⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A)) -
              (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) -
              ((↑W₁⁻¹ : A) * (W₁ : A)) * (W₂ : A) * (↑W₁⁻¹ : A) +
              ((↑W₁⁻¹ : A) * (W₁ : A)) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) +
              (↑W₁⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) -
              (↑W₂⁻¹ : A) * ((↑W₁⁻¹ : A) * (W₁ : A)) * (W₂ : A) * (↑W₁⁻¹ : A) +
              (↑W₂⁻¹ : A) * ((↑W₁⁻¹ : A) * (W₁ : A)) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) +
              (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) := by noncomm_ring
        _ = 1 * ((W₁ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A)) -
              1 * ((↑W₁⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A)) -
              (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) -
              1 * (W₂ : A) * (↑W₁⁻¹ : A) +
              1 * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) +
              (↑W₁⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) -
              (↑W₂⁻¹ : A) * 1 * (W₂ : A) * (↑W₁⁻¹ : A) +
              (↑W₂⁻¹ : A) * 1 * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) +
              (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) := by rw [h22', h11']
        _ = _ := by noncomm_ring
    have hrhs :
        -((1 + (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A)) * ((W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A)) +
          (1 + (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A) * ((W₁ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A)) +
          ((W₁ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A)) =
        (W₁ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) -
          (W₂ : A) * (↑W₁⁻¹ : A) +
          (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) -
          (↑W₂⁻¹ : A) * (W₂ : A) * (↑W₁⁻¹ : A) +
          (↑W₂⁻¹ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) := by
      calc -((1 + (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A)) * ((W₁ : A) * (W₂ : A) * (↑W₁⁻¹ : A)) +
            (1 + (↑W₂⁻¹ : A)) * (↑W₁⁻¹ : A) * ((W₁ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A)) +
            ((W₁ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A))
          = -((↑W₁⁻¹ : A) * (W₁ : A)) * (W₂ : A) * (↑W₁⁻¹ : A) -
              (↑W₂⁻¹ : A) * ((↑W₁⁻¹ : A) * (W₁ : A)) * (W₂ : A) * (↑W₁⁻¹ : A) +
              ((↑W₁⁻¹ : A) * (W₁ : A)) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) +
              (↑W₂⁻¹ : A) * ((↑W₁⁻¹ : A) * (W₁ : A)) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) +
              (W₁ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) := by noncomm_ring
        _ = -1 * (W₂ : A) * (↑W₁⁻¹ : A) -
              (↑W₂⁻¹ : A) * 1 * (W₂ : A) * (↑W₁⁻¹ : A) +
              1 * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) +
              (↑W₂⁻¹ : A) * 1 * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) +
              (W₁ : A) * (↑W₂⁻¹ : A) * (↑W₁⁻¹ : A) := by rw [h11']
        _ = _ := by noncomm_ring
    rw [hlhs, hrhs]

/-- Specialization of `duzhinKontsevich_leibniz` to any inner derivation `x ↦ c * x - x * c` on
a noncommutative ring `A`. -/
theorem duzhinKontsevich_inner_derivation_symmetry (c : A) (W₁ W₂ U : Aˣ)
    (hU : (U : A) = 1 + ↑W₂⁻¹)
    (hW₁ : c * (W₁ : A) - (W₁ : A) * c = (duzhinKontsevichFlow W₁ W₂).1)
    (hW₂ : c * (W₂ : A) - (W₂ : A) * c = (duzhinKontsevichFlow W₁ W₂).2) :
    let U₁ : Aˣ := W₁ * W₂ * W₁⁻¹
    let U₂ : Aˣ := U * W₁⁻¹
    c * (U₁ : A) - (U₁ : A) * c = (duzhinKontsevichFlow U₁ U₂).1 ∧
      c * (U₂ : A) - (U₂ : A) * c = (duzhinKontsevichFlow U₁ U₂).2 :=
  duzhinKontsevich_leibniz (D := fun x : A ↦ c * x - x * c)
    (fun a b ↦ by noncomm_ring) (fun a b ↦ by noncomm_ring)
    W₁ W₂ U hU hW₁ hW₂

/-- Concrete noncommutative non-vacuity witness in `Matrix (Fin 2) (Fin 2) ℚ` showing that the
hypotheses `(W₁, W₂, U)` of the noncommutative Duzhin–Kontsevich symmetry are inhabited on
genuinely non-commuting matrices (`W₁ * W₂ ≠ W₂ * W₁`) with non-zero flow. -/
theorem duzhinKontsevich_noncomm_witness :
    ∃ W₁ W₂ U : (Matrix (Fin 2) (Fin 2) ℚ)ˣ,
      (U : Matrix (Fin 2) (Fin 2) ℚ) = 1 + ↑W₂⁻¹ ∧
      (W₁ : Matrix (Fin 2) (Fin 2) ℚ) * (W₂ : Matrix (Fin 2) (Fin 2) ℚ) ≠
        (W₂ : Matrix (Fin 2) (Fin 2) ℚ) * (W₁ : Matrix (Fin 2) (Fin 2) ℚ) ∧
      duzhinKontsevichFlow W₁ W₂ ≠ (0, 0) := by
  let M₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 1 else 0
  let M₁_inv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 1 then 1 else 0
  let M₂ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0
  let M₂_inv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 1 else 0
  let MU : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 2 else 0
  let MU_inv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / 2 else if i = 1 ∧ j = 0 then 1 / 4
    else if i = 1 ∧ j = 1 then 1 / 2 else 0
  have h1a : M₁ * M₁_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, M₁_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have h1b : M₁_inv * M₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, M₁_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have h2a : M₂ * M₂_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, M₂_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have h2b : M₂_inv * M₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, M₂_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hua : MU * MU_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [MU, MU_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hub : MU_inv * MU = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [MU, MU_inv, Matrix.mul_apply, Fin.sum_univ_two]
  let W₁ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ := ⟨M₁, M₁_inv, h1a, h1b⟩
  let W₂ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ := ⟨M₂, M₂_inv, h2a, h2b⟩
  let U : (Matrix (Fin 2) (Fin 2) ℚ)ˣ := ⟨MU, MU_inv, hua, hub⟩
  refine ⟨W₁, W₂, U, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W₂, U, MU, M₂_inv]
  · intro hcomm
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) hcomm
    simp [W₁, W₂, M₁, M₂, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · intro hflow
    have h00 := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ ↦ p.1 0 0)
      hflow
    simp [duzhinKontsevichFlow_fst, W₁, W₂, M₁, M₂, M₂_inv, Matrix.mul_apply, Fin.sum_univ_two]
      at h00

end DuzhinKontsevich

end Papers.arxiv_2409_00406

end
