module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo José Vega Esparza, "Fibonacci
   sequence and Pythagorean triples in the composition of functions for integer solutions from
   certain operator", arXiv:2405.21039 (v1), https://arxiv.org/abs/2405.21039v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.PythagoreanTriples

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Quadratic Equations from Pythagorean Triples and Primitive Scaling

This module formalizes the quadratic equations constructed from Pythagorean triples, their integer
roots, symmetry under negation of the leading leg, derivative and definite-integral formulas
between roots, primitive Pythagorean triples, and scaling properties.

## Main declarations

- `Papers.arxiv_2405_21039.pythagoreanQuadInt`: integer quadratic polynomial
  `a * x ^ 2 + 2 * a * ψ * x + a ^ 3`.
- `Papers.arxiv_2405_21039.pythagoreanQuadPoly`: real quadratic function
  `x ↦ (a : ℝ) * x ^ 2 + 2 * (a : ℝ) * (ψ : ℝ) * x + (a : ℝ) ^ 3`.
- `Papers.arxiv_2405_21039.pythagoreanQuadSymPoly`: reflected real quadratic function
  `x ↦ -(a : ℝ) * x ^ 2 + 2 * (a : ℝ) * (ψ : ℝ) * x - (a : ℝ) ^ 3`.
- `Papers.arxiv_2405_21039.IsPrimitivePythagoreanTriple`: predicate stating that a Pythagorean
  triple `(a, b, c)` has coprime components `Int.gcd a (Int.gcd b c) = 1`.
- `Papers.arxiv_2405_21039.pythagoreanQuadPoly_eq_zero_iff`: complete characterization of the
  real roots of `pythagoreanQuadPoly a ψ` as `-ψ + d` and `-ψ - d` when `a ^ 2 + d ^ 2 = ψ ^ 2`
  and `a ≠ 0`.
- `Papers.arxiv_2405_21039.pythagoreanQuadPoly_integral_roots`: exact root-to-root integral
  `∫ x in (-ψ - d)..(-ψ + d), pythagoreanQuadPoly a ψ x = -(4 / 3 : ℝ) * a * d ^ 3`.
- `Papers.arxiv_2405_21039.isPrimitivePythagoreanTriple_scale_iff`: characterization of when a
  scaled triple `(k * a, k * b, k * c)` is primitive.

## Source correspondence

- `main.tex` (`arXiv:2405.21039v1`), Section 1 (Formulas (1)–(2)),
  Section 3 (Definition 1, scaling theorem, and Formula 1.1).

## Formalization Notes

- In the scaling theorem, scaling a primitive Pythagorean triple by `k = ±1` preserves
  primitivity (`isPrimitivePythagoreanTriple_scale_iff`); non-primitivity holds whenever `k ≠ ±1`.
-/

public section

namespace Papers.arxiv_2405_21039

open intervalIntegral

/-- Integer quadratic polynomial `a * x ^ 2 + 2 * a * ψ * x + a ^ 3` associated with a leg `a`
and hypotenuse `ψ` of a Pythagorean triple. -/
@[expose] def pythagoreanQuadInt (a ψ x : ℤ) : ℤ :=
  a * x ^ 2 + 2 * a * ψ * x + a ^ 3

/-- Definitional unfolding lemma for `pythagoreanQuadInt`. -/
theorem pythagoreanQuadInt_def (a ψ x : ℤ) :
    pythagoreanQuadInt a ψ x = a * x ^ 2 + 2 * a * ψ * x + a ^ 3 :=
  rfl

/-- Evaluation simp lemma for `pythagoreanQuadInt`. -/
@[simp]
theorem pythagoreanQuadInt_apply (a ψ x : ℤ) :
    pythagoreanQuadInt a ψ x = a * x ^ 2 + 2 * a * ψ * x + a ^ 3 :=
  rfl

/-- Real quadratic function `x ↦ (a : ℝ) * x ^ 2 + 2 * (a : ℝ) * (ψ : ℝ) * x + (a : ℝ) ^ 3`
associated with a leg `a` and hypotenuse `ψ` of a Pythagorean triple. -/
@[expose] def pythagoreanQuadPoly (a ψ : ℤ) (x : ℝ) : ℝ :=
  (a : ℝ) * x ^ 2 + 2 * (a : ℝ) * (ψ : ℝ) * x + (a : ℝ) ^ 3

/-- Definitional unfolding lemma for `pythagoreanQuadPoly`. -/
theorem pythagoreanQuadPoly_def (a ψ : ℤ) (x : ℝ) :
    pythagoreanQuadPoly a ψ x =
      (a : ℝ) * x ^ 2 + 2 * (a : ℝ) * (ψ : ℝ) * x + (a : ℝ) ^ 3 :=
  rfl

/-- Evaluation simp lemma for `pythagoreanQuadPoly`. -/
@[simp]
theorem pythagoreanQuadPoly_apply (a ψ : ℤ) (x : ℝ) :
    pythagoreanQuadPoly a ψ x =
      (a : ℝ) * x ^ 2 + 2 * (a : ℝ) * (ψ : ℝ) * x + (a : ℝ) ^ 3 :=
  rfl

/-- Compatibility between `pythagoreanQuadPoly` on integer inputs and `pythagoreanQuadInt`. -/
@[simp]
theorem pythagoreanQuadPoly_intCast (a ψ x : ℤ) :
    pythagoreanQuadPoly a ψ (x : ℝ) = (pythagoreanQuadInt a ψ x : ℝ) := by
  simp only [pythagoreanQuadPoly_apply, pythagoreanQuadInt_apply, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat]

/-- Reflected real quadratic function
`x ↦ -(a : ℝ) * x ^ 2 + 2 * (a : ℝ) * (ψ : ℝ) * x - (a : ℝ) ^ 3` obtained by negating the leading
leg and constant term while keeping the middle coefficient positive. -/
@[expose] def pythagoreanQuadSymPoly (a ψ : ℤ) (x : ℝ) : ℝ :=
  -(a : ℝ) * x ^ 2 + 2 * (a : ℝ) * (ψ : ℝ) * x - (a : ℝ) ^ 3

/-- Definitional unfolding lemma for `pythagoreanQuadSymPoly`. -/
theorem pythagoreanQuadSymPoly_def (a ψ : ℤ) (x : ℝ) :
    pythagoreanQuadSymPoly a ψ x =
      -(a : ℝ) * x ^ 2 + 2 * (a : ℝ) * (ψ : ℝ) * x - (a : ℝ) ^ 3 :=
  rfl

/-- Evaluation simp lemma for `pythagoreanQuadSymPoly`. -/
@[simp]
theorem pythagoreanQuadSymPoly_apply (a ψ : ℤ) (x : ℝ) :
    pythagoreanQuadSymPoly a ψ x =
      -(a : ℝ) * x ^ 2 + 2 * (a : ℝ) * (ψ : ℝ) * x - (a : ℝ) ^ 3 :=
  rfl

/-- Reflection identity relating `pythagoreanQuadSymPoly` at `x` to `pythagoreanQuadPoly` at
`-x`. -/
theorem pythagoreanQuadSymPoly_eq_neg_eval_neg (a ψ : ℤ) (x : ℝ) :
    pythagoreanQuadSymPoly a ψ x = -pythagoreanQuadPoly a ψ (-x) := by
  simp only [pythagoreanQuadSymPoly_apply, pythagoreanQuadPoly_apply]
  ring

/-- A Pythagorean triple `(a, b, c)` is primitive if its components are mutually coprime,
`Int.gcd a (Int.gcd b c) = 1`. -/
@[expose] def IsPrimitivePythagoreanTriple (a b c : ℤ) : Prop :=
  PythagoreanTriple a b c ∧ Int.gcd a (Int.gcd b c) = 1

/-- Definitional characterization of `IsPrimitivePythagoreanTriple`. -/
@[simp]
theorem isPrimitivePythagoreanTriple_iff (a b c : ℤ) :
    IsPrimitivePythagoreanTriple a b c ↔
      PythagoreanTriple a b c ∧ Int.gcd a (Int.gcd b c) = 1 :=
  Iff.rfl

/-- Equivalence between mutual coprimality of `(a, b, c)` and coprimality of the two legs
`Int.gcd a b = 1` for a Pythagorean triple. -/
theorem isPrimitivePythagoreanTriple_iff_gcd_left_eq_one {a b c : ℤ} :
    IsPrimitivePythagoreanTriple a b c ↔ PythagoreanTriple a b c ∧ Int.gcd a b = 1 := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · have hdvd_c : ((Int.gcd a b : ℕ) : ℤ) ∣ c := h.1.gcd_dvd
    have hdvd : Int.gcd a b ∣ Int.gcd a (Int.gcd b c) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Int.ofNat_dvd_left.mp hdvd_c))
    rw [h.2] at hdvd
    exact Nat.dvd_one.mp hdvd
  · have hbc : Int.gcd b c = 1 := h.1.coprime_of_coprime h.2
    rw [hbc]
    simp

/-- Swapping the two legs preserves primitivity of a Pythagorean triple. -/
theorem isPrimitivePythagoreanTriple_symm {a b c : ℤ} (h : IsPrimitivePythagoreanTriple a b c) :
    IsPrimitivePythagoreanTriple b a c := by
  rw [isPrimitivePythagoreanTriple_iff_gcd_left_eq_one] at h ⊢
  exact ⟨h.1.symm, by rw [Int.gcd_comm]; exact h.2⟩

/-- First integer root `-ψ + d` of `pythagoreanQuadInt a ψ` when `(a, d, ψ)` is a Pythagorean
triple. -/
theorem pythagoreanQuadInt_eval_neg_add {a d ψ : ℤ} (h : PythagoreanTriple a d ψ) :
    pythagoreanQuadInt a ψ (-ψ + d) = 0 := by
  have heq : a ^ 2 + d ^ 2 = ψ ^ 2 := by
    have h0 := h.eq
    linear_combination h0
  simp only [pythagoreanQuadInt_apply]
  linear_combination a * heq

/-- Second integer root `-ψ - d` of `pythagoreanQuadInt a ψ` when `(a, d, ψ)` is a Pythagorean
triple. -/
theorem pythagoreanQuadInt_eval_neg_sub {a d ψ : ℤ} (h : PythagoreanTriple a d ψ) :
    pythagoreanQuadInt a ψ (-ψ - d) = 0 := by
  have heq : a ^ 2 + d ^ 2 = ψ ^ 2 := by
    have h0 := h.eq
    linear_combination h0
  simp only [pythagoreanQuadInt_apply]
  linear_combination a * heq

/-- Factorization of `pythagoreanQuadPoly a ψ` over `ℝ` in terms of its roots `-(ψ : ℝ) + d` and
`-(ψ : ℝ) - d` when `(a, d, ψ)` is a Pythagorean triple. -/
theorem pythagoreanQuadPoly_factored {a d ψ : ℤ} (h : PythagoreanTriple a d ψ) (x : ℝ) :
    pythagoreanQuadPoly a ψ x =
      (a : ℝ) * (x - (-(ψ : ℝ) + (d : ℝ))) * (x - (-(ψ : ℝ) - (d : ℝ))) := by
  have heq : (a : ℝ) ^ 2 + (d : ℝ) ^ 2 = (ψ : ℝ) ^ 2 := by
    exact_mod_cast (show a ^ 2 + d ^ 2 = ψ ^ 2 by have h0 := h.eq; linear_combination h0)
  simp only [pythagoreanQuadPoly_apply]
  linear_combination (a : ℝ) * heq

/-- Complete classification of real roots of `pythagoreanQuadPoly a ψ` when `a ≠ 0` and
`(a, d, ψ)` is a Pythagorean triple: every real root is one of the two integers `-ψ + d` or
`-ψ - d`. -/
theorem pythagoreanQuadPoly_eq_zero_iff {a d ψ : ℤ} (h : PythagoreanTriple a d ψ) (ha : a ≠ 0)
    (x : ℝ) :
    pythagoreanQuadPoly a ψ x = 0 ↔
      x = (-(ψ : ℝ) + (d : ℝ)) ∨ x = (-(ψ : ℝ) - (d : ℝ)) := by
  rw [pythagoreanQuadPoly_factored h x]
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  simp [haR, sub_eq_zero]

/-- The two integer roots `-ψ + d` and `-ψ - d` are distinct if and only if `d ≠ 0`
(equivalently `a ^ 2 < ψ ^ 2`). -/
theorem pythagoreanQuadPoly_roots_distinct_iff (d ψ : ℤ) :
    (-(ψ : ℝ) + (d : ℝ)) ≠ (-(ψ : ℝ) - (d : ℝ)) ↔ d ≠ 0 := by
  constructor
  · intro hne hd
    apply hne
    simp [hd]
  · intro hd heq
    apply hd
    have h2d : (2 : ℝ) * (d : ℝ) = 0 := by linarith
    have hdR : (d : ℝ) = 0 := by linarith
    exact Int.cast_eq_zero.mp hdR

/-- Derivative of `pythagoreanQuadPoly a ψ` at any `x : ℝ`. -/
theorem pythagoreanQuadPoly_hasDerivAt (a ψ : ℤ) (x : ℝ) :
    HasDerivAt (pythagoreanQuadPoly a ψ) (2 * (a : ℝ) * x + 2 * (a : ℝ) * (ψ : ℝ)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (a : ℝ) * t ^ 2) ((a : ℝ) * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (a : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * (a : ℝ) * (ψ : ℝ) * t) (2 * (a : ℝ) * (ψ : ℝ) * 1) x :=
    (hasDerivAt_id' x).const_mul (2 * (a : ℝ) * (ψ : ℝ))
  have h3 : HasDerivAt (fun _ : ℝ ↦ (a : ℝ) ^ 3) 0 x := hasDerivAt_const x ((a : ℝ) ^ 3)
  have hsum := (h1.add h2).add h3
  have hfn :
      (((fun t : ℝ ↦ (a : ℝ) * t ^ 2) + fun t : ℝ ↦ 2 * (a : ℝ) * (ψ : ℝ) * t) +
        fun _ : ℝ ↦ (a : ℝ) ^ 3) = pythagoreanQuadPoly a ψ := by
    ext t
    simp [pythagoreanQuadPoly_apply]
  have hval :
      (a : ℝ) * ((2 : ℕ) * x ^ (2 - 1)) + 2 * (a : ℝ) * (ψ : ℝ) * 1 + 0 =
        2 * (a : ℝ) * x + 2 * (a : ℝ) * (ψ : ℝ) := by
    norm_num
    ring
  rwa [hfn, hval] at hsum

/-- Explicit formula for `deriv (pythagoreanQuadPoly a ψ)`. -/
theorem pythagoreanQuadPoly_deriv_eq (a ψ : ℤ) (x : ℝ) :
    deriv (pythagoreanQuadPoly a ψ) x = 2 * (a : ℝ) * x + 2 * (a : ℝ) * (ψ : ℝ) :=
  (pythagoreanQuadPoly_hasDerivAt a ψ x).deriv

/-- When `a ≠ 0`, `pythagoreanQuadPoly a ψ` has a unique critical point at `x = -(ψ : ℝ)`. -/
theorem pythagoreanQuadPoly_deriv_eq_zero_iff {a : ℤ} (ha : a ≠ 0) (ψ : ℤ) (x : ℝ) :
    deriv (pythagoreanQuadPoly a ψ) x = 0 ↔ x = -(ψ : ℝ) := by
  rw [pythagoreanQuadPoly_deriv_eq]
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  constructor
  · intro h
    have hfac : 2 * (a : ℝ) * (x + (ψ : ℝ)) = 0 := by linear_combination h
    have hsum : x + (ψ : ℝ) = 0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero two_ne_zero haR)
    linarith
  · intro hx
    subst hx
    ring

/-- Critical value of `pythagoreanQuadPoly a ψ` at `x = -(ψ : ℝ)` when `(a, d, ψ)` is a
Pythagorean triple. -/
theorem pythagoreanQuadPoly_critical_value {a d ψ : ℤ} (h : PythagoreanTriple a d ψ) :
    pythagoreanQuadPoly a ψ (-(ψ : ℝ)) = -((a : ℝ) * (d : ℝ) ^ 2) := by
  have heq : (a : ℝ) ^ 2 + (d : ℝ) ^ 2 = (ψ : ℝ) ^ 2 := by
    exact_mod_cast (show a ^ 2 + d ^ 2 = ψ ^ 2 by have h0 := h.eq; linear_combination h0)
  simp only [pythagoreanQuadPoly_apply]
  linear_combination (a : ℝ) * heq

/-- When `0 ≤ a` and `(a, d, ψ)` is a Pythagorean triple, `-((a : ℝ) * (d : ℝ) ^ 2)` is the
global minimum value of `pythagoreanQuadPoly a ψ` on `ℝ`. -/
theorem pythagoreanQuadPoly_min_of_nonneg {a d ψ : ℤ} (h : PythagoreanTriple a d ψ) (ha : 0 ≤ a)
    (x : ℝ) :
    -((a : ℝ) * (d : ℝ) ^ 2) ≤ pythagoreanQuadPoly a ψ x := by
  rw [← pythagoreanQuadPoly_critical_value h]
  simp only [pythagoreanQuadPoly_apply]
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hdiff :
      ((a : ℝ) * x ^ 2 + 2 * (a : ℝ) * (ψ : ℝ) * x + (a : ℝ) ^ 3) -
        ((a : ℝ) * (-(ψ : ℝ)) ^ 2 + 2 * (a : ℝ) * (ψ : ℝ) * (-(ψ : ℝ)) + (a : ℝ) ^ 3) =
      (a : ℝ) * (x + (ψ : ℝ)) ^ 2 := by
    ring
  have hnonneg : 0 ≤ (a : ℝ) * (x + (ψ : ℝ)) ^ 2 := mul_nonneg haR (sq_nonneg _)
  linarith

/-- Exact definite integral of `pythagoreanQuadPoly a ψ` between its two integer roots
`-(ψ : ℝ) - d` and `-(ψ : ℝ) + d`. -/
theorem pythagoreanQuadPoly_integral_roots {a d ψ : ℤ} (h : PythagoreanTriple a d ψ) :
    ∫ x in (-(ψ : ℝ) - (d : ℝ))..(-(ψ : ℝ) + (d : ℝ)), pythagoreanQuadPoly a ψ x =
      -(4 / 3 : ℝ) * (a : ℝ) * (d : ℝ) ^ 3 := by
  set u : ℝ := -(ψ : ℝ) - (d : ℝ)
  set v : ℝ := -(ψ : ℝ) + (d : ℝ)
  have hint_sq : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) MeasureTheory.volume u v :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable u v
  have hint_id : IntervalIntegrable (fun x : ℝ ↦ x) MeasureTheory.volume u v :=
    (by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable u v
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (a : ℝ) ^ 3) MeasureTheory.volume u v :=
    intervalIntegrable_const
  have hsplit :
      ∫ x in u..v, pythagoreanQuadPoly a ψ x =
        (a : ℝ) * (∫ x in u..v, x ^ 2) +
          (2 * (a : ℝ) * (ψ : ℝ)) * (∫ x in u..v, x) +
          ∫ _ in u..v, (a : ℝ) ^ 3 := by
    have h1 :
        ∫ x in u..v,
            (((a : ℝ) * x ^ 2 + (2 * (a : ℝ) * (ψ : ℝ)) * x) + (a : ℝ) ^ 3) =
          (∫ x in u..v, ((a : ℝ) * x ^ 2 + (2 * (a : ℝ) * (ψ : ℝ)) * x)) +
            ∫ _ in u..v, (a : ℝ) ^ 3 :=
      integral_add ((hint_sq.const_mul _).add (hint_id.const_mul _)) hint_c
    have h2 :
        ∫ x in u..v, ((a : ℝ) * x ^ 2 + (2 * (a : ℝ) * (ψ : ℝ)) * x) =
          (∫ x in u..v, (a : ℝ) * x ^ 2) + ∫ x in u..v, (2 * (a : ℝ) * (ψ : ℝ)) * x :=
      integral_add (hint_sq.const_mul _) (hint_id.const_mul _)
    calc
      ∫ x in u..v, pythagoreanQuadPoly a ψ x
          = ∫ x in u..v,
              (((a : ℝ) * x ^ 2 + (2 * (a : ℝ) * (ψ : ℝ)) * x) + (a : ℝ) ^ 3) := by
            refine integral_congr fun x _ ↦ ?_
            simp only [pythagoreanQuadPoly_apply]
      _ = (a : ℝ) * (∫ x in u..v, x ^ 2) +
            (2 * (a : ℝ) * (ψ : ℝ)) * (∫ x in u..v, x) +
            ∫ _ in u..v, (a : ℝ) ^ 3 := by
            rw [h1, h2, integral_const_mul, integral_const_mul]
  rw [hsplit, integral_pow, integral_id, integral_const]
  simp only [smul_eq_mul, u, v]
  have heq : (a : ℝ) ^ 2 + (d : ℝ) ^ 2 = (ψ : ℝ) ^ 2 := by
    exact_mod_cast (show a ^ 2 + d ^ 2 = ψ ^ 2 by have h0 := h.eq; linear_combination h0)
  norm_num
  linear_combination (2 * (a : ℝ) * (d : ℝ)) * heq

/-- Complete classification of real roots of the reflected quadratic `pythagoreanQuadSymPoly a ψ`
when `a ≠ 0` and `(a, d, ψ)` is a Pythagorean triple: the roots are `(ψ : ℝ) - d` and
`(ψ : ℝ) + d`. -/
theorem pythagoreanQuadSymPoly_eq_zero_iff {a d ψ : ℤ} (h : PythagoreanTriple a d ψ) (ha : a ≠ 0)
    (x : ℝ) :
    pythagoreanQuadSymPoly a ψ x = 0 ↔
      x = (ψ : ℝ) - (d : ℝ) ∨ x = (ψ : ℝ) + (d : ℝ) := by
  rw [pythagoreanQuadSymPoly_eq_neg_eval_neg, neg_eq_zero,
    pythagoreanQuadPoly_eq_zero_iff h ha (-x)]
  constructor
  · rintro (hx | hx)
    · left; linarith
    · right; linarith
  · rintro (hx | hx)
    · left; linarith
    · right; linarith

/-- Critical value of `pythagoreanQuadSymPoly a ψ` at `x = (ψ : ℝ)` when `(a, d, ψ)` is a
Pythagorean triple. -/
theorem pythagoreanQuadSymPoly_critical_value {a d ψ : ℤ} (h : PythagoreanTriple a d ψ) :
    pythagoreanQuadSymPoly a ψ (ψ : ℝ) = (a : ℝ) * (d : ℝ) ^ 2 := by
  rw [pythagoreanQuadSymPoly_eq_neg_eval_neg, pythagoreanQuadPoly_critical_value h, neg_neg]

/-- When `0 ≤ a` and `(a, d, ψ)` is a Pythagorean triple, `(a : ℝ) * (d : ℝ) ^ 2` is the global
maximum value of `pythagoreanQuadSymPoly a ψ` on `ℝ`. -/
theorem pythagoreanQuadSymPoly_max_of_nonneg {a d ψ : ℤ} (h : PythagoreanTriple a d ψ) (ha : 0 ≤ a)
    (x : ℝ) :
    pythagoreanQuadSymPoly a ψ x ≤ (a : ℝ) * (d : ℝ) ^ 2 := by
  rw [pythagoreanQuadSymPoly_eq_neg_eval_neg]
  have hmin := pythagoreanQuadPoly_min_of_nonneg h ha (-x)
  linarith

/-- Exact definite integral of `pythagoreanQuadSymPoly a ψ` between its two integer roots
`(ψ : ℝ) - d` and `(ψ : ℝ) + d`. -/
theorem pythagoreanQuadSymPoly_integral_roots {a d ψ : ℤ} (h : PythagoreanTriple a d ψ) :
    ∫ x in ((ψ : ℝ) - (d : ℝ))..((ψ : ℝ) + (d : ℝ)), pythagoreanQuadSymPoly a ψ x =
      (4 / 3 : ℝ) * (a : ℝ) * (d : ℝ) ^ 3 := by
  set lo : ℝ := (ψ : ℝ) - (d : ℝ)
  set hi : ℝ := (ψ : ℝ) + (d : ℝ)
  have hcomp :
      ∫ x in lo..hi, pythagoreanQuadSymPoly a ψ x =
        -(∫ x in (-(ψ : ℝ) - (d : ℝ))..(-(ψ : ℝ) + (d : ℝ)), pythagoreanQuadPoly a ψ x) := by
    calc
      ∫ x in lo..hi, pythagoreanQuadSymPoly a ψ x
          = ∫ x in lo..hi, -pythagoreanQuadPoly a ψ (-x) := by
            refine integral_congr fun x _ ↦ ?_
            exact pythagoreanQuadSymPoly_eq_neg_eval_neg a ψ x
      _ = -(∫ x in lo..hi, pythagoreanQuadPoly a ψ (-x)) :=
            integral_neg
      _ = -(∫ x in (-hi)..(-lo), pythagoreanQuadPoly a ψ x) := by
            rw [integral_comp_neg]
      _ = -(∫ x in (-(ψ : ℝ) - (d : ℝ))..(-(ψ : ℝ) + (d : ℝ)), pythagoreanQuadPoly a ψ x) := by
            have hlo : -hi = -(ψ : ℝ) - (d : ℝ) := by simp only [hi]; ring
            have hhi : -lo = -(ψ : ℝ) + (d : ℝ) := by simp only [lo]; ring
            rw [hlo, hhi]
  rw [hcomp, pythagoreanQuadPoly_integral_roots h]
  ring

/-- Scaling all three entries of a Pythagorean triple by an integer `k` yields a Pythagorean
triple. -/
theorem pythagoreanTriple_scale {a b c : ℤ} (h : PythagoreanTriple a b c) (k : ℤ) :
    PythagoreanTriple (k * a) (k * b) (k * c) :=
  h.mul k

/-- Scaling a triple `(a, b, c)` by an integer `k` yields a primitive Pythagorean triple if and
only if `(a, b, c)` is primitive and `k = 1` or `k = -1`. -/
theorem isPrimitivePythagoreanTriple_scale_iff (k a b c : ℤ) :
    IsPrimitivePythagoreanTriple (k * a) (k * b) (k * c) ↔
      IsPrimitivePythagoreanTriple a b c ∧ (k = 1 ∨ k = -1) := by
  rw [isPrimitivePythagoreanTriple_iff_gcd_left_eq_one,
    isPrimitivePythagoreanTriple_iff_gcd_left_eq_one, Int.gcd_mul_left, mul_eq_one]
  constructor
  · rintro ⟨htri, hk1, hg1⟩
    have hkpm : k = 1 ∨ k = -1 := Int.natAbs_eq_iff.mp hk1
    have htri0 : PythagoreanTriple a b c := by
      rcases hkpm with rfl | rfl
      · simpa using htri
      · exact (PythagoreanTriple.mul_iff (-1) (by decide)).mp htri
    exact ⟨⟨htri0, hg1⟩, hkpm⟩
  · rintro ⟨⟨htri0, hg1⟩, hkpm⟩
    refine ⟨htri0.mul k, ?_, hg1⟩
    rcases hkpm with rfl | rfl <;> rfl

/-- Any integer scaling factor `k` with `k ≠ 1` and `k ≠ -1` produces a non-primitive
Pythagorean triple. -/
theorem not_isPrimitivePythagoreanTriple_scale_of_ne_one_neg_one {k : ℤ} (hk1 : k ≠ 1)
    (hkm1 : k ≠ -1) (a b c : ℤ) :
    ¬ IsPrimitivePythagoreanTriple (k * a) (k * b) (k * c) := by
  rw [isPrimitivePythagoreanTriple_scale_iff]
  rintro ⟨_, h | h⟩
  · exact hk1 h
  · exact hkm1 h

/-- The classical base triple `(3, 4, 5)` is a primitive Pythagorean triple. -/
theorem three_four_five_isPrimitive : IsPrimitivePythagoreanTriple 3 4 5 := by
  refine ⟨?_, by decide⟩
  unfold PythagoreanTriple
  decide

end Papers.arxiv_2405_21039
