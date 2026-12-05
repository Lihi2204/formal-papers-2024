module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "The
   Jackson-Richmond 4CT Constant is EXACTLY 10/27", arXiv:2402.05938,
   https://arxiv.org/abs/2402.05938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05938.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Equations, ODEs, and Second Proof for `arXiv:2402.05938`

This module proves that the Jackson–Richmond formal power series $g(X)$ and its square $h(X) =
g(X)^2$ satisfy the quartic algebraic equations `jrAlgPoly` and `jrSqAlgPoly` (together with
uniqueness of their power series roots), derives the third-order linear differential equations and
coefficient recurrences (`diffeqtorec`) satisfied by $g(X)$ and $g(X)^2$, and completes the
second proof of the exact closed form for $[X^n](g(X)^2) / [X^n]g(X)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_05938.jrAlgPoly_jrSeries`,
  `Papers.arxiv_2402_05938.eq_jrSeries_of_jrAlgPoly`: quartic algebraic equation for $g(X)$ and
  uniqueness of its vanishing-constant-term root.
- `Papers.arxiv_2402_05938.jrSqAlgPoly_sq_eq_mul_jrAlgPoly`,
  `Papers.arxiv_2402_05938.jrSqAlgPoly_jrSeries_sq`,
  `Papers.arxiv_2402_05938.eq_jrSeries_sq_of_jrSqAlgPoly`: quartic algebraic equation for
  $g(X)^2$ and uniqueness of its power series root.
- `Papers.arxiv_2402_05938.jrOdePoly`, `Papers.arxiv_2402_05938.jrOdePoly_jrSeries`,
  `Papers.arxiv_2402_05938.coeff_jrOdePoly_eq_iff`: third-order ODE and `diffeqtorec`
  recurrence for $g(X)$.
- `Papers.arxiv_2402_05938.jrSqOdePoly`, `Papers.arxiv_2402_05938.jrSqOdePoly_jrSeries_sq`,
  `Papers.arxiv_2402_05938.jrSqOdePoly_eq_iff`: third-order ODE and `diffeqtorec` recurrence for
  $g(X)^2$.
- `Papers.arxiv_2402_05938.jrLemma2Rhs`,
  `Papers.arxiv_2402_05938.coeff_jrSeries_sq_secondProof`: second proof of the exact ratio
  formula for $[X^n](g(X)^2) / [X^n]g(X)$.

## Source correspondence

- `main.tex:76-78`: `jrSqAlgPoly_jrSeries_sq`, `jrSqOdePoly`, `jrSqOdePoly_jrSeries_sq`,
  `coeff_jrSeries_sq_secondProof`.
- `main.tex:86-88`: `jrAlgPoly_jrSeries`.
- `main.tex:92-94`: `jrOdePoly`, `jrOdePoly_jrSeries`, `coeff_jrOdePoly_eq_iff`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_05938

open PowerSeries

/-! ### Part 1: Quartic algebraic equation for $g(X)$ -/

private lemma jrAlgPoly_param_clear {R : Type*} [CommRing R] (t : R) :
    let s := (1 - t) ^ 3
    let x := t * s
    let p := t - 3 * t ^ 2 + t ^ 3
    x * (x ^ 2 + 11 * x - 1) * s ^ 4 +
        (4 * x ^ 3 + 25 * x ^ 2 - 14 * x + 1) * p * s ^ 3 +
        x * (6 * x ^ 2 + 17 * x + 3) * p ^ 2 * s ^ 2 +
        x ^ 2 * (4 * x + 3) * p ^ 3 * s +
        x ^ 3 * p ^ 4 = 0 := by
  intro s x p
  dsimp only [s, x, p]
  ring

/-- The Jackson–Richmond power series $g(X)$ satisfies the quartic algebraic equation
`jrAlgPoly X (jrSeries R) = 0`. -/
theorem jrAlgPoly_jrSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    jrAlgPoly (X : R⟦X⟧) (jrSeries R) = 0 := by
  let T : R⟦X⟧ := jrParamT R
  let S : R⟦X⟧ := (1 - T) ^ 3
  let U : R⟦X⟧ := (invOneSubPow R 3).val.subst T
  let P : R⟦X⟧ := T - 3 * T ^ 2 + T ^ 3
  have hUS : U * S = 1 := invOneSubPow_val_subst_jrParamT_mul R 3
  have hX : (X : R⟦X⟧) = T * S := (jrParamT_mul_one_sub_cube R).symm
  have hg : jrSeries R = P * U := jrSeries_eq_param R
  have hgS : jrSeries R * S = P := by
    calc
      jrSeries R * S = P * (U * S) := by rw [hg, mul_assoc]
      _ = P := by rw [hUS, mul_one]
  have hclear : jrAlgPoly (X : R⟦X⟧) (jrSeries R) * S ^ 4 = 0 := by
    rw [jrAlgPoly_def]
    calc
      ((X : R⟦X⟧) * (X ^ 2 + 11 * X - 1) +
          (4 * X ^ 3 + 25 * X ^ 2 - 14 * X + 1) * jrSeries R +
          X * (6 * X ^ 2 + 17 * X + 3) * jrSeries R ^ 2 +
          X ^ 2 * (4 * X + 3) * jrSeries R ^ 3 +
          X ^ 3 * jrSeries R ^ 4) * S ^ 4
        = X * (X ^ 2 + 11 * X - 1) * S ^ 4 +
            (4 * X ^ 3 + 25 * X ^ 2 - 14 * X + 1) * (jrSeries R * S) * S ^ 3 +
            X * (6 * X ^ 2 + 17 * X + 3) * (jrSeries R * S) ^ 2 * S ^ 2 +
            X ^ 2 * (4 * X + 3) * (jrSeries R * S) ^ 3 * S +
            X ^ 3 * (jrSeries R * S) ^ 4 := by ring
      _ = (T * S) * ((T * S) ^ 2 + 11 * (T * S) - 1) * S ^ 4 +
            (4 * (T * S) ^ 3 + 25 * (T * S) ^ 2 - 14 * (T * S) + 1) * P * S ^ 3 +
            (T * S) * (6 * (T * S) ^ 2 + 17 * (T * S) + 3) * P ^ 2 * S ^ 2 +
            (T * S) ^ 2 * (4 * (T * S) + 3) * P ^ 3 * S +
            (T * S) ^ 3 * P ^ 4 := by rw [hgS, hX]
      _ = 0 := jrAlgPoly_param_clear T
  calc
    jrAlgPoly (X : R⟦X⟧) (jrSeries R)
      = jrAlgPoly (X : R⟦X⟧) (jrSeries R) * (U * S) ^ 4 := by rw [hUS, one_pow, mul_one]
    _ = (jrAlgPoly (X : R⟦X⟧) (jrSeries R) * S ^ 4) * U ^ 4 := by ring
    _ = 0 := by rw [hclear, zero_mul]

private lemma coeff_mul_eq_of_forall_le {R : Type*} [CommRing R] {f₁ f₂ g₁ g₂ : R⟦X⟧} {k : ℕ}
    (hf : ∀ i ≤ k, coeff i f₁ = coeff i f₂) (hg : ∀ i ≤ k, coeff i g₁ = coeff i g₂) :
    ∀ i ≤ k, coeff i (f₁ * g₁) = coeff i (f₂ * g₂) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma coeff_pow_eq_of_forall_le {R : Type*} [CommRing R] {f₁ f₂ : R⟦X⟧} {k : ℕ}
    (hf : ∀ i ≤ k, coeff i f₁ = coeff i f₂) (m : ℕ) :
    ∀ i ≤ k, coeff i (f₁ ^ m) = coeff i (f₂ ^ m) := by
  induction m with
  | zero => intro i _; simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_forall_le ih hf

private lemma eq_X_mul_of_jrAlgPoly {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : jrAlgPoly X f = 0) :
    f = X * (-(X ^ 2 + 11 * X - 1) -
      ((4 * X ^ 2 + 25 * X - 14) * f + (6 * X ^ 2 + 17 * X + 3) * f ^ 2 +
        X * (4 * X + 3) * f ^ 3 + X ^ 2 * f ^ 4)) := by
  rw [jrAlgPoly_def] at hf
  linear_combination hf

/-- Uniqueness of the formal power series solution to `jrAlgPoly X f = 0` with vanishing
constant term. -/
theorem eq_jrSeries_of_jrAlgPoly {R : Type*} [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    (hf0 : constantCoeff f = 0) (hf : jrAlgPoly X f = 0) : f = jrSeries R := by
  have hg := jrAlgPoly_jrSeries R
  have hf_rec := eq_X_mul_of_jrAlgPoly hf
  have hg_rec := eq_X_mul_of_jrAlgPoly hg
  have hcoeff : ∀ n : ℕ, coeff n f = coeff n (jrSeries R) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hf0,
          constantCoeff_jrSeries]
      | succ k =>
        have hle : ∀ i ≤ k, coeff i f = coeff i (jrSeries R) := fun i hi ↦ ih i (by omega)
        have h2 := coeff_pow_eq_of_forall_le hle 2
        have h3 := coeff_pow_eq_of_forall_le hle 3
        have h4 := coeff_pow_eq_of_forall_le hle 4
        have hf_step : coeff (k + 1) f =
            coeff k (-(X ^ 2 + 11 * X - 1) -
              ((4 * X ^ 2 + 25 * X - 14) * f + (6 * X ^ 2 + 17 * X + 3) * f ^ 2 +
                X * (4 * X + 3) * f ^ 3 + X ^ 2 * f ^ 4)) := by
          conv_lhs => rw [hf_rec]
          exact coeff_succ_X_mul k _
        have hg_step : coeff (k + 1) (jrSeries R) =
            coeff k (-(X ^ 2 + 11 * X - 1) -
              ((4 * X ^ 2 + 25 * X - 14) * jrSeries R +
                (6 * X ^ 2 + 17 * X + 3) * jrSeries R ^ 2 +
                X * (4 * X + 3) * jrSeries R ^ 3 + X ^ 2 * jrSeries R ^ 4)) := by
          conv_lhs => rw [hg_rec]
          exact coeff_succ_X_mul k _
        rw [hf_step, hg_step]
        simp only [map_sub, map_add]
        congr 1
        have t1 : coeff k ((4 * X ^ 2 + 25 * X - 14 : R⟦X⟧) * f) =
            coeff k ((4 * X ^ 2 + 25 * X - 14 : R⟦X⟧) * jrSeries R) :=
          coeff_mul_eq_of_forall_le (fun _ _ ↦ rfl) hle k le_rfl
        have t2 : coeff k ((6 * X ^ 2 + 17 * X + 3 : R⟦X⟧) * f ^ 2) =
            coeff k ((6 * X ^ 2 + 17 * X + 3 : R⟦X⟧) * jrSeries R ^ 2) :=
          coeff_mul_eq_of_forall_le (fun _ _ ↦ rfl) h2 k le_rfl
        have t3 : coeff k ((X * (4 * X + 3) : R⟦X⟧) * f ^ 3) =
            coeff k ((X * (4 * X + 3) : R⟦X⟧) * jrSeries R ^ 3) :=
          coeff_mul_eq_of_forall_le (fun _ _ ↦ rfl) h3 k le_rfl
        have t4 : coeff k ((X ^ 2 : R⟦X⟧) * f ^ 4) =
            coeff k ((X ^ 2 : R⟦X⟧) * jrSeries R ^ 4) :=
          coeff_mul_eq_of_forall_le (fun _ _ ↦ rfl) h4 k le_rfl
        rw [t1, t2, t3, t4]
  ext n
  exact hcoeff n

/-! ### Part 2: Quartic algebraic equation for $h(X) = g(X)^2$ -/

/-- Explicit polynomial factorization showing `jrSqAlgPoly x (g ^ 2)` is a multiple of
`jrAlgPoly x g`. -/
theorem jrSqAlgPoly_sq_eq_mul_jrAlgPoly {R : Type*} [CommRing R] (x g : R) :
    jrSqAlgPoly x (g ^ 2) =
      ((x * (x ^ 2 + 11 * x - 1) + x * (6 * x ^ 2 + 17 * x + 3) * g ^ 2 + x ^ 3 * g ^ 4) -
        g * (4 * x ^ 3 + 25 * x ^ 2 - 14 * x + 1 + x ^ 2 * (4 * x + 3) * g ^ 2)) *
        jrAlgPoly x g := by
  rw [jrSqAlgPoly_def, jrAlgPoly_def]
  ring

/-- The squared Jackson–Richmond series $h(X) = g(X)^2$ satisfies
`jrSqAlgPoly X (jrSeries R ^ 2) = 0`. -/
theorem jrSqAlgPoly_jrSeries_sq (R : Type*) [CommRing R] [Algebra ℚ R] :
    jrSqAlgPoly (X : R⟦X⟧) (jrSeries R ^ 2) = 0 := by
  rw [jrSqAlgPoly_sq_eq_mul_jrAlgPoly, jrAlgPoly_jrSeries, mul_zero]

private lemma eq_X_mul_of_jrSqAlgPoly {R : Type*} [CommRing R] {h : R⟦X⟧}
    (hh : jrSqAlgPoly X h = 0) :
    h = X * (X ^ 5 * h ^ 4 + (-4 * X ^ 5 + 10 * X ^ 4 - 3 * X ^ 3) * h ^ 3 +
      (6 * X ^ 5 + 2 * X ^ 4 + 285 * X ^ 3 + 178 * X ^ 2 + 3 * X) * h ^ 2 +
      (-4 * X ^ 5 - 34 * X ^ 4 - 145 * X ^ 3 + 724 * X ^ 2 - 252 * X + 28) * h +
      (X ^ 5 + 22 * X ^ 4 + 119 * X ^ 3 - 22 * X ^ 2 + X)) := by
  rw [jrSqAlgPoly_def] at hh
  linear_combination -hh

/-- Uniqueness of the formal power series root of `jrSqAlgPoly X h = 0`. -/
theorem eq_jrSeries_sq_of_jrSqAlgPoly {R : Type*} [CommRing R] [Algebra ℚ R] {h : R⟦X⟧}
    (hh : jrSqAlgPoly X h = 0) : h = jrSeries R ^ 2 := by
  have hg2 := jrSqAlgPoly_jrSeries_sq R
  have hh_rec := eq_X_mul_of_jrSqAlgPoly hh
  have hg2_rec := eq_X_mul_of_jrSqAlgPoly hg2
  have hcoeff : ∀ n : ℕ, coeff n h = coeff n (jrSeries R ^ 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [hh_rec, hg2_rec, coeff_zero_X_mul, coeff_zero_X_mul]
      | succ k =>
        have hle : ∀ i ≤ k, coeff i h = coeff i (jrSeries R ^ 2) := fun i hi ↦ ih i (by omega)
        have h2 := coeff_pow_eq_of_forall_le hle 2
        have h3 := coeff_pow_eq_of_forall_le hle 3
        have h4 := coeff_pow_eq_of_forall_le hle 4
        have hh_step : coeff (k + 1) h =
            coeff k (X ^ 5 * h ^ 4 + (-4 * X ^ 5 + 10 * X ^ 4 - 3 * X ^ 3) * h ^ 3 +
              (6 * X ^ 5 + 2 * X ^ 4 + 285 * X ^ 3 + 178 * X ^ 2 + 3 * X) * h ^ 2 +
              (-4 * X ^ 5 - 34 * X ^ 4 - 145 * X ^ 3 + 724 * X ^ 2 - 252 * X + 28) * h +
              (X ^ 5 + 22 * X ^ 4 + 119 * X ^ 3 - 22 * X ^ 2 + X)) := by
          conv_lhs => rw [hh_rec]
          exact coeff_succ_X_mul k _
        have hg2_step : coeff (k + 1) (jrSeries R ^ 2) =
            coeff k (X ^ 5 * (jrSeries R ^ 2) ^ 4 +
              (-4 * X ^ 5 + 10 * X ^ 4 - 3 * X ^ 3) * (jrSeries R ^ 2) ^ 3 +
              (6 * X ^ 5 + 2 * X ^ 4 + 285 * X ^ 3 + 178 * X ^ 2 + 3 * X) * (jrSeries R ^ 2) ^ 2 +
              (-4 * X ^ 5 - 34 * X ^ 4 - 145 * X ^ 3 + 724 * X ^ 2 - 252 * X + 28) *
                (jrSeries R ^ 2) +
              (X ^ 5 + 22 * X ^ 4 + 119 * X ^ 3 - 22 * X ^ 2 + X)) := by
          conv_lhs => rw [hg2_rec]
          exact coeff_succ_X_mul k _
        rw [hh_step, hg2_step]
        simp only [map_add]
        have t1 : coeff k ((-4 * X ^ 5 - 34 * X ^ 4 - 145 * X ^ 3 + 724 * X ^ 2 - 252 * X + 28 :
              R⟦X⟧) * h) =
            coeff k ((-4 * X ^ 5 - 34 * X ^ 4 - 145 * X ^ 3 + 724 * X ^ 2 - 252 * X + 28 :
              R⟦X⟧) * (jrSeries R ^ 2)) :=
          coeff_mul_eq_of_forall_le (fun _ _ ↦ rfl) hle k le_rfl
        have t2 : coeff k ((6 * X ^ 5 + 2 * X ^ 4 + 285 * X ^ 3 + 178 * X ^ 2 + 3 * X :
              R⟦X⟧) * h ^ 2) =
            coeff k ((6 * X ^ 5 + 2 * X ^ 4 + 285 * X ^ 3 + 178 * X ^ 2 + 3 * X :
              R⟦X⟧) * (jrSeries R ^ 2) ^ 2) :=
          coeff_mul_eq_of_forall_le (fun _ _ ↦ rfl) h2 k le_rfl
        have t3 : coeff k ((-4 * X ^ 5 + 10 * X ^ 4 - 3 * X ^ 3 : R⟦X⟧) * h ^ 3) =
            coeff k ((-4 * X ^ 5 + 10 * X ^ 4 - 3 * X ^ 3 : R⟦X⟧) * (jrSeries R ^ 2) ^ 3) :=
          coeff_mul_eq_of_forall_le (fun _ _ ↦ rfl) h3 k le_rfl
        have t4 : coeff k ((X ^ 5 : R⟦X⟧) * h ^ 4) =
            coeff k ((X ^ 5 : R⟦X⟧) * (jrSeries R ^ 2) ^ 4) :=
          coeff_mul_eq_of_forall_le (fun _ _ ↦ rfl) h4 k le_rfl
        rw [t1, t2, t3, t4]
  ext n
  exact hcoeff n

/-! ### Part 3: Third-order ODE and `diffeqtorec` for $g(X)$ -/

/-- Third-order linear differential operator annihilating $g(X)$ up to the inhomogeneous term
$120X$. -/
noncomputable def jrOdePoly {R : Type*} [CommRing R] (f : R⟦X⟧) : R⟦X⟧ :=
  X ^ 3 * (27 - 256 * X) * (d⁄dX^[3] f) +
    X ^ 2 * (135 - 1408 * X) * (d⁄dX^[2] f) +
    6 * X * (19 - 232 * X) * (d⁄dX f) +
    6 * (1 - 20 * X) * f

/-- Unfolding formula for `jrOdePoly`. -/
theorem jrOdePoly_def {R : Type*} [CommRing R] (f : R⟦X⟧) :
    jrOdePoly f =
      X ^ 3 * (27 - 256 * X) * (d⁄dX^[3] f) +
        X ^ 2 * (135 - 1408 * X) * (d⁄dX^[2] f) +
        6 * X * (19 - 232 * X) * (d⁄dX f) +
        6 * (1 - 20 * X) * f := by rfl

private lemma coeff_deriv2 {R : Type*} [CommRing R] (f : R⟦X⟧) (k : ℕ) :
    coeff k (d⁄dX^[2] f) = (k + 1 : R) * (k + 2 : R) * coeff (k + 2) f := by
  rw [Function.iterate_succ_apply', Function.iterate_one, coeff_derivative, coeff_derivative]
  push_cast
  ring

private lemma coeff_deriv3 {R : Type*} [CommRing R] (f : R⟦X⟧) (k : ℕ) :
    coeff k (d⁄dX^[3] f) = (k + 1 : R) * (k + 2 : R) * (k + 3 : R) * coeff (k + 3) f := by
  rw [Function.iterate_succ_apply', coeff_derivative, coeff_deriv2]
  push_cast
  ring

private lemma coeff_X_pow_mul_of_le {R : Type*} [CommRing R] (f : R⟦X⟧) {d n : ℕ}
    (hd : d ≤ n) : coeff n (X ^ d * f) = coeff (n - d) f := by
  rw [coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd hd h]

private lemma coeff_X_pow_mul_deriv_of_le {R : Type*} [CommRing R] (f : R⟦X⟧) {d n : ℕ}
    (hd : d ≤ n) :
    coeff n (X ^ (d + 1) * d⁄dX f) = ((n - d : ℕ) : R) * coeff (n - d) f := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · have hsub : n - (d + 1) + 1 = n - d := by omega
    rw [coeff_derivative, hsub, mul_comm]
    have hnat : ((n - (d + 1) : ℕ) : R) + 1 = ((n - d : ℕ) : R) := by
      have h' : n - (d + 1) + 1 = n - d := by omega
      have hc := congrArg (Nat.cast : ℕ → R) h'
      push_cast at hc
      exact hc
    rw [hnat]
  · have hnd : n - d = 0 := by omega
    rw [hnd, Nat.cast_zero, zero_mul]

private lemma coeff_X_pow_mul_deriv2_of_le {R : Type*} [CommRing R] (f : R⟦X⟧) {d n : ℕ}
    (hd : d ≤ n) :
    coeff n (X ^ (d + 2) * d⁄dX^[2] f) =
      ((n - d : ℕ) : R) * (((n - d : ℕ) : R) - 1) * coeff (n - d) f := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · have hsub : n - (d + 2) + 2 = n - d := by omega
    rw [coeff_deriv2, hsub]
    have hc1 : ((n - (d + 2) : ℕ) : R) + 1 = ((n - d : ℕ) : R) - 1 := by
      have h1 : n - (d + 2) + 1 + 1 = n - d := by omega
      have h1r := congrArg (Nat.cast : ℕ → R) h1
      push_cast at h1r
      linear_combination h1r
    have hc2 : ((n - (d + 2) : ℕ) : R) + 2 = ((n - d : ℕ) : R) := by
      have h2 : n - (d + 2) + 2 = n - d := by omega
      have h2r := congrArg (Nat.cast : ℕ → R) h2
      push_cast at h2r
      exact h2r
    rw [hc1, hc2]
    ring
  · have hcases : n - d = 0 ∨ n - d = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp

private lemma coeff_X_pow_mul_deriv3_of_le {R : Type*} [CommRing R] (f : R⟦X⟧) {d n : ℕ}
    (hd : d ≤ n) :
    coeff n (X ^ (d + 3) * d⁄dX^[3] f) =
      ((n - d : ℕ) : R) * (((n - d : ℕ) : R) - 1) * (((n - d : ℕ) : R) - 2) *
        coeff (n - d) f := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · have hsub : n - (d + 3) + 3 = n - d := by omega
    rw [coeff_deriv3, hsub]
    have hc1 : ((n - (d + 3) : ℕ) : R) + 1 = ((n - d : ℕ) : R) - 2 := by
      have h1 : n - (d + 3) + 1 + 2 = n - d := by omega
      have h1r := congrArg (Nat.cast : ℕ → R) h1
      push_cast at h1r
      linear_combination h1r
    have hc2 : ((n - (d + 3) : ℕ) : R) + 2 = ((n - d : ℕ) : R) - 1 := by
      have h2 : n - (d + 3) + 2 + 1 = n - d := by omega
      have h2r := congrArg (Nat.cast : ℕ → R) h2
      push_cast at h2r
      linear_combination h2r
    have hc3 : ((n - (d + 3) : ℕ) : R) + 3 = ((n - d : ℕ) : R) := by
      have h3 : n - (d + 3) + 3 = n - d := by omega
      have h3r := congrArg (Nat.cast : ℕ → R) h3
      push_cast at h3r
      exact h3r
    rw [hc1, hc2, hc3]
    ring
  · have hcases : n - d = 0 ∨ n - d = 1 ∨ n - d = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0]; simp
    · rw [h1]; simp
    · rw [h2]; simp

private lemma jrOdePoly_expand {R : Type*} [CommRing R] (f : R⟦X⟧) :
    jrOdePoly f =
      (C (27 : R) * (X ^ (0 + 3) * d⁄dX^[3] f) - C (256 : R) * (X ^ (1 + 3) * d⁄dX^[3] f)) +
        (C (135 : R) * (X ^ (0 + 2) * d⁄dX^[2] f) - C (1408 : R) * (X ^ (1 + 2) * d⁄dX^[2] f)) +
        (C (114 : R) * (X ^ (0 + 1) * d⁄dX f) - C (1392 : R) * (X ^ (1 + 1) * d⁄dX f)) +
        (C (6 : R) * (X ^ 0 * f) - C (120 : R) * (X ^ 1 * f)) := by
  rw [jrOdePoly_def]
  simp only [map_ofNat, pow_zero, one_mul, pow_one]
  ring

private lemma coeff_succ_jrOdePoly {R : Type*} [CommRing R] (f : R⟦X⟧) (m : ℕ) :
    coeff (m + 1) (jrOdePoly f) =
      3 * (m + 2 : R) * (3 * m + 4) * (3 * m + 5) * coeff (m + 1) f -
        4 * (4 * m + 2) * (4 * m + 3) * (4 * m + 5) * coeff m f := by
  rw [jrOdePoly_expand]
  simp only [map_add, map_sub, coeff_C_mul]
  rw [coeff_X_pow_mul_deriv3_of_le f (by omega : 0 ≤ m + 1),
    coeff_X_pow_mul_deriv3_of_le f (by omega : 1 ≤ m + 1),
    coeff_X_pow_mul_deriv2_of_le f (by omega : 0 ≤ m + 1),
    coeff_X_pow_mul_deriv2_of_le f (by omega : 1 ≤ m + 1),
    coeff_X_pow_mul_deriv_of_le f (by omega : 0 ≤ m + 1),
    coeff_X_pow_mul_deriv_of_le f (by omega : 1 ≤ m + 1),
    coeff_X_pow_mul_of_le f (by omega : 0 ≤ m + 1),
    coeff_X_pow_mul_of_le f (by omega : 1 ≤ m + 1)]
  simp only [Nat.sub_zero, Nat.add_sub_cancel]
  push_cast
  ring

private lemma coeff_zero_jrOdePoly {R : Type*} [CommRing R] (f : R⟦X⟧) :
    coeff 0 (jrOdePoly f) = 6 * coeff 0 f := by
  rw [jrOdePoly_expand]
  simp only [map_add, map_sub, coeff_C_mul, pow_zero, one_mul, pow_one, coeff_zero_X_mul,
    coeff_X_pow_mul']
  norm_num

private lemma mul_nat_eq_cancel_of_algebra_rat {R : Type*} [CommRing R] [Algebra ℚ R]
    {k : ℕ} (hk : k ≠ 0) {a b : R} (h : (k : R) * a = (k : R) * b) : a = b := by
  have hk_rat : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hk_inv : algebraMap ℚ R (k : ℚ)⁻¹ * (k : R) = 1 := by
    rw [show (k : R) = algebraMap ℚ R (k : ℚ) by simp, ← map_mul, inv_mul_cancel₀ hk_rat,
      map_one]
  calc
    a = (algebraMap ℚ R (k : ℚ)⁻¹ * (k : R)) * a := by rw [hk_inv, one_mul]
    _ = algebraMap ℚ R (k : ℚ)⁻¹ * ((k : R) * a) := by rw [mul_assoc]
    _ = algebraMap ℚ R (k : ℚ)⁻¹ * ((k : R) * b) := by rw [h]
    _ = (algebraMap ℚ R (k : ℚ)⁻¹ * (k : R)) * b := by rw [mul_assoc]
    _ = b := by rw [hk_inv, one_mul]

private lemma coeff_120_mul_X {R : Type*} [CommRing R] (n : ℕ) :
    coeff n ((120 : R⟦X⟧) * X) = if n = 1 then (120 : R) else 0 := by
  rw [show (120 : R⟦X⟧) * X = C (120 : R) * X by simp [map_ofNat], coeff_C_mul, coeff_X]
  split_ifs <;> simp

/-- `diffeqtorec` equivalence for the third-order ODE `jrOdePoly f = 120 * X`. -/
theorem coeff_jrOdePoly_eq_iff {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) :
    jrOdePoly f = 120 * X ↔
      coeff 0 f = 0 ∧ coeff 1 f = 1 ∧
        ∀ n : ℕ, 1 ≤ n →
          3 * (n + 2 : R) * (3 * n + 4) * (3 * n + 5) * coeff (n + 1) f =
            4 * (4 * n + 2) * (4 * n + 3) * (4 * n + 5) * coeff n f := by
  constructor
  · intro h
    have h0 := congrArg (coeff 0) h
    rw [coeff_zero_jrOdePoly, coeff_120_mul_X] at h0
    norm_num at h0
    have hc0 : coeff 0 f = 0 := by
      refine mul_nat_eq_cancel_of_algebra_rat (k := 6) (by omega) ?_
      rw [← coeff_zero_eq_constantCoeff_apply] at h0
      simpa using h0
    have h1 := congrArg (coeff 1) h
    rw [coeff_succ_jrOdePoly f 0, coeff_120_mul_X] at h1
    simp only [↓reduceIte, hc0] at h1
    have hc1 : coeff 1 f = 1 := by
      refine mul_nat_eq_cancel_of_algebra_rat (k := 120) (by omega) ?_
      have h1' : (120 : R) * coeff 1 f = (120 : R) * 1 := by
        linear_combination h1
      exact h1'
    refine ⟨hc0, hc1, fun n hn ↦ ?_⟩
    have hn1 := congrArg (coeff (n + 1)) h
    rw [coeff_succ_jrOdePoly f n, coeff_120_mul_X,
      ite_eq_right_iff.mpr fun hne ↦ absurd hne (by omega)] at hn1
    linear_combination hn1
  · rintro ⟨hc0, hc1, hrec⟩
    ext n
    cases n with
    | zero =>
      rw [coeff_zero_jrOdePoly, hc0, mul_zero, coeff_120_mul_X]
      simp
    | succ m =>
      rw [coeff_succ_jrOdePoly, coeff_120_mul_X]
      cases m with
      | zero =>
        rw [hc0, hc1]
        norm_num
      | succ k =>
        have hstep := hrec (k + 1) (by omega)
        simp only [show k + 1 + 1 ≠ 1 by omega, ↓reduceIte]
        linear_combination hstep

/-- The Jackson–Richmond series $g(X)$ satisfies the third-order ODE `jrOdePoly (jrSeries R) =
120 * X`. -/
theorem jrOdePoly_jrSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    jrOdePoly (jrSeries R) = 120 * X := by
  rw [coeff_jrOdePoly_eq_iff]
  refine ⟨?_, ?_, fun n hn ↦ ?_⟩
  · simp
  · simp
  · have hq := congrArg (algebraMap ℚ R) (jrCoeff_succ_eq hn)
    simp only [map_mul, map_add, map_ofNat, map_natCast, ← coeff_jrSeries] at hq
    exact hq

/-- Any vanishing-constant-term power series root of `jrAlgPoly X f = 0` satisfies the third-order
ODE `jrOdePoly f = 120 * X`. -/
theorem jrOdePoly_eq_of_jrAlgPoly {R : Type*} [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    (hf0 : constantCoeff f = 0) (hf : jrAlgPoly X f = 0) : jrOdePoly f = 120 * X := by
  rw [eq_jrSeries_of_jrAlgPoly hf0 hf, jrOdePoly_jrSeries]

/-- Uniqueness of the formal power series solution to `jrOdePoly f = 120 * X`. -/
theorem eq_jrSeries_of_jrOdePoly {R : Type*} [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    (hf : jrOdePoly f = 120 * X) : f = jrSeries R := by
  rcases (coeff_jrOdePoly_eq_iff f).mp hf with ⟨hf0, hf1, hfrec⟩
  rcases (coeff_jrOdePoly_eq_iff (jrSeries R)).mp (jrOdePoly_jrSeries R) with
    ⟨hg0, hg1, hgrec⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · rw [hf0, hg0]
      · rw [hf1, hg1]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 1 ≤ m := by omega
      have hfm := hfrec m hm
      have hgm := hgrec m hm
      rw [ih m (by omega)] at hfm
      have hden :
          ((3 * (m + 2) * (3 * m + 4) * (3 * m + 5) : ℕ) : R) * coeff (m + 1) f =
            ((3 * (m + 2) * (3 * m + 4) * (3 * m + 5) : ℕ) : R) *
              coeff (m + 1) (jrSeries R) := by
        push_cast
        linear_combination hfm - hgm
      exact mul_nat_eq_cancel_of_algebra_rat (by positivity) hden

/-! ### Part 4: Third-order ODE, `diffeqtorec`, and Second Proof for $h(X) = g(X)^2$ -/

/-- Third-order linear differential operator annihilating $h(X) = g(X)^2$ up to
$360 X^2 (252 X^2 - 1155 X + 121)$. -/
noncomputable def jrSqOdePoly {R : Type*} [CommRing R] (h : R⟦X⟧) : R⟦X⟧ :=
  X ^ 3 * (256 * X - 27) * (756 * X ^ 3 - 1806 * X ^ 2 + 502 * X - 33) * (d⁄dX^[3] h) +
    6 * X ^ 2 *
      (177408 * X ^ 4 - 517874 * X ^ 3 + 209402 * X ^ 2 - 27781 * X + 1188) *
      (d⁄dX^[2] h) +
    36 * X * (29232 * X ^ 4 - 104986 * X ^ 3 + 51353 * X ^ 2 - 7609 * X + 352) * (d⁄dX h) +
    120 * (756 * X ^ 4 - 3339 * X ^ 3 + 3331 * X ^ 2 - 626 * X + 33) * h

/-- Unfolding formula for `jrSqOdePoly`. -/
theorem jrSqOdePoly_def {R : Type*} [CommRing R] (h : R⟦X⟧) :
    jrSqOdePoly h =
      X ^ 3 * (256 * X - 27) * (756 * X ^ 3 - 1806 * X ^ 2 + 502 * X - 33) * (d⁄dX^[3] h) +
        6 * X ^ 2 *
          (177408 * X ^ 4 - 517874 * X ^ 3 + 209402 * X ^ 2 - 27781 * X + 1188) *
          (d⁄dX^[2] h) +
        36 * X * (29232 * X ^ 4 - 104986 * X ^ 3 + 51353 * X ^ 2 - 7609 * X + 352) * (d⁄dX h) +
        120 * (756 * X ^ 4 - 3339 * X ^ 3 + 3331 * X ^ 2 - 626 * X + 33) * h := by rfl

private lemma deriv_C_mul {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    d⁄dX (C c * f) = C c * d⁄dX f := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

private lemma deriv_ofNat_mul {R : Type*} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    d⁄dX ((n : R⟦X⟧) * f) = (n : R⟦X⟧) * d⁄dX f := by
  rw [← map_natCast C n, deriv_C_mul]

private lemma jrSqOdePoly_param_clear {R : Type*} [CommRing R] (t : R) :
    let s := 1 - t
    let s3 := s ^ 3
    let v := 1 - 4 * t
    let x := t * s3
    let q0 := (t - 3 * t ^ 2 + t ^ 3) ^ 2
    let q1 := 2 * (t - 3 * t ^ 2 + t ^ 3)
    let q2 := 2 + 4 * t - 36 * t ^ 2 + 12 * t ^ 3
    let q2' := 4 - 72 * t + 36 * t ^ 2
    let q3 := (12 * v + 4 * s) * q2 + s * v * q2'
    t ^ 3 * (256 * x - 27) * (756 * x ^ 3 - 1806 * x ^ 2 + 502 * x - 33) * q3 +
        6 * t ^ 2 *
          (177408 * x ^ 4 - 517874 * x ^ 3 + 209402 * x ^ 2 - 27781 * x + 1188) *
          q2 * v ^ 2 +
        36 * t * (29232 * x ^ 4 - 104986 * x ^ 3 + 51353 * x ^ 2 - 7609 * x + 352) *
          q1 * v ^ 3 +
        120 * (756 * x ^ 4 - 3339 * x ^ 3 + 3331 * x ^ 2 - 626 * x + 33) * q0 * v ^ 3 -
        360 * x ^ 2 * (252 * x ^ 2 - 1155 * x + 121) * s ^ 6 * v ^ 3 = 0 := by
  intro s s3 v x q0 q1 q2 q2' q3
  dsimp only [s, s3, v, x, q0, q1, q2, q2', q3]
  ring

/-- The squared Jackson–Richmond series $h(X) = g(X)^2$ satisfies the third-order linear ODE
`jrSqOdePoly (jrSeries R ^ 2) = 360 * X ^ 2 * (252 * X ^ 2 - 1155 * X + 121)`. -/
theorem jrSqOdePoly_jrSeries_sq (R : Type*) [CommRing R] [Algebra ℚ R] :
    jrSqOdePoly (jrSeries R ^ 2) = 360 * X ^ 2 * (252 * X ^ 2 - 1155 * X + 121) := by
  let T : R⟦X⟧ := jrParamT R
  let S : R⟦X⟧ := 1 - T
  let V : R⟦X⟧ := 1 - 4 * T
  let D : R⟦X⟧ := d⁄dX T
  let g : R⟦X⟧ := jrSeries R
  let h : R⟦X⟧ := g ^ 2
  have hX : (X : R⟦X⟧) = T * S ^ 3 := (jrParamT_mul_one_sub_cube R).symm
  have hdS : d⁄dX S = -D := by
    simp only [S, D, map_sub, derivative_one, zero_sub]
  have hdV : d⁄dX V = -(4 : R⟦X⟧) * D := by
    dsimp only [V, D]
    rw [map_sub, derivative_one, zero_sub, show (4 : R⟦X⟧) = ((4 : ℕ) : R⟦X⟧) by rfl,
      deriv_ofNat_mul]
    simp only [Nat.cast_ofNat]
    ring
  have hS2VD : S ^ 2 * V * D = 1 := by
    have hdX := congrArg (d⁄dX : R⟦X⟧ → R⟦X⟧) (jrParamT_mul_one_sub_cube R)
    rw [derivative_X, Derivation.leibniz, derivative_pow, hdS] at hdX
    change T * (↑3 * S ^ (3 - 1) * -D) + S ^ 3 * D = 1 at hdX
    linear_combination hdX
  have hUS : (invOneSubPow R 3).val.subst T * S ^ 3 = 1 :=
    invOneSubPow_val_subst_jrParamT_mul R 3
  have hgS3 : g * S ^ 3 = T - 3 * T ^ 2 + T ^ 3 := by
    dsimp only [g]
    calc
      jrSeries R * S ^ 3 =
          ((T - 3 * T ^ 2 + T ^ 3) * (invOneSubPow R 3).val.subst T) * S ^ 3 := by
        rw [jrSeries_eq_param R]
      _ = (T - 3 * T ^ 2 + T ^ 3) * ((invOneSubPow R 3).val.subst T * S ^ 3) := by ring
      _ = T - 3 * T ^ 2 + T ^ 3 := by rw [hUS, mul_one]
  have hd_poly : d⁄dX (T - 3 * T ^ 2 + T ^ 3) = (1 - 6 * T + 3 * T ^ 2) * D := by
    have c3 : (3 : R⟦X⟧) * T ^ 2 = ((3 : ℕ) : R⟦X⟧) * T ^ 2 := by rfl
    have c3' : (3 : R⟦X⟧) * T ^ 3 = ((3 : ℕ) : R⟦X⟧) * T ^ 3 := by rfl
    rw [map_add, map_sub, c3, deriv_ofNat_mul, derivative_pow, derivative_pow]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change D - 3 * (2 * T * D) + 3 * T ^ 2 * D = (1 - 6 * T + 3 * T ^ 2) * D
    ring
  have hdgV : (d⁄dX g) * S ^ 6 * V = V := by
    have hdg_eq := congrArg (d⁄dX : R⟦X⟧ → R⟦X⟧) hgS3
    rw [Derivation.leibniz, derivative_pow S 3, hdS, hd_poly] at hdg_eq
    change g * (↑3 * S ^ (3 - 1) * -D) + S ^ 3 * d⁄dX g = (1 - 6 * T + 3 * T ^ 2) * D at hdg_eq
    have hdg_mul := congrArg (· * (S ^ 3 * V)) hdg_eq
    calc
      (d⁄dX g) * S ^ 6 * V
        = (g * (↑3 * S ^ (3 - 1) * -D) + S ^ 3 * d⁄dX g) * (S ^ 3 * V) +
            3 * (g * S ^ 3) * (S ^ 2 * V * D) := by
          norm_num; ring
      _ = (1 - 6 * T + 3 * T ^ 2) * S * (S ^ 2 * V * D) + 3 * (g * S ^ 3) * (S ^ 2 * V * D) := by
          rw [hdg_mul]; ring
      _ = (1 - 6 * T + 3 * T ^ 2) * S + 3 * (T - 3 * T ^ 2 + T ^ 3) := by
          rw [hS2VD, mul_one, hgS3, mul_one]
      _ = V := by
          dsimp only [S, V]; ring
  have hdg : (d⁄dX g) * S ^ 6 = 1 := by
    calc
      (d⁄dX g) * S ^ 6 = ((d⁄dX g) * S ^ 6 * V) * (S ^ 2 * D) := by
        calc
          (d⁄dX g) * S ^ 6 = (d⁄dX g) * S ^ 6 * (S ^ 2 * V * D) := by rw [hS2VD, mul_one]
          _ = ((d⁄dX g) * S ^ 6 * V) * (S ^ 2 * D) := by ring
      _ = V * (S ^ 2 * D) := by rw [hdgV]
      _ = S ^ 2 * V * D := by ring
      _ = 1 := hS2VD
  let Q0 : R⟦X⟧ := (T - 3 * T ^ 2 + T ^ 3) ^ 2
  let Q1 : R⟦X⟧ := 2 * (T - 3 * T ^ 2 + T ^ 3)
  let Q2 : R⟦X⟧ := 2 + 4 * T - 36 * T ^ 2 + 12 * T ^ 3
  let Q2' : R⟦X⟧ := 4 - 72 * T + 36 * T ^ 2
  let Q3 : R⟦X⟧ := (12 * V + 4 * S) * Q2 + S * V * Q2'
  have hh0 : h * S ^ 6 = Q0 := by
    calc
      h * S ^ 6 = (g * S ^ 3) ^ 2 := by dsimp only [h]; ring
      _ = Q0 := by rw [hgS3]
  have hh1 : (d⁄dX h) * S ^ 9 = Q1 := by
    have hdh : d⁄dX h = 2 * g * d⁄dX g := by
      dsimp only [h]
      rw [derivative_pow g 2]
      norm_num
    calc
      (d⁄dX h) * S ^ 9 = 2 * (g * S ^ 3) * ((d⁄dX g) * S ^ 6) := by
        rw [hdh]; ring
      _ = Q1 := by rw [hgS3, hdg, mul_one]
  have hdQ1 : d⁄dX Q1 = (2 - 12 * T + 6 * T ^ 2) * D := by
    dsimp only [Q1]
    rw [show (2 : R⟦X⟧) = ((2 : ℕ) : R⟦X⟧) by rfl, deriv_ofNat_mul, hd_poly]
    simp only [Nat.cast_ofNat]
    ring
  have hh2 : (d⁄dX^[2] h) * S ^ 12 * V = Q2 := by
    have hh1d := congrArg (d⁄dX : R⟦X⟧ → R⟦X⟧) hh1
    rw [Derivation.leibniz, derivative_pow S 9, hdS, hdQ1] at hh1d
    change d⁄dX h * (↑9 * S ^ (9 - 1) * -D) + S ^ 9 * d⁄dX (d⁄dX h) = _ at hh1d
    have hh1d' := congrArg (· * (S ^ 3 * V)) hh1d
    have hiter2 : d⁄dX^[2] h = d⁄dX (d⁄dX h) := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
    calc
      (d⁄dX^[2] h) * S ^ 12 * V
        = (d⁄dX h * (↑9 * S ^ (9 - 1) * -D) + S ^ 9 * d⁄dX (d⁄dX h)) * (S ^ 3 * V) +
            9 * (d⁄dX h * S ^ 9) * (S ^ 2 * V * D) := by
          rw [hiter2]; norm_num; ring
      _ = (2 - 12 * T + 6 * T ^ 2) * S * (S ^ 2 * V * D) + 9 * Q1 * (S ^ 2 * V * D) := by
          rw [hh1d', hh1]; ring
      _ = (2 - 12 * T + 6 * T ^ 2) * S + 9 * Q1 := by
          simp only [hS2VD, mul_one]
      _ = Q2 := by dsimp only [S, Q1, Q2]; ring
  have hdQ2 : d⁄dX Q2 = Q2' * D := by
    dsimp only [Q2, Q2']
    have c4 : (4 : R⟦X⟧) * T = ((4 : ℕ) : R⟦X⟧) * T := by rfl
    have c36 : (36 : R⟦X⟧) * T ^ 2 = ((36 : ℕ) : R⟦X⟧) * T ^ 2 := by rfl
    have c12 : (12 : R⟦X⟧) * T ^ 3 = ((12 : ℕ) : R⟦X⟧) * T ^ 3 := by rfl
    rw [map_add, map_sub, map_add,
      show (2 : R⟦X⟧) = C (2 : R) by simp [map_ofNat], derivative_C, c4, c36, c12,
      deriv_ofNat_mul, deriv_ofNat_mul, deriv_ofNat_mul, derivative_pow, derivative_pow]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change 0 + 4 * D - 36 * (2 * T * D) + 12 * (3 * T ^ 2 * D) = _
    ring
  have hh3 : (d⁄dX^[3] h) * S ^ 15 * V ^ 3 = Q3 := by
    have hh2d := congrArg (d⁄dX : R⟦X⟧ → R⟦X⟧) hh2
    rw [Derivation.leibniz, Derivation.leibniz, derivative_pow S 12, hdS, hdV, hdQ2] at hh2d
    change (d⁄dX^[2] h * S ^ 12) * (-(4 : R⟦X⟧) * D) +
        V * (d⁄dX^[2] h * (↑12 * S ^ (12 - 1) * -D) + S ^ 12 * d⁄dX (d⁄dX^[2] h)) =
        Q2' * D at hh2d
    have hh2d' := congrArg (· * (S ^ 3 * V ^ 2)) hh2d
    have hiter3 : d⁄dX^[3] h = d⁄dX (d⁄dX^[2] h) := by
      rw [Function.iterate_succ_apply']
    calc
      (d⁄dX^[3] h) * S ^ 15 * V ^ 3
        = ((d⁄dX^[2] h * S ^ 12) * (-(4 : R⟦X⟧) * D) +
              V * (d⁄dX^[2] h * (↑12 * S ^ (12 - 1) * -D) + S ^ 12 * d⁄dX (d⁄dX^[2] h))) *
            (S ^ 3 * V ^ 2) +
            (12 * V + 4 * S) * ((d⁄dX^[2] h) * S ^ 12 * V) * (S ^ 2 * V * D) := by
          rw [hiter3]; norm_num; ring
      _ = Q2' * S * V * (S ^ 2 * V * D) + (12 * V + 4 * S) * Q2 * (S ^ 2 * V * D) := by
          rw [hh2d', hh2]; ring
      _ = Q3 := by rw [hS2VD, mul_one]; dsimp only [Q3]; ring
  have hclear :
      (jrSqOdePoly h - 360 * X ^ 2 * (252 * X ^ 2 - 1155 * X + 121)) * S ^ 6 * V ^ 3 = 0 := by
    have hX3 : (X : R⟦X⟧) ^ 3 = T ^ 3 * S ^ 9 := by rw [hX]; ring
    have hX2 : (X : R⟦X⟧) ^ 2 = T ^ 2 * S ^ 6 := by rw [hX]; ring
    have ht3 :
        (X ^ 3 * (256 * X - 27) * (756 * X ^ 3 - 1806 * X ^ 2 + 502 * X - 33) * (d⁄dX^[3] h)) *
          S ^ 6 * V ^ 3 =
        T ^ 3 * (256 * (T * S ^ 3) - 27) *
          (756 * (T * S ^ 3) ^ 3 - 1806 * (T * S ^ 3) ^ 2 + 502 * (T * S ^ 3) - 33) * Q3 := by
      calc
        (X ^ 3 * (256 * X - 27) * (756 * X ^ 3 - 1806 * X ^ 2 + 502 * X - 33) * (d⁄dX^[3] h)) *
            S ^ 6 * V ^ 3
          = (T ^ 3 * S ^ 9) * (256 * X - 27) * (756 * X ^ 3 - 1806 * X ^ 2 + 502 * X - 33) *
              (d⁄dX^[3] h) * S ^ 6 * V ^ 3 := by rw [hX3]
        _ = T ^ 3 * (256 * X - 27) * (756 * X ^ 3 - 1806 * X ^ 2 + 502 * X - 33) *
              ((d⁄dX^[3] h) * S ^ 15 * V ^ 3) := by ring
        _ = _ := by rw [hh3, hX]
    have ht2 :
        (6 * X ^ 2 * (177408 * X ^ 4 - 517874 * X ^ 3 + 209402 * X ^ 2 - 27781 * X + 1188) *
            (d⁄dX^[2] h)) * S ^ 6 * V ^ 3 =
        6 * T ^ 2 *
          (177408 * (T * S ^ 3) ^ 4 - 517874 * (T * S ^ 3) ^ 3 + 209402 * (T * S ^ 3) ^ 2 -
            27781 * (T * S ^ 3) + 1188) * Q2 * V ^ 2 := by
      calc
        (6 * X ^ 2 * (177408 * X ^ 4 - 517874 * X ^ 3 + 209402 * X ^ 2 - 27781 * X + 1188) *
            (d⁄dX^[2] h)) * S ^ 6 * V ^ 3
          = (6 * (T ^ 2 * S ^ 6) *
              (177408 * X ^ 4 - 517874 * X ^ 3 + 209402 * X ^ 2 - 27781 * X + 1188) *
              (d⁄dX^[2] h)) * S ^ 6 * V ^ 3 := by rw [hX2]
        _ = 6 * T ^ 2 * (177408 * X ^ 4 - 517874 * X ^ 3 + 209402 * X ^ 2 - 27781 * X + 1188) *
              ((d⁄dX^[2] h) * S ^ 12 * V) * V ^ 2 := by ring
        _ = _ := by rw [hh2, hX]
    have ht1 :
        (36 * X * (29232 * X ^ 4 - 104986 * X ^ 3 + 51353 * X ^ 2 - 7609 * X + 352) *
            (d⁄dX h)) * S ^ 6 * V ^ 3 =
        36 * T *
          (29232 * (T * S ^ 3) ^ 4 - 104986 * (T * S ^ 3) ^ 3 + 51353 * (T * S ^ 3) ^ 2 -
            7609 * (T * S ^ 3) + 352) * Q1 * V ^ 3 := by
      calc
        (36 * X * (29232 * X ^ 4 - 104986 * X ^ 3 + 51353 * X ^ 2 - 7609 * X + 352) *
            (d⁄dX h)) * S ^ 6 * V ^ 3
          = 36 * (T * S ^ 3) * (29232 * X ^ 4 - 104986 * X ^ 3 + 51353 * X ^ 2 - 7609 * X + 352) *
              (d⁄dX h) * S ^ 6 * V ^ 3 := by
            conv_lhs => enter [1, 1, 1, 1, 2]; rw [hX]
        _ = 36 * T * (29232 * X ^ 4 - 104986 * X ^ 3 + 51353 * X ^ 2 - 7609 * X + 352) *
              ((d⁄dX h) * S ^ 9) * V ^ 3 := by ring
        _ = _ := by rw [hh1, hX]
    have ht0 :
        (120 * (756 * X ^ 4 - 3339 * X ^ 3 + 3331 * X ^ 2 - 626 * X + 33) * h) *
          S ^ 6 * V ^ 3 =
        120 * (756 * (T * S ^ 3) ^ 4 - 3339 * (T * S ^ 3) ^ 3 + 3331 * (T * S ^ 3) ^ 2 -
          626 * (T * S ^ 3) + 33) * Q0 * V ^ 3 := by
      calc
        (120 * (756 * X ^ 4 - 3339 * X ^ 3 + 3331 * X ^ 2 - 626 * X + 33) * h) * S ^ 6 * V ^ 3
          = 120 * (756 * X ^ 4 - 3339 * X ^ 3 + 3331 * X ^ 2 - 626 * X + 33) *
              (h * S ^ 6) * V ^ 3 := by ring
        _ = _ := by rw [hh0, hX]
    rw [jrSqOdePoly_def, sub_mul, sub_mul, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul]
    rw [ht3, ht2, ht1, ht0, hX]
    exact jrSqOdePoly_param_clear T
  have hdiff : jrSqOdePoly h - 360 * X ^ 2 * (252 * X ^ 2 - 1155 * X + 121) = 0 := by
    calc
      jrSqOdePoly h - 360 * X ^ 2 * (252 * X ^ 2 - 1155 * X + 121)
        = (jrSqOdePoly h - 360 * X ^ 2 * (252 * X ^ 2 - 1155 * X + 121)) *
            (S ^ 2 * V * D) ^ 3 := by rw [hS2VD, one_pow, mul_one]
      _ = ((jrSqOdePoly h - 360 * X ^ 2 * (252 * X ^ 2 - 1155 * X + 121)) *
            S ^ 6 * V ^ 3) * D ^ 3 := by ring
      _ = 0 := by rw [hclear, zero_mul]
  exact sub_eq_zero.mp hdiff

/-- Any root of `jrSqAlgPoly X h = 0` satisfies the third-order linear ODE
`jrSqOdePoly h = 360 * X ^ 2 * (252 * X ^ 2 - 1155 * X + 121)`. -/
theorem jrSqOdePoly_eq_of_jrSqAlgPoly {R : Type*} [CommRing R] [Algebra ℚ R] {h : R⟦X⟧}
    (hh : jrSqAlgPoly X h = 0) :
    jrSqOdePoly h = 360 * X ^ 2 * (252 * X ^ 2 - 1155 * X + 121) := by
  rw [eq_jrSeries_sq_of_jrSqAlgPoly hh, jrSqOdePoly_jrSeries_sq]

/-! #### `diffeqtorec` coefficients and recurrence extraction for $h(X)$ -/

/-- Degree-$0$ coefficient polynomial $p_0(n) = 99(n+2)(3n+4)(3n+5)$ in the `diffeqtorec`
recurrence for $h(X)$. -/
def jrSqRecP0 (n : ℕ) : ℚ :=
  99 * ((n : ℚ) + 2) * (3 * (n : ℚ) + 4) * (3 * (n : ℚ) + 5)

/-- Unfolding formula for `jrSqRecP0`. -/
theorem jrSqRecP0_def (n : ℕ) :
    jrSqRecP0 n = 99 * ((n : ℚ) + 2) * (3 * (n : ℚ) + 4) * (3 * (n : ℚ) + 5) := by rfl

/-- Strict positivity of `jrSqRecP0 n` for all `n : ℕ`. -/
theorem jrSqRecP0_pos (n : ℕ) : 0 < jrSqRecP0 n := by
  rw [jrSqRecP0_def]
  positivity

/-- Degree-$1$ shift coefficient polynomial $p_1(n)$ in the `diffeqtorec` recurrence for
$h(X)$. -/
def jrSqRecP1 (n : ℕ) : ℚ :=
  -6 * (3667 * (n : ℚ) ^ 3 + 5779 * (n : ℚ) ^ 2 + 2648 * (n : ℚ) + 426)

/-- Unfolding formula for `jrSqRecP1`. -/
theorem jrSqRecP1_def (n : ℕ) :
    jrSqRecP1 n = -6 * (3667 * (n : ℚ) ^ 3 + 5779 * (n : ℚ) ^ 2 + 2648 * (n : ℚ) + 426) := by
  rfl

/-- Degree-$2$ shift coefficient polynomial $p_2(n)$ in the `diffeqtorec` recurrence for
$h(X)$. -/
def jrSqRecP2 (n : ℕ) : ℚ :=
  2 * (88637 * (n : ℚ) ^ 3 - 169527 * (n : ℚ) ^ 2 + 87886 * (n : ℚ) - 6900)

/-- Unfolding formula for `jrSqRecP2`. -/
theorem jrSqRecP2_def (n : ℕ) :
    jrSqRecP2 n = 2 * (88637 * (n : ℚ) ^ 3 - 169527 * (n : ℚ) ^ 2 + 87886 * (n : ℚ) - 6900) := by
  rfl

/-- Degree-$3$ shift coefficient polynomial $p_3(n)$ in the `diffeqtorec` recurrence for
$h(X)$. -/
def jrSqRecP3 (n : ℕ) : ℚ :=
  -84 * (5747 * (n : ℚ) ^ 3 - 31973 * (n : ℚ) ^ 2 + 56166 * (n : ℚ) - 31140)

/-- Unfolding formula for `jrSqRecP3`. -/
theorem jrSqRecP3_def (n : ℕ) :
    jrSqRecP3 n =
      -84 * (5747 * (n : ℚ) ^ 3 - 31973 * (n : ℚ) ^ 2 + 56166 * (n : ℚ) - 31140) := by rfl

/-- Degree-$4$ shift coefficient polynomial $p_4(n) = 6048(2n-7)(4n-13)(4n-11)$ in the
`diffeqtorec` recurrence for $h(X)$. -/
def jrSqRecP4 (n : ℕ) : ℚ :=
  6048 * (2 * (n : ℚ) - 7) * (4 * (n : ℚ) - 13) * (4 * (n : ℚ) - 11)

/-- Unfolding formula for `jrSqRecP4`. -/
theorem jrSqRecP4_def (n : ℕ) :
    jrSqRecP4 n = 6048 * (2 * (n : ℚ) - 7) * (4 * (n : ℚ) - 13) * (4 * (n : ℚ) - 11) := by rfl

private lemma jrSqOdePoly_expand {R : Type*} [CommRing R] (h : R⟦X⟧) :
    jrSqOdePoly h =
      (C (193536 : R) * (X ^ (4 + 3) * d⁄dX^[3] h) -
        C (482748 : R) * (X ^ (3 + 3) * d⁄dX^[3] h) +
        C (177274 : R) * (X ^ (2 + 3) * d⁄dX^[3] h) -
        C (22002 : R) * (X ^ (1 + 3) * d⁄dX^[3] h) +
        C (891 : R) * (X ^ (0 + 3) * d⁄dX^[3] h)) +
      (C (1064448 : R) * (X ^ (4 + 2) * d⁄dX^[2] h) -
        C (3107244 : R) * (X ^ (3 + 2) * d⁄dX^[2] h) +
        C (1256412 : R) * (X ^ (2 + 2) * d⁄dX^[2] h) -
        C (166686 : R) * (X ^ (1 + 2) * d⁄dX^[2] h) +
        C (7128 : R) * (X ^ (0 + 2) * d⁄dX^[2] h)) +
      (C (1052352 : R) * (X ^ (4 + 1) * d⁄dX h) -
        C (3779496 : R) * (X ^ (3 + 1) * d⁄dX h) +
        C (1848708 : R) * (X ^ (2 + 1) * d⁄dX h) -
        C (273924 : R) * (X ^ (1 + 1) * d⁄dX h) +
        C (12672 : R) * (X ^ (0 + 1) * d⁄dX h)) +
      (C (90720 : R) * (X ^ 4 * h) -
        C (400680 : R) * (X ^ 3 * h) +
        C (399720 : R) * (X ^ 2 * h) -
        C (75120 : R) * (X ^ 1 * h) +
        C (3960 : R) * (X ^ 0 * h)) := by
  rw [jrSqOdePoly_def]
  simp only [map_ofNat]
  ring

private lemma coeff_jrSqOdePoly_ge_four (h : ℚ⟦X⟧) {n : ℕ} (hn : 4 ≤ n) :
    coeff n (jrSqOdePoly h) =
      jrSqRecP0 n * coeff n h + jrSqRecP1 n * coeff (n - 1) h +
        jrSqRecP2 n * coeff (n - 2) h + jrSqRecP3 n * coeff (n - 3) h +
        jrSqRecP4 n * coeff (n - 4) h := by
  rw [jrSqOdePoly_expand]
  simp only [map_add, map_sub, coeff_C_mul]
  rw [coeff_X_pow_mul_deriv3_of_le h (by omega : 4 ≤ n),
    coeff_X_pow_mul_deriv3_of_le h (by omega : 3 ≤ n),
    coeff_X_pow_mul_deriv3_of_le h (by omega : 2 ≤ n),
    coeff_X_pow_mul_deriv3_of_le h (by omega : 1 ≤ n),
    coeff_X_pow_mul_deriv3_of_le h (by omega : 0 ≤ n),
    coeff_X_pow_mul_deriv2_of_le h (by omega : 4 ≤ n),
    coeff_X_pow_mul_deriv2_of_le h (by omega : 3 ≤ n),
    coeff_X_pow_mul_deriv2_of_le h (by omega : 2 ≤ n),
    coeff_X_pow_mul_deriv2_of_le h (by omega : 1 ≤ n),
    coeff_X_pow_mul_deriv2_of_le h (by omega : 0 ≤ n),
    coeff_X_pow_mul_deriv_of_le h (by omega : 4 ≤ n),
    coeff_X_pow_mul_deriv_of_le h (by omega : 3 ≤ n),
    coeff_X_pow_mul_deriv_of_le h (by omega : 2 ≤ n),
    coeff_X_pow_mul_deriv_of_le h (by omega : 1 ≤ n),
    coeff_X_pow_mul_deriv_of_le h (by omega : 0 ≤ n),
    coeff_X_pow_mul_of_le h (by omega : 4 ≤ n),
    coeff_X_pow_mul_of_le h (by omega : 3 ≤ n),
    coeff_X_pow_mul_of_le h (by omega : 2 ≤ n),
    coeff_X_pow_mul_of_le h (by omega : 1 ≤ n),
    coeff_X_pow_mul_of_le h (by omega : 0 ≤ n)]
  simp only [Nat.sub_zero]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n)]
  rw [jrSqRecP0_def, jrSqRecP1_def, jrSqRecP2_def, jrSqRecP3_def, jrSqRecP4_def]
  push_cast
  ring

private lemma coeff_jrSqOdePoly_zero (h : ℚ⟦X⟧) :
    coeff 0 (jrSqOdePoly h) = 3960 * coeff 0 h := by
  rw [jrSqOdePoly_expand]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul']
  norm_num

private lemma coeff_jrSqOdePoly_one (h : ℚ⟦X⟧) :
    coeff 1 (jrSqOdePoly h) = 16632 * coeff 1 h - 75120 * coeff 0 h := by
  rw [jrSqOdePoly_expand]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative]
  norm_num
  ring

private lemma coeff_jrSqOdePoly_two (h : ℚ⟦X⟧) :
    coeff 2 (jrSqOdePoly h) = 43560 * coeff 2 h - 349044 * coeff 1 h + 399720 * coeff 0 h := by
  rw [jrSqOdePoly_expand]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, coeff_deriv2]
  norm_num
  ring

private lemma coeff_jrSqOdePoly_three (h : ℚ⟦X⟧) :
    coeff 3 (jrSqOdePoly h) =
      90090 * coeff 3 h - 956340 * coeff 2 h + 2248428 * coeff 1 h - 400680 * coeff 0 h := by
  rw [jrSqOdePoly_expand]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, coeff_deriv2,
    coeff_deriv3]
  norm_num
  ring

private lemma coeff_jrSqOdeRhs (n : ℕ) :
    coeff n (360 * X ^ 2 * (252 * X ^ 2 - 1155 * X + 121) : ℚ⟦X⟧) =
      if n = 2 then 43560
      else if n = 3 then -415800
      else if n = 4 then 90720
      else 0 := by
  have hexp :
      (360 * X ^ 2 * (252 * X ^ 2 - 1155 * X + 121) : ℚ⟦X⟧) =
        C 90720 * X ^ 4 - C 415800 * X ^ 3 + C 43560 * X ^ 2 := by
    simp only [map_ofNat]
    ring
  rw [hexp]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow]
  rcases eq_or_ne n 2 with rfl | h2
  · norm_num
  rcases eq_or_ne n 3 with rfl | h3
  · norm_num
  rcases eq_or_ne n 4 with rfl | h4
  · norm_num
  simp [h2, h3, h4]

/-- `diffeqtorec` equivalence for the third-order ODE satisfied by $h(X) = g(X)^2$. -/
theorem jrSqOdePoly_eq_iff (h : ℚ⟦X⟧) :
    jrSqOdePoly h = 360 * X ^ 2 * (252 * X ^ 2 - 1155 * X + 121) ↔
      coeff 0 h = 0 ∧ coeff 1 h = 0 ∧ coeff 2 h = 1 ∧ coeff 3 h = 6 ∧ coeff 4 h = 35 ∧
        ∀ n : ℕ, 5 ≤ n →
          jrSqRecP0 n * coeff n h + jrSqRecP1 n * coeff (n - 1) h +
            jrSqRecP2 n * coeff (n - 2) h + jrSqRecP3 n * coeff (n - 3) h +
            jrSqRecP4 n * coeff (n - 4) h = 0 := by
  constructor
  · intro heq
    have h0 : coeff 0 h = 0 := by
      have c0 := congrArg (coeff 0) heq
      rw [coeff_jrSqOdePoly_zero, coeff_jrSqOdeRhs] at c0
      norm_num at c0
      rw [← coeff_zero_eq_constantCoeff_apply] at c0
      exact c0
    have h1 : coeff 1 h = 0 := by
      have c1 := congrArg (coeff 1) heq
      rw [coeff_jrSqOdePoly_one, coeff_jrSqOdeRhs, h0] at c1
      norm_num at c1
      linarith
    have h2 : coeff 2 h = 1 := by
      have c2 := congrArg (coeff 2) heq
      rw [coeff_jrSqOdePoly_two, coeff_jrSqOdeRhs, h0, h1] at c2
      norm_num at c2
      linarith
    have h3 : coeff 3 h = 6 := by
      have c3 := congrArg (coeff 3) heq
      rw [coeff_jrSqOdePoly_three, coeff_jrSqOdeRhs, h0, h1, h2] at c3
      norm_num at c3
      linarith
    have h4 : coeff 4 h = 35 := by
      have c4 := congrArg (coeff 4) heq
      rw [coeff_jrSqOdePoly_ge_four h (by omega), coeff_jrSqOdeRhs, h0, h1, h2, h3] at c4
      simp only [jrSqRecP0_def, jrSqRecP1_def, jrSqRecP2_def, jrSqRecP3_def, jrSqRecP4_def] at c4
      norm_num at c4
      linarith
    refine ⟨h0, h1, h2, h3, h4, fun n hn ↦ ?_⟩
    have cn := congrArg (coeff n) heq
    rw [coeff_jrSqOdePoly_ge_four h (by omega), coeff_jrSqOdeRhs] at cn
    simp only [show n ≠ 2 by omega, ↓reduceIte, show n ≠ 3 by omega, show n ≠ 4 by omega] at cn
    exact cn
  · rintro ⟨h0, h1, h2, h3, h4, hrec⟩
    ext n
    rw [coeff_jrSqOdeRhs]
    rcases lt_or_ge n 5 with hn5 | hn5
    · interval_cases n
      · rw [coeff_jrSqOdePoly_zero, h0]; norm_num
      · rw [coeff_jrSqOdePoly_one, h0, h1]; norm_num
      · rw [coeff_jrSqOdePoly_two, h0, h1, h2]; norm_num
      · rw [coeff_jrSqOdePoly_three, h0, h1, h2, h3]; norm_num
      · rw [coeff_jrSqOdePoly_ge_four h (by omega), h0, h1, h2, h3, h4]
        simp only [jrSqRecP0_def, jrSqRecP1_def, jrSqRecP2_def, jrSqRecP3_def, jrSqRecP4_def]
        norm_num
    · rw [coeff_jrSqOdePoly_ge_four h (by omega)]
      simp only [show n ≠ 2 by omega, ↓reduceIte, show n ≠ 3 by omega, show n ≠ 4 by omega]
      exact hrec n hn5

/-- Uniqueness of solutions to the 4th-order `diffeqtorec` recurrence with matching initial
values `n = 0..4`. -/
theorem eq_of_jrSqRec {a b : ℕ → ℚ}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) (h3 : a 3 = b 3) (h4 : a 4 = b 4)
    (ha : ∀ n, 5 ≤ n →
      jrSqRecP0 n * a n + jrSqRecP1 n * a (n - 1) + jrSqRecP2 n * a (n - 2) +
        jrSqRecP3 n * a (n - 3) + jrSqRecP4 n * a (n - 4) = 0)
    (hb : ∀ n, 5 ≤ n →
      jrSqRecP0 n * b n + jrSqRecP1 n * b (n - 1) + jrSqRecP2 n * b (n - 2) +
        jrSqRecP3 n * b (n - 3) + jrSqRecP4 n * b (n - 4) = 0)
    (n : ℕ) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 5 with hn5 | hn5
    · interval_cases n <;> assumption
    · have ha_n := ha n hn5
      have hb_n := hb n hn5
      rw [ih (n - 1) (by omega), ih (n - 2) (by omega), ih (n - 3) (by omega),
        ih (n - 4) (by omega)] at ha_n
      have hp0 : jrSqRecP0 n ≠ 0 := (jrSqRecP0_pos n).ne'
      have hmul : jrSqRecP0 n * a n = jrSqRecP0 n * b n := by linarith
      exact mul_left_cancel₀ hp0 hmul

/-! #### Second proof of the Lemma for $A_2(n)$ -/

/-- Exact rational expression for the Lemma ratio $A_2(n) = [X^n](g(X)^2)/[X^n]g(X)$ for
$n \ge 1$. -/
def jrLemma2Rhs (n : ℕ) : ℚ :=
  10 * ((n : ℚ) - 1) * ((n : ℚ) ^ 2 + 14 * (n : ℚ) + 12) /
    (3 * (3 * (n : ℚ) + 5) * (3 * (n : ℚ) + 4) * ((n : ℚ) + 2))

/-- Unfolding formula for `jrLemma2Rhs`. -/
theorem jrLemma2Rhs_def (n : ℕ) :
    jrLemma2Rhs n =
      10 * ((n : ℚ) - 1) * ((n : ℚ) ^ 2 + 14 * (n : ℚ) + 12) /
        (3 * (3 * (n : ℚ) + 5) * (3 * (n : ℚ) + 4) * ((n : ℚ) + 2)) := by rfl

private lemma jrCoeff_step_ratio {k : ℕ} (hk : 1 ≤ k) :
    jrCoeff (k + 1) =
      (4 * (4 * (k : ℚ) + 2) * (4 * (k : ℚ) + 3) * (4 * (k : ℚ) + 5)) /
        (3 * ((k : ℚ) + 2) * (3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 5)) * jrCoeff k := by
  have hd : 3 * ((k : ℚ) + 2) * (3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 5) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hd]
  linear_combination jrCoeff_succ_eq hk

private lemma jrLemma2Rhs_mul_jrCoeff_rec {n : ℕ} (hn : 5 ≤ n) :
    jrSqRecP0 n * (jrLemma2Rhs n * jrCoeff n) +
      jrSqRecP1 n * (jrLemma2Rhs (n - 1) * jrCoeff (n - 1)) +
      jrSqRecP2 n * (jrLemma2Rhs (n - 2) * jrCoeff (n - 2)) +
      jrSqRecP3 n * (jrLemma2Rhs (n - 3) * jrCoeff (n - 3)) +
      jrSqRecP4 n * (jrLemma2Rhs (n - 4) * jrCoeff (n - 4)) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 5 := ⟨n - 5, by omega⟩
  have h1 : m + 5 - 1 = (m + 1) + 3 := by omega
  have h2 : m + 5 - 2 = (m + 1) + 2 := by omega
  have h3 : m + 5 - 3 = (m + 1) + 1 := by omega
  have h4 : m + 5 - 4 = m + 1 := by omega
  have h0 : m + 5 = (m + 1) + 4 := by omega
  rw [h1, h2, h3, h4, h0]
  set k := m + 1
  have hc1 := jrCoeff_step_ratio (k := k) (by omega)
  have hc2 := jrCoeff_step_ratio (k := k + 1) (by omega)
  have hc3 := jrCoeff_step_ratio (k := k + 2) (by omega)
  have hc4 := jrCoeff_step_ratio (k := k + 3) (by omega)
  rw [hc4, hc3, hc2, hc1]
  simp only [jrSqRecP0_def, jrSqRecP1_def, jrSqRecP2_def, jrSqRecP3_def, jrSqRecP4_def,
    jrLemma2Rhs_def]
  push_cast
  have hd0 : 3 * ((k : ℚ) + 2) * (3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 5) ≠ 0 := by positivity
  have hd1 : 3 * (((k : ℚ) + 1) + 2) * (3 * ((k : ℚ) + 1) + 4) *
      (3 * ((k : ℚ) + 1) + 5) ≠ 0 := by positivity
  have hd2 : 3 * (((k : ℚ) + 2) + 2) * (3 * ((k : ℚ) + 2) + 4) *
      (3 * ((k : ℚ) + 2) + 5) ≠ 0 := by positivity
  have hd3 : 3 * (((k : ℚ) + 3) + 2) * (3 * ((k : ℚ) + 3) + 4) *
      (3 * ((k : ℚ) + 3) + 5) ≠ 0 := by positivity
  have hd4 : 3 * (3 * ((k : ℚ) + 4) + 5) * (3 * ((k : ℚ) + 4) + 4) *
      (((k : ℚ) + 4) + 2) ≠ 0 := by positivity
  have hd1' : 3 * (3 * ((k : ℚ) + 1) + 5) * (3 * ((k : ℚ) + 1) + 4) *
      (((k : ℚ) + 1) + 2) ≠ 0 := by positivity
  have hd2' : 3 * (3 * ((k : ℚ) + 2) + 5) * (3 * ((k : ℚ) + 2) + 4) *
      (((k : ℚ) + 2) + 2) ≠ 0 := by positivity
  have hd3' : 3 * (3 * ((k : ℚ) + 3) + 5) * (3 * ((k : ℚ) + 3) + 4) *
      (((k : ℚ) + 3) + 2) ≠ 0 := by positivity
  have hd0' : 3 * (3 * (k : ℚ) + 5) * (3 * (k : ℚ) + 4) * ((k : ℚ) + 2) ≠ 0 := by positivity
  field_simp
  ring

/-- Second proof of the exact closed-form identity for $[X^n](g(X)^2)$: via the quartic algebraic
equation for $g(X)^2$, the third-order ODE `jrSqOdePoly`, and `diffeqtorec`, we have
$[X^n](g(X)^2) = A_2(n) [X^n]g(X)$ for all $n \ge 1$. -/
theorem coeff_jrSeries_sq_secondProof (n : ℕ) :
    coeff n (jrSeries ℚ ^ 2) = jrLemma2Rhs n * jrCoeff n := by
  have hode := (jrSqOdePoly_eq_iff (jrSeries ℚ ^ 2)).mp (jrSqOdePoly_jrSeries_sq ℚ)
  rcases hode with ⟨hc0, hc1, hc2, hc3, hc4, hcrec⟩
  refine eq_of_jrSqRec (a := fun k ↦ coeff k (jrSeries ℚ ^ 2))
    (b := fun k ↦ jrLemma2Rhs k * jrCoeff k) ?_ ?_ ?_ ?_ ?_ hcrec
    (fun k hk ↦ jrLemma2Rhs_mul_jrCoeff_rec hk) n
  · rw [hc0, jrCoeff_zero, mul_zero]
  · rw [hc1, jrLemma2Rhs_def, jrCoeff_one]; norm_num
  · rw [hc2, jrLemma2Rhs_def, jrCoeff_two]; norm_num
  · rw [hc3, jrLemma2Rhs_def, jrCoeff_three]; norm_num
  · rw [hc4, jrLemma2Rhs_def, jrCoeff_four]; norm_num

/-- Second proof of the exact closed form for `jrRatio 2 n` when `1 ≤ n`. -/
theorem jrRatio_two_secondProof {n : ℕ} (hn : 1 ≤ n) : jrRatio 2 n = jrLemma2Rhs n := by
  have h := coeff_jrSeries_sq_secondProof n
  rw [← jrRatio_mul_coeff hn] at h
  exact mul_right_cancel₀ (jrCoeff_ne_zero hn) h

end Papers.arxiv_2402_05938
