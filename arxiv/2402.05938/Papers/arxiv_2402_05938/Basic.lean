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

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Lagrange–Bürmann Parameterization for `arXiv:2402.05938`

This module defines the Jackson–Richmond formal power series
$$g(x) = \sum_{n \ge 1} \frac{2(4n+1)!}{(n+1)!(3n+2)!}\,x^n,$$
its coefficient ratio sequence $A_r(n) = [x^n](g(x)^r) / [x^n]g(x)$, the quartic algebraic
polynomials satisfied by $g(x)$ and $g(x)^2$, and the Lagrange–Bürmann parameterization
$x = t(1-t)^3$, $g(x) = (t - 3t^2 + t^3)/(1-t)^3$ used throughout the formalization.

## Main declarations

- `Papers.arxiv_2402_05938.jrCoeff`: rational coefficients $a_n$ of $g(x)$ ($a_0 = 0$).
- `Papers.arxiv_2402_05938.jrSeries`: formal power series $g \in R\llbracket X \rrbracket$.
- `Papers.arxiv_2402_05938.jrRatio`: coefficient ratio $A_r(n) = [X^n](g^r)/[X^n]g$.
- `Papers.arxiv_2402_05938.jrConst`, `Papers.arxiv_2402_05938.jrCritArg`,
  `Papers.arxiv_2402_05938.jrCritVal`: the constants $10/27$, $27/256$, and $5/27$.
- `Papers.arxiv_2402_05938.jrAlgPoly`, `Papers.arxiv_2402_05938.jrSqAlgPoly`: the quartic
  algebraic polynomials annihilating $g(x)$ and $g(x)^2$.
- `Papers.arxiv_2402_05938.jrParamT`: the Lagrange series $T$ satisfying $T(1-T)^3 = X$.
- `Papers.arxiv_2402_05938.jrSeries_eq_param`: $g(X) = (T - 3T^2 + T^3)(1-T)^{-3}$.
- `Papers.arxiv_2402_05938.coeff_jrSeries_pow_lagrange`: Lagrange–Bürmann coefficient formula
  for $[X^{m+1}](g(X)^r)$ for all $r \ge 1$ and $m \ge 0$.

## Source correspondence

- `main.tex:46` (`[x^n] f(x)`): `PowerSeries.coeff`.
- `main.tex:49-52`: `jrCoeff`, `jrSeries`.
- `main.tex:62`: `jrConst`.
- `main.tex:83-88`: `jrCritArg`, `jrCritVal`, `jrAlgPoly`.
- `main.tex:76-78`: `jrSqAlgPoly`.
- `main.tex:115-118`: `jrRatio`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_05938

open PowerSeries

/-- Rational coefficient $a_n$ of $x^n$ in the Jackson–Richmond series $g(x)$: $a_0 = 0$ and
$a_n = \frac{2(4n+1)!}{(n+1)!(3n+2)!}$ for $n \ge 1$. -/
def jrCoeff (n : ℕ) : ℚ :=
  if n = 0 then 0
  else 2 * ((4 * n + 1).factorial : ℚ) /
    (((n + 1).factorial : ℚ) * ((3 * n + 2).factorial : ℚ))

/-- Unfolding formula for `jrCoeff`. -/
theorem jrCoeff_def (n : ℕ) :
    jrCoeff n = if n = 0 then 0
      else 2 * ((4 * n + 1).factorial : ℚ) /
        (((n + 1).factorial : ℚ) * ((3 * n + 2).factorial : ℚ)) := by rfl

@[simp]
theorem jrCoeff_zero : jrCoeff 0 = 0 := by simp [jrCoeff]

/-- Coefficient formula for `jrCoeff n` when `1 ≤ n`. -/
theorem jrCoeff_of_pos {n : ℕ} (hn : 1 ≤ n) :
    jrCoeff n = 2 * ((4 * n + 1).factorial : ℚ) /
      (((n + 1).factorial : ℚ) * ((3 * n + 2).factorial : ℚ)) := by
  simp [jrCoeff, Nat.ne_of_gt hn]

/-- Strict positivity of `jrCoeff n` for `1 ≤ n`. -/
theorem jrCoeff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < jrCoeff n := by
  rw [jrCoeff_of_pos hn]
  have h1 : (0 : ℚ) < ((4 * n + 1).factorial : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℚ) < ((n + 1).factorial : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (0 : ℚ) < ((3 * n + 2).factorial : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact div_pos (mul_pos two_pos h1) (mul_pos h2 h3)

/-- Nonnegativity of `jrCoeff n` for all `n`. -/
theorem jrCoeff_nonneg (n : ℕ) : 0 ≤ jrCoeff n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (jrCoeff_pos hn).le

/-- Nonvanishing of `jrCoeff n` for `1 ≤ n`. -/
theorem jrCoeff_ne_zero {n : ℕ} (hn : 1 ≤ n) : jrCoeff n ≠ 0 :=
  (jrCoeff_pos hn).ne'

/-- Explicit value `jrCoeff 1 = 1`. -/
@[simp]
theorem jrCoeff_one : jrCoeff 1 = 1 := by
  rw [jrCoeff_of_pos (by omega)]
  norm_num [Nat.factorial]

/-- Explicit value `jrCoeff 2 = 3`. -/
@[simp]
theorem jrCoeff_two : jrCoeff 2 = 3 := by
  rw [jrCoeff_of_pos (by omega)]
  norm_num [Nat.factorial]

/-- Explicit value `jrCoeff 3 = 13`. -/
@[simp]
theorem jrCoeff_three : jrCoeff 3 = 13 := by
  rw [jrCoeff_of_pos (by omega)]
  norm_num [Nat.factorial]

/-- Explicit value `jrCoeff 4 = 68`. -/
@[simp]
theorem jrCoeff_four : jrCoeff 4 = 68 := by
  rw [jrCoeff_of_pos (by omega)]
  norm_num [Nat.factorial]

/-- First-order hypergeometric recurrence satisfied by `jrCoeff` for `n ≥ 1`. -/
theorem jrCoeff_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    3 * (n + 2 : ℚ) * (3 * n + 4) * (3 * n + 5) * jrCoeff (n + 1) =
      4 * (4 * n + 2) * (4 * n + 3) * (4 * n + 5) * jrCoeff n := by
  rw [jrCoeff_of_pos hn, jrCoeff_of_pos (by omega)]
  have h4 : ((4 * (n + 1) + 1).factorial : ℚ) =
      (4 * n + 5) * (4 * n + 4) * (4 * n + 3) * (4 * n + 2) *
        ((4 * n + 1).factorial : ℚ) := by
    have h4eq : 4 * (n + 1) + 1 = (4 * n + 1) + 4 := by omega
    rw [h4eq, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have h1 : ((n + 1 + 1).factorial : ℚ) = (n + 2) * ((n + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h3 : ((3 * (n + 1) + 2).factorial : ℚ) =
      (3 * n + 5) * (3 * n + 4) * (3 * n + 3) * ((3 * n + 2).factorial : ℚ) := by
    have h3eq : 3 * (n + 1) + 2 = (3 * n + 2) + 3 := by omega
    rw [h3eq, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [h4, h1, h3]
  have hf1 : ((n + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((3 * n + 2).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Polynomial form of the ratio step `(jrCoeff (n + 1) * (27/256)^(n+1)) / (jrCoeff n *
(27/256)^n) ≤ ((n+1)/(n+2))^2` for `n ≥ 1`. -/
theorem jrCoeff_step_mul_crit_le {n : ℕ} (hn : 1 ≤ n) :
    jrCoeff (n + 1) * (27 / 256 : ℚ) ≤
      jrCoeff n * (((n : ℚ) + 1) / ((n : ℚ) + 2)) ^ 2 := by
  have hrec := jrCoeff_succ_eq hn
  have hrec' : jrCoeff (n + 1) =
      (4 * (4 * n + 2) * (4 * n + 3) * (4 * n + 5)) /
        (3 * (n + 2) * (3 * n + 4) * (3 * n + 5)) * jrCoeff n := by
    have hd : (3 * ((n : ℚ) + 2) * (3 * n + 4) * (3 * n + 5)) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    linear_combination hrec
  rw [hrec']
  have hpos : 0 ≤ jrCoeff n := jrCoeff_nonneg n
  have hn_nonneg : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have h_num_le :
      (4 * (4 * (n : ℚ) + 2) * (4 * n + 3) * (4 * n + 5)) * (27 / 256) * ((n + 2) ^ 2) ≤
        ((n + 1) ^ 2) * (3 * (n + 2) * (3 * n + 4) * (3 * n + 5)) := by
    have hdiff :
        ((n + 1 : ℚ) ^ 2) * (3 * ((n : ℚ) + 2) * (3 * n + 4) * (3 * n + 5)) -
          (4 * (4 * n + 2) * (4 * n + 3) * (4 * n + 5)) * (27 / 256) * ((n + 2) ^ 2) =
        (144 * (n : ℚ) ^ 4 + 946 * (n : ℚ) ^ 3 + 2209 * (n : ℚ) ^ 2 +
          2156 * (n : ℚ) + 740) * 3 / 32 := by
      ring
    have hnonneg :
        0 ≤ (144 * (n : ℚ) ^ 4 + 946 * (n : ℚ) ^ 3 + 2209 * (n : ℚ) ^ 2 +
          2156 * (n : ℚ) + 740) * 3 / 32 := by
      have h2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
      have h3 : (0 : ℚ) ≤ (n : ℚ) ^ 3 := pow_nonneg hn_nonneg 3
      have h4 : (0 : ℚ) ≤ (n : ℚ) ^ 4 := pow_nonneg hn_nonneg 4
      linarith
    linarith
  have hd1 : (0 : ℚ) < 3 * ((n : ℚ) + 2) * (3 * n + 4) * (3 * n + 5) := by positivity
  have hd2 : (0 : ℚ) < ((n : ℚ) + 2) ^ 2 := by positivity
  have hfrac :
      (4 * (4 * (n : ℚ) + 2) * (4 * n + 3) * (4 * n + 5)) /
          (3 * (n + 2) * (3 * n + 4) * (3 * n + 5)) * (27 / 256) ≤
        (((n : ℚ) + 1) / (n + 2)) ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ hd1 hd2]
    simpa only [mul_comm] using h_num_le
  calc
    (4 * (4 * (n : ℚ) + 2) * (4 * n + 3) * (4 * n + 5)) /
          (3 * (n + 2) * (3 * n + 4) * (3 * n + 5)) * jrCoeff n * (27 / 256)
      = (4 * (4 * (n : ℚ) + 2) * (4 * n + 3) * (4 * n + 5)) /
          (3 * (n + 2) * (3 * n + 4) * (3 * n + 5)) * (27 / 256) * jrCoeff n := by ring
    _ ≤ (((n : ℚ) + 1) / (n + 2)) ^ 2 * jrCoeff n := mul_le_mul_of_nonneg_right hfrac hpos
    _ = jrCoeff n * (((n : ℚ) + 1) / (n + 2)) ^ 2 := mul_comm _ _

/-- Uniform convergent upper bound `jrCoeff n * (27/256)^n ≤ 27 / (64 * (n + 1)^2)` for all
`n : ℕ`. -/
theorem jrCoeff_mul_crit_pow_le (n : ℕ) :
    jrCoeff n * (27 / 256 : ℚ) ^ n ≤ 27 / (64 * ((n : ℚ) + 1) ^ 2) := by
  induction n with
  | zero =>
    simp
    norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [jrCoeff_one, one_mul, pow_one, zero_add]
      norm_num
    · have hstep := jrCoeff_step_mul_crit_le hn
      have hpow : (27 / 256 : ℚ) ^ (n + 1) = (27 / 256) * (27 / 256) ^ n := by ring
      rw [hpow, ← mul_assoc]
      calc
        jrCoeff (n + 1) * (27 / 256 : ℚ) * (27 / 256) ^ n
          ≤ jrCoeff n * (((n : ℚ) + 1) / (n + 2)) ^ 2 * (27 / 256) ^ n := by
            gcongr
        _ = (jrCoeff n * (27 / 256 : ℚ) ^ n) * (((n : ℚ) + 1) / (n + 2)) ^ 2 := by ring
        _ ≤ (27 / (64 * ((n : ℚ) + 1) ^ 2)) * (((n : ℚ) + 1) / (n + 2)) ^ 2 := by
            gcongr
        _ = 27 / (64 * (((n + 1 : ℕ) : ℚ) + 1) ^ 2) := by
            have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
            have hn2 : ((n : ℚ) + 2) ≠ 0 := by positivity
            push_cast
            field_simp
            ring

/-- The Jackson–Richmond formal power series $g(X) \in R\llbracket X \rrbracket$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def jrSeries (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (jrCoeff n)

/-- Unfolding formula for `jrSeries`. -/
theorem jrSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    jrSeries R = PowerSeries.mk fun n ↦ algebraMap ℚ R (jrCoeff n) := by rfl

@[simp]
theorem coeff_jrSeries (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    coeff n (jrSeries R) = algebraMap ℚ R (jrCoeff n) := by
  rw [jrSeries_def, coeff_mk]

@[simp]
theorem constantCoeff_jrSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (jrSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_jrSeries, jrCoeff_zero, map_zero]

@[simp]
theorem map_jrSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) : (jrSeries R).map f = jrSeries S := by
  ext n
  rw [coeff_map, coeff_jrSeries, coeff_jrSeries]
  let q : ℚ := jrCoeff n
  let d : ℕ := q.den
  let m : ℤ := q.num
  have hden : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdiv : q = (m : ℚ) / (d : ℚ) := (Rat.num_div_den q).symm
  have hq : q * (d : ℚ) = (m : ℚ) := by
    rw [hdiv, div_mul_cancel₀ _ hden]
  have hinvS : algebraMap ℚ S (d : ℚ) * algebraMap ℚ S (d : ℚ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hden, map_one]
  calc
    f (algebraMap ℚ R q)
      = f (algebraMap ℚ R q) * (algebraMap ℚ S (d : ℚ) * algebraMap ℚ S (d : ℚ)⁻¹) := by
        rw [hinvS, mul_one]
    _ = (f (algebraMap ℚ R q) * f (algebraMap ℚ R (d : ℚ))) *
          algebraMap ℚ S (d : ℚ)⁻¹ := by
        rw [map_natCast (algebraMap ℚ S), map_natCast (algebraMap ℚ R), map_natCast f, mul_assoc]
    _ = f (algebraMap ℚ R (q * (d : ℚ))) * algebraMap ℚ S (d : ℚ)⁻¹ := by
        rw [← map_mul, ← map_mul]
    _ = algebraMap ℚ S ((m : ℚ) * (d : ℚ)⁻¹) := by
        rw [hq, map_intCast (algebraMap ℚ R), map_intCast f, map_mul, map_intCast (algebraMap ℚ S)]
    _ = algebraMap ℚ S q := by rw [← div_eq_mul_inv, ← hdiv]

/-- Coefficient ratio $A_r(n) := [x^n](g(x)^r) / [x^n]g(x)$. -/
noncomputable def jrRatio (r n : ℕ) : ℚ :=
  coeff n ((jrSeries ℚ) ^ r) / coeff n (jrSeries ℚ)

/-- Unfolding formula for `jrRatio`. -/
theorem jrRatio_def (r n : ℕ) :
    jrRatio r n = coeff n ((jrSeries ℚ) ^ r) / coeff n (jrSeries ℚ) := by rfl

@[simp]
theorem jrRatio_one {n : ℕ} (hn : 1 ≤ n) : jrRatio 1 n = 1 := by
  rw [jrRatio_def, pow_one, div_self]
  simpa using jrCoeff_ne_zero hn

/-- Relation `jrRatio r n * jrCoeff n = coeff n ((jrSeries ℚ) ^ r)` for `n ≥ 1`. -/
theorem jrRatio_mul_coeff {r n : ℕ} (hn : 1 ≤ n) :
    jrRatio r n * jrCoeff n = coeff n ((jrSeries ℚ) ^ r) := by
  rw [jrRatio_def, coeff_jrSeries, Algebra.algebraMap_self, RingHom.id_apply]
  exact div_mul_cancel₀ _ (jrCoeff_ne_zero hn)

/-- The Jackson–Richmond 4CT constant $c = 10/27$. -/
def jrConst : ℚ := 10 / 27

/-- Unfolding formula for `jrConst`. -/
theorem jrConst_def : jrConst = 10 / 27 := by rfl

/-- Critical evaluation point $x_c = 27/256$ from Section 2.2 of `[JR]`. -/
def jrCritArg : ℚ := 27 / 256

/-- Unfolding formula for `jrCritArg`. -/
theorem jrCritArg_def : jrCritArg = 27 / 256 := by rfl

/-- Exact value $A = g(27/256) = 5/27$. -/
def jrCritVal : ℚ := 5 / 27

/-- Unfolding formula for `jrCritVal`. -/
theorem jrCritVal_def : jrCritVal = 5 / 27 := by rfl

/-- Quartic algebraic relation polynomial satisfied by $g(x)$:
$x(x^2+11x-1) + (4x^3+25x^2-14x+1)g + x(6x^2+17x+3)g^2 + x^2(4x+3)g^3 + x^3 g^4$. -/
def jrAlgPoly {R : Type*} [CommRing R] (x g : R) : R :=
  x * (x ^ 2 + 11 * x - 1) +
    (4 * x ^ 3 + 25 * x ^ 2 - 14 * x + 1) * g +
    x * (6 * x ^ 2 + 17 * x + 3) * g ^ 2 +
    x ^ 2 * (4 * x + 3) * g ^ 3 +
    x ^ 3 * g ^ 4

/-- Unfolding formula for `jrAlgPoly`. -/
theorem jrAlgPoly_def {R : Type*} [CommRing R] (x g : R) :
    jrAlgPoly x g =
      x * (x ^ 2 + 11 * x - 1) +
        (4 * x ^ 3 + 25 * x ^ 2 - 14 * x + 1) * g +
        x * (6 * x ^ 2 + 17 * x + 3) * g ^ 2 +
        x ^ 2 * (4 * x + 3) * g ^ 3 +
        x ^ 3 * g ^ 4 := by rfl

/-- Quartic algebraic relation polynomial satisfied by $h(x) = g(x)^2$. -/
def jrSqAlgPoly {R : Type*} [CommRing R] (x h : R) : R :=
  x ^ 6 * h ^ 4 +
    (-4 * x ^ 6 + 10 * x ^ 5 - 3 * x ^ 4) * h ^ 3 +
    (6 * x ^ 6 + 2 * x ^ 5 + 285 * x ^ 4 + 178 * x ^ 3 + 3 * x ^ 2) * h ^ 2 +
    (-4 * x ^ 6 - 34 * x ^ 5 - 145 * x ^ 4 + 724 * x ^ 3 - 252 * x ^ 2 + 28 * x - 1) * h +
    (x ^ 6 + 22 * x ^ 5 + 119 * x ^ 4 - 22 * x ^ 3 + x ^ 2)

/-- Unfolding formula for `jrSqAlgPoly`. -/
theorem jrSqAlgPoly_def {R : Type*} [CommRing R] (x h : R) :
    jrSqAlgPoly x h =
      x ^ 6 * h ^ 4 +
        (-4 * x ^ 6 + 10 * x ^ 5 - 3 * x ^ 4) * h ^ 3 +
        (6 * x ^ 6 + 2 * x ^ 5 + 285 * x ^ 4 + 178 * x ^ 3 + 3 * x ^ 2) * h ^ 2 +
        (-4 * x ^ 6 - 34 * x ^ 5 - 145 * x ^ 4 + 724 * x ^ 3 - 252 * x ^ 2 + 28 * x - 1) * h +
        (x ^ 6 + 22 * x ^ 5 + 119 * x ^ 4 - 22 * x ^ 3 + x ^ 2) := by rfl

/-! ### Lagrange–Bürmann parameterization of $g(X)$ -/

/-- Unit constant coefficient of `(invOneSubPow R k).val`. -/
theorem isUnit_constantCoeff_invOneSubPow (R : Type*) [CommRing R] (k : ℕ) :
    IsUnit (constantCoeff (invOneSubPow R k).val) := by
  have hmul : (invOneSubPow R k).val * (1 - X) ^ k = 1 := by
    rw [← invOneSubPow_inv_eq_one_sub_pow]
    exact (invOneSubPow R k).val_inv
  have hc : constantCoeff ((invOneSubPow R k).val * (1 - X) ^ k) = 1 := by
    rw [hmul, map_one]
  rw [map_mul, map_pow, map_sub, map_one, constantCoeff_X, sub_zero, one_pow, mul_one] at hc
  rw [hc]
  exact isUnit_one

/-- Formal Lagrange parameter series $T \in R\llbracket X \rrbracket$ solving $T(1-T)^3 = X$. -/
noncomputable def jrParamT (R : Type*) [CommRing R] : R⟦X⟧ :=
  lagrangeSeries (invOneSubPow R 3).val (isUnit_constantCoeff_invOneSubPow R 3)

/-- Unfolding formula for `jrParamT`. -/
theorem jrParamT_def (R : Type*) [CommRing R] :
    jrParamT R =
      lagrangeSeries (invOneSubPow R 3).val (isUnit_constantCoeff_invOneSubPow R 3) := by rfl

@[simp]
theorem constantCoeff_jrParamT (R : Type*) [CommRing R] :
    constantCoeff (jrParamT R) = 0 := by
  rw [jrParamT_def, constantCoeff_lagrangeSeries]

/-- Substitution admissibility of `jrParamT R`. -/
theorem hasSubst_jrParamT (R : Type*) [CommRing R] : HasSubst (jrParamT R) := by
  rw [jrParamT_def]
  exact hasSubst_lagrangeSeries _ _

private lemma invOneSubPow_val_mul_one_sub_pow (R : Type*) [CommRing R] (k : ℕ) :
    (invOneSubPow R k).val * (1 - X) ^ k = 1 := by
  rw [← invOneSubPow_inv_eq_one_sub_pow]
  exact (invOneSubPow R k).val_inv

private lemma invOneSubPow_val_pow (R : Type*) [CommRing R] (k m : ℕ) :
    ((invOneSubPow R k).val) ^ m = (invOneSubPow R (k * m)).val := by
  induction m with
  | zero => simp [invOneSubPow_zero]
  | succ m ih =>
    rw [pow_succ, ih, Nat.mul_succ, invOneSubPow_add, Units.val_mul, mul_comm]

/-- Key inverse identity `((1 - X)^(-k)).subst T * (1 - T)^k = 1`. -/
theorem invOneSubPow_val_subst_jrParamT_mul (R : Type*) [CommRing R] (k : ℕ) :
    (invOneSubPow R k).val.subst (jrParamT R) * (1 - jrParamT R) ^ k = 1 := by
  have hT := hasSubst_jrParamT R
  have h := congrArg (substAlgHom hT) (invOneSubPow_val_mul_one_sub_pow R k)
  rw [map_mul, map_pow, map_sub, map_one, coe_substAlgHom, subst_X hT] at h
  exact h

/-- Functional equation $T(1 - T)^3 = X$ satisfied by `jrParamT R`. -/
theorem jrParamT_mul_one_sub_cube (R : Type*) [CommRing R] :
    jrParamT R * (1 - jrParamT R) ^ 3 = X := by
  have h1 : jrParamT R = X * (invOneSubPow R 3).val.subst (jrParamT R) := by
    rw [jrParamT_def]
    exact lagrangeSeries_eq_X_mul_subst _ _
  calc
    jrParamT R * (1 - jrParamT R) ^ 3
      = (X * (invOneSubPow R 3).val.subst (jrParamT R)) * (1 - jrParamT R) ^ 3 := by
        rw [← h1]
    _ = X * ((invOneSubPow R 3).val.subst (jrParamT R) * (1 - jrParamT R) ^ 3) := by ring
    _ = X * 1 := by rw [invOneSubPow_val_subst_jrParamT_mul R 3]
    _ = X := mul_one X

private lemma derivative_invOneSubPow_val (R : Type*) [CommRing R] (k : ℕ) :
    d⁄dX ((invOneSubPow R k).val) = (k : R) • (invOneSubPow R (k + 1)).val := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [invOneSubPow_zero]
  · have hmul : (invOneSubPow R k).val * (1 - X) ^ k = 1 :=
      invOneSubPow_val_mul_one_sub_pow R k
    have hd : d⁄dX ((invOneSubPow R k).val * (1 - X) ^ k) = 0 := by
      rw [hmul, derivative_one]
    have h1sub : d⁄dX (1 - X : R⟦X⟧) = -1 := by
      rw [map_sub, derivative_one, derivative_X, zero_sub]
    rw [Derivation.leibniz, derivative_pow, h1sub, smul_eq_mul, smul_eq_mul] at hd
    have hkill : (1 - X : R⟦X⟧) ^ (k + 1) * d⁄dX ((invOneSubPow R k).val) =
        (k : R) • (1 : R⟦X⟧) := by
      have hpow : (1 - X : R⟦X⟧) * (1 - X) ^ (k - 1) = (1 - X) ^ k := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ']
      have h2 : (1 - X : R⟦X⟧) ^ (k + 1) * d⁄dX ((invOneSubPow R k).val) -
          (k : R⟦X⟧) * ((invOneSubPow R k).val * (1 - X) ^ k) = 0 := by
        calc
          (1 - X : R⟦X⟧) ^ (k + 1) * d⁄dX ((invOneSubPow R k).val) -
              (k : R⟦X⟧) * ((invOneSubPow R k).val * (1 - X) ^ k)
            = (1 - X) * ((invOneSubPow R k).val * ((k : R⟦X⟧) * (1 - X) ^ (k - 1) * -1) +
                (1 - X) ^ k * d⁄dX ((invOneSubPow R k).val)) +
              (k : R⟦X⟧) * (invOneSubPow R k).val *
                ((1 - X) * (1 - X) ^ (k - 1) - (1 - X) ^ k) := by
              rw [pow_succ]; ring
          _ = 0 := by rw [hd, mul_zero, hpow, sub_self, mul_zero, add_zero]
      rw [hmul, mul_one, sub_eq_zero] at h2
      rw [h2, Algebra.smul_def, PowerSeries.algebraMap_eq, mul_one]
      rfl
    have hinv : (invOneSubPow R (k + 1)).val * (1 - X) ^ (k + 1) = 1 :=
      invOneSubPow_val_mul_one_sub_pow R (k + 1)
    calc
      d⁄dX ((invOneSubPow R k).val)
        = ((invOneSubPow R (k + 1)).val * (1 - X) ^ (k + 1)) *
            d⁄dX ((invOneSubPow R k).val) := by rw [hinv, one_mul]
      _ = (invOneSubPow R (k + 1)).val *
            ((1 - X) ^ (k + 1) * d⁄dX ((invOneSubPow R k).val)) := by ring
      _ = (invOneSubPow R (k + 1)).val * ((k : R) • (1 : R⟦X⟧)) := by rw [hkill]
      _ = (k : R) • (invOneSubPow R (k + 1)).val := by
        rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_eq]
        ring

private noncomputable def jrTemplatePoly (R : Type*) [CommRing R] : R⟦X⟧ :=
  (X - 3 * X ^ 2 + X ^ 3) * (invOneSubPow R 3).val

private lemma jrTemplatePoly_pow (R : Type*) [CommRing R] (r : ℕ) :
    (jrTemplatePoly R) ^ r =
      (X - 3 * X ^ 2 + X ^ 3) ^ r * (invOneSubPow R (3 * r)).val := by
  rw [jrTemplatePoly, mul_pow, invOneSubPow_val_pow]

private lemma derivative_jrTemplatePoly_pow (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    d⁄dX ((jrTemplatePoly R) ^ r) =
      (r : R) • (X ^ (r - 1) * (1 - 3 * X + X ^ 2) ^ (r - 1) * (1 - 4 * X) *
        (invOneSubPow R (3 * r + 1)).val) := by
  rw [jrTemplatePoly_pow, Derivation.leibniz]
  have hd_base : d⁄dX (X - 3 * X ^ 2 + X ^ 3 : R⟦X⟧) = 1 - 6 * X + 3 * X ^ 2 := by
    have h3 : (3 : R⟦X⟧) * X ^ 2 = C (3 : R) * X ^ 2 := by simp [map_ofNat]
    rw [map_add, map_sub, derivative_X, h3, Derivation.leibniz, derivative_C, smul_zero,
      add_zero, smul_eq_mul, derivative_pow, derivative_X, mul_one, derivative_pow, derivative_X,
      mul_one, map_ofNat]
    ring
  have hd1 : d⁄dX ((X - 3 * X ^ 2 + X ^ 3 : R⟦X⟧) ^ r) =
      (r : R⟦X⟧) * (X - 3 * X ^ 2 + X ^ 3) ^ (r - 1) * (1 - 6 * X + 3 * X ^ 2) := by
    rw [derivative_pow, hd_base]
  have hd2 : d⁄dX ((invOneSubPow R (3 * r)).val) =
      ((3 * r : ℕ) : R) • (invOneSubPow R (3 * r + 1)).val :=
    derivative_invOneSubPow_val R (3 * r)
  have hrel : (invOneSubPow R (3 * r)).val =
      (1 - X) * (invOneSubPow R (3 * r + 1)).val := by
    have h := one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val R (3 * r) 1
    simpa only [pow_one] using h.symm
  have hsplit : X - 3 * X ^ 2 + X ^ 3 = X * (1 - 3 * X + X ^ 2 : R⟦X⟧) := by ring
  have hr1 : (X - 3 * X ^ 2 + X ^ 3 : R⟦X⟧) ^ r =
      (X - 3 * X ^ 2 + X ^ 3) ^ (r - 1) * (X - 3 * X ^ 2 + X ^ 3) := by
    cases r with
    | zero => omega
    | succ s => simp [pow_succ]
  rw [hd1, hd2, smul_eq_mul, smul_eq_mul]
  calc
    (X - 3 * X ^ 2 + X ^ 3) ^ r * (((3 * r : ℕ) : R) • (invOneSubPow R (3 * r + 1)).val) +
        (invOneSubPow R (3 * r)).val *
          ((r : R⟦X⟧) * (X - 3 * X ^ 2 + X ^ 3) ^ (r - 1) * (1 - 6 * X + 3 * X ^ 2))
      = ((X - 3 * X ^ 2 + X ^ 3) ^ (r - 1) * (X - 3 * X ^ 2 + X ^ 3)) *
            ((3 * (r : R⟦X⟧)) * (invOneSubPow R (3 * r + 1)).val) +
          ((1 - X) * (invOneSubPow R (3 * r + 1)).val) *
            ((r : R⟦X⟧) * (X - 3 * X ^ 2 + X ^ 3) ^ (r - 1) * (1 - 6 * X + 3 * X ^ 2)) := by
        rw [← hrel, hr1, Algebra.smul_def, PowerSeries.algebraMap_eq]
        simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat, map_natCast]
    _ = (r : R⟦X⟧) * ((X - 3 * X ^ 2 + X ^ 3) ^ (r - 1) *
          ((1 - X) * (1 - 6 * X + 3 * X ^ 2) + 3 * (X - 3 * X ^ 2 + X ^ 3)) *
          (invOneSubPow R (3 * r + 1)).val) := by ring
    _ = (r : R⟦X⟧) * (X ^ (r - 1) * (1 - 3 * X + X ^ 2) ^ (r - 1) * (1 - 4 * X) *
          (invOneSubPow R (3 * r + 1)).val) := by
        rw [hsplit, mul_pow]
        ring
    _ = (r : R) • (X ^ (r - 1) * (1 - 3 * X + X ^ 2) ^ (r - 1) * (1 - 4 * X) *
          (invOneSubPow R (3 * r + 1)).val) := by
        rw [Algebra.smul_def, PowerSeries.algebraMap_eq, map_natCast]

private lemma coeff_jrTemplatePoly_subst_jrParamT (m : ℕ) :
    coeff m ((jrTemplatePoly ℚ).subst (jrParamT ℚ)) = jrCoeff m := by
  have hT := hasSubst_jrParamT ℚ
  cases m with
  | zero =>
    have hT0 : MvPowerSeries.constantCoeff (jrParamT ℚ) = 0 := by
      rw [← constantCoeff_eq]
      exact constantCoeff_jrParamT ℚ
    have hz := constantCoeff_subst_of_constantCoeff_zero hT0 (jrTemplatePoly ℚ)
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq, hz]
    simp [jrTemplatePoly]
  | succ m =>
    have hLB := coeff_succ_subst_lagrangeSeries (invOneSubPow ℚ 3).val (jrTemplatePoly ℚ)
      (isUnit_constantCoeff_invOneSubPow ℚ 3) m
    rw [← jrParamT_def, ← pow_one (jrTemplatePoly ℚ),
      derivative_jrTemplatePoly_pow ℚ (by omega), Nat.sub_self, pow_zero, pow_zero, one_mul,
      one_mul, Nat.cast_one, one_smul, invOneSubPow_val_pow,
      show 3 * 1 + 1 = 4 by rfl, pow_one] at hLB
    have hexp : (invOneSubPow ℚ 4).val * (invOneSubPow ℚ (3 * (m + 1))).val =
        (invOneSubPow ℚ (3 * m + 7)).val := by
      rw [← Units.val_mul, ← invOneSubPow_add]
      congr 2
      omega
    have hLB' : coeff (m + 1) ((jrTemplatePoly ℚ).subst (jrParamT ℚ)) =
        (1 / ((m + 1 : ℕ) : ℚ)) *
          coeff m ((1 - 4 * X) * (invOneSubPow ℚ (3 * m + 7)).val) := by
      rw [hLB, Algebra.algebraMap_self, RingHom.id_apply, mul_assoc, hexp]
      push_cast
      rfl
    rw [hLB', sub_mul, one_mul, map_sub,
      show (4 * X : ℚ⟦X⟧) * (invOneSubPow ℚ (3 * m + 7)).val =
        (4 : ℚ⟦X⟧) * (X * (invOneSubPow ℚ (3 * m + 7)).val) by ring,
      coeff_ofNat_mul]
    rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ (3 * m + 7) (by omega)]
    cases m with
    | zero =>
      simp [jrCoeff_one]
    | succ k =>
      rw [coeff_succ_X_mul]
      have hk1 : coeff (k + 1) (mk fun n ↦ ((3 * (k + 1) + 7 - 1 + n).choose
          (3 * (k + 1) + 7 - 1) : ℚ)) = ((4 * k + 10).choose (3 * k + 9) : ℚ) := by
        rw [coeff_mk]
        congr 2; omega
      have hk0 : coeff k (mk fun n ↦ ((3 * (k + 1) + 7 - 1 + n).choose
          (3 * (k + 1) + 7 - 1) : ℚ)) = ((4 * k + 9).choose (3 * k + 9) : ℚ) := by
        rw [coeff_mk]
        congr 2; omega
      rw [hk1, hk0, jrCoeff_of_pos (by omega)]
      have hch1 : ((4 * k + 10).choose (3 * k + 9) : ℚ) *
          (((k + 1 : ℕ).factorial : ℚ) * ((3 * k + 9).factorial : ℚ)) =
          ((4 * k + 10).factorial : ℚ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : 3 * k + 9 ≤ 4 * k + 10)
        have hsub : 4 * k + 10 - (3 * k + 9) = k + 1 := by omega
        rw [hsub] at hnat
        have hnat' : (4 * k + 10).choose (3 * k + 9) * ((k + 1).factorial * (3 * k + 9).factorial) =
            (4 * k + 10).factorial := by
          calc
            _ = (4 * k + 10).choose (3 * k + 9) * (3 * k + 9).factorial * (k + 1).factorial := by
              ring
            _ = _ := hnat
        exact_mod_cast hnat'
      have hch0 : ((4 * k + 9).choose (3 * k + 9) : ℚ) *
          (((k : ℕ).factorial : ℚ) * ((3 * k + 9).factorial : ℚ)) =
          ((4 * k + 9).factorial : ℚ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : 3 * k + 9 ≤ 4 * k + 9)
        have hsub : 4 * k + 9 - (3 * k + 9) = k := by omega
        rw [hsub] at hnat
        have hnat' : (4 * k + 9).choose (3 * k + 9) * (k.factorial * (3 * k + 9).factorial) =
            (4 * k + 9).factorial := by
          calc
            _ = (4 * k + 9).choose (3 * k + 9) * (3 * k + 9).factorial * k.factorial := by ring
            _ = _ := hnat
        exact_mod_cast hnat'
      have hf4 : 4 * (k + 1 + 1) + 1 = 4 * k + 9 := by omega
      have h410 : ((4 * k + 10).factorial : ℚ) =
          (4 * k + 10) * ((4 * k + 9).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hk1f : ((k + 1 + 1 + 1).factorial : ℚ) =
          (k + 3) * (k + 2) * (k + 1) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hk2f : ((k + 1).factorial : ℚ) = (k + 1) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h3f : ((3 * k + 9).factorial : ℚ) =
          (3 * k + 9) * ((3 * (k + 1 + 1) + 2).factorial : ℚ) := by
        rw [show 3 * k + 9 = (3 * (k + 1 + 1) + 2) + 1 by omega, Nat.factorial_succ]
        push_cast
        ring
      have hfac1 : (k.factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac2 : ((3 * k + 9).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac3 : ((3 * (k + 1 + 1) + 2).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch1' : ((4 * k + 10).choose (3 * k + 9) : ℚ) =
          (4 * k + 10) * ((4 * k + 9).factorial : ℚ) /
            ((k + 1) * (k.factorial : ℚ) * ((3 * k + 9).factorial : ℚ)) := by
        rw [← h410, ← hch1, hk2f]
        field_simp
      have hch0' : ((4 * k + 9).choose (3 * k + 9) : ℚ) =
          ((4 * k + 9).factorial : ℚ) /
            ((k.factorial : ℚ) * ((3 * k + 9).factorial : ℚ)) := by
        rw [← hch0]
        field_simp
      rw [hch1', hch0', hf4, hk1f, h3f]
      push_cast
      field_simp
      ring

private lemma jrSeries_eq_jrTemplatePoly_subst (R : Type*) [CommRing R] [Algebra ℚ R] :
    jrSeries R = (jrTemplatePoly R).subst (jrParamT R) := by
  have hQ : jrSeries ℚ = (jrTemplatePoly ℚ).subst (jrParamT ℚ) := by
    ext m
    rw [coeff_jrSeries, Algebra.algebraMap_self, RingHom.id_apply,
      coeff_jrTemplatePoly_subst_jrParamT]
  have hmap := congrArg (PowerSeries.map (algebraMap ℚ R)) hQ
  rw [map_jrSeries] at hmap
  have hsubst_map :
      PowerSeries.map (algebraMap ℚ R) ((jrTemplatePoly ℚ).subst (jrParamT ℚ)) =
        ((jrTemplatePoly ℚ).map (algebraMap ℚ R)).subst ((jrParamT ℚ).map (algebraMap ℚ R)) :=
    map_subst (hasSubst_jrParamT ℚ) (jrTemplatePoly ℚ)
  rw [hsubst_map] at hmap
  have hTmap : (jrParamT ℚ).map (algebraMap ℚ R) = jrParamT R := by
    rw [jrParamT_def, jrParamT_def, map_lagrangeSeries]
    congr 1
    ext n
    simp [invOneSubPow]
  have hfmap : (jrTemplatePoly ℚ).map (algebraMap ℚ R) = jrTemplatePoly R := by
    rw [jrTemplatePoly, jrTemplatePoly, map_mul]
    congr 1
    · simp only [map_add, map_sub, map_X, map_mul, map_ofNat, map_pow]
    · ext n; simp [invOneSubPow]
  rw [hTmap, hfmap] at hmap
  exact hmap

/-- Lagrange–Bürmann parametric representation of $g(X)$:
$g(X) = (T - 3T^2 + T^3) \cdot ((1 - X)^{-3}).\mathrm{subst}(T)$, where $T(1 - T)^3 = X$. -/
theorem jrSeries_eq_param (R : Type*) [CommRing R] [Algebra ℚ R] :
    jrSeries R =
      (jrParamT R - 3 * jrParamT R ^ 2 + jrParamT R ^ 3) *
        (invOneSubPow R 3).val.subst (jrParamT R) := by
  rw [jrSeries_eq_jrTemplatePoly_subst, jrTemplatePoly, ← coe_substAlgHom (hasSubst_jrParamT R),
    map_mul, map_add, map_sub, map_mul, map_ofNat, map_pow, map_pow, substAlgHom_X,
    coe_substAlgHom]

/-- General Lagrange–Bürmann coefficient formula for $[X^{m+1}](g(X)^r)$ ($r \ge 1$, $m \ge 0$):
$$(m + 1)\, [X^{m+1}]\bigl(g(X)^r\bigr) = r\, [X^m]\Bigl(X^{r-1} (1 - 3X + X^2)^{r-1} (1 - 4X)
(1 - X)^{-(3m + 3r + 4)}\Bigr).$$ -/
theorem coeff_jrSeries_pow_lagrange (R : Type*) [CommRing R] [Algebra ℚ R]
    {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    coeff (m + 1) ((jrSeries R) ^ r) =
      algebraMap ℚ R ((r : ℚ) / (m + 1 : ℚ)) *
        coeff m (X ^ (r - 1) * (1 - 3 * X + X ^ 2) ^ (r - 1) * (1 - 4 * X) *
          (invOneSubPow R (3 * m + 3 * r + 4)).val) := by
  have hT := hasSubst_jrParamT R
  have hpow : (jrSeries R) ^ r = ((jrTemplatePoly R) ^ r).subst (jrParamT R) := by
    rw [jrSeries_eq_jrTemplatePoly_subst, ← coe_substAlgHom hT, ← map_pow, coe_substAlgHom]
  rw [hpow, jrParamT_def, coeff_succ_subst_lagrangeSeries _ _ _ m,
    derivative_jrTemplatePoly_pow R hr, invOneSubPow_val_pow]
  have hsmul :
      ((r : R) • (X ^ (r - 1) * (1 - 3 * X + X ^ 2) ^ (r - 1) * (1 - 4 * X) *
          (invOneSubPow R (3 * r + 1)).val)) * (invOneSubPow R (3 * (m + 1))).val =
        C (r : R) * (X ^ (r - 1) * (1 - 3 * X + X ^ 2) ^ (r - 1) * (1 - 4 * X) *
          (invOneSubPow R (3 * m + 3 * r + 4)).val) := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq]
    have hexp : (invOneSubPow R (3 * r + 1)).val * (invOneSubPow R (3 * (m + 1))).val =
        (invOneSubPow R (3 * m + 3 * r + 4)).val := by
      rw [← Units.val_mul, ← invOneSubPow_add]
      congr 2
      omega
    calc
      C (r : R) * (X ^ (r - 1) * (1 - 3 * X + X ^ 2) ^ (r - 1) * (1 - 4 * X) *
            (invOneSubPow R (3 * r + 1)).val) * (invOneSubPow R (3 * (m + 1))).val
        = C (r : R) * (X ^ (r - 1) * (1 - 3 * X + X ^ 2) ^ (r - 1) * (1 - 4 * X) *
            ((invOneSubPow R (3 * r + 1)).val * (invOneSubPow R (3 * (m + 1))).val)) := by ring
      _ = _ := by rw [hexp]
  rw [hsmul, coeff_C_mul, ← mul_assoc]
  have hcast : (r : R) = algebraMap ℚ R (r : ℚ) := by simp
  have h1 : (algebraMap ℚ R (1 / ((m : ℚ) + 1)) * algebraMap ℚ R (r : ℚ)) =
      algebraMap ℚ R ((r : ℚ) / (m + 1 : ℚ)) := by
    rw [← map_mul]; congr 1; ring
  rw [hcast, h1]

end Papers.arxiv_2402_05938
