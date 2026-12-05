module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Solving Functional Equations Dear to W.T. Tutte using the Naive (yet fullly rigorous!) Guess
   And Check Method", arXiv:2403.07009, https://arxiv.org/abs/2403.07009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Derivative
public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.Operator
public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.RingTheory.PowerSeries.DFinite

import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Quartic Tree Series and Tutte's Parametric Generating Function

This module develops the formal power series theory of the quartic tree series
`w(X) = 1 + X w(X)^4` (realized via `PowerSeries.raneyCatalanSeries 4`) and Tutte's univariate
generating function `g(X) = 2 w(X)^2 - w(X)^3` enumerating planar triangulations with a triangular
boundary (`arXiv:2403.07009v1`).

## Main declarations

* `Papers.«arxiv-2403.07009».quarticTreeSeries`,
  `Papers.«arxiv-2403.07009».quarticTreeSeries_eq`,
  `Papers.«arxiv-2403.07009».eq_quarticTreeSeries_of_eq`,
  `Papers.«arxiv-2403.07009».isUnit_quarticTreeSeries`: alias for the scalar cast of
  `PowerSeries.raneyCatalanSeries 4`, its functional equation, uniqueness, and invertibility.
* `Papers.«arxiv-2403.07009».derivative_quarticTreeSeries`,
  `Papers.«arxiv-2403.07009».add_three_mul_derivative_quarticTreeSeries_pow`,
  `Papers.«arxiv-2403.07009».mul_coeff_quarticTreeSeries_pow_succ`,
  `Papers.«arxiv-2403.07009».factorial_mul_coeff_quarticTreeSeries_pow`,
  `Papers.«arxiv-2403.07009».factorial_mul_coeff_quarticTreeSeries_pow_ring`: differential
  recurrence and Raney / Fuss–Catalan closed form for `w(X)^k` (`k ≥ 1`).
* `Papers.«arxiv-2403.07009».tutteParamUnivar`, `Papers.«arxiv-2403.07009».tutteParamUnivar_def`,
  `Papers.«arxiv-2403.07009».coeff_tutteParamUnivar`,
  `Papers.«arxiv-2403.07009».constantCoeff_tutteParamUnivar`,
  `Papers.«arxiv-2403.07009».map_tutteParamUnivar`,
  `Papers.«arxiv-2403.07009».factorial_mul_coeff_tutteParamUnivar`,
  `Papers.«arxiv-2403.07009».coeff_tutteParamUnivar_eq_div`,
  `Papers.«arxiv-2403.07009».coeff_tutteParamUnivar_eq_prod_div`,
  `Papers.«arxiv-2403.07009».tutteParamUnivar_eq_one_add_X_add`: Tutte's parametric series
  `g(X) = 2 w(X)^2 - w(X)^3` and its closed-form coefficients.
* `Papers.«arxiv-2403.07009».recurrence_coeff_tutteParamUnivar`,
  `Papers.«arxiv-2403.07009».algebraic_tutteParamUnivar`,
  `Papers.«arxiv-2403.07009».isDFinite_tutteParamUnivar`,
  `Papers.«arxiv-2403.07009».eulerODE_tutteParamUnivar`: first-order polynomial recurrence,
  quartic algebraic equation, D-finiteness over arbitrary field extensions, and third-order
  Euler-operator differential equation for `g(X)` using `PowerSeries.eulerTheta`.

## Source correspondence

* `main.tex` (`arXiv:2403.07009v1`), Sections
  "W.T. Tutte's functional equation" and "Our Way": closed-form expansion, algebraic equation,
  holonomic ODE, and linear recurrence for `g(x) = ψ(x, 0)`.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2403_07009

/-! ### Quartic tree series `w = 1 + X * w ^ 4` -/

/-- The quartic tree power series `w(X) = ∑_{n ≥ 0} C_n^{(4)} X^n` over `R`, obtained by scalar
cast from `PowerSeries.raneyCatalanSeries 4`. -/
noncomputable abbrev quarticTreeSeries (R : Type*) [CommSemiring R] : PowerSeries R :=
  (PowerSeries.raneyCatalanSeries 4).map (Nat.castRingHom R)

private theorem quarticTreeSeries_nat :
    quarticTreeSeries ℕ = PowerSeries.raneyCatalanSeries 4 := by
  ext n
  simp [quarticTreeSeries]

private theorem constantCoeff_quarticTreeSeries (R : Type*) [CommSemiring R] :
    PowerSeries.constantCoeff (quarticTreeSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, quarticTreeSeries, PowerSeries.coeff_map,
    PowerSeries.coeff_raneyCatalanSeries, Nat.raneyCatalan_zero_right, map_one]

private theorem map_quarticTreeSeries {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) :
    PowerSeries.map f (quarticTreeSeries R) = quarticTreeSeries S := by
  ext n
  simp [quarticTreeSeries]

/-- Functional equation `w = 1 + X * w ^ 4` satisfied by `quarticTreeSeries R`. -/
theorem quarticTreeSeries_eq (R : Type*) [CommSemiring R] :
    quarticTreeSeries R = 1 + PowerSeries.X * quarticTreeSeries R ^ 4 := by
  simpa [quarticTreeSeries] using
    congrArg (PowerSeries.map (Nat.castRingHom R))
      (PowerSeries.raneyCatalanSeries_eq_one_add_X_mul_pow 4)

/-- Uniqueness of the formal power series solution to `w = 1 + X * w ^ 4`. -/
theorem eq_quarticTreeSeries_of_eq {R : Type*} [CommRing R] {w : PowerSeries R}
    (hw : w = 1 + PowerSeries.X * w ^ 4) : w = quarticTreeSeries R :=
  (PowerSeries.eq_map_raneyCatalanSeries_iff 4).mpr hw

/-- Over any commutative ring `R`, `quarticTreeSeries R` is a unit because its constant term is
`1`. -/
theorem isUnit_quarticTreeSeries (R : Type*) [CommRing R] : IsUnit (quarticTreeSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (constantCoeff_quarticTreeSeries R ▸ isUnit_one)

/-! ### Differential identity and Raney/Fuss-Catalan closed form for `w ^ k` -/

/-- Differentiating `w = 1 + X * w ^ 4` gives `w' = w ^ 4 + 4 * X * w ^ 3 * w'`. -/
theorem derivative_quarticTreeSeries (R : Type*) [CommSemiring R] :
    d⁄dX (quarticTreeSeries R) =
      quarticTreeSeries R ^ 4 +
        4 * PowerSeries.X * quarticTreeSeries R ^ 3 * d⁄dX (quarticTreeSeries R) := by
  conv_lhs => rw [quarticTreeSeries_eq R]
  rw [map_add, PowerSeries.derivative_one, zero_add, (d⁄dX).leibniz, smul_eq_mul, smul_eq_mul,
    PowerSeries.derivative_X, mul_one, PowerSeries.derivative_pow]
  ring

/-- Weighted differential identity relating `d⁄dX (w ^ k)` and `d⁄dX (w ^ (k + 3))` for `k ≥ 1`.
-/
theorem add_three_mul_derivative_quarticTreeSeries_pow (R : Type*) [CommSemiring R] (k : ℕ)
    (hk : 1 ≤ k) :
    ((k + 3 : ℕ) : R) • d⁄dX (quarticTreeSeries R ^ k) =
      (k * (k + 3) : ℕ) • quarticTreeSeries R ^ (k + 3) +
        (4 * k : ℕ) • (PowerSeries.X * d⁄dX (quarticTreeSeries R ^ (k + 3))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  set w := quarticTreeSeries R
  have h1 : d⁄dX (w ^ (m + 1)) = ((m + 1 : ℕ) : R⟦X⟧) * w ^ m * d⁄dX w := by
    rw [PowerSeries.derivative_pow, Nat.add_sub_cancel]
  have h2 : d⁄dX (w ^ (m + 1 + 3)) = ((m + 4 : ℕ) : R⟦X⟧) * w ^ (m + 3) * d⁄dX w := by
    rw [PowerSeries.derivative_pow, show m + 1 + 3 - 1 = m + 3 by omega,
      show m + 1 + 3 = m + 4 by omega]
  rw [h1, h2]
  simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hd : d⁄dX w = w ^ 4 + 4 * PowerSeries.X * w ^ 3 * d⁄dX w :=
    derivative_quarticTreeSeries R
  calc
    ((m + 1 + 3 : ℕ) : R⟦X⟧) * (((m + 1 : ℕ) : R⟦X⟧) * w ^ m * d⁄dX w)
      = ((m + 4 : ℕ) : R⟦X⟧) * ((m + 1 : ℕ) : R⟦X⟧) * w ^ m * d⁄dX w := by push_cast; ring
    _ = ((m + 4 : ℕ) : R⟦X⟧) * ((m + 1 : ℕ) : R⟦X⟧) * w ^ m *
          (w ^ 4 + 4 * PowerSeries.X * w ^ 3 * d⁄dX w) := by conv_lhs => rw [hd]
    _ = (((m + 1) * (m + 1 + 3) : ℕ) : R⟦X⟧) * w ^ (m + 1 + 3) +
          ((4 * (m + 1) : ℕ) : R⟦X⟧) *
            (PowerSeries.X * (((m + 4 : ℕ) : R⟦X⟧) * w ^ (m + 3) * d⁄dX w)) := by
        push_cast; ring

/-- Coefficient recurrence relating `[X^(n+1)] w^k` and `[X^n] w^(k+3)` over `ℕ` for `k ≥ 1`. -/
theorem mul_coeff_quarticTreeSeries_pow_succ (k n : ℕ) (hk : 1 ≤ k) :
    (k + 3) * (n + 1) * PowerSeries.coeff (n + 1) (quarticTreeSeries ℕ ^ k) =
      k * (4 * n + k + 3) * PowerSeries.coeff n (quarticTreeSeries ℕ ^ (k + 3)) := by
  have h := congrArg (PowerSeries.coeff n)
    (add_three_mul_derivative_quarticTreeSeries_pow ℕ k hk)
  simp only [Nat.cast_id, map_add, PowerSeries.coeff_smul, map_nsmul, smul_eq_mul] at h
  rw [PowerSeries.coeff_derivative] at h
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, add_zero] at h
    set a := PowerSeries.coeff 1 (quarticTreeSeries ℕ ^ k)
    set b := PowerSeries.coeff 0 (quarticTreeSeries ℕ ^ (k + 3))
    calc
      (k + 3) * (0 + 1) * a = (k + 3) * (a * ((0 : ℕ) + 1)) := by ring
      _ = k * (k + 3) * b := h
      _ = k * (4 * 0 + k + 3) * b := by ring
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h
    simp only [Nat.cast_id] at h
    set a := PowerSeries.coeff (m + 1 + 1) (quarticTreeSeries ℕ ^ k)
    set b := PowerSeries.coeff (m + 1) (quarticTreeSeries ℕ ^ (k + 3))
    calc
      (k + 3) * (m + 1 + 1) * a = (k + 3) * (a * (m + 1 + 1)) := by ring
      _ = k * (k + 3) * b + 4 * k * (b * (m + 1)) := h
      _ = k * (4 * (m + 1) + k + 3) * b := by ring

/-- Raney / Fuss–Catalan closed form `n ! (3n + k)! [X^n] w^k = k (4n + k - 1)!` over `ℕ`
for `k ≥ 1`. -/
theorem factorial_mul_coeff_quarticTreeSeries_pow (k n : ℕ) (hk : 1 ≤ k) :
    n.factorial * (3 * n + k).factorial * PowerSeries.coeff n (quarticTreeSeries ℕ ^ k) =
      k * (4 * n + k - 1).factorial := by
  induction n generalizing k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_quarticTreeSeries,
      one_pow]
    simp only [Nat.factorial_zero, one_mul, mul_zero, zero_add, mul_one]
    exact (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
  | succ n ih =>
    apply Nat.mul_left_cancel (by positivity : 0 < (k + 3) * (n + 1))
    have hrec := mul_coeff_quarticTreeSeries_pow_succ k n hk
    have hih := ih (k + 3) (by omega)
    have h3 : 3 * (n + 1) + k = 3 * n + (k + 3) := by omega
    have h4 : 4 * (n + 1) + k - 1 = (4 * n + (k + 3) - 1) + 1 := by omega
    calc
      (k + 3) * (n + 1) *
          ((n + 1).factorial * (3 * (n + 1) + k).factorial *
            PowerSeries.coeff (n + 1) (quarticTreeSeries ℕ ^ k))
        = (n + 1) * n.factorial * (3 * n + (k + 3)).factorial *
            ((k + 3) * (n + 1) * PowerSeries.coeff (n + 1) (quarticTreeSeries ℕ ^ k)) := by
          rw [Nat.factorial_succ, h3]; ring
      _ = (n + 1) * n.factorial * (3 * n + (k + 3)).factorial *
            (k * (4 * n + k + 3) * PowerSeries.coeff n (quarticTreeSeries ℕ ^ (k + 3))) := by
          rw [hrec]
      _ = (n + 1) * k * (4 * n + k + 3) *
            (n.factorial * (3 * n + (k + 3)).factorial *
              PowerSeries.coeff n (quarticTreeSeries ℕ ^ (k + 3))) := by ring
      _ = (n + 1) * k * (4 * n + k + 3) * ((k + 3) * (4 * n + (k + 3) - 1).factorial) := by
          rw [hih]
      _ = (k + 3) * (n + 1) *
            (k * ((4 * n + (k + 3) - 1 + 1) * (4 * n + (k + 3) - 1).factorial)) := by
          have hadd : 4 * n + k + 3 = 4 * n + (k + 3) - 1 + 1 := by omega
          rw [hadd]; ring
      _ = (k + 3) * (n + 1) * (k * (4 * (n + 1) + k - 1).factorial) := by
          rw [← Nat.factorial_succ, ← h4]

/-- Raney / Fuss–Catalan closed form `n ! (3n + k)! [X^n] w^k = k (4n + k - 1)!` over any
commutative ring `R` for `k ≥ 1`. -/
theorem factorial_mul_coeff_quarticTreeSeries_pow_ring (R : Type*) [CommRing R] (k n : ℕ)
    (hk : 1 ≤ k) :
    ((n.factorial * (3 * n + k).factorial : ℕ) : R) *
        PowerSeries.coeff n (quarticTreeSeries R ^ k) =
      ((k * (4 * n + k - 1).factorial : ℕ) : R) := by
  have hmap : quarticTreeSeries R = PowerSeries.map (Nat.castRingHom R) (quarticTreeSeries ℕ) := by
    rw [quarticTreeSeries_nat]
  rw [hmap, ← map_pow, PowerSeries.coeff_map, eq_natCast, ← Nat.cast_mul,
    factorial_mul_coeff_quarticTreeSeries_pow k n hk]

/-! ### Tutte's parametric univariate series `g = 2 * w ^ 2 - w ^ 3` -/

/-- Tutte's univariate parametric generating function `g(X) = 2 w(X)^2 - w(X)^3`. -/
noncomputable def tutteParamUnivar (R : Type*) [CommRing R] : PowerSeries R :=
  2 * quarticTreeSeries R ^ 2 - quarticTreeSeries R ^ 3

/-- Unfolding lemma for `tutteParamUnivar`. -/
theorem tutteParamUnivar_def (R : Type*) [CommRing R] :
    tutteParamUnivar R = 2 * quarticTreeSeries R ^ 2 - quarticTreeSeries R ^ 3 := by
  rfl

/-- Coefficient extraction for `tutteParamUnivar`. -/
@[simp]
theorem coeff_tutteParamUnivar (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (tutteParamUnivar R) =
      2 * PowerSeries.coeff n (quarticTreeSeries R ^ 2) -
        PowerSeries.coeff n (quarticTreeSeries R ^ 3) := by
  simp [tutteParamUnivar]

/-- Constant coefficient of `tutteParamUnivar` is `1`. -/
@[simp]
theorem constantCoeff_tutteParamUnivar (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (tutteParamUnivar R) = 1 := by
  simp only [tutteParamUnivar, map_sub, map_mul, map_pow, map_ofNat,
    constantCoeff_quarticTreeSeries]
  norm_num

/-- Coefficientwise ring homomorphisms map `tutteParamUnivar R` to `tutteParamUnivar S`. -/
@[simp]
theorem map_tutteParamUnivar {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (tutteParamUnivar R) = tutteParamUnivar S := by
  simp only [tutteParamUnivar, map_sub, map_mul, map_pow, map_ofNat, map_quarticTreeSeries]

private theorem factorial_mul_coeff_sq_nat (n : ℕ) :
    (n + 1).factorial * (3 * n + 2).factorial *
        PowerSeries.coeff n (quarticTreeSeries ℕ ^ 2) =
      2 * (n + 1) * (4 * n + 1).factorial := by
  have h2 := factorial_mul_coeff_quarticTreeSeries_pow 2 n (by omega)
  rw [show 4 * n + 2 - 1 = 4 * n + 1 by omega] at h2
  calc
    (n + 1).factorial * (3 * n + 2).factorial *
        PowerSeries.coeff n (quarticTreeSeries ℕ ^ 2)
      = (n + 1) * (n.factorial * (3 * n + 2).factorial *
          PowerSeries.coeff n (quarticTreeSeries ℕ ^ 2)) := by
        rw [Nat.factorial_succ]; ring
    _ = (n + 1) * (2 * (4 * n + 1).factorial) := by rw [h2]
    _ = 2 * (n + 1) * (4 * n + 1).factorial := by ring

private theorem factorial_mul_coeff_cube_nat (n : ℕ) :
    (n + 1).factorial * (3 * n + 2).factorial *
        PowerSeries.coeff n (quarticTreeSeries ℕ ^ 3) =
      (4 * n + 2).factorial := by
  apply Nat.mul_left_cancel (by positivity : 0 < 3)
  have h3 := factorial_mul_coeff_quarticTreeSeries_pow 3 n (by omega)
  rw [show 4 * n + 3 - 1 = 4 * n + 2 by omega] at h3
  have hfac : (3 * n + 3).factorial = 3 * (n + 1) * (3 * n + 2).factorial := by
    rw [show 3 * n + 3 = (3 * n + 2) + 1 by omega, Nat.factorial_succ]
    ring
  calc
    3 * ((n + 1).factorial * (3 * n + 2).factorial *
        PowerSeries.coeff n (quarticTreeSeries ℕ ^ 3))
      = n.factorial * (3 * (n + 1) * (3 * n + 2).factorial) *
          PowerSeries.coeff n (quarticTreeSeries ℕ ^ 3) := by
        rw [Nat.factorial_succ]; ring
    _ = n.factorial * (3 * n + 3).factorial *
          PowerSeries.coeff n (quarticTreeSeries ℕ ^ 3) := by rw [← hfac]
    _ = 3 * (4 * n + 2).factorial := h3

/-- Closed-form factorial identity `(n + 1)! (3n + 2)! [X^n] g = 2 (4n + 1)!` over any
commutative ring `R`. -/
theorem factorial_mul_coeff_tutteParamUnivar (R : Type*) [CommRing R] (n : ℕ) :
    (((n + 1).factorial * (3 * n + 2).factorial : ℕ) : R) *
        PowerSeries.coeff n (tutteParamUnivar R) =
      2 * ((4 * n + 1).factorial : R) := by
  have hmap : quarticTreeSeries R = PowerSeries.map (Nat.castRingHom R) (quarticTreeSeries ℕ) := by
    rw [quarticTreeSeries_nat]
  have hsq : (((n + 1).factorial * (3 * n + 2).factorial : ℕ) : R) *
      PowerSeries.coeff n (quarticTreeSeries R ^ 2) =
      2 * ((n : R) + 1) * ((4 * n + 1).factorial : R) := by
    rw [hmap, ← map_pow, PowerSeries.coeff_map, eq_natCast, ← Nat.cast_mul,
      factorial_mul_coeff_sq_nat n]
    push_cast; ring
  have hcube : (((n + 1).factorial * (3 * n + 2).factorial : ℕ) : R) *
      PowerSeries.coeff n (quarticTreeSeries R ^ 3) =
      ((4 * n + 2).factorial : R) := by
    rw [hmap, ← map_pow, PowerSeries.coeff_map, eq_natCast, ← Nat.cast_mul,
      factorial_mul_coeff_cube_nat n]
  have hfac42 : ((4 * n + 2).factorial : R) = (4 * (n : R) + 2) * ((4 * n + 1).factorial : R) := by
    have hn42 : (4 * n + 2).factorial = (4 * n + 2) * (4 * n + 1).factorial := by
      rw [show 4 * n + 2 = (4 * n + 1) + 1 by omega, Nat.factorial_succ]
    rw [hn42, Nat.cast_mul]
    push_cast
    ring
  rw [coeff_tutteParamUnivar, mul_sub, mul_left_comm, hsq, hcube, hfac42]
  ring

/-- Closed-form division expression for `[X^n] g` over any field of characteristic zero. -/
theorem coeff_tutteParamUnivar_eq_div (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    PowerSeries.coeff n (tutteParamUnivar K) =
      2 * ((4 * n + 1).factorial : K) /
        (((n + 1).factorial * (3 * n + 2).factorial : ℕ) : K) := by
  have hden : (((n + 1).factorial * (3 * n + 2).factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by positivity)
  rw [eq_div_iff hden, mul_comm, factorial_mul_coeff_tutteParamUnivar]

private theorem factorial_eq_factorial_mul_prod_Icc (a b : ℕ) (hab : a ≤ b) :
    b.factorial = a.factorial * ∏ k ∈ Finset.Icc (a + 1) b, k := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one]
    · have hab' : a ≤ b := by omega
      have hins : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hins, Finset.prod_insert (by simp), Nat.factorial_succ, ih hab']
      ring

/-- Tutte's rising-product formula `[X^n] g = 2 (3n + 3)⋯(4n + 1) / (n + 1)!` for `n ≥ 1`. -/
theorem coeff_tutteParamUnivar_eq_prod_div (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    PowerSeries.coeff n (tutteParamUnivar K) =
      2 * (∏ k ∈ Finset.Icc (3 * n + 3) (4 * n + 1), (k : K)) / ((n + 1).factorial : K) := by
  rw [coeff_tutteParamUnivar_eq_div]
  have hfac : (4 * n + 1).factorial =
      (3 * n + 2).factorial * ∏ k ∈ Finset.Icc (3 * n + 3) (4 * n + 1), k := by
    simpa [show 3 * n + 2 + 1 = 3 * n + 3 by omega] using
      factorial_eq_factorial_mul_prod_Icc (3 * n + 2) (4 * n + 1) (by omega)
  have hfacK : ((4 * n + 1).factorial : K) =
      ((3 * n + 2).factorial : K) * ∏ k ∈ Finset.Icc (3 * n + 3) (4 * n + 1), (k : K) := by
    rw [hfac, Nat.cast_mul, Nat.cast_prod]
  have hden1 : ((n + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hden2 : ((3 * n + 2).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [hfacK, Nat.cast_mul]
  field_simp

/-- Tutte's explicit series expansion
`g = 1 + X + 2 ∑_{n ≥ 2} ((3n + 3)⋯(4n + 1) / (n + 1)!) X^n`. -/
theorem tutteParamUnivar_eq_one_add_X_add (K : Type*) [Field K] [CharZero K] :
    tutteParamUnivar K =
      1 + PowerSeries.X +
        PowerSeries.mk (fun n ↦
          if n < 2 then 0
          else 2 * (∏ k ∈ Finset.Icc (3 * n + 3) (4 * n + 1), (k : K)) /
            ((n + 1).factorial : K)) := by
  ext n
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_tutteParamUnivar,
      map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, add_zero,
      PowerSeries.constantCoeff_mk, Nat.ofNat_pos, ↓reduceIte]
  · rw [coeff_tutteParamUnivar_eq_prod_div K le_rfl]
    simp only [Nat.reduceAdd, Finset.Icc_eq_empty (by decide : ¬ 6 ≤ 5),
      Finset.prod_empty, mul_one, Nat.factorial_two, Nat.cast_ofNat, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, div_self, map_add, PowerSeries.coeff_one,
      one_ne_zero, ↓reduceIte, PowerSeries.coeff_one_X, zero_add, PowerSeries.coeff_mk,
      Nat.one_lt_ofNat, add_zero]
  · rw [coeff_tutteParamUnivar_eq_prod_div K (by omega)]
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have hnot : ¬ n < 2 := by omega
    simp only [map_add, PowerSeries.coeff_one, hn0, ↓reduceIte, PowerSeries.coeff_X, hn1,
      add_zero, zero_add, PowerSeries.coeff_mk, hnot]

private theorem recurrence_coeff_tutteParamUnivar_int (n : ℕ) :
    3 * ((n : ℤ) + 2) * (3 * (n : ℤ) + 4) * (3 * (n : ℤ) + 5) *
        PowerSeries.coeff (n + 1) (tutteParamUnivar ℤ) =
      8 * (2 * (n : ℤ) + 1) * (4 * (n : ℤ) + 3) * (4 * (n : ℤ) + 5) *
        PowerSeries.coeff n (tutteParamUnivar ℤ) := by
  have hden : (((n + 1) * (n + 1).factorial * (3 * n + 2).factorial : ℕ) : ℤ) ≠ 0 := by
    positivity
  apply mul_left_cancel₀ hden
  have h0 := factorial_mul_coeff_tutteParamUnivar ℤ n
  have h1 := factorial_mul_coeff_tutteParamUnivar ℤ (n + 1)
  have hfac_n : (n + 1 + 1).factorial = (n + 2) * (n + 1).factorial := by
    rw [show n + 1 + 1 = (n + 1) + 1 by omega, Nat.factorial_succ]
  have hfac_3n : (3 * (n + 1) + 2).factorial =
      3 * (n + 1) * (3 * n + 4) * (3 * n + 5) * (3 * n + 2).factorial := by
    rw [show 3 * (n + 1) + 2 = (3 * n + 4) + 1 by omega, Nat.factorial_succ,
      show 3 * n + 4 = (3 * n + 3) + 1 by omega, Nat.factorial_succ,
      show 3 * n + 3 = (3 * n + 2) + 1 by omega, Nat.factorial_succ]
    ring
  have hfac_4n : (4 * (n + 1) + 1).factorial =
      8 * (n + 1) * (2 * n + 1) * (4 * n + 3) * (4 * n + 5) * (4 * n + 1).factorial := by
    rw [show 4 * (n + 1) + 1 = (4 * n + 4) + 1 by omega, Nat.factorial_succ,
      show 4 * n + 4 = (4 * n + 3) + 1 by omega, Nat.factorial_succ,
      show 4 * n + 3 = (4 * n + 2) + 1 by omega, Nat.factorial_succ,
      show 4 * n + 2 = (4 * n + 1) + 1 by omega, Nat.factorial_succ]
    ring
  have hL : (((n + 1) * (n + 1).factorial * (3 * n + 2).factorial : ℕ) : ℤ) *
      (3 * ((n : ℤ) + 2) * (3 * (n : ℤ) + 4) * (3 * (n : ℤ) + 5)) =
      (((n + 1 + 1).factorial * (3 * (n + 1) + 2).factorial : ℕ) : ℤ) := by
    rw [hfac_n, hfac_3n]
    push_cast
    ring
  calc
    (((n + 1) * (n + 1).factorial * (3 * n + 2).factorial : ℕ) : ℤ) *
        (3 * ((n : ℤ) + 2) * (3 * (n : ℤ) + 4) * (3 * (n : ℤ) + 5) *
          PowerSeries.coeff (n + 1) (tutteParamUnivar ℤ))
      = ((((n + 1) * (n + 1).factorial * (3 * n + 2).factorial : ℕ) : ℤ) *
          (3 * ((n : ℤ) + 2) * (3 * (n : ℤ) + 4) * (3 * (n : ℤ) + 5))) *
          PowerSeries.coeff (n + 1) (tutteParamUnivar ℤ) := by ring
    _ = (((n + 1 + 1).factorial * (3 * (n + 1) + 2).factorial : ℕ) : ℤ) *
          PowerSeries.coeff (n + 1) (tutteParamUnivar ℤ) := by rw [hL]
    _ = 2 * ((4 * (n + 1) + 1).factorial : ℤ) := h1
    _ = (8 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) * (4 * (n : ℤ) + 3) * (4 * (n : ℤ) + 5)) *
          (2 * ((4 * n + 1).factorial : ℤ)) := by
        rw [hfac_4n]
        push_cast
        ring
    _ = (8 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) * (4 * (n : ℤ) + 3) * (4 * (n : ℤ) + 5)) *
          ((((n + 1).factorial * (3 * n + 2).factorial : ℕ) : ℤ) *
            PowerSeries.coeff n (tutteParamUnivar ℤ)) := by rw [← h0]
    _ = (((n + 1) * (n + 1).factorial * (3 * n + 2).factorial : ℕ) : ℤ) *
          (8 * (2 * (n : ℤ) + 1) * (4 * (n : ℤ) + 3) * (4 * (n : ℤ) + 5) *
            PowerSeries.coeff n (tutteParamUnivar ℤ)) := by push_cast; ring

/-- First-order polynomial recurrence satisfied by the coefficients of `tutteParamUnivar R`. -/
theorem recurrence_coeff_tutteParamUnivar (R : Type*) [CommRing R] (n : ℕ) :
    3 * ((n : R) + 2) * (3 * (n : R) + 4) * (3 * (n : R) + 5) *
        PowerSeries.coeff (n + 1) (tutteParamUnivar R) =
      8 * (2 * (n : R) + 1) * (4 * (n : R) + 3) * (4 * (n : R) + 5) *
        PowerSeries.coeff n (tutteParamUnivar R) := by
  have hmap : tutteParamUnivar R = PowerSeries.map (Int.castRingHom R) (tutteParamUnivar ℤ) := by
    simp
  rw [hmap, PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast, eq_intCast]
  have hint := congrArg (Int.castRingHom R) (recurrence_coeff_tutteParamUnivar_int n)
  simpa using hint

/-- Degree-4 algebraic equation satisfied by `tutteParamUnivar R` over any commutative ring `R`. -/
theorem algebraic_tutteParamUnivar (R : Type*) [CommRing R] :
    let g := tutteParamUnivar R
    PowerSeries.X ^ 3 * g ^ 4 + 3 * PowerSeries.X ^ 2 * g ^ 3 +
      (8 * PowerSeries.X ^ 2 + 3 * PowerSeries.X) * g ^ 2 +
      (1 - 20 * PowerSeries.X) * g + (16 * PowerSeries.X - 1) = 0 := by
  intro g
  set w := quarticTreeSeries R
  have hx : PowerSeries.X * w ^ 4 = w - 1 :=
    eq_sub_iff_add_eq'.mpr (quarticTreeSeries_eq R).symm
  have hmul : w ^ 12 * (PowerSeries.X ^ 3 * g ^ 4 + 3 * PowerSeries.X ^ 2 * g ^ 3 +
      (8 * PowerSeries.X ^ 2 + 3 * PowerSeries.X) * g ^ 2 +
      (1 - 20 * PowerSeries.X) * g + (16 * PowerSeries.X - 1)) = 0 := by
    calc
      w ^ 12 * (PowerSeries.X ^ 3 * g ^ 4 + 3 * PowerSeries.X ^ 2 * g ^ 3 +
          (8 * PowerSeries.X ^ 2 + 3 * PowerSeries.X) * g ^ 2 +
          (1 - 20 * PowerSeries.X) * g + (16 * PowerSeries.X - 1))
        = (PowerSeries.X * w ^ 4) ^ 3 * g ^ 4 +
            3 * w ^ 4 * (PowerSeries.X * w ^ 4) ^ 2 * g ^ 3 +
            (8 * w ^ 4 * (PowerSeries.X * w ^ 4) ^ 2 +
              3 * w ^ 8 * (PowerSeries.X * w ^ 4)) * g ^ 2 +
            (w ^ 12 - 20 * w ^ 8 * (PowerSeries.X * w ^ 4)) * g +
            (16 * w ^ 8 * (PowerSeries.X * w ^ 4) - w ^ 12) := by ring
      _ = (w - 1) ^ 3 * (2 * w ^ 2 - w ^ 3) ^ 4 +
            3 * w ^ 4 * (w - 1) ^ 2 * (2 * w ^ 2 - w ^ 3) ^ 3 +
            (8 * w ^ 4 * (w - 1) ^ 2 + 3 * w ^ 8 * (w - 1)) * (2 * w ^ 2 - w ^ 3) ^ 2 +
            (w ^ 12 - 20 * w ^ 8 * (w - 1)) * (2 * w ^ 2 - w ^ 3) +
            (16 * w ^ 8 * (w - 1) - w ^ 12) := by rw [hx]; rfl
      _ = 0 := by ring
  exact ((isUnit_quarticTreeSeries R).pow 12).mul_right_eq_zero.mp hmul

/-- Over any field extension `k → K`, `tutteParamUnivar K` is D-finite over `k`. -/
theorem isDFinite_tutteParamUnivar (k K : Type*) [Field k] [Field K] [Algebra k K] :
    PowerSeries.IsDFinite k (tutteParamUnivar K) := by
  refine PowerSeries.isDFinite_of_isAlgebraic ?_
  let P : (k[X])[X] :=
    Polynomial.C (Polynomial.X ^ 3) * Polynomial.X ^ 4 +
      Polynomial.C (3 * Polynomial.X ^ 2) * Polynomial.X ^ 3 +
      Polynomial.C (8 * Polynomial.X ^ 2 + 3 * Polynomial.X) * Polynomial.X ^ 2 +
      Polynomial.C (1 - 20 * Polynomial.X) * Polynomial.X +
      Polynomial.C (16 * Polynomial.X - 1)
  refine ⟨P, fun h0 ↦ ?_, ?_⟩
  · have h4 := congrArg (fun p : (k[X])[X] ↦ p.coeff 4) h0
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, ite_true, OfNat.ofNat_ne_zero,
      ite_false, mul_one, add_zero, Polynomial.coeff_zero] at h4
    norm_num at h4
  · have hX : algebraMap k[X] K⟦X⟧ Polynomial.X = PowerSeries.X := by
      rw [PowerSeries.algebraMap_apply', Polynomial.coe_X, PowerSeries.map_X]
    simp only [P, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
      Polynomial.aeval_C, Polynomial.aeval_X, hX]
    exact algebraic_tutteParamUnivar K

/-- Third-order Euler-operator ODE satisfied by `tutteParamUnivar R`. -/
theorem eulerODE_tutteParamUnivar (R : Type*) [CommRing R] :
    let g := tutteParamUnivar R
    3 • (9 • (PowerSeries.eulerTheta R ^ 3) g + 18 • (PowerSeries.eulerTheta R ^ 2) g +
        11 • PowerSeries.eulerTheta R g + 2 • g) -
      8 * PowerSeries.X *
        (32 • (PowerSeries.eulerTheta R ^ 3) g + 80 • (PowerSeries.eulerTheta R ^ 2) g +
          62 • PowerSeries.eulerTheta R g + 15 • g) = 6 := by
  intro g
  set H : R⟦X⟧ :=
    32 • (PowerSeries.eulerTheta R ^ 3) g + 80 • (PowerSeries.eulerTheta R ^ 2) g +
      62 • PowerSeries.eulerTheta R g + 15 • g
  ext m
  rw [map_sub, show (6 : R⟦X⟧) = PowerSeries.C (6 : R) by
    rw [← map_ofNat PowerSeries.C 6]]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  cases m with
  | zero =>
    have h0 : PowerSeries.coeff 0 (8 * PowerSeries.X * H) = 0 := by
      rw [show 8 * PowerSeries.X * H = PowerSeries.X * (8 * H) by ring,
        PowerSeries.coeff_zero_X_mul]
    rw [h0, sub_zero, PowerSeries.coeff_zero_C]
    simp only [map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_pow_eulerTheta,
      PowerSeries.coeff_eulerTheta]
    have hg0 : PowerSeries.coeff 0 g = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_tutteParamUnivar]
    rw [hg0]
    norm_num
  | succ n =>
    have hsucc : PowerSeries.coeff (n + 1) (8 * PowerSeries.X * H) =
        8 * PowerSeries.coeff n H := by
      rw [show 8 * PowerSeries.X * H = PowerSeries.X * (PowerSeries.C 8 * H) by
        rw [map_ofNat]; ring, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    rw [hsucc, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n)]
    dsimp only [H]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, map_add, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_pow_eulerTheta, PowerSeries.coeff_eulerTheta]
    have hrec := recurrence_coeff_tutteParamUnivar R n
    change 3 * ((n : R) + 2) * (3 * (n : R) + 4) * (3 * (n : R) + 5) *
        PowerSeries.coeff (n + 1) g =
      8 * (2 * (n : R) + 1) * (4 * (n : R) + 3) * (4 * (n : R) + 5) *
        PowerSeries.coeff n g at hrec
    have hL : 3 * (9 * (((n + 1 : ℕ) ^ 3 : ℕ) * PowerSeries.coeff (n + 1) g) +
        18 * (((n + 1 : ℕ) ^ 2 : ℕ) * PowerSeries.coeff (n + 1) g) +
        11 * (((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) g) +
        2 * PowerSeries.coeff (n + 1) g) =
        3 * ((n : R) + 2) * (3 * (n : R) + 4) * (3 * (n : R) + 5) *
          PowerSeries.coeff (n + 1) g := by
      push_cast; ring
    have hR : 8 * (32 * ((n ^ 3 : ℕ) * PowerSeries.coeff n g) +
        80 * ((n ^ 2 : ℕ) * PowerSeries.coeff n g) +
        62 * ((n : R) * PowerSeries.coeff n g) +
        15 * PowerSeries.coeff n g) =
        8 * (2 * (n : R) + 1) * (4 * (n : R) + 3) * (4 * (n : R) + 5) *
          PowerSeries.coeff n g := by
      push_cast; ring
    rw [hL, hR, hrec, sub_self]

end Papers.arxiv_2403_07009
