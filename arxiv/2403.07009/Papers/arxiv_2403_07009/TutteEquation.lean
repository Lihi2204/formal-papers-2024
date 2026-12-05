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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2403_07009.GeneralApproach
public import Papers.arxiv_2403_07009.QuarticTree
public import Papers.arxiv_2403_07009.ZeroCertificates

import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# W.T. Tutte's Functional Equation and Rigorous Verification

This module formalizes Tutte's bivariate functional equation for planar triangulations
(`arXiv:2403.07009v1`, Sections "W.T. Tutte's functional equation" and "Our Way"), constructs its
unique formal power series solution `tutteSeries`, proves the specialization identity
`ψ(x, 0) = tutteParamUnivar R` over every commutative ring `R`, derives the closed-form
enumeration formulas, linear recurrence, and Euler ODE, and instantiates the Step-1 rationality,
Step-3 holonomic verification certificate, and P-recurrence results of `GeneralApproach` and
`ZeroCertificates` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2403.07009».tutteQ`, `Papers.«arxiv-2403.07009».tutteP1`,
  `Papers.«arxiv-2403.07009».tutteP2`: Tutte's functional equation polynomial `Q(ψ, g, x, y)` and
  its univariate/bivariate elimination polynomials `P₁(g, x)` and `P₂(ψ, x, y)`.
* `Papers.«arxiv-2403.07009».tutteSeries`,
  `Papers.«arxiv-2403.07009».isBivFESolution_tutteQ`,
  `Papers.«arxiv-2403.07009».eq_tutteSeries_of_isBivFESolution`,
  `Papers.«arxiv-2403.07009».existsUnique_isBivFESolution_tutteQ`: existence and uniqueness of the
  bivariate power series solution `ψ(x, y)` over any commutative ring `R`.
* `Papers.«arxiv-2403.07009».bivToUnivarYZero_tutteSeries`: identification
  `ψ(x, 0) = tutteParamUnivar R` via the quadratic radical representation over `ℚ`.
* `Papers.«arxiv-2403.07009».tutteSeries_yZero_eq_one_add_X_add`,
  `Papers.«arxiv-2403.07009».coeff_tutteSeries_yZero_eq_prod_div`,
  `Papers.«arxiv-2403.07009».factorial_mul_coeff_tutteSeries_yZero`,
  `Papers.«arxiv-2403.07009».coeff_tutteSeries_yZero_zero`,
  `Papers.«arxiv-2403.07009».coeff_tutteSeries_yZero_one`,
  `Papers.«arxiv-2403.07009».coeff_tutteSeries_yZero_two`,
  `Papers.«arxiv-2403.07009».coeff_tutteSeries_yZero_three`,
  `Papers.«arxiv-2403.07009».recurrence_coeff_tutteSeries_yZero`,
  `Papers.«arxiv-2403.07009».eulerODE_tutteSeries_yZero`,
  `Papers.«arxiv-2403.07009».algebraic_tutteSeries_yZero`,
  `Papers.«arxiv-2403.07009».algebraic_tutteSeries`,
  `Papers.«arxiv-2403.07009».dQpsi_tutteSeries`,
  `Papers.«arxiv-2403.07009».isRational_xCoeff_tutteSeries`,
  `Papers.«arxiv-2403.07009».exists_threshold_holonomic_tutteQ`,
  `Papers.«arxiv-2403.07009».pRecursive_tutteSeries_yZero`: closed-form formulas, small-index
  coefficient evaluations, algebraic and differential equations, rationality of `x`-coefficients,
  holonomic zero-certificate, and P-recursiveness for Tutte's triangulation series.

## Source correspondence

* `main.tex` (`arXiv:2403.07009v1`), Sections
  "W.T. Tutte's functional equation" and "Our Way".
-/

public section

namespace Papers.arxiv_2403_07009

open scoped Polynomial PowerSeries

/-! ### Part 1: Tutte's functional equation polynomial and elimination polynomials -/

section TuttePolynomials

/-- Tutte's 4-variable functional equation polynomial
`y² ψ² + (x + x g y - y - y²) ψ + y - x g` (`0 ↦ ψ`, `1 ↦ g`, `2 ↦ x`, `3 ↦ y`). -/
noncomputable def tutteQ (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R :=
  MvPolynomial.X 3 ^ 2 * MvPolynomial.X 0 ^ 2 +
    (MvPolynomial.X 2 + MvPolynomial.X 2 * MvPolynomial.X 1 * MvPolynomial.X 3 -
      MvPolynomial.X 3 - MvPolynomial.X 3 ^ 2) * MvPolynomial.X 0 +
    MvPolynomial.X 3 - MvPolynomial.X 2 * MvPolynomial.X 1

/-- Definitional unfolding of `tutteQ`. -/
theorem tutteQ_def (R : Type*) [CommRing R] :
    tutteQ R = MvPolynomial.X 3 ^ 2 * MvPolynomial.X 0 ^ 2 +
      (MvPolynomial.X 2 + MvPolynomial.X 2 * MvPolynomial.X 1 * MvPolynomial.X 3 -
        MvPolynomial.X 3 - MvPolynomial.X 3 ^ 2) * MvPolynomial.X 0 +
      MvPolynomial.X 3 - MvPolynomial.X 2 * MvPolynomial.X 1 := by rfl

/-- Mapping coefficients of `tutteQ R` along a ring homomorphism produces `tutteQ S`. -/
@[simp]
theorem map_tutteQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (tutteQ R) = tutteQ S := by simp [tutteQ_def]

/-- Evaluation of `tutteQ R` at a bivariate formal power series `ψ`. -/
@[simp]
theorem evalBivFE_tutteQ (R : Type*) [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    evalBivFE (tutteQ R) ψ =
      MvPowerSeries.X 1 ^ 2 * ψ ^ 2 +
        (MvPowerSeries.X 0 + MvPowerSeries.X 0 * bivEvalYZero R ψ * MvPowerSeries.X 1 -
          MvPowerSeries.X 1 - MvPowerSeries.X 1 ^ 2) * ψ +
        MvPowerSeries.X 1 - MvPowerSeries.X 0 * bivEvalYZero R ψ := by
  rw [tutteQ_def]; simp

/-- Univariate quartic algebraic equation polynomial `P₁(g, x)` satisfied by `g(x) = ψ(x, 0)`
(`0 ↦ g`, `1 ↦ x`). -/
noncomputable def tutteP1 (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 1 ^ 3 * MvPolynomial.X 0 ^ 4 +
    3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 3 +
    (8 * MvPolynomial.X 1 ^ 2 + 3 * MvPolynomial.X 1) * MvPolynomial.X 0 ^ 2 +
    (1 - 20 * MvPolynomial.X 1) * MvPolynomial.X 0 + (16 * MvPolynomial.X 1 - 1)

/-- Definitional unfolding of `tutteP1`. -/
theorem tutteP1_def (R : Type*) [CommRing R] :
    tutteP1 R = MvPolynomial.X 1 ^ 3 * MvPolynomial.X 0 ^ 4 +
      3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 3 +
      (8 * MvPolynomial.X 1 ^ 2 + 3 * MvPolynomial.X 1) * MvPolynomial.X 0 ^ 2 +
      (1 - 20 * MvPolynomial.X 1) * MvPolynomial.X 0 + (16 * MvPolynomial.X 1 - 1) := by rfl

/-- Mapping coefficients of `tutteP1 R` along a ring homomorphism produces `tutteP1 S`. -/
@[simp]
theorem map_tutteP1 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (tutteP1 R) = tutteP1 S := by simp [tutteP1_def]

/-- Evaluation of `tutteP1 R` at a univariate formal power series `g`. -/
@[simp]
theorem evalUnivarPoly2_tutteP1 (R : Type*) [CommRing R] (g : PowerSeries R) :
    evalUnivarPoly2 (tutteP1 R) g =
      PowerSeries.X ^ 3 * g ^ 4 + 3 * PowerSeries.X ^ 2 * g ^ 3 +
        (8 * PowerSeries.X ^ 2 + 3 * PowerSeries.X) * g ^ 2 +
        (1 - 20 * PowerSeries.X) * g + (16 * PowerSeries.X - 1) := by
  rw [tutteP1_def, evalUnivarPoly2_def]; simp

/-- Over any nontrivial commutative ring `R`, `tutteP1 R` is nonzero. -/
theorem tutteP1_ne_zero (R : Type*) [CommRing R] [Nontrivial R] : tutteP1 R ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval ![0, 0]) h0
  rw [tutteP1_def] at hev; simp at hev

/-- Bivariate algebraic elimination polynomial `P₂(ψ, x, y)` obtained by eliminating `g` between
`tutteQ` and `tutteP1` (`0 ↦ ψ`, `1 ↦ x`, `2 ↦ y`). -/
noncomputable def tutteP2 (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  let A : MvPolynomial (Fin 3) R := MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 ^ 2 +
    (MvPolynomial.X 1 - MvPolynomial.X 2 - MvPolynomial.X 2 ^ 2) * MvPolynomial.X 0 +
    MvPolynomial.X 2
  let B : MvPolynomial (Fin 3) R := 1 - MvPolynomial.X 2 * MvPolynomial.X 0
  A ^ 4 + 3 * B * A ^ 3 + (8 * MvPolynomial.X 1 + 3) * B ^ 2 * A ^ 2 +
    (1 - 20 * MvPolynomial.X 1) * B ^ 3 * A +
    MvPolynomial.X 1 * (16 * MvPolynomial.X 1 - 1) * B ^ 4

/-- Definitional unfolding of `tutteP2`. -/
theorem tutteP2_def (R : Type*) [CommRing R] :
    tutteP2 R =
      let A : MvPolynomial (Fin 3) R := MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 ^ 2 +
        (MvPolynomial.X 1 - MvPolynomial.X 2 - MvPolynomial.X 2 ^ 2) * MvPolynomial.X 0 +
        MvPolynomial.X 2
      let B : MvPolynomial (Fin 3) R := 1 - MvPolynomial.X 2 * MvPolynomial.X 0
      A ^ 4 + 3 * B * A ^ 3 + (8 * MvPolynomial.X 1 + 3) * B ^ 2 * A ^ 2 +
        (1 - 20 * MvPolynomial.X 1) * B ^ 3 * A +
        MvPolynomial.X 1 * (16 * MvPolynomial.X 1 - 1) * B ^ 4 := by rfl

/-- Mapping coefficients of `tutteP2 R` along a ring homomorphism produces `tutteP2 S`. -/
@[simp]
theorem map_tutteP2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (tutteP2 R) = tutteP2 S := by simp [tutteP2_def]

/-- Setting `y = 0` in `tutteP2 R` yields `x * tutteP1 R`. -/
theorem tutteP2_eval_y_zero (R : Type*) [CommRing R] :
    MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) R)] (tutteP2 R) =
      MvPolynomial.X 1 * tutteP1 R := by
  rw [tutteP2_def, tutteP1_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Over any nontrivial commutative ring `R`, the `y = 0` specialization of `tutteP2 R` is
nonzero. -/
theorem tutteP2_eval_y_zero_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) R)] (tutteP2 R) ≠ 0 := by
  rw [tutteP2_eval_y_zero]; intro h0
  have hev := congrArg (fun p : MvPolynomial (Fin 2) R ↦
    (MvPolynomial.aeval ![(0 : R[X]), Polynomial.X] p).coeff 1) h0
  rw [tutteP1_def] at hev
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, zero_add, map_zero, Polynomial.coeff_zero] at hev
  rw [Polynomial.coeff_X_mul] at hev; simp at hev

/-- Over any nontrivial commutative ring `R`, `tutteP2 R` is nonzero. -/
theorem tutteP2_ne_zero (R : Type*) [CommRing R] [Nontrivial R] : tutteP2 R ≠ 0 :=
  fun h0 ↦ tutteP2_eval_y_zero_ne_zero R (by simp [h0])

private theorem bivEquivIter_bivEvalYZero_ring {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) :
    bivEquivIter R (bivEvalYZero R ψ) = PowerSeries.map PowerSeries.C (bivToUnivarYZero R ψ) := by
  ext n m; rw [coeff_coeff_bivEquivIter, coeff_bivEvalYZero, PowerSeries.coeff_map,
    PowerSeries.coeff_C, coeff_bivToUnivarYZero]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]

private theorem tutteP2_elim_alg {S : Type*} [CommRing S] (x y Ψ g : S)
    (hQ : y ^ 2 * Ψ ^ 2 + (x + x * g * y - y - y ^ 2) * Ψ + y - x * g = 0)
    (hP1 : x ^ 3 * g ^ 4 + 3 * x ^ 2 * g ^ 3 + (8 * x ^ 2 + 3 * x) * g ^ 2 +
      (1 - 20 * x) * g + (16 * x - 1) = 0) :
    let A := y ^ 2 * Ψ ^ 2 + (x - y - y ^ 2) * Ψ + y; let B := 1 - y * Ψ
    A ^ 4 + 3 * B * A ^ 3 + (8 * x + 3) * B ^ 2 * A ^ 2 +
      (1 - 20 * x) * B ^ 3 * A + x * (16 * x - 1) * B ^ 4 = 0 := by
  intro A B; have hxg : x * B * g = A := by linear_combination -hQ
  rw [← hxg]; linear_combination x * B ^ 4 * hP1

/-- Algebraic elimination lemma: any solution `ψ` of `tutteQ R` whose specialization `ψ(x, 0)`
annihilates `tutteP1 R` automatically annihilates `tutteP2 R`. -/
theorem evalBivPoly3_tutteP2_eq_zero_of_isBivFESolution {R : Type*} [CommRing R]
    {ψ : MvPowerSeries (Fin 2) R} (hQ : IsBivFESolution (tutteQ R) ψ)
    (hP1 : evalUnivarPoly2 (tutteP1 R) (bivToUnivarYZero R ψ) = 0) :
    evalBivPoly3 (tutteP2 R) ψ = 0 := by
  apply (bivEquivIter R).injective; rw [map_zero]
  have hQ_iter := congrArg (bivEquivIter R) ((isBivFESolution_def (tutteQ R) ψ).mp hQ)
  rw [evalBivFE_tutteQ] at hQ_iter
  simp only [map_sub, map_add, map_mul, map_pow, bivEquivIter_X_zero, bivEquivIter_X_one,
    map_zero] at hQ_iter
  have hP1_iter := congrArg (PowerSeries.map PowerSeries.C) hP1
  rw [evalUnivarPoly2_tutteP1] at hP1_iter
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, PowerSeries.map_X,
    map_zero, ← bivEquivIter_bivEvalYZero_ring] at hP1_iter
  rw [tutteP2_def, evalBivPoly3_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, bivEquivIter_X_zero,
    bivEquivIter_X_one]
  exact tutteP2_elim_alg PowerSeries.X (PowerSeries.C PowerSeries.X) (bivEquivIter R ψ)
    (bivEquivIter R (bivEvalYZero R ψ)) hQ_iter hP1_iter

end TuttePolynomials

/-! ### Part 2: Construction and uniqueness of Tutte's bivariate series `tutteSeries` -/

section TutteSeriesExistence

private theorem powerSeries_X_mul_eq_zero {S : Type*} [CommRing S] {f : PowerSeries S}
    (hf : PowerSeries.X * f = 0) : f = 0 :=
  PowerSeries.ext fun n ↦ by simpa using congrArg (PowerSeries.coeff (n + 1)) hf

private theorem C_X_mul_eq_zero {R : Type*} [CommRing R] {F : PowerSeries (PowerSeries R)}
    (hF : PowerSeries.C (PowerSeries.X : PowerSeries R) * F = 0) : F = 0 :=
  PowerSeries.ext fun n ↦ powerSeries_X_mul_eq_zero <| by
    have hn := congrArg (PowerSeries.coeff n) hF; rwa [PowerSeries.coeff_C_mul, map_zero] at hn

private theorem coeff_zero_mul_ps {S : Type*} [CommRing S] (f g : PowerSeries S) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem one_sub_X_mul_mk_one (R : Type*) [CommRing R] :
    (1 - PowerSeries.X) * PowerSeries.mk (fun _ ↦ (1 : R)) = 1 := by
  ext n; cases n <;> simp [sub_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]

private theorem eq_mk_one_mul_of_one_sub_X_mul {R : Type*} [CommRing R] {f g : PowerSeries R}
    (h : (1 - PowerSeries.X) * f = g) : f = PowerSeries.mk (fun _ ↦ (1 : R)) * g := by
  rw [← one_mul f, ← one_sub_X_mul_mk_one R, mul_comm (1 - PowerSeries.X), mul_assoc, h]

private noncomputable def shiftY {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun m ↦ PowerSeries.coeff (m + 1) f

@[simp] private theorem coeff_shiftY {R : Type*} [CommRing R] (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (shiftY f) = PowerSeries.coeff (m + 1) f := by simp [shiftY]

private theorem map_shiftY {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : PowerSeries R) : PowerSeries.map φ (shiftY f) = shiftY (PowerSeries.map φ f) := by
  ext m; simp

private noncomputable def shiftYIter {R : Type*} [CommRing R]
    (φ : PowerSeries (PowerSeries R)) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun n ↦ shiftY (PowerSeries.coeff n φ)

private theorem sub_map_C_map_constantCoeff_eq {R : Type*} [CommRing R]
    (φ : PowerSeries (PowerSeries R)) :
    φ - PowerSeries.map PowerSeries.C (PowerSeries.map PowerSeries.constantCoeff φ) =
      PowerSeries.C (PowerSeries.X : PowerSeries R) * shiftYIter φ := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_C_mul,
    shiftYIter, PowerSeries.coeff_mk, sub_eq_iff_eq_add']
  ext m; cases m <;> simp

private theorem xCoeff_zero_mul {R : Type*} [CommRing R] (ψ φ : MvPowerSeries (Fin 2) R) :
    xCoeff (ψ * φ) 0 = xCoeff ψ 0 * xCoeff φ 0 := by
  simp [xCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff]

private theorem xCoeff_zero_pow {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) (k : ℕ) :
    xCoeff (ψ ^ k) 0 = xCoeff ψ 0 ^ k := by
  simp [xCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff]

private theorem xCoeff_zero_eq_one_of_isBivFESolution {R : Type*} [CommRing R]
    {ψ : MvPowerSeries (Fin 2) R} (hψ : IsBivFESolution (tutteQ R) ψ) : xCoeff ψ 0 = 1 := by
  set ψ₀ : PowerSeries R := xCoeff ψ 0; set Y : PowerSeries R := PowerSeries.X
  have hx0 := congrArg (fun F ↦ xCoeff F 0) ((isBivFESolution_def (tutteQ R) ψ).mp hψ)
  rw [evalBivFE_tutteQ] at hx0
  simp only [xCoeff_sub, xCoeff_add, xCoeff_zero_mul, xCoeff_zero_pow, xCoeff_X_one,
    xCoeff_X_zero, Nat.zero_ne_one, ↓reduceIte, xCoeff_zero] at hx0
  have hfac : Y * (ψ₀ - 1) * (Y * ψ₀ - 1) = 0 := by linear_combination hx0
  have hu : IsUnit (Y * ψ₀ - 1) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr; simp [Y, isUnit_one.neg]
  exact sub_eq_zero.mp (powerSeries_X_mul_eq_zero (hu.mul_left_eq_zero.mp hfac))

private noncomputable def tutteStep {R : Type*} [CommRing R]
    (φ : PowerSeries (PowerSeries R)) : PowerSeries (PowerSeries R) :=
  let G := PowerSeries.map PowerSeries.C (PowerSeries.map PowerSeries.constantCoeff φ)
  PowerSeries.C (PowerSeries.X : PowerSeries R) * φ ^ 2 + G + φ + shiftYIter φ +
    PowerSeries.X * G * φ

private theorem coeff_tutteStep {R : Type*} [CommRing R]
    (φ : PowerSeries (PowerSeries R)) (m : ℕ) :
    PowerSeries.coeff m (tutteStep φ) =
      PowerSeries.X *
        (∑ a ∈ Finset.HasAntidiagonal.antidiagonal m,
          PowerSeries.coeff a.1 φ * PowerSeries.coeff a.2 φ) +
        PowerSeries.C (PowerSeries.constantCoeff (PowerSeries.coeff m φ)) +
        PowerSeries.coeff m φ + shiftY (PowerSeries.coeff m φ) +
        if m = 0 then 0 else
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m - 1),
            PowerSeries.C (PowerSeries.constantCoeff (PowerSeries.coeff a.1 φ)) *
              PowerSeries.coeff a.2 φ := by
  dsimp only [tutteStep]
  rw [map_add, map_add, map_add, map_add, PowerSeries.coeff_C_mul, pow_two, PowerSeries.coeff_mul,
    PowerSeries.coeff_map, PowerSeries.coeff_map, shiftYIter, PowerSeries.coeff_mk]
  congr 1; rw [mul_assoc]; cases m with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [PowerSeries.coeff_map, PowerSeries.coeff_map]

private theorem bivEquivIter_evalBivFE_tutteQ_factor {R : Type*} [CommRing R]
    {ψ : MvPowerSeries (Fin 2) R} {φ : PowerSeries (PowerSeries R)}
    (hψ : bivEquivIter R ψ = 1 + PowerSeries.X * φ) :
    bivEquivIter R (evalBivFE (tutteQ R) ψ) =
      -PowerSeries.X * PowerSeries.C (PowerSeries.X : PowerSeries R) *
        ((1 - PowerSeries.C (PowerSeries.X : PowerSeries R)) * φ - 1 -
          PowerSeries.X * tutteStep φ) := by
  set G := PowerSeries.map PowerSeries.C (PowerSeries.map PowerSeries.constantCoeff φ)
  have hg : bivEquivIter R (bivEvalYZero R ψ) = 1 + PowerSeries.X * G := by
    rw [bivEquivIter_bivEvalYZero_ring, bivToUnivarYZero_def, hψ]; simp [G]
  rw [evalBivFE_tutteQ]
  simp only [map_sub, map_add, map_mul, map_pow, bivEquivIter_X_zero, bivEquivIter_X_one, hψ, hg]
  have hsub := sub_map_C_map_constantCoeff_eq φ
  set X : PowerSeries (PowerSeries R) := PowerSeries.X
  set Y : PowerSeries (PowerSeries R) := PowerSeries.C PowerSeries.X
  calc Y ^ 2 * (1 + X * φ) ^ 2 + (X + X * (1 + X * G) * Y - Y - Y ^ 2) * (1 + X * φ) +
        Y - X * (1 + X * G)
      = -X * Y * ((1 - Y) * φ - 1 - X * (Y * φ ^ 2 + G + φ + X * G * φ)) +
          X ^ 2 * (φ - G) := by ring
    _ = -X * Y * ((1 - Y) * φ - 1 - X * tutteStep φ) := by
        rw [hsub]; dsimp only [tutteStep]; ring

private noncomputable def tuttePhiCoeff : ℕ → PowerSeries ℤ
  | 0 => PowerSeries.mk fun _ ↦ 1
  | m + 1 =>
    PowerSeries.mk (fun _ ↦ 1) *
      (PowerSeries.X * (∑ a ∈ Finset.HasAntidiagonal.antidiagonal m,
        if _ : a.1 ≤ m ∧ a.2 ≤ m then tuttePhiCoeff a.1 * tuttePhiCoeff a.2 else 0) +
        PowerSeries.C (PowerSeries.constantCoeff (tuttePhiCoeff m)) +
        tuttePhiCoeff m + shiftY (tuttePhiCoeff m) +
        if _ : m = 0 then 0 else
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m - 1),
            if _ : a.1 ≤ m - 1 ∧ a.2 ≤ m - 1 then
              PowerSeries.C (PowerSeries.constantCoeff (tuttePhiCoeff a.1)) * tuttePhiCoeff a.2
            else 0)
termination_by n => n
decreasing_by all_goals omega

private theorem tuttePhiCoeff_zero : tuttePhiCoeff 0 = PowerSeries.mk fun _ ↦ 1 := by
  unfold tuttePhiCoeff; rfl

private theorem sum_antidiag_dite {S : Type*} [AddCommMonoid S] (m : ℕ) (f : ℕ × ℕ → S) :
    (∑ a ∈ Finset.HasAntidiagonal.antidiagonal m,
      if _ : a.1 ≤ m ∧ a.2 ≤ m then f a else 0) =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m, f a :=
  Finset.sum_congr rfl fun a ha ↦
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp ha; dite_eq_left ⟨by omega, by omega⟩

private theorem tuttePhiCoeff_succ (m : ℕ) :
    tuttePhiCoeff (m + 1) =
      PowerSeries.mk (fun _ ↦ 1) *
        (PowerSeries.X *
          (∑ a ∈ Finset.HasAntidiagonal.antidiagonal m, tuttePhiCoeff a.1 * tuttePhiCoeff a.2) +
          PowerSeries.C (PowerSeries.constantCoeff (tuttePhiCoeff m)) +
          tuttePhiCoeff m + shiftY (tuttePhiCoeff m) +
          if m = 0 then 0 else
            ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m - 1),
              PowerSeries.C (PowerSeries.constantCoeff (tuttePhiCoeff a.1)) *
                tuttePhiCoeff a.2) := by
  conv_lhs => unfold tuttePhiCoeff
  rw [sum_antidiag_dite m (fun a ↦ tuttePhiCoeff a.1 * tuttePhiCoeff a.2)]
  congr 2; split_ifs with hm
  · rfl
  · exact sum_antidiag_dite (m - 1)
      (fun a ↦ PowerSeries.C (PowerSeries.constantCoeff (tuttePhiCoeff a.1)) * tuttePhiCoeff a.2)

/-- Tutte's unique bivariate formal power series `ψ(x, y)` over any commutative ring `R`, defined
by base change from `ℤ`. -/
noncomputable def tutteSeries (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.map (Int.castRingHom R)
    ((bivEquivIter ℤ).symm (1 + PowerSeries.X * PowerSeries.mk tuttePhiCoeff))

/-- Definitional unfolding of `tutteSeries`. -/
theorem tutteSeries_def (R : Type*) [CommRing R] :
    tutteSeries R = MvPowerSeries.map (Int.castRingHom R) (tutteSeries ℤ) := by
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := Subsingleton.elim _ _
  rw [tutteSeries, tutteSeries, hid]; simp

/-- Coefficientwise ring homomorphisms map `tutteSeries R` to `tutteSeries S`. -/
@[simp]
theorem map_tutteSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPowerSeries.map f (tutteSeries R) = tutteSeries S := by
  have hcomp : f.comp (Int.castRingHom R) = Int.castRingHom S := Subsingleton.elim _ _
  rw [tutteSeries, tutteSeries, MvPowerSeries.map_map, hcomp]

private theorem xCoeff_tutteSeries_int (n : ℕ) :
    xCoeff (tutteSeries ℤ) n = if n = 0 then 1 else tuttePhiCoeff (n - 1) := by
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := Subsingleton.elim _ _
  have hZ : tutteSeries ℤ =
      (bivEquivIter ℤ).symm (1 + PowerSeries.X * PowerSeries.mk tuttePhiCoeff) := by
    rw [tutteSeries, hid]; simp
  rw [xCoeff_def, hZ, AlgEquiv.apply_symm_apply]; cases n <;> simp

/-- The `x⁰`-coefficient of `tutteSeries R` in `R⟦y⟧` is `1`. -/
@[simp]
theorem xCoeff_tutteSeries_zero (R : Type*) [CommRing R] :
    xCoeff (tutteSeries R) 0 = 1 := by
  rw [tutteSeries_def, ← map_xCoeff, xCoeff_tutteSeries_int]; simp

/-- The constant coefficient of `tutteSeries R` is `1`. -/
@[simp]
theorem constantCoeff_tutteSeries (R : Type*) [CommRing R] :
    MvPowerSeries.constantCoeff (tutteSeries R) = 1 := by
  have h0 := congrArg (PowerSeries.coeff 0) (xCoeff_tutteSeries_zero R)
  rwa [coeff_xCoeff, Finsupp.single_zero, Finsupp.single_zero, zero_add,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one] at h0

private theorem isBivFESolution_tutteQ_int : IsBivFESolution (tutteQ ℤ) (tutteSeries ℤ) := by
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := Subsingleton.elim _ _
  set φ : PowerSeries (PowerSeries ℤ) := PowerSeries.mk tuttePhiCoeff
  have hiter : bivEquivIter ℤ (tutteSeries ℤ) = 1 + PowerSeries.X * φ := by
    rw [tutteSeries, hid]; simp [φ]
  have hrec : (1 - PowerSeries.C (PowerSeries.X : PowerSeries ℤ)) * φ - 1 -
      PowerSeries.X * tutteStep φ = 0 := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [map_zero, map_sub, map_sub, sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul]
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, ↓reduceIte,
        PowerSeries.coeff_zero_X_mul, sub_zero, φ, tuttePhiCoeff_zero]
      rw [show PowerSeries.mk (fun _ ↦ (1 : ℤ)) -
          PowerSeries.X * PowerSeries.mk (fun _ ↦ (1 : ℤ)) =
          (1 - PowerSeries.X) * PowerSeries.mk (fun _ ↦ (1 : ℤ)) by ring,
        one_sub_X_mul_mk_one, sub_self]
    | succ m =>
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
        sub_zero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, tuttePhiCoeff_succ,
        show ∀ a b : PowerSeries ℤ,
          a * b - PowerSeries.X * (a * b) = ((1 - PowerSeries.X) * a) * b from fun _ _ ↦ by ring,
        one_sub_X_mul_mk_one, one_mul, coeff_tutteStep]
      simp [φ]
  rw [isBivFESolution_def]; apply (bivEquivIter ℤ).injective
  rw [bivEquivIter_evalBivFE_tutteQ_factor hiter, hrec, mul_zero, map_zero]

/-- `tutteSeries R` solves Tutte's functional equation over any commutative ring `R`. -/
theorem isBivFESolution_tutteQ (R : Type*) [CommRing R] :
    IsBivFESolution (tutteQ R) (tutteSeries R) := by
  rw [tutteSeries_def, ← map_tutteQ (Int.castRingHom R)]
  exact isBivFESolution_tutteQ_int.map (Int.castRingHom R)

/-- Uniqueness of the formal power series solution to Tutte's functional equation over any
commutative ring `R`. -/
theorem eq_tutteSeries_of_isBivFESolution {R : Type*} [CommRing R]
    {ψ : MvPowerSeries (Fin 2) R} (hψ : IsBivFESolution (tutteQ R) ψ) :
    ψ = tutteSeries R := by
  have h0 : xCoeff ψ 0 = 1 := xCoeff_zero_eq_one_of_isBivFESolution hψ
  let φ : PowerSeries (PowerSeries R) := PowerSeries.mk fun m ↦ xCoeff ψ (m + 1)
  have hiter : bivEquivIter R ψ = 1 + PowerSeries.X * φ := by
    ext n; cases n <;> simp [φ, ← xCoeff_def, h0]
  have hfac := bivEquivIter_evalBivFE_tutteQ_factor hiter
  rw [(isBivFESolution_def (tutteQ R) ψ).mp hψ, map_zero] at hfac
  have hrec : (1 - PowerSeries.C (PowerSeries.X : PowerSeries R)) * φ - 1 -
      PowerSeries.X * tutteStep φ = 0 :=
    C_X_mul_eq_zero (powerSeries_X_mul_eq_zero (by linear_combination hfac))
  have hcc_map (p : PowerSeries ℤ) :
      PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom R) p) =
        (Int.castRingHom R) (PowerSeries.constantCoeff p) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hφ : ∀ m : ℕ,
      PowerSeries.coeff m φ = PowerSeries.map (Int.castRingHom R) (tuttePhiCoeff m) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hm := congrArg (PowerSeries.coeff m) hrec
      rw [map_zero, map_sub, map_sub, sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul] at hm
      rw [show PowerSeries.coeff m φ - PowerSeries.X * PowerSeries.coeff m φ =
        (1 - PowerSeries.X) * PowerSeries.coeff m φ by ring] at hm
      cases m with
      | zero =>
        simp only [PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_zero_X_mul,
          sub_zero] at hm
        rw [eq_mk_one_mul_of_one_sub_X_mul (sub_eq_zero.mp hm), tuttePhiCoeff_zero]
        ext d; simp
      | succ k =>
        rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
          sub_zero, PowerSeries.coeff_succ_X_mul, coeff_tutteStep] at hm
        rw [eq_mk_one_mul_of_one_sub_X_mul (sub_eq_zero.mp hm), tuttePhiCoeff_succ, map_mul]
        congr 1; · ext d; simp
        have ih' : ∀ j ≤ k, PowerSeries.coeff j φ =
            PowerSeries.map (Int.castRingHom R) (tuttePhiCoeff j) :=
          fun j hj ↦ ih j (Nat.lt_succ_of_le hj)
        have hsum1 : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k,
            PowerSeries.coeff a.1 φ * PowerSeries.coeff a.2 φ =
            PowerSeries.map (Int.castRingHom R) (∑ a ∈ Finset.HasAntidiagonal.antidiagonal k,
              tuttePhiCoeff a.1 * tuttePhiCoeff a.2) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
          rw [map_mul, ih' a.1 (by omega), ih' a.2 (by omega)]
        have hsum2 : (if k = 0 then 0 else ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (k - 1),
              PowerSeries.C (PowerSeries.constantCoeff (PowerSeries.coeff a.1 φ)) *
                PowerSeries.coeff a.2 φ) =
            PowerSeries.map (Int.castRingHom R) (if k = 0 then 0 else
              ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (k - 1),
                PowerSeries.C (PowerSeries.constantCoeff (tuttePhiCoeff a.1)) *
                  tuttePhiCoeff a.2) := by
          cases k with
          | zero => simp
          | succ j =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_sum]
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
            rw [ih' a.1 (by omega), ih' a.2 (by omega), map_mul, PowerSeries.map_C, hcc_map]
        rw [hsum1, ih' k le_rfl, hcc_map, ← PowerSeries.map_C, ← map_shiftY, hsum2]
        simp [PowerSeries.map_X]
  apply ext_xCoeff; intro n; cases n with
  | zero => rw [h0, xCoeff_tutteSeries_zero]
  | succ m =>
    have hc : xCoeff ψ (m + 1) = PowerSeries.coeff m φ := by simp [φ]
    rw [hc, hφ m, tutteSeries_def, ← map_xCoeff, xCoeff_tutteSeries_int]; simp

/-- Existence and uniqueness of the bivariate power series solution to Tutte's functional
equation over any commutative ring `R`. -/
theorem existsUnique_isBivFESolution_tutteQ (R : Type*) [CommRing R] :
    ∃! ψ : MvPowerSeries (Fin 2) R, IsBivFESolution (tutteQ R) ψ :=
  ⟨tutteSeries R, isBivFESolution_tutteQ R, fun _ hψ ↦ eq_tutteSeries_of_isBivFESolution hψ⟩

end TutteSeriesExistence

/-! ### Part 3: Quadratic candidate over `ℚ` and identification of `ψ(x, 0)` -/

section QuadraticCandidate

private noncomputable def iterYEquiv :
    MvPowerSeries (Fin 2) ℚ ≃ₐ[ℚ] PowerSeries (PowerSeries ℚ) :=
  (MvPowerSeries.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).trans (bivEquivIter ℚ)

private theorem iterYEquiv_X_zero :
    iterYEquiv (MvPowerSeries.X 0) = PowerSeries.C PowerSeries.X := by
  change bivEquivIter ℚ (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (MvPowerSeries.X 0)) = _
  rw [MvPowerSeries.rename_X]; exact bivEquivIter_X_one ℚ

private theorem iterYEquiv_X_one : iterYEquiv (MvPowerSeries.X 1) = PowerSeries.X := by
  change bivEquivIter ℚ (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (MvPowerSeries.X 1)) = _
  rw [MvPowerSeries.rename_X]; exact bivEquivIter_X_zero ℚ

private theorem coeff_coeff_iterYEquiv (ψ : MvPowerSeries (Fin 2) ℚ) (n m : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff m (iterYEquiv ψ)) =
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m) ψ := by
  rw [iterYEquiv, AlgEquiv.trans_apply, coeff_coeff_bivEquivIter]
  change MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n)
    (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) ψ) = _
  rw [show Finsupp.single (0 : Fin 2) m + Finsupp.single 1 n =
      Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding
        (Finsupp.single 0 n + Finsupp.single 1 m) by
    ext k; fin_cases k <;> simp [Finsupp.embDomain_eq_mapDomain]]
  exact MvPowerSeries.coeff_embDomain_rename _ ψ _

private theorem constantCoeff_iterYEquiv (ψ : MvPowerSeries (Fin 2) ℚ) :
    PowerSeries.constantCoeff (iterYEquiv ψ) = bivToUnivarYZero ℚ ψ := by
  ext n; rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_iterYEquiv,
    coeff_bivToUnivarYZero, Finsupp.single_zero, add_zero]

private theorem iterYEquiv_bivEvalYZero (ψ : MvPowerSeries (Fin 2) ℚ) :
    iterYEquiv (bivEvalYZero ℚ ψ) = PowerSeries.C (bivToUnivarYZero ℚ ψ) := by
  ext m n; rw [coeff_coeff_iterYEquiv, coeff_bivEvalYZero, PowerSeries.coeff_C]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
  split_ifs with hm
  · subst hm; simp
  · simp

private theorem iterYEquiv_evalBivFE_tutteQ (ψ : MvPowerSeries (Fin 2) ℚ) :
    let Ψ := iterYEquiv ψ; let g := bivToUnivarYZero ℚ ψ
    let Y : PowerSeries (PowerSeries ℚ) := PowerSeries.X; let X : PowerSeries ℚ := PowerSeries.X
    iterYEquiv (evalBivFE (tutteQ ℚ) ψ) =
      Y ^ 2 * Ψ ^ 2 + (PowerSeries.C X + PowerSeries.C (X * g) * Y - Y - Y ^ 2) * Ψ +
        Y - PowerSeries.C (X * g) := by
  rw [evalBivFE_tutteQ]
  simp only [map_sub, map_add, map_mul, map_pow, iterYEquiv_X_zero, iterYEquiv_X_one,
    iterYEquiv_bivEvalYZero]

private theorem coeff_one_mul_ps {S : Type*} [CommRing S] (f g : PowerSeries S) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; rfl

private theorem coeff_two_mul_ps {S : Type*} [CommRing S] (f g : PowerSeries S) :
    PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; rfl

private theorem two_mul_C_half : (2 : PowerSeries ℚ) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
  rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num

private noncomputable def sqrtQuadCoeff (A B : PowerSeries ℚ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | m + 1 => PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.coeff (m + 1)
      (1 + PowerSeries.C A * PowerSeries.X + PowerSeries.C B * PowerSeries.X ^ 2) -
      ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).filter (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0),
        if _ : a.1 ≤ m ∧ a.2 ≤ m then sqrtQuadCoeff A B a.1 * sqrtQuadCoeff A B a.2 else 0)
termination_by n => n
decreasing_by all_goals omega

private noncomputable def sqrtQuad (A B : PowerSeries ℚ) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk (sqrtQuadCoeff A B)

private theorem coeff_zero_sqrtQuad (A B : PowerSeries ℚ) :
    PowerSeries.coeff 0 (sqrtQuad A B) = 1 := by simp [sqrtQuad, sqrtQuadCoeff]

private theorem sqrtQuad_sq (A B : PowerSeries ℚ) :
    sqrtQuad A B ^ 2 =
      1 + PowerSeries.C A * PowerSeries.X + PowerSeries.C B * PowerSeries.X ^ 2 := by
  refine PowerSeries.ext fun n ↦ ?_; cases n with
  | zero => simp [pow_two, PowerSeries.coeff_mul, coeff_zero_sqrtQuad]
  | succ m =>
    rw [pow_two, PowerSeries.coeff_mul]
    have hne : (m + 1, 0) ≠ (0, m + 1) := fun h ↦ by have := congrArg Prod.fst h; omega
    have hm0 : (m + 1, 0) ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero (m + 1))
    have h0m : (0, m + 1) ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add (m + 1))
    rw [← Finset.add_sum_erase _ _ hm0,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, h0m⟩)]
    have hfilt : ((Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (m + 1, 0)).erase
        (0, m + 1) =
        (Finset.HasAntidiagonal.antidiagonal (m + 1)).filter (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0) := by
      ext ⟨a, b⟩; simp only [Finset.mem_erase, Finset.mem_filter,
        Finset.HasAntidiagonal.mem_antidiagonal, ne_eq, Prod.mk.injEq, not_and]; omega
    have hcm : PowerSeries.coeff (m + 1) (sqrtQuad A B) = PowerSeries.C (1 / 2 : ℚ) *
        (PowerSeries.coeff (m + 1) (1 + PowerSeries.C A * PowerSeries.X +
          PowerSeries.C B * PowerSeries.X ^ 2) - ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal
            (m + 1)).filter (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0),
          PowerSeries.coeff a.1 (sqrtQuad A B) * PowerSeries.coeff a.2 (sqrtQuad A B)) := by
      rw [sqrtQuad, PowerSeries.coeff_mk, sqrtQuadCoeff]
      congr 2; refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha' := Finset.mem_filter.mp ha
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp ha'.1; have := ha'.2
      rw [dite_eq_left ⟨by omega, by omega⟩]; simp only [PowerSeries.coeff_mk]
    rw [hfilt]; dsimp only
    rw [coeff_zero_sqrtQuad, mul_one, one_mul, ← add_assoc, ← two_mul, hcm,
      ← mul_assoc, two_mul_C_half, one_mul, sub_add_cancel]

private theorem coeff_one_sqrtQuad (A B : PowerSeries ℚ) :
    PowerSeries.coeff 1 (sqrtQuad A B) = PowerSeries.C (1 / 2 : ℚ) * A := by
  have h1 := congrArg (PowerSeries.coeff 1) (sqrtQuad_sq A B)
  rw [pow_two, coeff_one_mul_ps, coeff_zero_sqrtQuad, one_mul, mul_one, ← two_mul] at h1
  simp only [map_add, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, zero_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_one, PowerSeries.coeff_X_pow,
    (by decide : (1 : ℕ) ≠ 2), mul_zero, add_zero] at h1
  conv_rhs => rw [← h1]
  rw [← mul_assoc, mul_comm (PowerSeries.C _), two_mul_C_half, one_mul]

private theorem coeff_two_sqrtQuad (A B : PowerSeries ℚ) :
    PowerSeries.coeff 2 (sqrtQuad A B) =
      PowerSeries.C (1 / 2 : ℚ) * (B - PowerSeries.coeff 1 (sqrtQuad A B) ^ 2) := by
  have h2 := congrArg (PowerSeries.coeff 2) (sqrtQuad_sq A B)
  rw [pow_two, coeff_two_mul_ps, coeff_zero_sqrtQuad, one_mul, mul_one] at h2
  simp only [map_add, PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte, zero_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X, OfNat.ofNat_ne_one, mul_zero,
    PowerSeries.coeff_X_pow, add_zero] at h2
  have h2s : 2 * PowerSeries.coeff 2 (sqrtQuad A B) =
      B - PowerSeries.coeff 1 (sqrtQuad A B) ^ 2 := by linear_combination h2
  rw [← h2s, ← mul_assoc, mul_comm (PowerSeries.C _), two_mul_C_half, one_mul]

private theorem bivToUnivarYZero_tutteSeries_rat :
    bivToUnivarYZero ℚ (tutteSeries ℚ) = tutteParamUnivar ℚ := by
  let w : PowerSeries ℚ := quarticTreeSeries ℚ; let g : PowerSeries ℚ := tutteParamUnivar ℚ
  let wInv : PowerSeries ℚ := ((isUnit_quarticTreeSeries ℚ).unit⁻¹ : (PowerSeries ℚ)ˣ)
  have hwInv : w * wInv = 1 := Units.mul_inv (isUnit_quarticTreeSeries ℚ).unit
  have hwInv4 : w ^ 4 * wInv ^ 4 = 1 := by rw [← mul_pow, hwInv, one_pow]
  have hwInv8 : w ^ 8 * wInv ^ 8 = 1 := by rw [← mul_pow, hwInv, one_pow]
  have hX : PowerSeries.X = (w - 1) * wInv ^ 4 := by
    rw [← eq_sub_iff_add_eq'.mpr (quarticTreeSeries_eq ℚ).symm, mul_assoc, hwInv4, mul_one]
  have hg : g = 2 * w ^ 2 - w ^ 3 := tutteParamUnivar_def ℚ
  let S : PowerSeries (PowerSeries ℚ) := sqrtQuad (2 * w ^ 2 - 4 * w ^ 3) (w ^ 4)
  have hS_sq : S ^ 2 = 1 + PowerSeries.C (2 * w ^ 2 - 4 * w ^ 3) * PowerSeries.X +
      PowerSeries.C (w ^ 4) * PowerSeries.X ^ 2 := sqrtQuad_sq _ _
  have hS0 : PowerSeries.coeff 0 S = 1 := coeff_zero_sqrtQuad _ _
  have hS1 : PowerSeries.coeff 1 S = w ^ 2 - 2 * w ^ 3 := by
    rw [coeff_one_sqrtQuad, show 2 * w ^ 2 - 4 * w ^ 3 = 2 * (w ^ 2 - 2 * w ^ 3) by ring,
      ← mul_assoc, mul_comm (PowerSeries.C _), two_mul_C_half, one_mul]
  have hS2 : PowerSeries.coeff 2 S = 2 * w ^ 5 - 2 * w ^ 6 := by
    rw [coeff_two_sqrtQuad, hS1, show w ^ 4 - (w ^ 2 - 2 * w ^ 3) ^ 2 =
        2 * (2 * w ^ 5 - 2 * w ^ 6) by ring,
      ← mul_assoc, mul_comm (PowerSeries.C _), two_mul_C_half, one_mul]
  let Y : PowerSeries (PowerSeries ℚ) := PowerSeries.X
  let B : PowerSeries (PowerSeries ℚ) :=
    Y + Y ^ 2 - PowerSeries.C PowerSeries.X - PowerSeries.C (PowerSeries.X * g) * Y
  let D : PowerSeries (PowerSeries ℚ) :=
    PowerSeries.C (wInv ^ 4) * (PowerSeries.C (w ^ 2) * Y - PowerSeries.C (w - 1))
  let num : PowerSeries (PowerSeries ℚ) := B - D * S
  have hB0 : PowerSeries.coeff 0 B = -PowerSeries.X := by simp [B, Y]
  have hB1 : PowerSeries.coeff 1 B = 1 - PowerSeries.X * g := by
    simp [B, Y, PowerSeries.coeff_X_pow]
  have hB2 : PowerSeries.coeff 2 B = 1 := by
    simp [B, Y, PowerSeries.coeff_X_pow, PowerSeries.coeff_X, (by decide : (2 : ℕ) ≠ 1)]
  have hD0 : PowerSeries.coeff 0 D = -wInv ^ 4 * (w - 1) := by
    dsimp only [D]; rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C]; simp [Y]; ring
  have hD1 : PowerSeries.coeff 1 D = wInv ^ 4 * w ^ 2 := by
    dsimp only [D]; rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C]; simp [Y]
  have hD2 : PowerSeries.coeff 2 D = 0 := by
    dsimp only [D]; rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C]
    simp [Y, PowerSeries.coeff_X, (by decide : (2 : ℕ) ≠ 1)]
  have hnum0 : PowerSeries.coeff 0 num = 0 := by
    dsimp only [num]; rw [map_sub, coeff_zero_mul_ps, hB0, hD0, hS0, hX]; ring
  have hnum1 : PowerSeries.coeff 1 num = 0 := by
    dsimp only [num]; rw [map_sub, coeff_one_mul_ps, hB1, hD0, hD1, hS0, hS1, hX, hg,
      show 1 - (w - 1) * wInv ^ 4 * (2 * w ^ 2 - w ^ 3) - (-wInv ^ 4 * (w - 1) *
        (w ^ 2 - 2 * w ^ 3) + wInv ^ 4 * w ^ 2 * 1) = 1 - w ^ 4 * wInv ^ 4 by ring,
      hwInv4, sub_self]
  have hnum2 : PowerSeries.coeff 2 num = 2 * g := by
    dsimp only [num]; rw [map_sub, coeff_two_mul_ps, hB2, hD0, hD1, hD2, hS0, hS1, hS2,
      show 1 - (-wInv ^ 4 * (w - 1) * (2 * w ^ 5 - 2 * w ^ 6) + wInv ^ 4 * w ^ 2 *
        (w ^ 2 - 2 * w ^ 3) + 0 * 1) =
        (1 - w ^ 4 * wInv ^ 4) + 2 * (2 * w ^ 2 - w ^ 3) * (w ^ 4 * wInv ^ 4) by ring,
      hwInv4, hg]; ring
  let ψ_cand_y : PowerSeries (PowerSeries ℚ) :=
    PowerSeries.C (PowerSeries.C (1 / 2 : ℚ)) *
      PowerSeries.mk fun m ↦ PowerSeries.coeff (m + 2) num
  have h2half : PowerSeries.C (PowerSeries.C (1 / 2 : ℚ)) * (2 : PowerSeries (PowerSeries ℚ)) =
      1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_ofNat PowerSeries.C 2, ← map_mul, ← map_mul]; norm_num
  have h2Y2 : 2 * Y ^ 2 * ψ_cand_y = num := by
    refine PowerSeries.ext fun m ↦ ?_; rcases m with _ | _ | k
    · rw [hnum0, show 2 * Y ^ 2 * ψ_cand_y = Y * (2 * Y * ψ_cand_y) by ring,
        PowerSeries.coeff_zero_X_mul]
    · rw [hnum1, show 2 * Y ^ 2 * ψ_cand_y = Y * (Y * (2 * ψ_cand_y)) by ring,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
    · rw [show 2 * Y ^ 2 * ψ_cand_y = Y * (Y * (2 * ψ_cand_y)) by ring,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      dsimp only [ψ_cand_y]; rw [← mul_assoc, mul_comm 2 _, h2half, one_mul, PowerSeries.coeff_mk]
  have hcand_cc : PowerSeries.constantCoeff ψ_cand_y = g := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, zero_add, hnum2, ← mul_assoc, mul_comm (PowerSeries.C _),
      two_mul_C_half, one_mul]
  let ψ_cand : MvPowerSeries (Fin 2) ℚ := iterYEquiv.symm ψ_cand_y
  have hψ_y0 : bivToUnivarYZero ℚ ψ_cand = g := by
    rw [← constantCoeff_iterYEquiv, AlgEquiv.apply_symm_apply, hcand_cc]
  have hQ_cand : IsBivFESolution (tutteQ ℚ) ψ_cand := by
    rw [isBivFESolution_def]; apply iterYEquiv.injective
    rw [map_zero, iterYEquiv_evalBivFE_tutteQ, AlgEquiv.apply_symm_apply, hψ_y0]
    set E := Y ^ 2 * ψ_cand_y ^ 2 +
      (PowerSeries.C PowerSeries.X + PowerSeries.C (PowerSeries.X * g) * Y - Y - Y ^ 2) *
        ψ_cand_y + Y - PowerSeries.C (PowerSeries.X * g)
    have h4E : 4 * Y ^ 2 * E = D ^ 2 * S ^ 2 - B ^ 2 +
        4 * Y ^ 2 * (Y - PowerSeries.C (PowerSeries.X * g)) := by
      rw [show 4 * Y ^ 2 * E = (2 * Y ^ 2 * ψ_cand_y) ^ 2 - 2 * B * (2 * Y ^ 2 * ψ_cand_y) +
          4 * Y ^ 2 * (Y - PowerSeries.C (PowerSeries.X * g)) by simp only [E, B]; ring, h2Y2]
      ring
    have hcw : PowerSeries.C (w ^ 4) * PowerSeries.C PowerSeries.X = PowerSeries.C (w - 1) := by
      rw [hX, ← map_mul, show w ^ 4 * ((w - 1) * wInv ^ 4) = (w - 1) * (w ^ 4 * wInv ^ 4) by ring,
        hwInv4, mul_one]
    have hcw2 : PowerSeries.C (w ^ 4) * PowerSeries.C (PowerSeries.X * g) =
        PowerSeries.C ((w - 1) * g) := by
      rw [map_mul (PowerSeries.C), ← mul_assoc, hcw, ← map_mul]
    have hCwB : PowerSeries.C (w ^ 4) * B = PowerSeries.C (w ^ 4) * (Y + Y ^ 2) -
        PowerSeries.C (w - 1) - PowerSeries.C ((w - 1) * g) * Y := by
      dsimp only [B]
      rw [mul_sub, mul_sub, mul_add, ← mul_assoc (PowerSeries.C (w ^ 4)) _ Y, hcw, hcw2]
    have hCwD : PowerSeries.C (w ^ 4) * D = PowerSeries.C (w ^ 2) * Y - PowerSeries.C (w - 1) := by
      dsimp only [D]; rw [← mul_assoc, ← map_mul, hwInv4, map_one, one_mul]
    have hw8E : PowerSeries.C (w ^ 8) * (4 * Y ^ 2 * E) = 0 := by
      rw [show PowerSeries.C (w ^ 8) = PowerSeries.C (w ^ 4) ^ 2 by
          rw [show w ^ 8 = (w ^ 4) ^ 2 by ring, map_pow], h4E,
        show PowerSeries.C (w ^ 4) ^ 2 * (D ^ 2 * S ^ 2 - B ^ 2 + 4 * Y ^ 2 *
            (Y - PowerSeries.C (PowerSeries.X * g))) =
          (PowerSeries.C (w ^ 4) * D) ^ 2 * S ^ 2 - (PowerSeries.C (w ^ 4) * B) ^ 2 +
            4 * Y ^ 2 * (PowerSeries.C (w ^ 4) ^ 2 * Y - PowerSeries.C (w ^ 4) *
              (PowerSeries.C (w ^ 4) * PowerSeries.C (PowerSeries.X * g))) by ring,
        hCwD, hCwB, hS_sq, hcw2, hg]
      simp only [map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
    have h4half : PowerSeries.C (PowerSeries.C (1 / 4 : ℚ)) * (4 : PowerSeries (PowerSeries ℚ)) =
        1 := by
      rw [← map_ofNat PowerSeries.C 4, ← map_ofNat PowerSeries.C 4, ← map_mul, ← map_mul]; norm_num
    have hY2E : Y ^ 2 * E = 0 := by
      have hmul := congrArg (PowerSeries.C (PowerSeries.C (1 / 4 : ℚ)) *
        PowerSeries.C (wInv ^ 8) * ·) hw8E
      rw [mul_zero, show PowerSeries.C (PowerSeries.C (1 / 4 : ℚ)) * PowerSeries.C (wInv ^ 8) *
          (PowerSeries.C (w ^ 8) * (4 * Y ^ 2 * E)) =
          (PowerSeries.C (PowerSeries.C (1 / 4 : ℚ)) * 4) *
            (PowerSeries.C (wInv ^ 8) * PowerSeries.C (w ^ 8)) * (Y ^ 2 * E) by ring,
        h4half, ← map_mul, mul_comm (wInv ^ 8), hwInv8, map_one, one_mul, one_mul] at hmul
      exact hmul
    exact powerSeries_X_mul_eq_zero
      (powerSeries_X_mul_eq_zero (by rw [← mul_assoc, ← pow_two]; exact hY2E))
  rw [(eq_tutteSeries_of_isBivFESolution hQ_cand).symm, hψ_y0]

/-- **Tutte's specialization theorem (`ψ(x, 0) = g(x)`).** Over every commutative ring `R`, the
`y = 0` specialization of Tutte's bivariate series `tutteSeries R` equals `tutteParamUnivar R`. -/
theorem bivToUnivarYZero_tutteSeries (R : Type*) [CommRing R] :
    bivToUnivarYZero R (tutteSeries R) = tutteParamUnivar R := by
  have hZ : bivToUnivarYZero ℤ (tutteSeries ℤ) = tutteParamUnivar ℤ := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_bivToUnivarYZero, map_tutteSeries, map_tutteParamUnivar]
    exact bivToUnivarYZero_tutteSeries_rat
  rw [tutteSeries_def, ← map_bivToUnivarYZero, hZ, map_tutteParamUnivar]

end QuadraticCandidate

/-! ### Part 4: Main formulas, algebraic/differential equations, and certificates -/

section MainResults

/-- Tutte's explicit series expansion for `ψ(x, 0)` over any field `K` of characteristic zero:
`ψ(x, 0) = 1 + x + 2 ∑_{n ≥ 2} ((3n + 3)⋯(4n + 1) / (n + 1)!) xⁿ`. -/
theorem tutteSeries_yZero_eq_one_add_X_add (K : Type*) [Field K] [CharZero K] :
    bivToUnivarYZero K (tutteSeries K) =
      1 + PowerSeries.X +
        PowerSeries.mk (fun n ↦
          if n < 2 then 0
          else 2 * (∏ k ∈ Finset.Icc (3 * n + 3) (4 * n + 1), (k : K)) /
            ((n + 1).factorial : K)) := by
  rw [bivToUnivarYZero_tutteSeries, tutteParamUnivar_eq_one_add_X_add]

/-- Tutte's closed-form formula `ψ_{n, 0} = 2 (3n + 3)⋯(4n + 1) / (n + 1)!` for `n ≥ 1`. -/
theorem coeff_tutteSeries_yZero_eq_prod_div (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    MvPowerSeries.coeff (Finsupp.single 0 n) (tutteSeries K) =
      2 * (∏ k ∈ Finset.Icc (3 * n + 3) (4 * n + 1), (k : K)) / ((n + 1).factorial : K) := by
  rw [← coeff_bivToUnivarYZero, bivToUnivarYZero_tutteSeries]
  exact coeff_tutteParamUnivar_eq_prod_div K hn

/-- Integral factorial identity `(n + 1)! (3n + 2)! ψ_{n, 0} = 2 (4n + 1)!` over any commutative
ring `R`. -/
theorem factorial_mul_coeff_tutteSeries_yZero (R : Type*) [CommRing R] (n : ℕ) :
    (((n + 1).factorial * (3 * n + 2).factorial : ℕ) : R) *
        MvPowerSeries.coeff (Finsupp.single 0 n) (tutteSeries R) =
      2 * ((4 * n + 1).factorial : R) := by
  rw [← coeff_bivToUnivarYZero, bivToUnivarYZero_tutteSeries]
  exact factorial_mul_coeff_tutteParamUnivar R n

private theorem coeff_tutteSeries_yZero_int_eq {n : ℕ} {val : ℤ}
    (h : (((n + 1).factorial * (3 * n + 2).factorial : ℕ) : ℤ) * val =
      2 * ((4 * n + 1).factorial : ℤ)) :
    MvPowerSeries.coeff (Finsupp.single 0 n) (tutteSeries ℤ) = val :=
  mul_left_cancel₀ (by positivity) ((factorial_mul_coeff_tutteSeries_yZero ℤ n).trans h.symm)

/-- Explicit constant term `ψ_{0, 0} = 1` over any commutative ring `R`. -/
theorem coeff_tutteSeries_yZero_zero (R : Type*) [CommRing R] :
    MvPowerSeries.coeff (Finsupp.single 0 0) (tutteSeries R) = 1 := by
  rw [← coeff_bivToUnivarYZero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    bivToUnivarYZero_tutteSeries, constantCoeff_tutteParamUnivar]

/-- Explicit linear coefficient `ψ_{1, 0} = 1` over any commutative ring `R`. -/
@[simp]
theorem coeff_tutteSeries_yZero_one (R : Type*) [CommRing R] :
    MvPowerSeries.coeff (Finsupp.single 0 1) (tutteSeries R) = 1 := by
  have hZ : MvPowerSeries.coeff (Finsupp.single 0 1) (tutteSeries ℤ) = 1 :=
    coeff_tutteSeries_yZero_int_eq (by decide)
  rw [tutteSeries_def, MvPowerSeries.coeff_map, hZ, map_one]

/-- Explicit quadratic coefficient `ψ_{2, 0} = 3` over any commutative ring `R`. -/
@[simp]
theorem coeff_tutteSeries_yZero_two (R : Type*) [CommRing R] :
    MvPowerSeries.coeff (Finsupp.single 0 2) (tutteSeries R) = 3 := by
  have hZ : MvPowerSeries.coeff (Finsupp.single 0 2) (tutteSeries ℤ) = 3 :=
    coeff_tutteSeries_yZero_int_eq (by decide)
  rw [tutteSeries_def, MvPowerSeries.coeff_map, hZ, eq_intCast, Int.cast_ofNat]

/-- Explicit cubic coefficient `ψ_{3, 0} = 13` over any commutative ring `R`. -/
@[simp]
theorem coeff_tutteSeries_yZero_three (R : Type*) [CommRing R] :
    MvPowerSeries.coeff (Finsupp.single 0 3) (tutteSeries R) = 13 := by
  have hZ : MvPowerSeries.coeff (Finsupp.single 0 3) (tutteSeries ℤ) = 13 :=
    coeff_tutteSeries_yZero_int_eq (by decide)
  rw [tutteSeries_def, MvPowerSeries.coeff_map, hZ, eq_intCast, Int.cast_ofNat]

/-- First-order polynomial recurrence satisfied by `{ψ_{n, 0}}` over any commutative ring `R`. -/
theorem recurrence_coeff_tutteSeries_yZero (R : Type*) [CommRing R] (n : ℕ) :
    3 * ((n : R) + 2) * (3 * (n : R) + 4) * (3 * (n : R) + 5) *
        MvPowerSeries.coeff (Finsupp.single 0 (n + 1)) (tutteSeries R) =
      8 * (2 * (n : R) + 1) * (4 * (n : R) + 3) * (4 * (n : R) + 5) *
        MvPowerSeries.coeff (Finsupp.single 0 n) (tutteSeries R) := by
  rw [← coeff_bivToUnivarYZero, ← coeff_bivToUnivarYZero, bivToUnivarYZero_tutteSeries]
  exact recurrence_coeff_tutteParamUnivar R n

/-- Third-order Euler-operator differential equation satisfied by `ψ(x, 0)` over any commutative
ring `R`. -/
theorem eulerODE_tutteSeries_yZero (R : Type*) [CommRing R] :
    let g := bivToUnivarYZero R (tutteSeries R)
    3 • (9 • (PowerSeries.eulerTheta R ^ 3) g + 18 • (PowerSeries.eulerTheta R ^ 2) g +
        11 • PowerSeries.eulerTheta R g + 2 • g) -
      8 * PowerSeries.X *
        (32 • (PowerSeries.eulerTheta R ^ 3) g + 80 • (PowerSeries.eulerTheta R ^ 2) g +
          62 • PowerSeries.eulerTheta R g + 15 • g) = 6 := by
  rw [bivToUnivarYZero_tutteSeries]; exact eulerODE_tutteParamUnivar R

/-- `ψ(x, 0)` satisfies the quartic algebraic equation `tutteP1(ψ(x, 0), x) = 0`. -/
theorem algebraic_tutteSeries_yZero (R : Type*) [CommRing R] :
    evalUnivarPoly2 (tutteP1 R) (bivToUnivarYZero R (tutteSeries R)) = 0 := by
  rw [bivToUnivarYZero_tutteSeries, evalUnivarPoly2_tutteP1]; exact algebraic_tutteParamUnivar R

/-- `tutteSeries R` satisfies the bivariate elimination polynomial equation
`tutteP2(ψ(x, y), x, y) = 0`. -/
theorem algebraic_tutteSeries (R : Type*) [CommRing R] :
    evalBivPoly3 (tutteP2 R) (tutteSeries R) = 0 :=
  evalBivPoly3_tutteP2_eq_zero_of_isBivFESolution
    (isBivFESolution_tutteQ R) (algebraic_tutteSeries_yZero R)

/-- Separability polynomial `(∂_ψ Q)(ψ(0, y), ψ(0, 0), 0, y) = y² - y` for `tutteQ R` at
`tutteSeries R`. -/
theorem dQpsi_tutteSeries (R : Type*) [CommRing R] :
    dQpsi (tutteQ R) (tutteSeries R) = PowerSeries.X ^ 2 - PowerSeries.X := by
  rw [tutteQ_def]
  simp only [dQpsi_sub, dQpsi_add, dQpsi_mul, dQpsi_X_zero, dQpsi_X_one, dQpsi_X_two,
    dQpsi_X_three, pow_two, evalBivFE_add, evalBivFE_sub, evalBivFE_mul, evalBivFE_X_zero,
    evalBivFE_X_one, evalBivFE_X_two, evalBivFE_X_three, xCoeff_add, xCoeff_sub,
    xCoeff_zero_mul, xCoeff_tutteSeries_zero, xCoeff_bivEvalYZero, xCoeff_X_zero, xCoeff_X_one,
    Nat.zero_ne_one, ↓reduceIte, map_one]
  ring

/-- Step-1 rationality for Tutte's equation: over any field `K`, every `x`-coefficient
`[xⁿ] ψ(x, y)` of `tutteSeries K` is a rational power series in `y`. -/
theorem isRational_xCoeff_tutteSeries (K : Type*) [Field K] (n : ℕ) :
    PowerSeries.IsRational (xCoeff (tutteSeries K) n) := by
  refine isRational_xCoeff_of_isBivFESolution (isBivFESolution_tutteQ K) ?_ ?_ n
  · rw [xCoeff_tutteSeries_zero]; exact PowerSeries.isRational_one
  · rw [dQpsi_tutteSeries]
    intro h0; have h1 := congrArg (PowerSeries.coeff 1) h0; simp at h1

/-- Step-3 holonomic verification certificate for Tutte's functional equation: over any field `K`
of characteristic zero, there exists a uniform finite cutoff `N₀ : ℕ` such that every candidate
series `ψ` solving `tutteP2(ψ(x, y), x, y) = 0` solves `tutteQ` identically once the first `N₀`
initial `x`-coefficients of `evalBivFE (tutteQ K) ψ` vanish. -/
theorem exists_threshold_holonomic_tutteQ (K : Type*) [Field K] [CharZero K] :
    ∃ N₀ : ℕ, ∀ ψ : MvPowerSeries (Fin 2) K,
      evalBivPoly3 (tutteP2 K) ψ = 0 →
      (∀ n < N₀, xCoeff (evalBivFE (tutteQ K) ψ) n = 0) →
      IsBivFESolution (tutteQ K) ψ :=
  exists_threshold_holonomic_certificate_of_bivPoly3
    (tutteQ K) (tutteP2_eval_y_zero_ne_zero K)

/-- Over any field extension `k → K`, `ψ(x, 0)` is D-finite over `k` and its coefficient sequence
`{ψ_{n, 0}}` satisfies a nontrivial linear recurrence with polynomial coefficients in `k[X]`. -/
theorem pRecursive_tutteSeries_yZero (k K : Type*) [Field k] [Field K] [Algebra k K] :
    PowerSeries.IsDFinite k (bivToUnivarYZero K (tutteSeries K)) ∧
      ∃ (r : ℕ) (q : Fin (r + 1) → k[X]), q (Fin.last r) ≠ 0 ∧
        ∀ n : ℕ, ∑ i, (q i).eval (n : k) •
          PowerSeries.coeff (n + i) (bivToUnivarYZero K (tutteSeries K)) = 0 := by
  refine pRecursive_of_evalUnivarPoly2_eq_zero (tutteP1_ne_zero k) ?_
  rw [map_tutteP1]; exact algebraic_tutteSeries_yZero K

end MainResults

end Papers.arxiv_2403_07009
