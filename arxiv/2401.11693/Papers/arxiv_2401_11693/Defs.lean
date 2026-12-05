module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah K. Wayment-Steele, "A translation of
   "On the positive representation of polynomials" by Ernst Meissner", arXiv:2401.11693 (v1),
   https://arxiv.org/abs/2401.11693v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic

/-!
# Definitions and Basic API for Positive Representations of Polynomials

This module defines the fundamental predicates and operators used throughout the formalization of
Ernst Meissner's 1911 paper *Über positive Darstellungen von Polynomen* (English translation in
`arXiv:2401.11693v1`):

* `HasPositiveCoeffs`: a nonzero univariate real polynomial `p : ℝ[X]` whose coefficients
  `p.coeff i` are strictly positive for all `0 ≤ i ≤ p.natDegree`.
* `HasPositiveRepresentation`: existence of `f₁, f₂ : ℝ[X]` with `HasPositiveCoeffs` such that
  `f * f₁ = f₂` (equivalently `f(x) = f₂(x) / f₁(x)` for `x ≥ 0`).
* `HasNonnegBivariateCoeffs` and `HasPositiveBivariateCoeffs`: nonnegativity and strict positivity
  (on the coordinate degree rectangle) of coefficients of a bivariate polynomial
  `f : MvPolynomial (Fin 2) ℝ`.
* `degX`, `degY`, `evalXInfty`, `evalYInfty`, `evalInftyInfty`: coordinate degrees and leading-term
  polynomials $f(\infty, y)$, $f(x, \infty)$, and $f(\infty, \infty)$.
* `HasBivariatePositiveRepresentation` and `HasStrictBivariatePositiveRepresentation`: positive
  rational representations $f(x, y) = f_2(x, y) / f_1(x, y)$ of bivariate real polynomials.
* `annularSector` and `QuadraticInRegion`: the open circular slit/annular sector region $G$
  parameterized by $(r_1, r_2, \psi)$ in $\mathbb{C}$.

## Main declarations

* `Papers.arxiv_2401_11693.HasPositiveCoeffs`
* `Papers.arxiv_2401_11693.HasPositiveRepresentation`
* `Papers.arxiv_2401_11693.HasNonnegBivariateCoeffs`
* `Papers.arxiv_2401_11693.HasPositiveBivariateCoeffs`
* `Papers.arxiv_2401_11693.degX`, `Papers.arxiv_2401_11693.degY`
* `Papers.arxiv_2401_11693.evalXInfty`, `Papers.arxiv_2401_11693.evalYInfty`,
  `Papers.arxiv_2401_11693.evalInftyInfty`
* `Papers.arxiv_2401_11693.HasBivariatePositiveRepresentation`
* `Papers.arxiv_2401_11693.HasStrictBivariatePositiveRepresentation`
* `Papers.arxiv_2401_11693.annularSector`, `Papers.arxiv_2401_11693.QuadraticInRegion`

## Source correspondence

In `Positive_Rational_Polynomials.tex`:

* Section 1 (`eq. (3)`, lines 52–62): `HasPositiveCoeffs`, `HasPositiveRepresentation`.
* Section 1.3 (`eq. (7)`, lines 253–265, Fig. 7): `annularSector`, `QuadraticInRegion`.
* Section 1.4 (`eq. (10)` and `eq. (13)`, lines 355–360, 374–413):
  `HasNonnegBivariateCoeffs`, `HasPositiveBivariateCoeffs`, `degX`, `degY`, `evalXInfty`,
  `evalYInfty`, `evalInftyInfty`, `HasBivariatePositiveRepresentation`,
  `HasStrictBivariatePositiveRepresentation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_11693

open Polynomial

section UnivariateDefs

/-- A univariate real polynomial `p : ℝ[X]` has strictly positive coefficients if `p ≠ 0` and
`0 < p.coeff i` for every `i ≤ p.natDegree`. -/
@[expose] def HasPositiveCoeffs (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ ∀ i ≤ p.natDegree, 0 < p.coeff i

/-- Unapplied unfolding equation for `HasPositiveCoeffs`. -/
theorem hasPositiveCoeffs_def :
    HasPositiveCoeffs = fun p : ℝ[X] ↦ p ≠ 0 ∧ ∀ i ≤ p.natDegree, 0 < p.coeff i :=
  rfl

/-- Characterization of `HasPositiveCoeffs`: `p ≠ 0` and every coefficient up to `p.natDegree` is
strictly positive. -/
@[simp, grind =]
theorem hasPositiveCoeffs_iff {p : ℝ[X]} :
    HasPositiveCoeffs p ↔ p ≠ 0 ∧ ∀ i ≤ p.natDegree, 0 < p.coeff i :=
  Iff.rfl

/-- Every coefficient of a polynomial satisfying `HasPositiveCoeffs` is nonnegative. -/
theorem HasPositiveCoeffs.coeff_nonneg {p : ℝ[X]} (hp : HasPositiveCoeffs p) (i : ℕ) :
    0 ≤ p.coeff i := by
  by_cases hi : i ≤ p.natDegree
  · exact (hp.2 i hi).le
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi)]

/-- A polynomial satisfying `HasPositiveCoeffs` takes strictly positive values on `[0, ∞)`. -/
theorem HasPositiveCoeffs.eval_pos {p : ℝ[X]} (hp : HasPositiveCoeffs p) {x : ℝ} (hx : 0 ≤ x) :
    0 < p.eval x := by
  rw [eval_eq_sum_range]
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hp.coeff_nonneg i) (pow_nonneg hx i)) ?_
  refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
  simp [hp.2 0 (Nat.zero_le _)]

/-- The constant polynomial `1` has strictly positive coefficients. -/
theorem hasPositiveCoeffs_one : HasPositiveCoeffs (1 : ℝ[X]) := by
  refine ⟨one_ne_zero, fun i hi ↦ ?_⟩
  rw [natDegree_one, Nat.le_zero] at hi
  subst hi
  simp

/-- A linear polynomial `X + C a` with `0 < a` has strictly positive coefficients. -/
theorem hasPositiveCoeffs_X_add_C {a : ℝ} (ha : 0 < a) : HasPositiveCoeffs (X + C a) := by
  have hne : (X + C a : ℝ[X]) ≠ 0 := by
    intro h
    have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h
    simp at h1
  refine ⟨hne, fun i hi ↦ ?_⟩
  have hdeg : (X + C a : ℝ[X]).natDegree = 1 := natDegree_X_add_C a
  rw [hdeg] at hi
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · simpa using ha
  · simp

/-- A quadratic polynomial `X ^ 2 + C b * X + C c` with `0 < b` and `0 < c` has strictly positive
coefficients. -/
theorem hasPositiveCoeffs_quadratic {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    HasPositiveCoeffs (X ^ 2 + C b * X + C c) := by
  have h1 : degree (C b * X + C c) ≤ 1 := by
    have h1a : degree (C b * X + C c) ≤ max (degree (C b * X)) (degree (C c)) := degree_add_le _ _
    have h1b : degree (C b * X) ≤ 1 := by
      calc
        degree (C b * X) ≤ degree (C b) + degree X := degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
        _ = 1 := zero_add 1
    exact le_trans h1a (max_le h1b (le_trans degree_C_le (by norm_num)))
  have hlt : degree (C b * X + C c) < degree (X ^ 2 : ℝ[X]) := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt h1 (by decide)
  have hmonX2 : (X ^ 2 : ℝ[X]).Monic := monic_X_pow 2
  have hmon : (X ^ 2 + C b * X + C c : ℝ[X]).Monic := by
    rw [add_assoc]
    exact hmonX2.add_of_left hlt
  have hdeg : (X ^ 2 + C b * X + C c : ℝ[X]).natDegree = 2 := by
    rw [add_assoc, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  refine ⟨hmon.ne_zero, fun i hi ↦ ?_⟩
  rw [hdeg] at hi
  rcases Nat.le_succ_iff.mp hi with hi1 | rfl
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with rfl | rfl
    · simpa using hc
    · simpa [coeff_C_mul] using hb
  · simp

/-- The product of two univariate polynomials with strictly positive coefficients also has strictly
positive coefficients. -/
theorem HasPositiveCoeffs.mul {p q : ℝ[X]} (hp : HasPositiveCoeffs p) (hq : HasPositiveCoeffs q) :
    HasPositiveCoeffs (p * q) := by
  refine ⟨mul_ne_zero hp.1 hq.1, fun m hm ↦ ?_⟩
  rw [natDegree_mul hp.1 hq.1] at hm
  rw [coeff_mul]
  refine Finset.sum_pos' (fun ij _ ↦ mul_nonneg (hp.coeff_nonneg ij.1) (hq.coeff_nonneg ij.2)) ?_
  let i₀ := min m p.natDegree
  have hi₀ : i₀ ≤ p.natDegree := min_le_right m p.natDegree
  have hi₀_le : i₀ ≤ m := min_le_left m p.natDegree
  have hj₀ : m - i₀ ≤ q.natDegree := by omega
  refine ⟨(i₀, m - i₀), Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hi₀_le), ?_⟩
  exact mul_pos (hp.2 i₀ hi₀) (hq.2 (m - i₀) hj₀)

/-- Every natural power of a polynomial with strictly positive coefficients has strictly positive
coefficients. -/
theorem HasPositiveCoeffs.pow {p : ℝ[X]} (hp : HasPositiveCoeffs p) (k : ℕ) :
    HasPositiveCoeffs (p ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact hasPositiveCoeffs_one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hp

/-- Scaling a polynomial with strictly positive coefficients by `c > 0` preserves
`HasPositiveCoeffs`. -/
theorem HasPositiveCoeffs.smul {p : ℝ[X]} (hp : HasPositiveCoeffs p) {c : ℝ} (hc : 0 < c) :
    HasPositiveCoeffs (C c * p) := by
  have hc0 : (C c : ℝ[X]) ≠ 0 := C_ne_zero.mpr hc.ne'
  have hne : C c * p ≠ 0 := mul_ne_zero hc0 hp.1
  refine ⟨hne, fun i hi ↦ ?_⟩
  rw [natDegree_mul hc0 hp.1, natDegree_C, zero_add] at hi
  rw [coeff_C_mul]
  exact mul_pos hc (hp.2 i hi)

/-- A univariate polynomial `f : ℝ[X]` admits a positive representation if there exist polynomials
`f₁, f₂ : ℝ[X]` with strictly positive coefficients such that `f * f₁ = f₂`. -/
@[expose] def HasPositiveRepresentation (f : ℝ[X]) : Prop :=
  ∃ f₁ f₂ : ℝ[X], HasPositiveCoeffs f₁ ∧ HasPositiveCoeffs f₂ ∧ f * f₁ = f₂

/-- Unapplied unfolding equation for `HasPositiveRepresentation`. -/
theorem hasPositiveRepresentation_def :
    HasPositiveRepresentation =
      fun f : ℝ[X] ↦ ∃ f₁ f₂ : ℝ[X], HasPositiveCoeffs f₁ ∧ HasPositiveCoeffs f₂ ∧ f * f₁ = f₂ :=
  rfl

/-- Characterization of `HasPositiveRepresentation`. -/
@[simp, grind =]
theorem hasPositiveRepresentation_iff {f : ℝ[X]} :
    HasPositiveRepresentation f ↔
      ∃ f₁ f₂ : ℝ[X], HasPositiveCoeffs f₁ ∧ HasPositiveCoeffs f₂ ∧ f * f₁ = f₂ :=
  Iff.rfl

/-- If `f` admits a positive representation `f * f₁ = f₂`, then `f(x) = f₂(x) / f₁(x)` for all
`x ≥ 0`. -/
theorem HasPositiveRepresentation.exists_eval_eq_div {f : ℝ[X]} (hf : HasPositiveRepresentation f) :
    ∃ f₁ f₂ : ℝ[X], HasPositiveCoeffs f₁ ∧ HasPositiveCoeffs f₂ ∧
      ∀ x : ℝ, 0 ≤ x → f.eval x = f₂.eval x / f₁.eval x := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hmul⟩ := hf
  refine ⟨f₁, f₂, hf₁, hf₂, fun x hx ↦ ?_⟩
  have hpos : f₁.eval x ≠ 0 := (hf₁.eval_pos hx).ne'
  rw [eq_div_iff hpos, ← Polynomial.eval_mul, hmul]

/-- A polynomial whose coefficients are already strictly positive admits a positive representation
with denominator `1`. -/
theorem HasPositiveCoeffs.hasPositiveRepresentation {f : ℝ[X]} (hf : HasPositiveCoeffs f) :
    HasPositiveRepresentation f :=
  ⟨1, f, hasPositiveCoeffs_one, hf, mul_one f⟩

/-- The product of two polynomials admitting positive representations also admits a positive
representation. -/
theorem HasPositiveRepresentation.mul {f g : ℝ[X]} (hf : HasPositiveRepresentation f)
    (hg : HasPositiveRepresentation g) : HasPositiveRepresentation (f * g) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfmul⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgmul⟩ := hg
  refine ⟨f₁ * g₁, f₂ * g₂, hf₁.mul hg₁, hf₂.mul hg₂, ?_⟩
  calc
    f * g * (f₁ * g₁) = (f * f₁) * (g * g₁) := by ring
    _ = f₂ * g₂ := by rw [hfmul, hgmul]

/-- Any multiset product of polynomials admitting positive representations admits a positive
representation. -/
theorem hasPositiveRepresentation_multisetProd {S : Multiset ℝ[X]}
    (hS : ∀ p ∈ S, HasPositiveRepresentation p) : HasPositiveRepresentation S.prod := by
  induction S using Multiset.induction_on with
  | empty =>
    simpa using hasPositiveCoeffs_one.hasPositiveRepresentation
  | cons p S ih =>
    rw [Multiset.prod_cons]
    exact (hS p (Multiset.mem_cons_self p S)).mul
      (ih fun q hq ↦ hS q (Multiset.mem_cons_of_mem hq))

end UnivariateDefs

section BivariateDefs

/-- Bivariate monomial `X ^ i * Y ^ j` in `MvPolynomial (Fin 2) ℝ`. -/
@[expose] noncomputable def bivarMonomial (i j : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.monomial (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) 1

/-- Unapplied unfolding equation for `bivarMonomial`. -/
theorem bivarMonomial_def :
    bivarMonomial = fun i j : ℕ ↦
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) (1 : ℝ) :=
  rfl

/-- Evaluation of `bivarMonomial i j` at `![x, y]`. -/
@[simp]
theorem eval_bivarMonomial (i j : ℕ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (bivarMonomial i j) = x ^ i * y ^ j := by
  simp [bivarMonomial, MvPolynomial.eval_monomial]

/-- Degree of a bivariate polynomial `f : MvPolynomial (Fin 2) ℝ` in the first variable `x`
(index `0`). -/
@[expose] noncomputable def degX (f : MvPolynomial (Fin 2) ℝ) : ℕ :=
  MvPolynomial.degreeOf 0 f

/-- Degree of a bivariate polynomial `f : MvPolynomial (Fin 2) ℝ` in the second variable `y`
(index `1`). -/
@[expose] noncomputable def degY (f : MvPolynomial (Fin 2) ℝ) : ℕ :=
  MvPolynomial.degreeOf 1 f

/-- Unfolding equation for `degX`. -/
theorem degX_def (f : MvPolynomial (Fin 2) ℝ) : degX f = MvPolynomial.degreeOf 0 f := rfl

/-- Unfolding equation for `degY`. -/
theorem degY_def (f : MvPolynomial (Fin 2) ℝ) : degY f = MvPolynomial.degreeOf 1 f := rfl

/-- Coefficient of $x^i y^j$ in a bivariate polynomial `f : MvPolynomial (Fin 2) ℝ`. -/
@[expose] noncomputable def bivarCoeff (f : MvPolynomial (Fin 2) ℝ) (i j : ℕ) : ℝ :=
  MvPolynomial.coeffAddMonoidHom (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) f

/-- Unfolding equation for `bivarCoeff`. -/
theorem bivarCoeff_def (f : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    bivarCoeff f i j =
      MvPolynomial.coeffAddMonoidHom
        (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) f :=
  rfl

/-- Every multi-index `m : Fin 2 →₀ ℕ` splits into
`Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)`. -/
theorem finTwo_finsupp_eq (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) := by
  ext k
  fin_cases k <;> simp

/-- Leading-term polynomial $f(\infty, y) \in \mathbb{R}[Y]$, obtained as the coefficient of
$x^{\deg_x f}$ in `f`. -/
@[expose] noncomputable def evalXInfty (f : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (degY f + 1), C (bivarCoeff f (degX f) j) * X ^ j

/-- Leading-term polynomial $f(x, \infty) \in \mathbb{R}[X]$, obtained as the coefficient of
$y^{\deg_y f}$ in `f`. -/
@[expose] noncomputable def evalYInfty (f : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (degX f + 1), C (bivarCoeff f i (degY f)) * X ^ i

/-- Top corner coefficient $f(\infty, \infty) \in \mathbb{R}$ at $x^{\deg_x f} y^{\deg_y f}$. -/
@[expose] noncomputable def evalInftyInfty (f : MvPolynomial (Fin 2) ℝ) : ℝ :=
  bivarCoeff f (degX f) (degY f)

/-- Unfolding equation for `evalXInfty`. -/
theorem evalXInfty_def (f : MvPolynomial (Fin 2) ℝ) :
    evalXInfty f =
      ∑ j ∈ Finset.range (degY f + 1), C (bivarCoeff f (degX f) j) * X ^ j :=
  rfl

/-- Unfolding equation for `evalYInfty`. -/
theorem evalYInfty_def (f : MvPolynomial (Fin 2) ℝ) :
    evalYInfty f =
      ∑ i ∈ Finset.range (degX f + 1), C (bivarCoeff f i (degY f)) * X ^ i :=
  rfl

/-- Unfolding equation for `evalInftyInfty`. -/
theorem evalInftyInfty_def (f : MvPolynomial (Fin 2) ℝ) :
    evalInftyInfty f = bivarCoeff f (degX f) (degY f) :=
  rfl

/-- A bivariate real polynomial `f : MvPolynomial (Fin 2) ℝ` is nonzero with nonnegative
coefficients. -/
@[expose] def HasNonnegBivariateCoeffs (f : MvPolynomial (Fin 2) ℝ) : Prop :=
  f ≠ 0 ∧ ∀ m : Fin 2 →₀ ℕ, 0 ≤ MvPolynomial.coeffAddMonoidHom m f

/-- Unapplied unfolding equation for `HasNonnegBivariateCoeffs`. -/
theorem hasNonnegBivariateCoeffs_def :
    HasNonnegBivariateCoeffs =
      fun f : MvPolynomial (Fin 2) ℝ ↦
        f ≠ 0 ∧ ∀ m : Fin 2 →₀ ℕ, 0 ≤ MvPolynomial.coeffAddMonoidHom m f :=
  rfl

/-- Characterization of `HasNonnegBivariateCoeffs`. -/
@[simp, grind =]
theorem hasNonnegBivariateCoeffs_iff {f : MvPolynomial (Fin 2) ℝ} :
    HasNonnegBivariateCoeffs f ↔ f ≠ 0 ∧ ∀ m : Fin 2 →₀ ℕ, 0 ≤ MvPolynomial.coeffAddMonoidHom m f :=
  Iff.rfl

/-- A bivariate real polynomial `f : MvPolynomial (Fin 2) ℝ` has strictly positive coefficients on
its coordinate-degree rectangle `0 ≤ i ≤ degX f`, `0 ≤ j ≤ degY f` (and `f ≠ 0`). -/
@[expose] def HasPositiveBivariateCoeffs (f : MvPolynomial (Fin 2) ℝ) : Prop :=
  f ≠ 0 ∧ ∀ i ≤ degX f, ∀ j ≤ degY f, 0 < bivarCoeff f i j

/-- Unapplied unfolding equation for `HasPositiveBivariateCoeffs`. -/
theorem hasPositiveBivariateCoeffs_def :
    HasPositiveBivariateCoeffs =
      fun f : MvPolynomial (Fin 2) ℝ ↦
        f ≠ 0 ∧ ∀ i ≤ degX f, ∀ j ≤ degY f, 0 < bivarCoeff f i j :=
  rfl

/-- Characterization of `HasPositiveBivariateCoeffs`. -/
@[simp, grind =]
theorem hasPositiveBivariateCoeffs_iff {f : MvPolynomial (Fin 2) ℝ} :
    HasPositiveBivariateCoeffs f ↔
      f ≠ 0 ∧ ∀ i ≤ degX f, ∀ j ≤ degY f, 0 < bivarCoeff f i j :=
  Iff.rfl

/-- Every bivariate polynomial with strictly positive coefficients on its coordinate-degree
rectangle is nonzero with nonnegative coefficients everywhere. -/
theorem HasPositiveBivariateCoeffs.hasNonnegBivariateCoeffs {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasPositiveBivariateCoeffs f) : HasNonnegBivariateCoeffs f := by
  refine ⟨hf.1, fun m ↦ ?_⟩
  have hm : m = Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) :=
    finTwo_finsupp_eq m
  by_cases hi : m 0 ≤ degX f
  · by_cases hj : m 1 ≤ degY f
    · rw [hm]
      exact (hf.2 (m 0) hi (m 1) hj).le
    · have hlt : MvPolynomial.degreeOf 1 f < m 1 := by
        simp only [degY_def, not_le] at hj
        exact hj
      have hnotmem := MvPolynomial.notMem_support_of_degreeOf_lt 1 hlt
      exact (MvPolynomial.notMem_support_iff.mp hnotmem).ge
  · have hlt : MvPolynomial.degreeOf 0 f < m 0 := by
      simp only [degX_def, not_le] at hi
      exact hi
    have hnotmem := MvPolynomial.notMem_support_of_degreeOf_lt 0 hlt
    exact (MvPolynomial.notMem_support_iff.mp hnotmem).ge

/-- A bivariate polynomial `f : MvPolynomial (Fin 2) ℝ` admits a positive representation if
`f * f₁ = f₂` for some nonzero bivariate polynomials `f₁, f₂` with nonnegative coefficients. -/
@[expose] def HasBivariatePositiveRepresentation (f : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∃ f₁ f₂ : MvPolynomial (Fin 2) ℝ,
    HasNonnegBivariateCoeffs f₁ ∧ HasNonnegBivariateCoeffs f₂ ∧ f * f₁ = f₂

/-- A bivariate polynomial `f : MvPolynomial (Fin 2) ℝ` admits a strict positive representation if
`f * f₁ = f₂` for some bivariate polynomials `f₁, f₂` with strictly positive coefficients on their
coordinate-degree rectangles. -/
@[expose] def HasStrictBivariatePositiveRepresentation (f : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∃ f₁ f₂ : MvPolynomial (Fin 2) ℝ,
    HasPositiveBivariateCoeffs f₁ ∧ HasPositiveBivariateCoeffs f₂ ∧ f * f₁ = f₂

/-- Unapplied unfolding equation for `HasBivariatePositiveRepresentation`. -/
theorem hasBivariatePositiveRepresentation_def :
    HasBivariatePositiveRepresentation =
      fun f : MvPolynomial (Fin 2) ℝ ↦
        ∃ f₁ f₂ : MvPolynomial (Fin 2) ℝ,
          HasNonnegBivariateCoeffs f₁ ∧ HasNonnegBivariateCoeffs f₂ ∧ f * f₁ = f₂ :=
  rfl

/-- Unapplied unfolding equation for `HasStrictBivariatePositiveRepresentation`. -/
theorem hasStrictBivariatePositiveRepresentation_def :
    HasStrictBivariatePositiveRepresentation =
      fun f : MvPolynomial (Fin 2) ℝ ↦
        ∃ f₁ f₂ : MvPolynomial (Fin 2) ℝ,
          HasPositiveBivariateCoeffs f₁ ∧ HasPositiveBivariateCoeffs f₂ ∧ f * f₁ = f₂ :=
  rfl

/-- Every strict bivariate positive representation yields a bivariate positive representation. -/
theorem HasStrictBivariatePositiveRepresentation.hasBivariatePositiveRepresentation
    {f : MvPolynomial (Fin 2) ℝ} (hf : HasStrictBivariatePositiveRepresentation f) :
    HasBivariatePositiveRepresentation f := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hmul⟩ := hf
  exact ⟨f₁, f₂, hf₁.hasNonnegBivariateCoeffs, hf₂.hasNonnegBivariateCoeffs, hmul⟩

end BivariateDefs

section RegionDefs

/-- The open circular slit/annular sector region $G(r_1, r_2, \psi) \subset \mathbb{C}$ consisting
of complex numbers $z$ with $r_1 < \|z\| < r_2$ and $|\arg z| > \psi$ (excluding the sector
$|\arg z| \le \psi$ around the positive real axis). -/
@[expose] def annularSector (r₁ r₂ ψ : ℝ) : Set ℂ :=
  {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂ ∧ ψ < |Complex.arg z|}

/-- Unapplied unfolding equation for `annularSector`. -/
theorem annularSector_def :
    annularSector = fun r₁ r₂ ψ : ℝ ↦ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂ ∧ ψ < |Complex.arg z|} :=
  rfl

/-- Membership characterization for `annularSector`. -/
@[simp, grind =]
theorem mem_annularSector_iff {r₁ r₂ ψ : ℝ} {z : ℂ} :
    z ∈ annularSector r₁ r₂ ψ ↔ r₁ < ‖z‖ ∧ ‖z‖ < r₂ ∧ ψ < |Complex.arg z| :=
  Iff.rfl

/-- Parameter condition stating that a real quadratic $x^2 - 2 r \cos \phi \, x + r^2$ belongs to
the annular sector region $G(r_1, r_2, \psi)$: $r_1 < r < r_2$ and $\psi < \phi \le \pi$. -/
@[expose] def QuadraticInRegion (r₁ r₂ ψ r φ : ℝ) : Prop :=
  r₁ < r ∧ r < r₂ ∧ ψ < φ ∧ φ ≤ Real.pi

/-- Unapplied unfolding equation for `QuadraticInRegion`. -/
theorem quadraticInRegion_def :
    QuadraticInRegion = fun r₁ r₂ ψ r φ : ℝ ↦ r₁ < r ∧ r < r₂ ∧ ψ < φ ∧ φ ≤ Real.pi :=
  rfl

/-- Characterization of `QuadraticInRegion`. -/
@[simp, grind =]
theorem quadraticInRegion_iff {r₁ r₂ ψ r φ : ℝ} :
    QuadraticInRegion r₁ r₂ ψ r φ ↔ r₁ < r ∧ r < r₂ ∧ ψ < φ ∧ φ ≤ Real.pi :=
  Iff.rfl

end RegionDefs

end Papers.arxiv_2401_11693
