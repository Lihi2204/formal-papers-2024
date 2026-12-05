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
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2401_11693.Defs

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Necessary Conditions at Infinity and Bivariate Counterexample

This module formalizes the first part of Section 1.4 of Ernst Meissner's 1911 paper
*Über positive Darstellungen von Polynomen* (English translation in `arXiv:2401.11693v1`):

* Coefficient, coordinate-degree, and multiplication rules for the leading-term polynomials
  $f(\infty, y)$ (`evalXInfty`) and $f(x, \infty)$ (`evalYInfty`) of bivariate real polynomials
  `f : MvPolynomial (Fin 2) ℝ`.
* Necessary positivity conditions at infinity for any bivariate real polynomial admitting a
  positive rational representation $f(x, y) = f_2(x, y) / f_1(x, y)$ with $f_1, f_2$ nonzero and
  nonnegative-coefficient: $f(\infty, y) > 0$ for all $y > 0$ and $f(x, \infty) > 0$ for all
  $x > 0$.
* Meissner's explicit counterexample $f(x, y) = x(y - 1)^2 + 1$, which satisfies $f(x, y) \ge 1 > 0$
  for all $x \ge 0$ and $y \in \mathbb{R}$, yet admits no bivariate positive representation
  because $f(\infty, y) = (y - 1)^2$ vanishes at $y = 1 > 0$.

## Main declarations

* `Papers.arxiv_2401_11693.bivarCoeff_eq_zero_of_degX_lt`,
  `Papers.arxiv_2401_11693.bivarCoeff_eq_zero_of_degY_lt`
* `Papers.arxiv_2401_11693.bivarCoeff_mul`
* `Papers.arxiv_2401_11693.coeff_evalXInfty`, `Papers.arxiv_2401_11693.coeff_evalYInfty`
* `Papers.arxiv_2401_11693.evalXInfty_ne_zero_of_hasNonnegBivariateCoeffs`,
  `Papers.arxiv_2401_11693.evalXInfty_eval_pos_of_hasNonnegBivariateCoeffs`
* `Papers.arxiv_2401_11693.evalYInfty_ne_zero_of_hasNonnegBivariateCoeffs`,
  `Papers.arxiv_2401_11693.evalYInfty_eval_pos_of_hasNonnegBivariateCoeffs`
* `Papers.arxiv_2401_11693.degX_mul_of_hasNonneg`,
  `Papers.arxiv_2401_11693.evalXInfty_mul_of_hasNonneg`,
  `Papers.arxiv_2401_11693.degY_mul_of_hasNonneg`,
  `Papers.arxiv_2401_11693.evalYInfty_mul_of_hasNonneg`
* `Papers.arxiv_2401_11693.evalXInfty_pos_of_hasBivariatePositiveRepresentation`,
  `Papers.arxiv_2401_11693.evalYInfty_pos_of_hasBivariatePositiveRepresentation`,
  `Papers.arxiv_2401_11693.eval_pos_of_hasBivariatePositiveRepresentation`
* `Papers.arxiv_2401_11693.counterexamplePoly`,
  `Papers.arxiv_2401_11693.eval_counterexamplePoly`,
  `Papers.arxiv_2401_11693.one_le_eval_counterexamplePoly`,
  `Papers.arxiv_2401_11693.pos_eval_counterexamplePoly`,
  `Papers.arxiv_2401_11693.degX_counterexamplePoly`,
  `Papers.arxiv_2401_11693.degY_counterexamplePoly`,
  `Papers.arxiv_2401_11693.evalXInfty_counterexamplePoly`,
  `Papers.arxiv_2401_11693.evalXInfty_counterexamplePoly_eval_one`,
  `Papers.arxiv_2401_11693.not_hasBivariatePositiveRepresentation_counterexamplePoly`

## Source correspondence

In `Positive_Rational_Polynomials.tex`:

* Section 1.4 (`eq. (10)` and `eq. (11)`, lines 353–390):
  `evalXInfty_pos_of_hasBivariatePositiveRepresentation`,
  `evalYInfty_pos_of_hasBivariatePositiveRepresentation`,
  `eval_pos_of_hasBivariatePositiveRepresentation`.
* Section 1.4 (`eq. (12)`, lines 391–401):
  `counterexamplePoly`, `one_le_eval_counterexamplePoly`, `pos_eval_counterexamplePoly`,
  `degX_counterexamplePoly`, `degY_counterexamplePoly`, `evalXInfty_counterexamplePoly`,
  `evalXInfty_counterexamplePoly_eval_one`,
  `not_hasBivariatePositiveRepresentation_counterexamplePoly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_11693

open Polynomial

section BivariateCoeffLemmas

private noncomputable def bivarIndex (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j

private lemma bivarIndex_def (i j : ℕ) :
    bivarIndex i j = Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j :=
  rfl

private lemma bivarIndex_apply_zero (i j : ℕ) : bivarIndex i j 0 = i := by
  simp [bivarIndex]

private lemma bivarIndex_apply_one (i j : ℕ) : bivarIndex i j 1 = j := by
  simp [bivarIndex]

private lemma bivarIndex_eq_self (m : Fin 2 →₀ ℕ) : bivarIndex (m 0) (m 1) = m :=
  (finTwo_finsupp_eq m).symm

private lemma bivarCoeff_eq_coeff (f : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    bivarCoeff f i j = f.coeff (bivarIndex i j) :=
  rfl

/-- Any coefficient `bivarCoeff f i j` with `degX f < i` vanishes. -/
theorem bivarCoeff_eq_zero_of_degX_lt {f : MvPolynomial (Fin 2) ℝ} {i : ℕ}
    (hi : degX f < i) (j : ℕ) : bivarCoeff f i j = 0 := by
  rw [bivarCoeff_eq_coeff]
  have hlt : MvPolynomial.degreeOf 0 f < bivarIndex i j 0 := by
    rw [bivarIndex_apply_zero, ← degX_def]
    exact hi
  exact MvPolynomial.notMem_support_iff.mp (MvPolynomial.notMem_support_of_degreeOf_lt 0 hlt)

/-- Any coefficient `bivarCoeff f i j` with `degY f < j` vanishes. -/
theorem bivarCoeff_eq_zero_of_degY_lt {f : MvPolynomial (Fin 2) ℝ} {j : ℕ}
    (hj : degY f < j) (i : ℕ) : bivarCoeff f i j = 0 := by
  rw [bivarCoeff_eq_coeff]
  have hlt : MvPolynomial.degreeOf 1 f < bivarIndex i j 1 := by
    rw [bivarIndex_apply_one, ← degY_def]
    exact hj
  exact MvPolynomial.notMem_support_iff.mp (MvPolynomial.notMem_support_of_degreeOf_lt 1 hlt)

/-- Cauchy-product formula for the `(i, j)`-th coefficient of a product of two bivariate
polynomials. -/
theorem bivarCoeff_mul (f g : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    bivarCoeff (f * g) i j =
      ∑ p ∈ Finset.antidiagonal i, ∑ q ∈ Finset.antidiagonal j,
        bivarCoeff f p.1 q.1 * bivarCoeff g p.2 q.2 := by
  rw [bivarCoeff_eq_coeff, MvPolynomial.coeff_mul, ← Finset.sum_product']
  refine Finset.sum_bij
    (fun (x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) _ ↦ ((x.1 0, x.2 0), (x.1 1, x.2 1)))
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
    refine ⟨?_, ?_⟩
    · have h0 := DFunLike.congr_fun hx 0
      simpa [bivarIndex_apply_zero] using h0
    · have h1 := DFunLike.congr_fun hx 1
      simpa [bivarIndex_apply_one] using h1
  · intro x₁ _ x₂ _ heq
    simp only [Prod.mk.injEq] at heq
    ext1
    · rw [finTwo_finsupp_eq x₁.1, finTwo_finsupp_eq x₂.1, heq.1.1, heq.2.1]
    · rw [finTwo_finsupp_eq x₁.2, finTwo_finsupp_eq x₂.2, heq.1.2, heq.2.2]
  · intro pq hpq
    rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hpq
    refine ⟨(bivarIndex pq.1.1 pq.2.1, bivarIndex pq.1.2 pq.2.2), ?_, ?_⟩
    · rw [Finset.mem_antidiagonal]
      ext k
      fin_cases k
      · simp [bivarIndex_apply_zero, hpq.1]
      · simp [bivarIndex_apply_one, hpq.2]
    · simp [bivarIndex_apply_zero, bivarIndex_apply_one]
  · intro x _
    rw [bivarCoeff_eq_coeff, bivarCoeff_eq_coeff, bivarIndex_eq_self x.1, bivarIndex_eq_self x.2]

/-- The `j`-th coefficient of `evalXInfty f` is `bivarCoeff f (degX f) j` for every `j : ℕ`. -/
@[simp]
theorem coeff_evalXInfty (f : MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    (evalXInfty f).coeff j = bivarCoeff f (degX f) j := by
  rw [evalXInfty_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j ≤ degY f
  · have hmem : j ∈ Finset.range (degY f + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [Ne.symm hbj]
    · intro hnotmem
      exact False.elim (hnotmem hmem)
  · push Not at hj
    rw [bivarCoeff_eq_zero_of_degY_lt hj]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbj : j ≠ b := by
      have hb' := Finset.mem_range.mp hb
      omega
    simp [hbj]

/-- The `i`-th coefficient of `evalYInfty f` is `bivarCoeff f i (degY f)` for every `i : ℕ`. -/
@[simp]
theorem coeff_evalYInfty (f : MvPolynomial (Fin 2) ℝ) (i : ℕ) :
    (evalYInfty f).coeff i = bivarCoeff f i (degY f) := by
  rw [evalYInfty_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hi : i ≤ degX f
  · have hmem : i ∈ Finset.range (degX f + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [Ne.symm hbi]
    · intro hnotmem
      exact False.elim (hnotmem hmem)
  · push Not at hi
    rw [bivarCoeff_eq_zero_of_degX_lt hi]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbi : i ≠ b := by
      have hb' := Finset.mem_range.mp hb
      omega
    simp [hbi]

/-- Any nonzero bivariate polynomial `f` has nonzero `x = ∞` leading polynomial `evalXInfty f`. -/
theorem evalXInfty_ne_zero {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) :
    evalXInfty f ≠ 0 := by
  have hsupp : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_mem_eq_sup f.support hsupp (fun m : Fin 2 →₀ ℕ ↦ m 0)
  have hm0 : m 0 = degX f := by
    rw [degX_def, MvPolynomial.degreeOf_eq_sup]
    exact hm_max.symm
  have hm_coeff : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm_mem
  intro hzero
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (m 1)) hzero
  rw [coeff_evalXInfty, coeff_zero, ← hm0, bivarCoeff_eq_coeff, bivarIndex_eq_self m] at hcoeff
  exact hm_coeff hcoeff

/-- Any nonzero bivariate polynomial `f` has nonzero `y = ∞` leading polynomial `evalYInfty f`. -/
theorem evalYInfty_ne_zero {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) :
    evalYInfty f ≠ 0 := by
  have hsupp : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_mem_eq_sup f.support hsupp (fun m : Fin 2 →₀ ℕ ↦ m 1)
  have hm1 : m 1 = degY f := by
    rw [degY_def, MvPolynomial.degreeOf_eq_sup]
    exact hm_max.symm
  have hm_coeff : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm_mem
  intro hzero
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (m 0)) hzero
  rw [coeff_evalYInfty, coeff_zero, ← hm1, bivarCoeff_eq_coeff, bivarIndex_eq_self m] at hcoeff
  exact hm_coeff hcoeff

/-- If `HasNonnegBivariateCoeffs f`, then `evalXInfty f ≠ 0`. -/
theorem evalXInfty_ne_zero_of_hasNonnegBivariateCoeffs {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasNonnegBivariateCoeffs f) : evalXInfty f ≠ 0 :=
  evalXInfty_ne_zero hf.1

/-- If `HasNonnegBivariateCoeffs f`, then `evalYInfty f ≠ 0`. -/
theorem evalYInfty_ne_zero_of_hasNonnegBivariateCoeffs {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasNonnegBivariateCoeffs f) : evalYInfty f ≠ 0 :=
  evalYInfty_ne_zero hf.1

/-- If `HasNonnegBivariateCoeffs f`, then every coefficient of `evalXInfty f` is nonnegative. -/
theorem evalXInfty_coeff_nonneg_of_hasNonnegBivariateCoeffs {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasNonnegBivariateCoeffs f) (j : ℕ) : 0 ≤ (evalXInfty f).coeff j := by
  rw [coeff_evalXInfty, bivarCoeff_def]
  exact hf.2 _

/-- If `HasNonnegBivariateCoeffs f`, then every coefficient of `evalYInfty f` is nonnegative. -/
theorem evalYInfty_coeff_nonneg_of_hasNonnegBivariateCoeffs {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasNonnegBivariateCoeffs f) (i : ℕ) : 0 ≤ (evalYInfty f).coeff i := by
  rw [coeff_evalYInfty, bivarCoeff_def]
  exact hf.2 _

/-- If `HasNonnegBivariateCoeffs f`, then `(evalXInfty f).eval y > 0` for every `y > 0`. -/
theorem evalXInfty_eval_pos_of_hasNonnegBivariateCoeffs {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasNonnegBivariateCoeffs f) {y : ℝ} (hy : 0 < y) :
    0 < (evalXInfty f).eval y := by
  have hne : evalXInfty f ≠ 0 := evalXInfty_ne_zero_of_hasNonnegBivariateCoeffs hf
  rw [eval_eq_sum_range]
  refine Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (evalXInfty_coeff_nonneg_of_hasNonnegBivariateCoeffs hf j)
      (pow_nonneg hy.le j)) ?_
  let d := (evalXInfty f).natDegree
  have hd_ne : (evalXInfty f).coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hd_pos : 0 < (evalXInfty f).coeff d :=
    lt_of_le_of_ne (evalXInfty_coeff_nonneg_of_hasNonnegBivariateCoeffs hf d) (Ne.symm hd_ne)
  exact ⟨d, Finset.mem_range.mpr (Nat.lt_succ_self d), mul_pos hd_pos (pow_pos hy d)⟩

/-- If `HasNonnegBivariateCoeffs f`, then `(evalYInfty f).eval x > 0` for every `x > 0`. -/
theorem evalYInfty_eval_pos_of_hasNonnegBivariateCoeffs {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasNonnegBivariateCoeffs f) {x : ℝ} (hx : 0 < x) :
    0 < (evalYInfty f).eval x := by
  have hne : evalYInfty f ≠ 0 := evalYInfty_ne_zero_of_hasNonnegBivariateCoeffs hf
  rw [eval_eq_sum_range]
  refine Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (evalYInfty_coeff_nonneg_of_hasNonnegBivariateCoeffs hf i)
      (pow_nonneg hx.le i)) ?_
  let d := (evalYInfty f).natDegree
  have hd_ne : (evalYInfty f).coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hd_pos : 0 < (evalYInfty f).coeff d :=
    lt_of_le_of_ne (evalYInfty_coeff_nonneg_of_hasNonnegBivariateCoeffs hf d) (Ne.symm hd_ne)
  exact ⟨d, Finset.mem_range.mpr (Nat.lt_succ_self d), mul_pos hd_pos (pow_pos hx d)⟩

private lemma bivarCoeff_mul_topX (f g : MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    bivarCoeff (f * g) (degX f + degX g) j = (evalXInfty f * evalXInfty g).coeff j := by
  rw [bivarCoeff_mul, coeff_mul]
  rw [Finset.sum_eq_single (degX f, degX g)]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [coeff_evalXInfty, coeff_evalXInfty]
  · intro p hp hpne
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : degX f < p.1
    · refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [bivarCoeff_eq_zero_of_degX_lt hp1, zero_mul]
    · have hp2 : degX g < p.2 := by
        have hp1' : p.1 ≤ degX f := Nat.le_of_not_lt hp1
        by_cases h1 : p.1 = degX f
        · have h2 : p.2 ≠ degX g := fun h2 ↦ hpne (Prod.ext h1 h2)
          omega
        · omega
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [bivarCoeff_eq_zero_of_degX_lt hp2, mul_zero]
  · intro hnotmem
    exact False.elim (hnotmem (Finset.mem_antidiagonal.mpr rfl))

private lemma bivarCoeff_mul_topY (f g : MvPolynomial (Fin 2) ℝ) (i : ℕ) :
    bivarCoeff (f * g) i (degY f + degY g) = (evalYInfty f * evalYInfty g).coeff i := by
  rw [bivarCoeff_mul, Finset.sum_comm, coeff_mul]
  rw [Finset.sum_eq_single (degY f, degY g)]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_evalYInfty, coeff_evalYInfty]
  · intro q hq hqne
    rw [Finset.mem_antidiagonal] at hq
    by_cases hq1 : degY f < q.1
    · refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [bivarCoeff_eq_zero_of_degY_lt hq1, zero_mul]
    · have hq2 : degY g < q.2 := by
        have hq1' : q.1 ≤ degY f := Nat.le_of_not_lt hq1
        by_cases h1 : q.1 = degY f
        · have h2 : q.2 ≠ degY g := fun h2 ↦ hqne (Prod.ext h1 h2)
          omega
        · omega
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [bivarCoeff_eq_zero_of_degY_lt hq2, mul_zero]
  · intro hnotmem
    exact False.elim (hnotmem (Finset.mem_antidiagonal.mpr rfl))

/-- For nonzero bivariate polynomials `f` and `g`, `degX (f * g) = degX f + degX g`. -/
theorem degX_mul {f g : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    degX (f * g) = degX f + degX g := by
  apply le_antisymm
  · exact MvPolynomial.degreeOf_mul_le 0 f g
  · have hprod_ne : evalXInfty f * evalXInfty g ≠ 0 :=
      mul_ne_zero (evalXInfty_ne_zero hf) (evalXInfty_ne_zero hg)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, (evalXInfty f * evalXInfty g).coeff j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hprod_ne (by ext j; simpa using hall j)
    rw [← bivarCoeff_mul_topX, bivarCoeff_eq_coeff] at hj₀
    have hmem : bivarIndex (degX f + degX g) j₀ ∈ (f * g).support :=
      MvPolynomial.mem_support_iff.mpr hj₀
    have hle : bivarIndex (degX f + degX g) j₀ 0 ≤
        (f * g).support.sup (fun m : Fin 2 →₀ ℕ ↦ m 0) :=
      Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 0) hmem
    rw [degX_def (f * g), MvPolynomial.degreeOf_eq_sup]
    simpa [bivarIndex_apply_zero] using hle

/-- For nonzero bivariate polynomials `f` and `g`,
`evalXInfty (f * g) = evalXInfty f * evalXInfty g`. -/
theorem evalXInfty_mul {f g : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    evalXInfty (f * g) = evalXInfty f * evalXInfty g := by
  ext j
  rw [coeff_evalXInfty, degX_mul hf hg, bivarCoeff_mul_topX]

/-- For nonzero bivariate polynomials `f` and `g`, `degY (f * g) = degY f + degY g`. -/
theorem degY_mul {f g : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    degY (f * g) = degY f + degY g := by
  apply le_antisymm
  · exact MvPolynomial.degreeOf_mul_le 1 f g
  · have hprod_ne : evalYInfty f * evalYInfty g ≠ 0 :=
      mul_ne_zero (evalYInfty_ne_zero hf) (evalYInfty_ne_zero hg)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℕ, (evalYInfty f * evalYInfty g).coeff i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hprod_ne (by ext i; simpa using hall i)
    rw [← bivarCoeff_mul_topY, bivarCoeff_eq_coeff] at hi₀
    have hmem : bivarIndex i₀ (degY f + degY g) ∈ (f * g).support :=
      MvPolynomial.mem_support_iff.mpr hi₀
    have hle : bivarIndex i₀ (degY f + degY g) 1 ≤
        (f * g).support.sup (fun m : Fin 2 →₀ ℕ ↦ m 1) :=
      Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 1) hmem
    rw [degY_def (f * g), MvPolynomial.degreeOf_eq_sup]
    simpa [bivarIndex_apply_one] using hle

/-- For nonzero bivariate polynomials `f` and `g`,
`evalYInfty (f * g) = evalYInfty f * evalYInfty g`. -/
theorem evalYInfty_mul {f g : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    evalYInfty (f * g) = evalYInfty f * evalYInfty g := by
  ext i
  rw [coeff_evalYInfty, degY_mul hf hg, bivarCoeff_mul_topY]

/-- If `f ≠ 0`, `HasNonnegBivariateCoeffs g`, and `f * g = h`, then `degX h = degX f + degX g`. -/
theorem degX_mul_of_hasNonneg {f g h : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0)
    (hg : HasNonnegBivariateCoeffs g) (hmul : f * g = h) :
    degX h = degX f + degX g := by
  rw [← hmul]
  exact degX_mul hf hg.1

/-- If `f ≠ 0`, `HasNonnegBivariateCoeffs g`, and `f * g = h`, then
`evalXInfty h = evalXInfty f * evalXInfty g`. -/
theorem evalXInfty_mul_of_hasNonneg {f g h : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0)
    (hg : HasNonnegBivariateCoeffs g) (hmul : f * g = h) :
    evalXInfty h = evalXInfty f * evalXInfty g := by
  rw [← hmul]
  exact evalXInfty_mul hf hg.1

/-- If `f ≠ 0`, `HasNonnegBivariateCoeffs g`, and `f * g = h`, then `degY h = degY f + degY g`. -/
theorem degY_mul_of_hasNonneg {f g h : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0)
    (hg : HasNonnegBivariateCoeffs g) (hmul : f * g = h) :
    degY h = degY f + degY g := by
  rw [← hmul]
  exact degY_mul hf hg.1

/-- If `f ≠ 0`, `HasNonnegBivariateCoeffs g`, and `f * g = h`, then
`evalYInfty h = evalYInfty f * evalYInfty g`. -/
theorem evalYInfty_mul_of_hasNonneg {f g h : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0)
    (hg : HasNonnegBivariateCoeffs g) (hmul : f * g = h) :
    evalYInfty h = evalYInfty f * evalYInfty g := by
  rw [← hmul]
  exact evalYInfty_mul hf hg.1

end BivariateCoeffLemmas

section NecessaryConditionsAtInfinity

/-- Every bivariate polynomial admitting a positive representation is nonzero. -/
theorem HasBivariatePositiveRepresentation.ne_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariatePositiveRepresentation f) : f ≠ 0 := by
  obtain ⟨f₁, f₂, _, hf₂, hmul⟩ := hf
  intro hzero
  rw [hzero, zero_mul] at hmul
  exact hf₂.1 hmul.symm

/-- A nonzero bivariate polynomial with nonnegative coefficients takes strictly positive values on
the open first quadrant `x > 0`, `y > 0`. -/
theorem HasNonnegBivariateCoeffs.eval_pos {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasNonnegBivariateCoeffs f) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < MvPolynomial.eval ![x, y] f := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_pos' (fun m _ ↦ ?_) ?_
  · refine mul_nonneg (hf.2 m) ?_
    refine Finset.prod_nonneg fun i _ ↦ ?_
    fin_cases i
    · exact pow_nonneg hx.le _
    · exact pow_nonneg hy.le _
  · obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hf.1
    refine ⟨m₀, hm₀, mul_pos ?_ ?_⟩
    · exact lt_of_le_of_ne (hf.2 m₀) (Ne.symm (MvPolynomial.mem_support_iff.mp hm₀))
    · rw [Fin.prod_univ_two]
      exact mul_pos (pow_pos hx _) (pow_pos hy _)

/-- Necessary condition at `x = ∞`: if `f` admits a bivariate positive representation, then
`(evalXInfty f).eval y > 0` for every `y > 0`. -/
theorem evalXInfty_pos_of_hasBivariatePositiveRepresentation
    {f : MvPolynomial (Fin 2) ℝ} (hf : HasBivariatePositiveRepresentation f)
    {y : ℝ} (hy : 0 < y) :
    0 < (evalXInfty f).eval y := by
  have hf_ne : f ≠ 0 := hf.ne_zero
  obtain ⟨f₁, f₂, hf₁, hf₂, hmul⟩ := hf
  have hinf := congrArg (fun p : ℝ[X] ↦ p.eval y) (evalXInfty_mul_of_hasNonneg hf_ne hf₁ hmul)
  rw [Polynomial.eval_mul] at hinf
  have h1 : 0 < (evalXInfty f₁).eval y := evalXInfty_eval_pos_of_hasNonnegBivariateCoeffs hf₁ hy
  have h2 : 0 < (evalXInfty f₂).eval y := evalXInfty_eval_pos_of_hasNonnegBivariateCoeffs hf₂ hy
  nlinarith

/-- Necessary condition at `y = ∞`: if `f` admits a bivariate positive representation, then
`(evalYInfty f).eval x > 0` for every `x > 0`. -/
theorem evalYInfty_pos_of_hasBivariatePositiveRepresentation
    {f : MvPolynomial (Fin 2) ℝ} (hf : HasBivariatePositiveRepresentation f)
    {x : ℝ} (hx : 0 < x) :
    0 < (evalYInfty f).eval x := by
  have hf_ne : f ≠ 0 := hf.ne_zero
  obtain ⟨f₁, f₂, hf₁, hf₂, hmul⟩ := hf
  have hinf := congrArg (fun p : ℝ[X] ↦ p.eval x) (evalYInfty_mul_of_hasNonneg hf_ne hf₁ hmul)
  rw [Polynomial.eval_mul] at hinf
  have h1 : 0 < (evalYInfty f₁).eval x := evalYInfty_eval_pos_of_hasNonnegBivariateCoeffs hf₁ hx
  have h2 : 0 < (evalYInfty f₂).eval x := evalYInfty_eval_pos_of_hasNonnegBivariateCoeffs hf₂ hx
  nlinarith

/-- Every bivariate polynomial admitting a positive representation takes strictly positive values on
the open first quadrant `x > 0`, `y > 0`. -/
theorem eval_pos_of_hasBivariatePositiveRepresentation
    {f : MvPolynomial (Fin 2) ℝ} (hf : HasBivariatePositiveRepresentation f)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < MvPolynomial.eval ![x, y] f := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hmul⟩ := hf
  have hev := congrArg (MvPolynomial.eval ![x, y]) hmul
  rw [map_mul] at hev
  have h1 : 0 < MvPolynomial.eval ![x, y] f₁ := hf₁.eval_pos hx hy
  have h2 : 0 < MvPolynomial.eval ![x, y] f₂ := hf₂.eval_pos hx hy
  nlinarith

end NecessaryConditionsAtInfinity

section Counterexample

/-- Meissner's counterexample polynomial $f(x, y) = x(y - 1)^2 + 1 \in \mathbb{R}[x, y]$, which is
bounded below by $1$ on $[0, \infty) \times \mathbb{R}$ yet fails $f(\infty, 1) > 0$. -/
noncomputable def counterexamplePoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 * (MvPolynomial.X 1 - 1) ^ 2 + 1

/-- Evaluation of `counterexamplePoly` at `(x, y)` is `x * (y - 1) ^ 2 + 1`. -/
@[simp]
theorem eval_counterexamplePoly (x y : ℝ) :
    MvPolynomial.eval ![x, y] counterexamplePoly = x * (y - 1) ^ 2 + 1 := by
  simp [counterexamplePoly]

/-- For every `x ≥ 0` and every `y : ℝ`, `counterexamplePoly` evaluates to at least `1`. -/
theorem one_le_eval_counterexamplePoly {x y : ℝ} (hx : 0 ≤ x) :
    1 ≤ MvPolynomial.eval ![x, y] counterexamplePoly := by
  rw [eval_counterexamplePoly]
  linarith [mul_nonneg hx (sq_nonneg (y - 1))]

/-- For every `x > 0` and every `y : ℝ` (in particular for `x > 0, y > 0`), `counterexamplePoly`
evaluates to a strictly positive real number. -/
theorem pos_eval_counterexamplePoly {x y : ℝ} (hx : 0 < x) :
    0 < MvPolynomial.eval ![x, y] counterexamplePoly := by
  linarith [one_le_eval_counterexamplePoly (y := y) hx.le]

private lemma bivarMonomial_eq_X_pow (a b : ℕ) :
    bivarMonomial a b = MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b := by
  rw [bivarMonomial_def]
  dsimp only
  rw [← bivarIndex_def, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rfl

private lemma bivarCoeff_bivarMonomial (a b i j : ℕ) :
    bivarCoeff (bivarMonomial a b) i j = if a = i ∧ b = j then 1 else 0 := by
  rw [bivarCoeff_eq_coeff, bivarMonomial_def]
  dsimp only
  rw [← bivarIndex_def, MvPolynomial.coeff_monomial]
  have hiff : bivarIndex a b = bivarIndex i j ↔ a = i ∧ b = j := by
    constructor
    · intro h
      exact ⟨by simpa [bivarIndex_apply_zero] using DFunLike.congr_fun h 0,
        by simpa [bivarIndex_apply_one] using DFunLike.congr_fun h 1⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  by_cases h : a = i ∧ b = j
  · simp [h]
  · have hne : bivarIndex a b ≠ bivarIndex i j := fun heq ↦ h (hiff.mp heq)
    simp [h, hne]

private lemma counterexamplePoly_expanded :
    counterexamplePoly =
      bivarMonomial 1 2 - (2 : ℝ) • bivarMonomial 1 1 + bivarMonomial 1 0 + bivarMonomial 0 0 := by
  rw [bivarMonomial_eq_X_pow 1 2, bivarMonomial_eq_X_pow 1 1,
    bivarMonomial_eq_X_pow 1 0, bivarMonomial_eq_X_pow 0 0, Algebra.smul_def]
  dsimp [counterexamplePoly]
  simp only [pow_zero, pow_one, mul_one, map_ofNat]
  ring

private lemma bivarCoeff_add (p q : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    bivarCoeff (p + q) i j = bivarCoeff p i j + bivarCoeff q i j :=
  map_add (MvPolynomial.coeffAddMonoidHom (bivarIndex i j)) p q

private lemma bivarCoeff_sub (p q : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    bivarCoeff (p - q) i j = bivarCoeff p i j - bivarCoeff q i j :=
  map_sub (MvPolynomial.coeffAddMonoidHom (bivarIndex i j)) p q

private lemma bivarCoeff_smul (c : ℝ) (p : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    bivarCoeff (c • p) i j = c * bivarCoeff p i j := by
  rw [bivarCoeff_eq_coeff, MvPolynomial.coeff_smul, smul_eq_mul, bivarCoeff_eq_coeff]

private lemma bivarCoeff_counterexamplePoly (i j : ℕ) :
    bivarCoeff counterexamplePoly i j =
      (if 1 = i ∧ 2 = j then (1 : ℝ) else 0) -
        2 * (if 1 = i ∧ 1 = j then (1 : ℝ) else 0) +
        (if 1 = i ∧ 0 = j then (1 : ℝ) else 0) +
        (if 0 = i ∧ 0 = j then (1 : ℝ) else 0) := by
  rw [counterexamplePoly_expanded, bivarCoeff_add, bivarCoeff_add, bivarCoeff_sub,
    bivarCoeff_smul]
  simp only [bivarCoeff_bivarMonomial]

/-- The `x`-degree of `counterexamplePoly` is `1`. -/
theorem degX_counterexamplePoly : degX counterexamplePoly = 1 := by
  apply le_antisymm
  · rw [degX_def, MvPolynomial.degreeOf_le_iff]
    intro m hm
    by_contra hlt
    push Not at hlt
    have hc : bivarCoeff counterexamplePoly (m 0) (m 1) = 0 := by
      rw [bivarCoeff_counterexamplePoly]
      have h1 : ¬ (1 = m 0 ∧ 2 = m 1) := by omega
      have h2 : ¬ (1 = m 0 ∧ 1 = m 1) := by omega
      have h3 : ¬ (1 = m 0 ∧ 0 = m 1) := by omega
      have h4 : ¬ (0 = m 0 ∧ 0 = m 1) := by omega
      simp [h1, h2, h3, h4]
    rw [bivarCoeff_eq_coeff, bivarIndex_eq_self m] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  · have hc : bivarCoeff counterexamplePoly 1 2 ≠ 0 := by
      rw [bivarCoeff_counterexamplePoly]
      norm_num
    rw [bivarCoeff_eq_coeff] at hc
    have hmem : bivarIndex 1 2 ∈ counterexamplePoly.support :=
      MvPolynomial.mem_support_iff.mpr hc
    have hle : bivarIndex 1 2 0 ≤ counterexamplePoly.support.sup (fun m : Fin 2 →₀ ℕ ↦ m 0) :=
      Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 0) hmem
    rw [degX_def, MvPolynomial.degreeOf_eq_sup]
    simpa [bivarIndex_apply_zero] using hle

/-- The `y`-degree of `counterexamplePoly` is `2`. -/
theorem degY_counterexamplePoly : degY counterexamplePoly = 2 := by
  apply le_antisymm
  · rw [degY_def, MvPolynomial.degreeOf_le_iff]
    intro m hm
    by_contra hlt
    push Not at hlt
    have hc : bivarCoeff counterexamplePoly (m 0) (m 1) = 0 := by
      rw [bivarCoeff_counterexamplePoly]
      have h1 : ¬ (1 = m 0 ∧ 2 = m 1) := by omega
      have h2 : ¬ (1 = m 0 ∧ 1 = m 1) := by omega
      have h3 : ¬ (1 = m 0 ∧ 0 = m 1) := by omega
      have h4 : ¬ (0 = m 0 ∧ 0 = m 1) := by omega
      simp [h1, h2, h3, h4]
    rw [bivarCoeff_eq_coeff, bivarIndex_eq_self m] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  · have hc : bivarCoeff counterexamplePoly 1 2 ≠ 0 := by
      rw [bivarCoeff_counterexamplePoly]
      norm_num
    rw [bivarCoeff_eq_coeff] at hc
    have hmem : bivarIndex 1 2 ∈ counterexamplePoly.support :=
      MvPolynomial.mem_support_iff.mpr hc
    have hle : bivarIndex 1 2 1 ≤ counterexamplePoly.support.sup (fun m : Fin 2 →₀ ℕ ↦ m 1) :=
      Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 1) hmem
    rw [degY_def, MvPolynomial.degreeOf_eq_sup]
    simpa [bivarIndex_apply_one] using hle

/-- The `x = ∞` leading polynomial of `counterexamplePoly` is `(Y - 1) ^ 2`. -/
theorem evalXInfty_counterexamplePoly :
    evalXInfty counterexamplePoly = (X - 1) ^ 2 := by
  rw [evalXInfty_def, degX_counterexamplePoly, degY_counterexamplePoly]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : bivarCoeff counterexamplePoly 1 0 = 1 := by
    rw [bivarCoeff_counterexamplePoly]; norm_num
  have hc1 : bivarCoeff counterexamplePoly 1 1 = -2 := by
    rw [bivarCoeff_counterexamplePoly]; norm_num
  have hc2 : bivarCoeff counterexamplePoly 1 2 = 1 := by
    rw [bivarCoeff_counterexamplePoly]; norm_num
  rw [hc0, hc1, hc2]
  simp only [map_one, map_neg, map_ofNat, pow_zero, pow_one, mul_one, one_mul]
  ring

/-- The `x = ∞` leading polynomial of `counterexamplePoly` vanishes at `y = 1`. -/
@[simp]
theorem evalXInfty_counterexamplePoly_eval_one :
    (evalXInfty counterexamplePoly).eval 1 = 0 := by
  rw [evalXInfty_counterexamplePoly]
  norm_num

/-- Meissner's counterexample `counterexamplePoly` admits no bivariate positive rational
representation, even though it is strictly positive on the entire open first quadrant. -/
theorem not_hasBivariatePositiveRepresentation_counterexamplePoly :
    ¬ HasBivariatePositiveRepresentation counterexamplePoly := by
  intro hrep
  have hpos := evalXInfty_pos_of_hasBivariatePositiveRepresentation hrep zero_lt_one
  rw [evalXInfty_counterexamplePoly_eval_one] at hpos
  exact lt_irrefl (0 : ℝ) hpos

end Counterexample

end Papers.arxiv_2401_11693
