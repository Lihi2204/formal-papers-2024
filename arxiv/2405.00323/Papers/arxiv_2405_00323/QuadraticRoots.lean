module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. S. Boxonov, U. A. Rozikov, "Stability
   analysis of a three-dimensional system of Topp model with diabetes", arXiv:2405.00323,
   https://arxiv.org/abs/2405.00323v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Root Location Criterion for Real Quadratic Polynomials

Formalization of the root-location classification relative to the open unit disk for monic
quadratic polynomials $F(\lambda) = \lambda^2 + B \lambda + C$ with real coefficients $B, C \in \R$.

## Main declarations

- `Papers.arxiv_2405_00323.realQuadEval`: evaluation of $F(x) = x^2 + B x + C$ on $\R$,
  together with `realQuadEval_one` and `realQuadEval_neg_one`.
- `Papers.arxiv_2405_00323.IsComplexQuadRoots`: relation asserting that
  $\lambda_1, \lambda_2 \in \C$ are the complex roots (counted with multiplicity) of
  $X^2 + B X + C$.
- `Papers.arxiv_2405_00323.isComplexQuadRoots_iff_vieta`,
  `Papers.arxiv_2405_00323.isComplexQuadRoots_dichotomy`,
  `Papers.arxiv_2405_00323.isComplexQuadRoots_disc_lt_zero_iff`:
  Vieta identities, real versus complex-conjugate root dichotomy, and discriminant criterion.
- `Papers.arxiv_2405_00323.quadRoots_norm_lt_one_iff`,
  `Papers.arxiv_2405_00323.quadRoots_one_eq_neg_one_iff`,
  `Papers.arxiv_2405_00323.quadRoots_one_lt_one_gt_iff`,
  `Papers.arxiv_2405_00323.quadRoots_norm_gt_one_iff`,
  `Papers.arxiv_2405_00323.quadRoots_conj_norm_eq_one_iff`,
  `Papers.arxiv_2405_00323.quadRoots_both_eq_neg_one_iff`:
  Schur-Cohn root location classification when $F(1) > 0$.
- `Papers.arxiv_2405_00323.quadRoots_other_norm_lt_one_of_eval_one_eq_zero`,
  `Papers.arxiv_2405_00323.quadRoots_other_norm_eq_one_of_eval_one_eq_zero`,
  `Papers.arxiv_2405_00323.quadRoots_other_norm_gt_one_of_eval_one_eq_zero`:
  modulus of the second root when $F(1) = 0$.
- `Papers.arxiv_2405_00323.quadRoots_exists_gt_one_of_eval_one_lt_zero`,
  `Papers.arxiv_2405_00323.quadRoots_other_lt_neg_one_iff`,
  `Papers.arxiv_2405_00323.quadRoots_other_eq_neg_one_iff`,
  `Papers.arxiv_2405_00323.quadRoots_other_mem_Ioo_iff`:
  location of both real roots when $F(1) < 0$.

## Source correspondence

- Lemma 2 of `RB-GIB.tex`:
  items `(i.1)`–`(i.6)`, `(ii)`, and `(iii.1)`–`(iii.2)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00323

open Polynomial

/-- Evaluation of the monic real quadratic polynomial $F(x) = x^2 + B x + C$ at $x \in \R$. -/
@[expose] def realQuadEval (B C x : ℝ) : ℝ := x ^ 2 + B * x + C

@[simp]
theorem realQuadEval_def (B C x : ℝ) : realQuadEval B C x = x ^ 2 + B * x + C := rfl

theorem realQuadEval_one (B C : ℝ) : realQuadEval B C 1 = 1 + B + C := by
  simp [realQuadEval]

theorem realQuadEval_neg_one (B C : ℝ) : realQuadEval B C (-1) = 1 - B + C := by
  simp [realQuadEval]
  ring

/-- Predicate asserting that $\lambda_1, \lambda_2 \in \C$ are the two roots (with multiplicity) of
the monic real quadratic polynomial $X^2 + B X + C$. -/
@[expose] def IsComplexQuadRoots (B C : ℝ) (lam₁ lam₂ : ℂ) : Prop :=
  Polynomial.X ^ 2 + Polynomial.C (B : ℂ) * Polynomial.X + Polynomial.C (C : ℂ) =
    (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂)

theorem isComplexQuadRoots_def (B C : ℝ) (lam₁ lam₂ : ℂ) :
    IsComplexQuadRoots B C lam₁ lam₂ ↔
      Polynomial.X ^ 2 + Polynomial.C (B : ℂ) * Polynomial.X + Polynomial.C (C : ℂ) =
        (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂) :=
  Iff.rfl

/-- Vieta's formulas characterizing when $\lambda_1, \lambda_2 \in \C$ are the roots of
$X^2 + B X + C$. -/
theorem isComplexQuadRoots_iff_vieta {B C : ℝ} {lam₁ lam₂ : ℂ} :
    IsComplexQuadRoots B C lam₁ lam₂ ↔ lam₁ + lam₂ = -(B : ℂ) ∧ lam₁ * lam₂ = (C : ℂ) := by
  constructor
  · intro h
    have h1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) h
    have h0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_mul_X,
      sub_mul, mul_sub, coeff_sub] at h1 h0
    norm_num at h1 h0
    constructor
    · calc
        lam₁ + lam₂ = -(-lam₁ - lam₂) := by ring
        _ = -(B : ℂ) := by rw [← h1]
    · exact h0.symm
  · rintro ⟨hsum, hmul⟩
    rw [isComplexQuadRoots_def]
    have hB : (B : ℂ) = -(lam₁ + lam₂) := by
      calc
        (B : ℂ) = -(-(B : ℂ)) := by ring
        _ = -(lam₁ + lam₂) := by rw [hsum]
    rw [hB, ← hmul]
    simp only [map_neg, map_add, map_mul]
    ring

/-- Symmetry of `IsComplexQuadRoots` in its two complex roots. -/
theorem isComplexQuadRoots_symm {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) : IsComplexQuadRoots B C lam₂ lam₁ := by
  rw [isComplexQuadRoots_def] at h ⊢
  rw [h, mul_comm]

/-- The first root satisfies $\lambda_1^2 + B \lambda_1 + C = 0$. -/
theorem isComplexQuadRoots_eval_left {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) :
    lam₁ ^ 2 + (B : ℂ) * lam₁ + (C : ℂ) = 0 := by
  obtain ⟨hsum, hmul⟩ := isComplexQuadRoots_iff_vieta.mp h
  have hB : (B : ℂ) = -(lam₁ + lam₂) := by
    calc
      (B : ℂ) = -(-(B : ℂ)) := by ring
      _ = -(lam₁ + lam₂) := by rw [hsum]
  rw [hB, ← hmul]
  ring

/-- The second root satisfies $\lambda_2^2 + B \lambda_2 + C = 0$. -/
theorem isComplexQuadRoots_eval_right {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) :
    lam₂ ^ 2 + (B : ℂ) * lam₂ + (C : ℂ) = 0 :=
  isComplexQuadRoots_eval_left (isComplexQuadRoots_symm h)

/-- Two distinct complex roots of $\lambda^2 + B \lambda + C = 0$ satisfy `IsComplexQuadRoots`. -/
theorem isComplexQuadRoots_of_ne_of_eval_eq_zero {B C : ℝ} {lam₁ lam₂ : ℂ}
    (hne : lam₁ ≠ lam₂)
    (h1 : lam₁ ^ 2 + (B : ℂ) * lam₁ + (C : ℂ) = 0)
    (h2 : lam₂ ^ 2 + (B : ℂ) * lam₂ + (C : ℂ) = 0) :
    IsComplexQuadRoots B C lam₁ lam₂ := by
  have hdiff : (lam₁ - lam₂) * (lam₁ + lam₂ + (B : ℂ)) = 0 := by
    calc
      (lam₁ - lam₂) * (lam₁ + lam₂ + (B : ℂ)) =
          (lam₁ ^ 2 + (B : ℂ) * lam₁ + (C : ℂ)) - (lam₂ ^ 2 + (B : ℂ) * lam₂ + (C : ℂ)) := by
        ring
      _ = 0 := by rw [h1, h2, sub_self]
  have hsum : lam₁ + lam₂ = -(B : ℂ) := by
    rcases mul_eq_zero.mp hdiff with hzero | hlin
    · exact absurd (sub_eq_zero.mp hzero) hne
    · linear_combination hlin
  have hmul : lam₁ * lam₂ = (C : ℂ) := by
    have hlam2 : lam₂ = -(B : ℂ) - lam₁ := by linear_combination hsum
    rw [hlam2]
    linear_combination -h1
  exact isComplexQuadRoots_iff_vieta.mpr ⟨hsum, hmul⟩

/-- Product identity $(1 - \lambda_1)(1 - \lambda_2) = F(1)$ for the roots of
$X^2 + B X + C$. -/
theorem isComplexQuadRoots_eval_one {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) :
    (1 - lam₁) * (1 - lam₂) = (realQuadEval B C 1 : ℂ) := by
  obtain ⟨hsum, hmul⟩ := isComplexQuadRoots_iff_vieta.mp h
  rw [realQuadEval_one]
  push_cast
  calc
    (1 - lam₁) * (1 - lam₂) = 1 - (lam₁ + lam₂) + lam₁ * lam₂ := by ring
    _ = 1 - -(B : ℂ) + (C : ℂ) := by rw [hsum, hmul]
    _ = 1 + (B : ℂ) + (C : ℂ) := by ring

/-- Product identity $(1 + \lambda_1)(1 + \lambda_2) = F(-1)$ for the roots of
$X^2 + B X + C$. -/
theorem isComplexQuadRoots_eval_neg_one {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) :
    (1 + lam₁) * (1 + lam₂) = (realQuadEval B C (-1) : ℂ) := by
  obtain ⟨hsum, hmul⟩ := isComplexQuadRoots_iff_vieta.mp h
  rw [realQuadEval_neg_one]
  push_cast
  calc
    (1 + lam₁) * (1 + lam₂) = 1 + (lam₁ + lam₂) + lam₁ * lam₂ := by ring
    _ = 1 + -(B : ℂ) + (C : ℂ) := by rw [hsum, hmul]
    _ = 1 - (B : ℂ) + (C : ℂ) := by ring

/-- Root dichotomy for a real quadratic polynomial: either both roots are real, or they are a
pair of non-real complex conjugates. -/
theorem isComplexQuadRoots_dichotomy {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) :
    (lam₁.im = 0 ∧ lam₂.im = 0) ∨ (lam₁.im ≠ 0 ∧ lam₂ = starRingEnd ℂ lam₁) := by
  obtain ⟨hsum, hmul⟩ := isComplexQuadRoots_iff_vieta.mp h
  have him1 : lam₁.im + lam₂.im = 0 := by
    have := congrArg Complex.im hsum
    simpa using this
  have him2 : lam₁.re * lam₂.im + lam₁.im * lam₂.re = 0 := by
    have := congrArg Complex.im hmul
    simpa [Complex.mul_im] using this
  by_cases h1 : lam₁.im = 0
  · left
    refine ⟨h1, ?_⟩
    linarith
  · right
    refine ⟨h1, ?_⟩
    have hre : lam₂.re = lam₁.re := by
      have hprod : lam₁.im * (lam₂.re - lam₁.re) = 0 := by
        linear_combination him2 - lam₁.re * him1
      rcases mul_eq_zero.mp hprod with hzero | hdiff
      · exact absurd hzero h1
      · linarith
    apply Complex.ext
    · simpa using hre
    · simp only [Complex.conj_im]
      linarith

/-- Discriminant criterion: a real quadratic polynomial has non-real roots if and only if
$B^2 < 4 C$. -/
theorem isComplexQuadRoots_disc_lt_zero_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) :
    B ^ 2 < 4 * C ↔ lam₁.im ≠ 0 := by
  obtain ⟨hsum, hmul⟩ := isComplexQuadRoots_iff_vieta.mp h
  rcases isComplexQuadRoots_dichotomy h with ⟨him1, him2⟩ | ⟨him1, hconj⟩
  · have hre_sum : lam₁.re + lam₂.re = -B := by
      have := congrArg Complex.re hsum
      simpa using this
    have hre_mul : lam₁.re * lam₂.re = C := by
      have := congrArg Complex.re hmul
      simpa [Complex.mul_re, him1, him2] using this
    constructor
    · intro hdisc
      have hBsq : B ^ 2 = (lam₁.re + lam₂.re) ^ 2 := by
        calc
          B ^ 2 = (-B) ^ 2 := by ring
          _ = (lam₁.re + lam₂.re) ^ 2 := by rw [hre_sum]
      have hsq : 0 ≤ (lam₁.re - lam₂.re) ^ 2 := sq_nonneg _
      linarith
    · intro hne
      exact absurd him1 hne
  · have hre_sum : 2 * lam₁.re = -B := by
      have := congrArg Complex.re hsum
      rw [hconj] at this
      simpa [two_mul] using this
    have hre_mul : lam₁.re ^ 2 + lam₁.im ^ 2 = C := by
      have := congrArg Complex.re hmul
      rw [hconj] at this
      simpa [Complex.mul_re, sq] using this
    constructor
    · intro _
      exact him1
    · intro _
      have him_pos : 0 < lam₁.im ^ 2 := sq_pos_of_ne_zero him1
      have hB : B = -2 * lam₁.re := by linarith
      rw [hB]
      linarith

private lemma real_roots_vieta {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (him1 : lam₁.im = 0) (him2 : lam₂.im = 0) :
    lam₁.re + lam₂.re = -B ∧ lam₁.re * lam₂.re = C ∧
      ‖lam₁‖ = |lam₁.re| ∧ ‖lam₂‖ = |lam₂.re| := by
  obtain ⟨hsum, hmul⟩ := isComplexQuadRoots_iff_vieta.mp h
  have h1 : lam₁ = (lam₁.re : ℂ) := Complex.ext rfl (by simp [him1])
  have h2 : lam₂ = (lam₂.re : ℂ) := Complex.ext rfl (by simp [him2])
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg Complex.re hsum
    simpa using this
  · have := congrArg Complex.re hmul
    simpa [Complex.mul_re, him1, him2] using this
  · rw [h1, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  · rw [h2, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]

private lemma conj_roots_vieta {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hconj : lam₂ = starRingEnd ℂ lam₁) :
    2 * lam₁.re = -B ∧ ‖lam₁‖ ^ 2 = C ∧ ‖lam₂‖ = ‖lam₁‖ := by
  obtain ⟨hsum, hmul⟩ := isComplexQuadRoots_iff_vieta.mp h
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg Complex.re hsum
    rw [hconj] at this
    simpa [two_mul] using this
  · have hre := congrArg Complex.re hmul
    rw [hconj] at hre
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
      Complex.ofReal_re] at hre
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  · rw [hconj, Complex.norm_conj]

private lemma real_roots_factor_prod {B C x₁ x₂ : ℝ}
    (hsum : x₁ + x₂ = -B) (hmul : x₁ * x₂ = C) :
    (1 - x₁ ^ 2) * (1 - x₂ ^ 2) = realQuadEval B C 1 * realQuadEval B C (-1) := by
  rw [realQuadEval_one, realQuadEval_neg_one]
  have hB : B = -(x₁ + x₂) := by linarith
  rw [hB, ← hmul]
  ring

private lemma conj_roots_eval_one_pos {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (him1 : lam₁.im ≠ 0)
    (hconj : lam₂ = starRingEnd ℂ lam₁) :
    0 < realQuadEval B C 1 ∧ 0 < realQuadEval B C (-1) := by
  obtain ⟨hre, hnorm, _⟩ := conj_roots_vieta h hconj
  rw [Complex.sq_norm, Complex.normSq_apply] at hnorm
  have him_pos : 0 < lam₁.im ^ 2 := sq_pos_of_ne_zero him1
  have hB : B = -2 * lam₁.re := by linarith
  rw [realQuadEval_one, realQuadEval_neg_one, hB, ← hnorm]
  constructor
  · have : 0 ≤ (1 - lam₁.re) ^ 2 := sq_nonneg _
    linarith
  · have : 0 ≤ (1 + lam₁.re) ^ 2 := sq_nonneg _
    linarith

/-- Characterization of when both roots of $F(\lambda) = \lambda^2 + B \lambda + C$ lie strictly
inside the unit disk under $F(1) > 0$. -/
theorem quadRoots_norm_lt_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : 0 < realQuadEval B C 1) :
    ‖lam₁‖ < 1 ∧ ‖lam₂‖ < 1 ↔ 0 < realQuadEval B C (-1) ∧ C < 1 := by
  rcases isComplexQuadRoots_dichotomy h with ⟨him1, him2⟩ | ⟨him1, hconj⟩
  · obtain ⟨hsum, hmul, hn1, hn2⟩ := real_roots_vieta h him1 him2
    have hprod := real_roots_factor_prod hsum hmul
    rw [hn1, hn2]
    constructor
    · rintro ⟨hx1, hx2⟩
      have hx1_sq : lam₁.re ^ 2 < 1 := by nlinarith [abs_lt.mp hx1]
      have hx2_sq : lam₂.re ^ 2 < 1 := by nlinarith [abs_lt.mp hx2]
      have hprod_pos : 0 < realQuadEval B C 1 * realQuadEval B C (-1) := by nlinarith
      have hFm1 : 0 < realQuadEval B C (-1) := by nlinarith
      have hC : C < 1 := by nlinarith [abs_lt.mp hx1, abs_lt.mp hx2]
      exact ⟨hFm1, hC⟩
    · rintro ⟨hFm1, hC⟩
      have hprod_pos : 0 < (1 - lam₁.re ^ 2) * (1 - lam₂.re ^ 2) := by nlinarith
      have hC_gt : -1 < C := by
        linarith [realQuadEval_one B C, realQuadEval_neg_one B C]
      have hC_sq : lam₁.re ^ 2 * lam₂.re ^ 2 < 1 := by
        have : C ^ 2 < 1 := by nlinarith
        nlinarith
      have h1 : lam₁.re ^ 2 < 1 := by nlinarith
      have h2 : lam₂.re ^ 2 < 1 := by nlinarith
      exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
  · obtain ⟨_, hnorm, hn2⟩ := conj_roots_vieta h hconj
    obtain ⟨_, hFm1⟩ := conj_roots_eval_one_pos h him1 hconj
    rw [hn2]
    constructor
    · rintro ⟨hn1, _⟩
      have hC : C < 1 := by nlinarith [norm_nonneg lam₁]
      exact ⟨hFm1, hC⟩
    · rintro ⟨_, hC⟩
      have hn1 : ‖lam₁‖ < 1 := by nlinarith [norm_nonneg lam₁]
      exact ⟨hn1, hn1⟩

/-- Characterization of when $-1$ is a simple root of $F(\lambda) = \lambda^2 + B \lambda + C$
under $F(1) > 0$. -/
theorem quadRoots_one_eq_neg_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : 0 < realQuadEval B C 1) :
    ((lam₁ = -1 ∧ lam₂ ≠ -1) ∨ (lam₂ = -1 ∧ lam₁ ≠ -1)) ↔
      realQuadEval B C (-1) = 0 ∧ B ≠ 2 := by
  obtain ⟨hsum, _⟩ := isComplexQuadRoots_iff_vieta.mp h
  have hev := isComplexQuadRoots_eval_neg_one h
  constructor
  · intro hor
    have hFm1 : realQuadEval B C (-1) = 0 := by
      have hzero : (realQuadEval B C (-1) : ℂ) = 0 := by
        rw [← hev]
        rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> ring
      exact Complex.ofReal_eq_zero.mp hzero
    have hB_pos : 0 < B := by
      linarith [realQuadEval_one B C, realQuadEval_neg_one B C]
    have hB_ne : B ≠ 2 := by
      intro hB2
      rcases hor with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · apply h2
        rw [hB2] at hsum
        push_cast at hsum
        linear_combination hsum - h1
      · apply h1
        rw [hB2] at hsum
        push_cast at hsum
        linear_combination hsum - h2
    exact ⟨hFm1, hB_ne⟩
  · rintro ⟨hFm1, hB_ne⟩
    have hzero : (1 + lam₁) * (1 + lam₂) = 0 := by
      rw [hev, hFm1, Complex.ofReal_zero]
    rcases mul_eq_zero.mp hzero with h1 | h2
    · left
      have hlam1 : lam₁ = -1 := by linear_combination h1
      refine ⟨hlam1, fun hlam2 => hB_ne ?_⟩
      have hre := congrArg Complex.re hsum
      rw [hlam1, hlam2] at hre
      norm_num at hre
      linarith
    · right
      have hlam2 : lam₂ = -1 := by linear_combination h2
      refine ⟨hlam2, fun hlam1 => hB_ne ?_⟩
      have hre := congrArg Complex.re hsum
      rw [hlam1, hlam2] at hre
      norm_num at hre
      linarith

/-- Characterization of when one root of $F(\lambda) = \lambda^2 + B \lambda + C$ lies inside
the open unit disk and the other lies strictly outside under $F(1) > 0$. -/
theorem quadRoots_one_lt_one_gt_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : 0 < realQuadEval B C 1) :
    ((‖lam₁‖ < 1 ∧ 1 < ‖lam₂‖) ∨ (‖lam₂‖ < 1 ∧ 1 < ‖lam₁‖)) ↔
      realQuadEval B C (-1) < 0 := by
  rcases isComplexQuadRoots_dichotomy h with ⟨him1, him2⟩ | ⟨him1, hconj⟩
  · obtain ⟨hsum, hmul, hn1, hn2⟩ := real_roots_vieta h him1 him2
    have hprod := real_roots_factor_prod hsum hmul
    rw [hn1, hn2]
    constructor
    · intro hor
      have hprod_neg : (1 - lam₁.re ^ 2) * (1 - lam₂.re ^ 2) < 0 := by
        rcases hor with ⟨hx1, hx2⟩ | ⟨hx2, hx1⟩
        · have : lam₁.re ^ 2 < 1 := by nlinarith [abs_lt.mp hx1]
          have : 1 < lam₂.re ^ 2 := by
            have := sq_abs lam₂.re
            nlinarith [abs_nonneg lam₂.re]
          nlinarith
        · have : lam₂.re ^ 2 < 1 := by nlinarith [abs_lt.mp hx2]
          have : 1 < lam₁.re ^ 2 := by
            have := sq_abs lam₁.re
            nlinarith [abs_nonneg lam₁.re]
          nlinarith
      nlinarith
    · intro hFm1
      have hprod_neg : (1 - lam₁.re ^ 2) * (1 - lam₂.re ^ 2) < 0 := by nlinarith
      by_cases h1 : lam₁.re ^ 2 < 1
      · left
        have h2 : 1 < lam₂.re ^ 2 := by nlinarith
        refine ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, lt_abs.mpr ?_⟩
        rcases le_or_gt 0 lam₂.re with hge | hlt
        · left; nlinarith
        · right; nlinarith
      · right
        have h1' : 1 < lam₁.re ^ 2 := by nlinarith
        have h2 : lam₂.re ^ 2 < 1 := by nlinarith
        refine ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, lt_abs.mpr ?_⟩
        rcases le_or_gt 0 lam₁.re with hge | hlt
        · left; nlinarith
        · right; nlinarith
  · obtain ⟨_, _, hn2⟩ := conj_roots_vieta h hconj
    obtain ⟨_, hFm1⟩ := conj_roots_eval_one_pos h him1 hconj
    rw [hn2]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
    · intro hneg
      linarith

/-- Characterization of when both roots of $F(\lambda) = \lambda^2 + B \lambda + C$ lie strictly
outside the closed unit disk under $F(1) > 0$. -/
theorem quadRoots_norm_gt_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : 0 < realQuadEval B C 1) :
    1 < ‖lam₁‖ ∧ 1 < ‖lam₂‖ ↔ 0 < realQuadEval B C (-1) ∧ 1 < C := by
  rcases isComplexQuadRoots_dichotomy h with ⟨him1, him2⟩ | ⟨him1, hconj⟩
  · obtain ⟨hsum, hmul, hn1, hn2⟩ := real_roots_vieta h him1 him2
    have hprod := real_roots_factor_prod hsum hmul
    rw [hn1, hn2]
    constructor
    · rintro ⟨hx1, hx2⟩
      have hx1_sq : 1 < lam₁.re ^ 2 := by
        have := sq_abs lam₁.re
        nlinarith [abs_nonneg lam₁.re]
      have hx2_sq : 1 < lam₂.re ^ 2 := by
        have := sq_abs lam₂.re
        nlinarith [abs_nonneg lam₂.re]
      have hFm1 : 0 < realQuadEval B C (-1) := by nlinarith
      have hC_sq_eq : C ^ 2 = lam₁.re ^ 2 * lam₂.re ^ 2 := by
        rw [← hmul]
        ring
      have hC_sq : 1 < C ^ 2 := by nlinarith
      have hC_gt : -1 < C := by
        linarith [realQuadEval_one B C, realQuadEval_neg_one B C]
      exact ⟨hFm1, by nlinarith⟩
    · rintro ⟨hFm1, hC⟩
      have hprod_pos : 0 < (1 - lam₁.re ^ 2) * (1 - lam₂.re ^ 2) := by nlinarith
      have hC_sq : 1 < lam₁.re ^ 2 * lam₂.re ^ 2 := by
        have hC_sq_eq : C ^ 2 = lam₁.re ^ 2 * lam₂.re ^ 2 := by
          rw [← hmul]
          ring
        nlinarith
      have h1 : 1 < lam₁.re ^ 2 := by
        by_contra hle
        push Not at hle
        have hb : lam₂.re ^ 2 < 1 := by nlinarith
        nlinarith [sq_nonneg lam₁.re, sq_nonneg lam₂.re]
      have h2 : 1 < lam₂.re ^ 2 := by
        by_contra hle
        push Not at hle
        have ha : lam₁.re ^ 2 < 1 := by nlinarith
        nlinarith [sq_nonneg lam₁.re, sq_nonneg lam₂.re]
      refine ⟨lt_abs.mpr ?_, lt_abs.mpr ?_⟩
      · rcases le_or_gt 0 lam₁.re with hge | hlt
        · left; nlinarith
        · right; nlinarith
      · rcases le_or_gt 0 lam₂.re with hge | hlt
        · left; nlinarith
        · right; nlinarith
  · obtain ⟨_, hnorm, hn2⟩ := conj_roots_vieta h hconj
    obtain ⟨_, hFm1⟩ := conj_roots_eval_one_pos h him1 hconj
    rw [hn2]
    constructor
    · rintro ⟨hn1, _⟩
      exact ⟨hFm1, by nlinarith [norm_nonneg lam₁]⟩
    · rintro ⟨_, hC⟩
      have hn1 : 1 < ‖lam₁‖ := by nlinarith [norm_nonneg lam₁]
      exact ⟨hn1, hn1⟩

/-- Characterization of when $F(\lambda) = \lambda^2 + B \lambda + C$ has a pair of non-real
complex-conjugate roots on the unit circle under $F(1) > 0$. -/
theorem quadRoots_conj_norm_eq_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : 0 < realQuadEval B C 1) :
    (lam₁.im ≠ 0 ∧ lam₂ = starRingEnd ℂ lam₁ ∧ ‖lam₁‖ = 1 ∧ ‖lam₂‖ = 1) ↔
      (-2 < B ∧ B < 2) ∧ C = 1 := by
  constructor
  · rintro ⟨him1, hconj, hn1, _⟩
    obtain ⟨_, hnorm, _⟩ := conj_roots_vieta h hconj
    have hC : C = 1 := by nlinarith
    have hdisc : B ^ 2 < 4 * C := (isComplexQuadRoots_disc_lt_zero_iff h).mpr him1
    rw [hC] at hdisc
    have hB_gt : -2 < B := by linarith [realQuadEval_one B C]
    exact ⟨⟨hB_gt, by nlinarith⟩, hC⟩
  · rintro ⟨⟨hB1, hB2⟩, hC⟩
    have hdisc : B ^ 2 < 4 * C := by nlinarith
    have him1 : lam₁.im ≠ 0 := (isComplexQuadRoots_disc_lt_zero_iff h).mp hdisc
    rcases isComplexQuadRoots_dichotomy h with ⟨hzero, _⟩ | ⟨_, hconj⟩
    · exact absurd hzero him1
    · obtain ⟨_, hnorm, hn2⟩ := conj_roots_vieta h hconj
      have hn1 : ‖lam₁‖ = 1 := by nlinarith [norm_nonneg lam₁]
      exact ⟨him1, hconj, hn1, by rw [hn2, hn1]⟩

/-- Characterization of when $-1$ is a double root of $F(\lambda) = \lambda^2 + B \lambda + C$
under $F(1) > 0$. -/
theorem quadRoots_both_eq_neg_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : 0 < realQuadEval B C 1) :
    (lam₁ = -1 ∧ lam₂ = -1) ↔ realQuadEval B C (-1) = 0 ∧ B = 2 := by
  obtain ⟨hsum, _⟩ := isComplexQuadRoots_iff_vieta.mp h
  have hev := isComplexQuadRoots_eval_neg_one h
  constructor
  · rintro ⟨rfl, rfl⟩
    have hFm1 : realQuadEval B C (-1) = 0 := by
      have hzero : (realQuadEval B C (-1) : ℂ) = 0 := by
        rw [← hev]
        ring
      exact Complex.ofReal_eq_zero.mp hzero
    have hB_pos : 0 < B := by
      linarith [realQuadEval_one B C, realQuadEval_neg_one B C]
    have hre := congrArg Complex.re hsum
    norm_num at hre
    exact ⟨hFm1, by linarith⟩
  · rintro ⟨hFm1, rfl⟩
    have hzero : (1 + lam₁) * (1 + lam₂) = 0 := by
      rw [hev, hFm1, Complex.ofReal_zero]
    rw [Complex.ofReal_ofNat] at hsum
    rcases mul_eq_zero.mp hzero with h1 | h2
    · have hlam1 : lam₁ = -1 := by linear_combination h1
      have hlam2 : lam₂ = -1 := by linear_combination hsum - hlam1
      exact ⟨hlam1, hlam2⟩
    · have hlam2 : lam₂ = -1 := by linear_combination h2
      have hlam1 : lam₁ = -1 := by linear_combination hsum - hlam2
      exact ⟨hlam1, hlam2⟩

/-- When $F(1) = 0$, at least one of the two roots equals $1$. -/
theorem quadRoots_eq_one_or_eq_one_of_eval_one_eq_zero {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : realQuadEval B C 1 = 0) :
    lam₁ = 1 ∨ lam₂ = 1 := by
  have hev := isComplexQuadRoots_eval_one h
  rw [hF1, Complex.ofReal_zero] at hev
  rcases mul_eq_zero.mp hev with h1 | h2
  · left; linear_combination -h1
  · right; linear_combination -h2

/-- When $\lambda_1 = 1$, the second root $\lambda_2$ satisfies $|\lambda_2| < 1 \iff |C| < 1$. -/
theorem quadRoots_other_norm_lt_one_of_eval_one_eq_zero {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (h₁ : lam₁ = 1) :
    ‖lam₂‖ < 1 ↔ |C| < 1 := by
  obtain ⟨_, hmul⟩ := isComplexQuadRoots_iff_vieta.mp h
  rw [h₁, one_mul] at hmul
  rw [hmul, Complex.norm_real, Real.norm_eq_abs]

/-- When $\lambda_1 = 1$, the second root $\lambda_2$ satisfies $|\lambda_2| = 1 \iff |C| = 1$. -/
theorem quadRoots_other_norm_eq_one_of_eval_one_eq_zero {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (h₁ : lam₁ = 1) :
    ‖lam₂‖ = 1 ↔ |C| = 1 := by
  obtain ⟨_, hmul⟩ := isComplexQuadRoots_iff_vieta.mp h
  rw [h₁, one_mul] at hmul
  rw [hmul, Complex.norm_real, Real.norm_eq_abs]

/-- When $\lambda_1 = 1$, the second root $\lambda_2$ satisfies $|\lambda_2| > 1 \iff |C| > 1$. -/
theorem quadRoots_other_norm_gt_one_of_eval_one_eq_zero {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (h₁ : lam₁ = 1) :
    1 < ‖lam₂‖ ↔ 1 < |C| := by
  obtain ⟨_, hmul⟩ := isComplexQuadRoots_iff_vieta.mp h
  rw [h₁, one_mul] at hmul
  rw [hmul, Complex.norm_real, Real.norm_eq_abs]

/-- Symmetric form of the modulus criterion when $F(1) = 0$ and the other root lies strictly
inside the unit circle. -/
theorem quadRoots_eval_one_eq_zero_norm_lt_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : realQuadEval B C 1 = 0) :
    ((lam₁ = 1 ∧ ‖lam₂‖ < 1) ∨ (lam₂ = 1 ∧ ‖lam₁‖ < 1)) ↔ |C| < 1 := by
  constructor
  · rintro (⟨h1, hn2⟩ | ⟨h2, hn1⟩)
    · exact (quadRoots_other_norm_lt_one_of_eval_one_eq_zero h h1).mp hn2
    · exact (quadRoots_other_norm_lt_one_of_eval_one_eq_zero
        (isComplexQuadRoots_symm h) h2).mp hn1
  · intro hC
    rcases quadRoots_eq_one_or_eq_one_of_eval_one_eq_zero h hF1 with h1 | h2
    · left
      exact ⟨h1, (quadRoots_other_norm_lt_one_of_eval_one_eq_zero h h1).mpr hC⟩
    · right
      exact ⟨h2, (quadRoots_other_norm_lt_one_of_eval_one_eq_zero
        (isComplexQuadRoots_symm h) h2).mpr hC⟩

/-- Symmetric form of the modulus criterion when $F(1) = 0$ and the other root lies on the unit
circle. -/
theorem quadRoots_eval_one_eq_zero_norm_eq_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : realQuadEval B C 1 = 0) :
    ((lam₁ = 1 ∧ ‖lam₂‖ = 1) ∨ (lam₂ = 1 ∧ ‖lam₁‖ = 1)) ↔ |C| = 1 := by
  constructor
  · rintro (⟨h1, hn2⟩ | ⟨h2, hn1⟩)
    · exact (quadRoots_other_norm_eq_one_of_eval_one_eq_zero h h1).mp hn2
    · exact (quadRoots_other_norm_eq_one_of_eval_one_eq_zero
        (isComplexQuadRoots_symm h) h2).mp hn1
  · intro hC
    rcases quadRoots_eq_one_or_eq_one_of_eval_one_eq_zero h hF1 with h1 | h2
    · left
      exact ⟨h1, (quadRoots_other_norm_eq_one_of_eval_one_eq_zero h h1).mpr hC⟩
    · right
      exact ⟨h2, (quadRoots_other_norm_eq_one_of_eval_one_eq_zero
        (isComplexQuadRoots_symm h) h2).mpr hC⟩

/-- Symmetric form of the modulus criterion when $F(1) = 0$ and the other root lies strictly
outside the closed unit disk. -/
theorem quadRoots_eval_one_eq_zero_norm_gt_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : realQuadEval B C 1 = 0) :
    ((lam₁ = 1 ∧ 1 < ‖lam₂‖) ∨ (lam₂ = 1 ∧ 1 < ‖lam₁‖)) ↔ 1 < |C| := by
  constructor
  · rintro (⟨h1, hn2⟩ | ⟨h2, hn1⟩)
    · exact (quadRoots_other_norm_gt_one_of_eval_one_eq_zero h h1).mp hn2
    · exact (quadRoots_other_norm_gt_one_of_eval_one_eq_zero
        (isComplexQuadRoots_symm h) h2).mp hn1
  · intro hC
    rcases quadRoots_eq_one_or_eq_one_of_eval_one_eq_zero h hF1 with h1 | h2
    · left
      exact ⟨h1, (quadRoots_other_norm_gt_one_of_eval_one_eq_zero h h1).mpr hC⟩
    · right
      exact ⟨h2, (quadRoots_other_norm_gt_one_of_eval_one_eq_zero
        (isComplexQuadRoots_symm h) h2).mpr hC⟩

/-- When $F(1) < 0$, both roots are real, with one root strictly greater than $1$ and the other
strictly less than $1$. -/
theorem quadRoots_exists_gt_one_of_eval_one_lt_zero {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : realQuadEval B C 1 < 0) :
    (lam₁.im = 0 ∧ lam₂.im = 0) ∧
      ((1 < lam₁.re ∧ lam₂.re < 1) ∨ (1 < lam₂.re ∧ lam₁.re < 1)) := by
  rcases isComplexQuadRoots_dichotomy h with ⟨him1, him2⟩ | ⟨him1, hconj⟩
  · refine ⟨⟨him1, him2⟩, ?_⟩
    obtain ⟨hsum, hmul, _, _⟩ := real_roots_vieta h him1 him2
    have hprod : (1 - lam₁.re) * (1 - lam₂.re) = realQuadEval B C 1 := by
      rw [realQuadEval_one]
      linear_combination -hsum + hmul
    by_cases h1 : 1 < lam₁.re
    · left
      refine ⟨h1, ?_⟩
      nlinarith
    · right
      have h1_le : lam₁.re ≤ 1 := le_of_not_gt h1
      have h1_lt : lam₁.re < 1 := by
        by_contra hge
        have heq : lam₁.re = 1 := le_antisymm h1_le (le_of_not_gt hge)
        rw [heq] at hprod
        linarith
      refine ⟨?_, h1_lt⟩
      nlinarith
  · obtain ⟨hF1_pos, _⟩ := conj_roots_eval_one_pos h him1 hconj
    linarith

private lemma real_roots_gt_one_aux {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : realQuadEval B C 1 < 0)
    (h₁ : 1 < lam₁.re) :
    lam₂.re < 1 ∧ (1 + lam₁.re) * (1 + lam₂.re) = realQuadEval B C (-1) := by
  obtain ⟨⟨him1, him2⟩, hor⟩ := quadRoots_exists_gt_one_of_eval_one_lt_zero h hF1
  obtain ⟨hsum, hmul, _, _⟩ := real_roots_vieta h him1 him2
  have hlt1 : lam₂.re < 1 := by
    rcases hor with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact h2
    · linarith
  have hprod : (1 + lam₁.re) * (1 + lam₂.re) = realQuadEval B C (-1) := by
    rw [realQuadEval_neg_one]
    linear_combination hsum + hmul
  exact ⟨hlt1, hprod⟩

/-- When $F(1) < 0$ and $\lambda_1 > 1$, the second real root satisfies
$\lambda_2 < -1 \iff F(-1) < 0$. -/
theorem quadRoots_other_lt_neg_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : realQuadEval B C 1 < 0)
    (h₁ : 1 < lam₁.re) :
    lam₂.re < -1 ↔ realQuadEval B C (-1) < 0 := by
  obtain ⟨_, hprod⟩ := real_roots_gt_one_aux h hF1 h₁
  constructor
  · intro h2
    nlinarith
  · intro hFm1
    nlinarith

/-- When $F(1) < 0$ and $\lambda_1 > 1$, the second real root satisfies
$\lambda_2 = -1 \iff F(-1) = 0$. -/
theorem quadRoots_other_eq_neg_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : realQuadEval B C 1 < 0)
    (h₁ : 1 < lam₁.re) :
    lam₂.re = -1 ↔ realQuadEval B C (-1) = 0 := by
  obtain ⟨_, hprod⟩ := real_roots_gt_one_aux h hF1 h₁
  constructor
  · intro h2
    rw [h2] at hprod
    linarith
  · intro hFm1
    rw [hFm1] at hprod
    rcases mul_eq_zero.mp hprod with hpos | hzero
    · linarith
    · linarith

/-- When $F(1) < 0$ and $\lambda_1 > 1$, the second real root satisfies
$-1 < \lambda_2 < 1 \iff F(-1) > 0$. -/
theorem quadRoots_other_mem_Ioo_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsComplexQuadRoots B C lam₁ lam₂) (hF1 : realQuadEval B C 1 < 0)
    (h₁ : 1 < lam₁.re) :
    (-1 < lam₂.re ∧ lam₂.re < 1) ↔ 0 < realQuadEval B C (-1) := by
  obtain ⟨hlt1, hprod⟩ := real_roots_gt_one_aux h hF1 h₁
  constructor
  · rintro ⟨hgt, _⟩
    nlinarith
  · intro hFm1
    refine ⟨?_, hlt1⟩
    nlinarith

end Papers.arxiv_2405_00323
