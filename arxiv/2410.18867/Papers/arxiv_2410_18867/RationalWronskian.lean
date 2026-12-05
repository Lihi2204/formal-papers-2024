module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Hermoso, Juan Gerardo Alcázar,
   "Nonzero Constant Wronskians of Polynomials and Laurent Polynomials, and Geometric
   Consequences", arXiv:2410.18867 (v1), https://arxiv.org/abs/2410.18867. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RatFunc.Wronskian
public import PaperLib.RingTheory.Derivation.LaurentWronskian
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Rational Functions with Multiple Poles and Constant Wronskians

This module formalizes Remark 21 and Section 4 (`\label{sec-impossible}`, lines 532–567) of
Carlos Hermoso and Juan Gerardo Alcázar, *"Nonzero Constant Wronskians of Polynomials and Laurent
Polynomials, and Geometric Consequences"* (`arXiv:2410.18867v1`), together with explicit
counterexamples, sharp repaired impossibility theorems, and constructive multi-pole families for all
$n \ge 2$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_18867.HasPoleAt`, `Papers.arxiv_2410_18867.hasPoleAt_def`,
  `Papers.arxiv_2410_18867.hasPoleAt_iff_dvd`,
  `Papers.arxiv_2410_18867.hasPoleAt_of_dvd_of_eval_ne_zero`: pole predicate on `RatFunc K`
  defined via roots of the reduced denominator, with divisibility and fraction criteria.
* `Papers.arxiv_2410_18867.hasPoleAt_splitPoleLeft_zero`,
  `Papers.arxiv_2410_18867.hasPoleAt_splitPoleRight_one`,
  `Papers.arxiv_2410_18867.hasPoleAt_splitPole_add`,
  `Papers.arxiv_2410_18867.hasPoleAt_splitPole_sub`,
  `Papers.arxiv_2410_18867.hasPoleAt_linearPolyLeft`,
  `Papers.arxiv_2410_18867.hasPoleAt_linearPolyRight_one`,
  `Papers.arxiv_2410_18867.hasPoleAt_linearPoly_add`,
  `Papers.arxiv_2410_18867.hasPoleAt_linearPoly_sub`: concrete pole verification lemmas at
  $0$ and $1$.
* `Papers.arxiv_2410_18867.rational_wronskian_translation_invariant`,
  `Papers.arxiv_2410_18867.rational_wronskian_translation_invariant_of_eq_C`,
  `Papers.arxiv_2410_18867.laurent_translation_wronskian_eq`,
  `Papers.arxiv_2410_18867.laurent_translation_wronskian_eq_of_eq_C`,
  `Papers.arxiv_2410_18867.remark21_shifted_laurent_constant_wronskian_iff`: translation
  covariance of rational Wronskians, invariance of constant Wronskians under $X \mapsto X + b$,
  and full shifted-Laurent characterization for single-pole rational tuples (Remark 21).
* `Papers.arxiv_2410_18867.theorem22_counterexample_split_poles`,
  `Papers.arxiv_2410_18867.theorem22_counterexample_shared_poles`,
  `Papers.arxiv_2410_18867.theorem22_counterexample_linear_poly_part`,
  `Papers.arxiv_2410_18867.not_theorem22_as_stated`,
  `Papers.arxiv_2410_18867.not_theorem22_for_field`: three explicit $n = 2$ counterexamples
  (with Wronskians $-6$, $12$, and $-2$) and formal refutations of the two-pole impossibility
  claim as stated (both globally and over every characteristic-zero field).
* `Papers.arxiv_2410_18867.theorem22_repaired_proper`,
  `Papers.arxiv_2410_18867.theorem22_repaired_proper_of_linearIndependent`,
  `Papers.arxiv_2410_18867.theorem22_repaired_bounded_at_infty`,
  `Papers.arxiv_2410_18867.theorem22_repaired_bounded_at_infty_of_linearIndependent`,
  `Papers.arxiv_2410_18867.theorem22_repaired_nonvacuous_witness`: sharp repaired $n = 2$
  impossibility theorems for proper and bounded-at-infinity rational functions together with a
  jointly inhabited proper two-pole witness.
* `Papers.arxiv_2410_18867.MultiPoleConstantWronskianConjecture`,
  `Papers.arxiv_2410_18867.multiPoleConstantWronskianConjecture_def`,
  `Papers.arxiv_2410_18867.exists_multiPole_constant_wronskian_all_n`,
  `Papers.arxiv_2410_18867.not_multiPoleConstantWronskianConjecture`,
  `Papers.arxiv_2410_18867.impossibility_bounded_at_infty_all_n`,
  `Papers.arxiv_2410_18867.impossibility_bounded_at_infty_all_n_of_linearIndependent`: the
  $n \ge 3$ multi-pole impossibility conjecture, its constructive refutation for every $n \ge 2$
  (with Wronskian $1$), and the general-$n$ impossibility theorem for bounded-at-infinity tuples.

## Source correspondence

In `Constant_Wronskian.tex` (`arXiv:2410.18867v1`):

* Remark 21 (lines 532–534) & Section 4 translation invariance (line 538):
  `rational_wronskian_translation_invariant`,
  `rational_wronskian_translation_invariant_of_eq_C`,
  `laurent_translation_wronskian_eq`, `laurent_translation_wronskian_eq_of_eq_C`,
  `remark21_shifted_laurent_constant_wronskian_iff`.
* Section 4 (`\label{sec-impossible}`, lines 538–546) pole predicate and concrete examples:
  `HasPoleAt`, `hasPoleAt_def`, `hasPoleAt_iff_dvd`, `hasPoleAt_of_dvd_of_eval_ne_zero`,
  and `hasPoleAt_*` concrete pole lemmas.
* Theorem 22 (`\label{notpossibledim2}`, lines 551–564): refuted by
  `theorem22_counterexample_split_poles`, `theorem22_counterexample_shared_poles`,
  `theorem22_counterexample_linear_poly_part`, and `not_theorem22_as_stated`; sharply repaired
  by `theorem22_repaired_proper`, `theorem22_repaired_bounded_at_infty`, and
  `theorem22_repaired_nonvacuous_witness`.
* Section 4 Open Problem (line 566): `MultiPoleConstantWronskianConjecture`,
  `multiPoleConstantWronskianConjecture_def`, refuted for all $n \ge 2$ by
  `exists_multiPole_constant_wronskian_all_n` and `not_multiPoleConstantWronskianConjecture`,
  with the sharp positive theorem `impossibility_bounded_at_infty_all_n`.

## Formalization Notes

In `Constant_Wronskian.tex` (`arXiv:2410.18867v1`), Theorem 22
(`\label{notpossibledim2}`, lines 551–564) and the Section 4 open-problem conjecture (line 566)
state that $n \ge 2$ linearly independent rational functions with at least two distinct poles
cannot have a nonzero constant Wronskian. The proof of Theorem 22 omits cancellation between
higher-degree polynomial parts and polar terms (and assumes secondary poles persist under
elimination). Over any field $K$ of characteristic zero, explicit counterexamples exist for $n = 2$
(with Wronskians $-6$, $12$, and $-2$, even when both functions share two poles and have at most
linear growth at infinity) and for every $n \ge 2$ (with Wronskian $1$). The impossibility
theorem holds sharply once all components are bounded at infinity
($\deg p_i.\mathrm{num} \le \deg p_i.\mathrm{denom}$).
-/

public section

open scoped LaurentPolynomial Polynomial
open PaperLib

namespace Papers.arxiv_2410_18867

/-! ### Section 1: Pole predicate on `RatFunc K` and concrete pole lemmas -/

section Poles

/-- A rational function $f \in K(X)$ has a pole at $a \in K$ if $a$ is a root of its reduced
denominator $f.\mathrm{denom}$. -/
def HasPoleAt {K : Type*} [Field K] (f : RatFunc K) (a : K) : Prop :=
  f.denom.IsRoot a

/-- Definitional characterization of `HasPoleAt` in terms of `Polynomial.IsRoot`. -/
@[simp, grind =]
theorem hasPoleAt_def {K : Type*} [Field K] (f : RatFunc K) (a : K) :
    HasPoleAt f a ↔ f.denom.IsRoot a :=
  Iff.rfl

/-- A rational function $f \in K(X)$ has a pole at $a \in K$ if and only if $X - C(a)$ divides
its reduced denominator $f.\mathrm{denom}$. -/
theorem hasPoleAt_iff_dvd {K : Type*} [Field K] (f : RatFunc K) (a : K) :
    HasPoleAt f a ↔ Polynomial.X - Polynomial.C a ∣ f.denom :=
  Polynomial.dvd_iff_isRoot.symm

/-- If `denPoly` is nonzero, $X - C(a)$ divides `denPoly`, and `numPoly.eval a ≠ 0`, then the
fraction `algebraMap K[X] (RatFunc K) numPoly / algebraMap K[X] (RatFunc K) denPoly` has a pole
at $a$. -/
theorem hasPoleAt_of_dvd_of_eval_ne_zero {K : Type*} [Field K]
    {numPoly denPoly : K[X]} {a : K} (hden : denPoly ≠ 0)
    (hdvd : Polynomial.X - Polynomial.C a ∣ denPoly) (hnum : numPoly.eval a ≠ 0) :
    HasPoleAt (algebraMap K[X] (RatFunc K) numPoly /
      algebraMap K[X] (RatFunc K) denPoly) a := by
  rw [hasPoleAt_def]
  set f := algebraMap K[X] (RatFunc K) numPoly / algebraMap K[X] (RatFunc K) denPoly
  have hcross : f.num * denPoly = numPoly * f.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hden).2 rfl
  have hprime : Prime (Polynomial.X - Polynomial.C a) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (Polynomial.irreducible_X_sub_C a)
  have hdvd_prod : Polynomial.X - Polynomial.C a ∣ numPoly * f.denom :=
    hcross ▸ dvd_mul_of_dvd_right hdvd f.num
  have hnot_dvd : ¬ Polynomial.X - Polynomial.C a ∣ numPoly := by
    rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  have hdvd_denom : Polynomial.X - Polynomial.C a ∣ f.denom :=
    (hprime.dvd_mul.mp hdvd_prod).resolve_left hnot_dvd
  exact Polynomial.dvd_iff_isRoot.mp hdvd_denom

private lemma ratFunc_eq_div_of_mul {K : Type*} [Field K] {f : RatFunc K} {p q : K[X]}
    (hq : q ≠ 0) (h : f * algebraMap K[X] (RatFunc K) q = algebraMap K[X] (RatFunc K) p) :
    f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
  (eq_div_iff (RatFunc.algebraMap_ne_zero hq)).2 h

private lemma ratFunc_X_sub_one_ne_zero (K : Type*) [Field K] :
    (RatFunc.X : RatFunc K) - 1 ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap K[X] (RatFunc K)), ← map_sub]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero 1)

private lemma poly_X_sub_one_ne_zero (K : Type*) [Field K] :
    (Polynomial.X - 1 : K[X]) ≠ 0 := by
  simpa using Polynomial.X_sub_C_ne_zero (1 : K)

private lemma poly_X_mul_X_sub_one_ne_zero (K : Type*) [Field K] :
    (Polynomial.X * (Polynomial.X - 1) : K[X]) ≠ 0 :=
  mul_ne_zero Polynomial.X_ne_zero (poly_X_sub_one_ne_zero K)

private lemma poly_three_mul_ne_zero (K : Type*) [Field K] [CharZero K] :
    (Polynomial.C 3 * Polynomial.X * (Polynomial.X - 1) : K[X]) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) Polynomial.X_ne_zero)
    (poly_X_sub_one_ne_zero K)

private lemma ratFunc_three_ne_zero (K : Type*) [Field K] [CharZero K] :
    (3 : RatFunc K) ≠ 0 := by
  rw [← map_ofNat (RatFunc.C (K := K)) 3]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num))

private lemma hasPoleAt_zero_and_one_of_X_mul_sub_one {K : Type*} [Field K]
    (f : RatFunc K) (p : K[X])
    (hf : f * (RatFunc.X * (RatFunc.X - 1)) = algebraMap K[X] (RatFunc K) p)
    (hp0 : p.eval 0 ≠ 0) (hp1 : p.eval 1 ≠ 0) :
    HasPoleAt f 0 ∧ HasPoleAt f 1 := by
  set q : K[X] := Polynomial.X * (Polynomial.X - 1)
  have hq : q ≠ 0 := poly_X_mul_X_sub_one_ne_zero K
  have hf_eq : f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q := by
    refine ratFunc_eq_div_of_mul hq ?_
    simpa [q, RatFunc.algebraMap_X] using hf
  rw [hf_eq]
  refine ⟨hasPoleAt_of_dvd_of_eval_ne_zero hq ?_ hp0,
    hasPoleAt_of_dvd_of_eval_ne_zero hq ?_ hp1⟩
  · rw [map_zero, sub_zero]
    exact dvd_mul_right Polynomial.X (Polynomial.X - 1)
  · rw [map_one]
    exact dvd_mul_left (Polynomial.X - 1) Polynomial.X

private lemma hasPoleAt_zero_and_one_of_three_mul {K : Type*} [Field K] [CharZero K]
    (f : RatFunc K) (p : K[X])
    (hf : f * (3 * RatFunc.X * (RatFunc.X - 1)) = algebraMap K[X] (RatFunc K) p)
    (hp0 : p.eval 0 ≠ 0) (hp1 : p.eval 1 ≠ 0) :
    HasPoleAt f 0 ∧ HasPoleAt f 1 := by
  set q : K[X] := Polynomial.C 3 * Polynomial.X * (Polynomial.X - 1)
  have hq : q ≠ 0 := poly_three_mul_ne_zero K
  have hf_eq : f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q := by
    refine ratFunc_eq_div_of_mul hq ?_
    simpa [q, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_ofNat] using hf
  rw [hf_eq]
  refine ⟨hasPoleAt_of_dvd_of_eval_ne_zero hq ?_ hp0,
    hasPoleAt_of_dvd_of_eval_ne_zero hq ?_ hp1⟩
  · rw [map_zero, sub_zero]
    exact dvd_mul_of_dvd_left (dvd_mul_left Polynomial.X (Polynomial.C 3)) (Polynomial.X - 1)
  · rw [map_one]
    exact dvd_mul_left (Polynomial.X - 1) (Polynomial.C 3 * Polynomial.X)

/-- Over any field $K$, the rational function $X^2 - X - 1 + X^{-1}$ has a pole at $0$. -/
theorem hasPoleAt_splitPoleLeft_zero (K : Type*) [Field K] :
    HasPoleAt ((RatFunc.X : RatFunc K) ^ 2 - RatFunc.X - 1 + RatFunc.X⁻¹) 0 := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  set p : K[X] := Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X + 1
  have hmul :
      ((RatFunc.X : RatFunc K) ^ 2 - RatFunc.X - 1 + RatFunc.X⁻¹) *
          algebraMap K[X] (RatFunc K) Polynomial.X =
        algebraMap K[X] (RatFunc K) p := by
    simp only [p, map_add, map_sub, map_pow, map_one, RatFunc.algebraMap_X]
    field_simp
  rw [ratFunc_eq_div_of_mul Polynomial.X_ne_zero hmul]
  refine hasPoleAt_of_dvd_of_eval_ne_zero Polynomial.X_ne_zero ?_ ?_
  · simp
  · simp [p]

/-- Over any field $K$, the rational function $-X^2 + X + 1 + (X - 1)^{-1}$ has a pole at $1$. -/
theorem hasPoleAt_splitPoleRight_one (K : Type*) [Field K] :
    HasPoleAt (-(RatFunc.X : RatFunc K) ^ 2 + RatFunc.X + 1 + (RatFunc.X - 1)⁻¹) 1 := by
  have hX1 : (RatFunc.X : RatFunc K) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero K
  have hq : (Polynomial.X - 1 : K[X]) ≠ 0 := poly_X_sub_one_ne_zero K
  set p : K[X] := -Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2
  have hmul :
      (-(RatFunc.X : RatFunc K) ^ 2 + RatFunc.X + 1 + (RatFunc.X - 1)⁻¹) *
          algebraMap K[X] (RatFunc K) (Polynomial.X - 1) =
        algebraMap K[X] (RatFunc K) p := by
    simp only [p, map_add, map_neg, map_mul, map_sub, map_pow, map_one, map_ofNat,
      RatFunc.algebraMap_X]
    field_simp
    ring
  rw [ratFunc_eq_div_of_mul hq hmul]
  refine hasPoleAt_of_dvd_of_eval_ne_zero hq ?_ ?_
  · simp
  · simp only [p, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, one_pow, mul_one]
    have h1 : (-1 : K) + 2 = 1 := by ring
    rw [h1]
    exact one_ne_zero

/-- Over any field $K$, the sum $(X^2 - X - 1 + X^{-1}) + (-X^2 + X + 1 + (X - 1)^{-1})$ has
poles at both $0$ and $1$. -/
theorem hasPoleAt_splitPole_add (K : Type*) [Field K] :
    let f₁ : RatFunc K := (RatFunc.X : RatFunc K) ^ 2 - RatFunc.X - 1 + RatFunc.X⁻¹
    let f₂ : RatFunc K := -(RatFunc.X : RatFunc K) ^ 2 + RatFunc.X + 1 + (RatFunc.X - 1)⁻¹
    HasPoleAt (f₁ + f₂) 0 ∧ HasPoleAt (f₁ + f₂) 1 := by
  intro f₁ f₂
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hX1 : (RatFunc.X : RatFunc K) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero K
  set p : K[X] := 2 * Polynomial.X - 1
  refine hasPoleAt_zero_and_one_of_X_mul_sub_one (f₁ + f₂) p ?_ ?_ ?_
  · simp only [f₁, f₂, p, map_sub, map_mul, map_ofNat, map_one, RatFunc.algebraMap_X]
    field_simp
    ring
  · simp [p]
  · simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one]
    have h1 : (2 : K) * 1 - 1 = 1 := by ring
    rw [h1]
    exact one_ne_zero

/-- Over any field $K$, the difference $(X^2 - X - 1 + X^{-1}) - (-X^2 + X + 1 + (X - 1)^{-1})$
has poles at both $0$ and $1$. -/
theorem hasPoleAt_splitPole_sub (K : Type*) [Field K] :
    let f₁ : RatFunc K := (RatFunc.X : RatFunc K) ^ 2 - RatFunc.X - 1 + RatFunc.X⁻¹
    let f₂ : RatFunc K := -(RatFunc.X : RatFunc K) ^ 2 + RatFunc.X + 1 + (RatFunc.X - 1)⁻¹
    HasPoleAt (f₁ - f₂) 0 ∧ HasPoleAt (f₁ - f₂) 1 := by
  intro f₁ f₂
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hX1 : (RatFunc.X : RatFunc K) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero K
  set p : K[X] :=
    (2 * Polynomial.X ^ 2 - 2 * Polynomial.X - 2) * (Polynomial.X * (Polynomial.X - 1)) - 1
  refine hasPoleAt_zero_and_one_of_X_mul_sub_one (f₁ - f₂) p ?_ ?_ ?_
  · simp only [f₁, f₂, p, map_sub, map_mul, map_pow, map_ofNat, map_one, RatFunc.algebraMap_X]
    field_simp
    ring
  · simp [p]
  · simp [p]

/-- Over a field $K$ of characteristic zero, $q_1 = 1 + (3 X (X - 1))^{-1}$ has poles at both
$0$ and $1$. -/
theorem hasPoleAt_linearPolyLeft (K : Type*) [Field K] [CharZero K] :
    let q₁ : RatFunc K := 1 + (3 * RatFunc.X * (RatFunc.X - 1))⁻¹
    HasPoleAt q₁ 0 ∧ HasPoleAt q₁ 1 := by
  intro q₁
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hX1 : (RatFunc.X : RatFunc K) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero K
  have h3 : (3 : RatFunc K) ≠ 0 := ratFunc_three_ne_zero K
  set p : K[X] := Polynomial.C 3 * Polynomial.X * (Polynomial.X - 1) + 1
  refine hasPoleAt_zero_and_one_of_three_mul q₁ p ?_ ?_ ?_
  · simp only [q₁, p, map_add, map_mul, map_sub, map_one, RatFunc.algebraMap_X, map_ofNat]
    field_simp
  · simp [p]
  · simp [p]

/-- Over any field $K$, $q_2 = X^2 / (X - 1)$ has a pole at $1$. -/
theorem hasPoleAt_linearPolyRight_one (K : Type*) [Field K] :
    HasPoleAt ((RatFunc.X : RatFunc K) ^ 2 / (RatFunc.X - 1)) 1 := by
  have hq : (Polynomial.X - 1 : K[X]) ≠ 0 := poly_X_sub_one_ne_zero K
  have heq :
      (RatFunc.X : RatFunc K) ^ 2 / (RatFunc.X - 1) =
        algebraMap K[X] (RatFunc K) (Polynomial.X ^ 2) /
          algebraMap K[X] (RatFunc K) (Polynomial.X - 1) := by
    simp
  rw [heq]
  refine hasPoleAt_of_dvd_of_eval_ne_zero hq ?_ ?_
  · simp
  · simp

/-- Over a field $K$ of characteristic zero, the sum
$(1 + (3 X (X - 1))^{-1}) + X^2 / (X - 1)$ has poles at both $0$ and $1$. -/
theorem hasPoleAt_linearPoly_add (K : Type*) [Field K] [CharZero K] :
    let q₁ : RatFunc K := 1 + (3 * RatFunc.X * (RatFunc.X - 1))⁻¹
    let q₂ : RatFunc K := (RatFunc.X : RatFunc K) ^ 2 / (RatFunc.X - 1)
    HasPoleAt (q₁ + q₂) 0 ∧ HasPoleAt (q₁ + q₂) 1 := by
  intro q₁ q₂
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hX1 : (RatFunc.X : RatFunc K) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero K
  have h3 : (3 : RatFunc K) ≠ 0 := ratFunc_three_ne_zero K
  set p : K[X] :=
    Polynomial.C 3 * Polynomial.X * (Polynomial.X - 1) + 1 + Polynomial.C 3 * Polynomial.X ^ 3
  refine hasPoleAt_zero_and_one_of_three_mul (q₁ + q₂) p ?_ ?_ ?_
  · simp only [q₁, q₂, p, map_add, map_mul, map_sub, map_pow, map_one, RatFunc.algebraMap_X,
      map_ofNat]
    field_simp
  · simp [p]
  · simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, sub_self, mul_zero,
      zero_add, one_pow, mul_one]
    norm_num

/-- Over a field $K$ of characteristic zero, the difference
$(1 + (3 X (X - 1))^{-1}) - X^2 / (X - 1)$ has poles at both $0$ and $1$. -/
theorem hasPoleAt_linearPoly_sub (K : Type*) [Field K] [CharZero K] :
    let q₁ : RatFunc K := 1 + (3 * RatFunc.X * (RatFunc.X - 1))⁻¹
    let q₂ : RatFunc K := (RatFunc.X : RatFunc K) ^ 2 / (RatFunc.X - 1)
    HasPoleAt (q₁ - q₂) 0 ∧ HasPoleAt (q₁ - q₂) 1 := by
  intro q₁ q₂
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hX1 : (RatFunc.X : RatFunc K) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero K
  have h3 : (3 : RatFunc K) ≠ 0 := ratFunc_three_ne_zero K
  set p : K[X] :=
    Polynomial.C 3 * Polynomial.X * (Polynomial.X - 1) + 1 - Polynomial.C 3 * Polynomial.X ^ 3
  refine hasPoleAt_zero_and_one_of_three_mul (q₁ - q₂) p ?_ ?_ ?_
  · simp only [q₁, q₂, p, map_add, map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_X,
      map_ofNat]
    field_simp
  · simp [p]
  · simp only [p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, sub_self, mul_zero,
      zero_add, one_pow, mul_one]
    norm_num

end Poles

/-! ### Section 2: Translation covariance of rational Wronskians -/

section TranslationInvariance

/-- Translation $X \mapsto X + b$ commutes with taking Wronskians of rational functions. -/
theorem rational_wronskian_translation_invariant {K : Type*} [Field K] (b : K) {n : ℕ}
    (f : Fin n → RatFunc K) :
    (RatFunc.derivation K).wronskian (RatFunc.translationAut b ∘ f) =
      RatFunc.translationAut b ((RatFunc.derivation K).wronskian f) :=
  RatFunc.wronskian_comp_translationAut b f

/-- Constant Wronskians of rational functions are invariant under translation $X \mapsto X + b$. -/
theorem rational_wronskian_translation_invariant_of_eq_C {K : Type*} [Field K] (b : K) {n : ℕ}
    {f : Fin n → RatFunc K} {c : K} (hw : (RatFunc.derivation K).wronskian f = RatFunc.C c) :
    (RatFunc.derivation K).wronskian (RatFunc.translationAut b ∘ f) = RatFunc.C c :=
  RatFunc.wronskian_comp_translationAut_of_eq_C b hw

/-- Shifting a tuple of Laurent polynomials by $X \mapsto X + b$ in $K(X)$ transforms its
Wronskian by `RatFunc.translationAut b`. -/
theorem laurent_translation_wronskian_eq {K : Type*} [Field K] (b : K) {n : ℕ}
    (f : Fin n → K[T;T⁻¹]) :
    (RatFunc.derivation K).wronskian
        (RatFunc.translationAut b ∘ RatFunc.laurentPolyAlgHom K ∘ f) =
      RatFunc.translationAut b
        (RatFunc.laurentPolyAlgHom K ((LaurentPolynomial.derivative' K).wronskian f)) := by
  rw [rational_wronskian_translation_invariant, RatFunc.wronskian_comp_laurentPolyAlgHom]

/-- A tuple of Laurent polynomials with constant Wronskian $C(c)$ retains the same constant
Wronskian $C(c)$ in $K(X)$ after any translation $X \mapsto X + b$. -/
theorem laurent_translation_wronskian_eq_of_eq_C {K : Type*} [Field K] (b : K) {n : ℕ}
    {f : Fin n → K[T;T⁻¹]} {c : K}
    (hw : (LaurentPolynomial.derivative' K).wronskian f = LaurentPolynomial.C c) :
    (RatFunc.derivation K).wronskian
        (RatFunc.translationAut b ∘ RatFunc.laurentPolyAlgHom K ∘ f) =
      RatFunc.C c := by
  rw [laurent_translation_wronskian_eq, hw, RatFunc.laurentPolyAlgHom_C,
    RatFunc.translationAut_C]

/-- **Remark 21**: over a characteristic-zero field $K$, a $K$-linearly independent tuple
$q : \mathrm{Fin}\,n \to K(X)$ of shifted Laurent polynomials (i.e. $q_i = \tau_a(p_i)$ under the
translation $X \mapsto X + a$ for Laurent polynomials $p_i \in K[T; T^{-1}]$, covering rational
functions with only the single pole $-a$) has a nonzero constant Wronskian if and only if
$q_i = \sum_{j=0}^{n-1} A_{ij} (X + a)^{r_j}$ for an invertible matrix $A$ and pairwise distinct
integers $r_0, \dots, r_{n-1}$ summing to $\binom{n}{2}$. -/
theorem remark21_shifted_laurent_constant_wronskian_iff {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (a : K) {q : Fin n → RatFunc K} (hq : LinearIndependent K q)
    (hshift : ∀ i : Fin n, ∃ f : K[T;T⁻¹],
      q i = RatFunc.translationAut a (RatFunc.laurentPolyAlgHom K f)) :
    (∃ c : K, c ≠ 0 ∧ (RatFunc.derivation K).wronskian q = RatFunc.C c) ↔
      ∃ (A : Matrix (Fin n) (Fin n) K) (r : Fin n → ℤ),
        IsUnit A.det ∧
        Function.Injective r ∧
        ∑ i, r i = (n.choose 2 : ℤ) ∧
        ∀ i : Fin n, q i =
          ∑ j : Fin n, RatFunc.C (A i j) * ((RatFunc.X : RatFunc K) + RatFunc.C a) ^ (r j) := by
  classical
  let φ : K[T;T⁻¹] →ₐ[K] RatFunc K :=
    (RatFunc.translationAut a).toAlgHom.comp (RatFunc.laurentPolyAlgHom K)
  have hφ_inj : Function.Injective φ :=
    (RatFunc.translationAut a).injective.comp (RatFunc.laurentPolyAlgHom_injective (K := K))
  have hφ_C : ∀ c : K, φ (LaurentPolynomial.C c) = RatFunc.C c := fun c ↦ by
    dsimp [φ]
    rw [RatFunc.laurentPolyAlgHom_C, RatFunc.translationAut_C]
  have hφ_T : ∀ m : ℤ, φ (LaurentPolynomial.T m) =
      ((RatFunc.X : RatFunc K) + RatFunc.C a) ^ m := fun m ↦ by
    dsimp [φ]
    rw [RatFunc.laurentPolyAlgHom_T, map_zpow₀, RatFunc.translationAut_X]
  let p : Fin n → K[T;T⁻¹] := fun i ↦ (hshift i).choose
  have hqp : q = RatFunc.translationAut a ∘ RatFunc.laurentPolyAlgHom K ∘ p :=
    funext fun i ↦ (hshift i).choose_spec
  have hq_φ : q = φ.toLinearMap ∘ p := hqp
  have hp_li : LinearIndependent K p :=
    LinearIndependent.of_comp φ.toLinearMap (hq_φ ▸ hq)
  have hw_eq : (RatFunc.derivation K).wronskian q =
      φ ((LaurentPolynomial.derivative' K).wronskian p) := by
    rw [hqp]
    exact laurent_translation_wronskian_eq a p
  constructor
  · rintro ⟨c, hc, hwc⟩
    have hwp : (LaurentPolynomial.derivative' K).wronskian p = LaurentPolynomial.C c := by
      apply hφ_inj
      rw [← hw_eq, hwc, hφ_C]
    obtain ⟨A, r, hA, hr_inj, hr_sum, hp_rep⟩ :=
      (LaurentPolynomial.exists_C_ne_zero_wronskian_iff hp_li).mp ⟨c, hc, hwp⟩
    refine ⟨A, r, hA, hr_inj, hr_sum, fun i ↦ ?_⟩
    have hqi : q i = φ (p i) := (hshift i).choose_spec
    rw [hqi, hp_rep i, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, hφ_C, hφ_T]
  · rintro ⟨A, r, hA, hr_inj, hr_sum, hq_rep⟩
    have hp_rep : ∀ i : Fin n,
        p i = ∑ j : Fin n, LaurentPolynomial.C (A i j) * LaurentPolynomial.T (r j) := by
      intro i
      apply hφ_inj
      have hqi : q i = φ (p i) := (hshift i).choose_spec
      rw [← hqi, hq_rep i, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, hφ_C, hφ_T]
    obtain ⟨c, hc, hwp⟩ :=
      (LaurentPolynomial.exists_C_ne_zero_wronskian_iff hp_li).mpr
        ⟨A, r, hA, hr_inj, hr_sum, hp_rep⟩
    exact ⟨c, hc, by rw [hw_eq, hwp, hφ_C]⟩

end TranslationInvariance

/-! ### Section 3: Counterexamples, refutation, and sharp repairs for `n = 2` -/

section DimTwo

private lemma wronskian_add_sub {K : Type*} [Field K] (a b : RatFunc K) :
    (RatFunc.derivation K).wronskian ![a + b, a - b] =
      -2 * (RatFunc.derivation K).wronskian ![a, b] := by
  rw [Derivation.wronskian_pair, Derivation.wronskian_pair, map_add, map_sub]
  ring

private lemma wronskian_linearPoly_base {K : Type*} [Field K] [CharZero K] :
    (RatFunc.derivation K).wronskian
      ![1 + (3 * (RatFunc.X : RatFunc K) * (RatFunc.X - 1))⁻¹,
        (RatFunc.X : RatFunc K) ^ 2 / (RatFunc.X - 1)] = 1 := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hX1 : (RatFunc.X : RatFunc K) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero K
  have h3 : (3 : RatFunc K) ≠ 0 := ratFunc_three_ne_zero K
  have hd1 :
      RatFunc.derivation K (1 + (3 * (RatFunc.X : RatFunc K) * (RatFunc.X - 1))⁻¹) =
        -(6 * RatFunc.X - 3) / (3 * RatFunc.X * (RatFunc.X - 1)) ^ 2 := by
    rw [map_add, (RatFunc.derivation K).map_one_eq_zero, zero_add, RatFunc.derivation_inv]
    have hprod :
        RatFunc.derivation K (3 * (RatFunc.X : RatFunc K) * (RatFunc.X - 1)) =
          6 * RatFunc.X - 3 := by
      have h3c : (3 : RatFunc K) = RatFunc.C 3 := (map_ofNat (RatFunc.C (K := K)) 3).symm
      rw [mul_assoc, h3c, (RatFunc.derivation K).leibniz, RatFunc.derivation_C, smul_zero,
        add_zero, smul_eq_mul, (RatFunc.derivation K).leibniz, RatFunc.derivation_X,
        map_sub, RatFunc.derivation_X, (RatFunc.derivation K).map_one_eq_zero, sub_zero,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← h3c]
      ring
    rw [hprod, neg_div]
  have hd2 :
      RatFunc.derivation K ((RatFunc.X : RatFunc K) ^ 2 / (RatFunc.X - 1)) =
        (2 * RatFunc.X * (RatFunc.X - 1) - RatFunc.X ^ 2) / (RatFunc.X - 1) ^ 2 := by
    rw [RatFunc.derivation_div, RatFunc.derivation_pow, RatFunc.derivation_X, map_sub,
      RatFunc.derivation_X, (RatFunc.derivation K).map_one_eq_zero, sub_zero]
    norm_num
  rw [Derivation.wronskian_pair, hd1, hd2]
  field_simp
  ring

private lemma natDegree_num_le_denom_add_one_of_inftyOrder_le_one {K : Type*} [Field K]
    {f : RatFunc K} (hf : RatFunc.inftyOrder f ≤ 1) :
    f.num.natDegree ≤ f.denom.natDegree + 1 := by
  by_cases h0 : f = 0
  · rw [h0, RatFunc.num_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · rw [RatFunc.inftyOrder_of_ne_zero h0, ← WithBot.coe_one, WithBot.coe_le_coe] at hf
    omega

/-- Over any field $K$ of characteristic zero, $f_1 = X^2 - X - 1 + X^{-1}$ and
$f_2 = -X^2 + X + 1 + (X - 1)^{-1}$ are $K$-linearly independent, have distinct poles at $0$
and $1$ respectively, and satisfy $W(f_1, f_2) = C(-6)$ with $-6 \ne 0$. -/
theorem theorem22_counterexample_split_poles {K : Type*} [Field K] [CharZero K] :
    let f₁ : RatFunc K := (RatFunc.X : RatFunc K) ^ 2 - RatFunc.X - 1 + RatFunc.X⁻¹
    let f₂ : RatFunc K := -(RatFunc.X : RatFunc K) ^ 2 + RatFunc.X + 1 + (RatFunc.X - 1)⁻¹
    LinearIndependent K ![f₁, f₂] ∧
      HasPoleAt f₁ 0 ∧ HasPoleAt f₂ 1 ∧ (0 : K) ≠ 1 ∧
      (RatFunc.derivation K).wronskian ![f₁, f₂] = RatFunc.C (-6) ∧ (-6 : K) ≠ 0 := by
  intro f₁ f₂
  have hw : (RatFunc.derivation K).wronskian ![f₁, f₂] = RatFunc.C (-6) :=
    RatFunc.wronskian_two_poles_counterexample_pair
  have hc : (-6 : K) ≠ 0 := by norm_num
  have hw_ne : (RatFunc.derivation K).wronskian ![f₁, f₂] ≠ 0 := by
    rw [hw, ← RatFunc.algebraMap_eq_C]
    exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
  have hlin : LinearIndependent K ![f₁, f₂] :=
    (RatFunc.derivation K).linearIndependent_of_wronskian_ne_zero hw_ne
  exact ⟨hlin, hasPoleAt_splitPoleLeft_zero K, hasPoleAt_splitPoleRight_one K, zero_ne_one, hw, hc⟩

/-- Over any field $K$ of characteristic zero, taking $p_1 = f_1 + f_2$ and $p_2 = f_1 - f_2$
gives a $K$-linearly independent pair whose components each have two distinct poles $0 \ne 1$
and whose Wronskian equals $C(12)$ with $12 \ne 0$. -/
theorem theorem22_counterexample_shared_poles {K : Type*} [Field K] [CharZero K] :
    let f₁ : RatFunc K := (RatFunc.X : RatFunc K) ^ 2 - RatFunc.X - 1 + RatFunc.X⁻¹
    let f₂ : RatFunc K := -(RatFunc.X : RatFunc K) ^ 2 + RatFunc.X + 1 + (RatFunc.X - 1)⁻¹
    let p₁ : RatFunc K := f₁ + f₂
    let p₂ : RatFunc K := f₁ - f₂
    LinearIndependent K ![p₁, p₂] ∧
      HasPoleAt p₁ 0 ∧ HasPoleAt p₁ 1 ∧ HasPoleAt p₂ 0 ∧ HasPoleAt p₂ 1 ∧
      (0 : K) ≠ 1 ∧
      (RatFunc.derivation K).wronskian ![p₁, p₂] = RatFunc.C 12 ∧ (12 : K) ≠ 0 := by
  intro f₁ f₂ p₁ p₂
  have hw0 : (RatFunc.derivation K).wronskian ![f₁, f₂] = RatFunc.C (-6) :=
    RatFunc.wronskian_two_poles_counterexample_pair
  have hw : (RatFunc.derivation K).wronskian ![p₁, p₂] = RatFunc.C 12 := by
    change (RatFunc.derivation K).wronskian ![f₁ + f₂, f₁ - f₂] = RatFunc.C 12
    rw [wronskian_add_sub, hw0]
    simp only [map_neg, map_ofNat]
    ring
  have hc : (12 : K) ≠ 0 := by norm_num
  have hw_ne : (RatFunc.derivation K).wronskian ![p₁, p₂] ≠ 0 := by
    rw [hw, ← RatFunc.algebraMap_eq_C]
    exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
  have hlin : LinearIndependent K ![p₁, p₂] :=
    (RatFunc.derivation K).linearIndependent_of_wronskian_ne_zero hw_ne
  obtain ⟨hp10, hp11⟩ := hasPoleAt_splitPole_add K
  obtain ⟨hp20, hp21⟩ := hasPoleAt_splitPole_sub K
  exact ⟨hlin, hp10, hp11, hp20, hp21, zero_ne_one, hw, hc⟩

/-- Over any field $K$ of characteristic zero, taking $g_1 = 1 + (3 X (X - 1))^{-1}$ and
$g_2 = X^2 / (X - 1)$, the sum and difference $h_1 = g_1 + g_2$ and $h_2 = g_1 - g_2$ each
satisfy $\deg h_i.\mathrm{num} \le \deg h_i.\mathrm{denom} + 1$, each have two distinct poles
$0 \ne 1$, are $K$-linearly independent, and satisfy $W(h_1, h_2) = C(-2)$ with $-2 \ne 0$. -/
theorem theorem22_counterexample_linear_poly_part {K : Type*} [Field K] [CharZero K] :
    let g₁ : RatFunc K := 1 + (3 * RatFunc.X * (RatFunc.X - 1))⁻¹
    let g₂ : RatFunc K := (RatFunc.X : RatFunc K) ^ 2 / (RatFunc.X - 1)
    let h₁ : RatFunc K := g₁ + g₂
    let h₂ : RatFunc K := g₁ - g₂
    LinearIndependent K ![h₁, h₂] ∧
      h₁.num.natDegree ≤ h₁.denom.natDegree + 1 ∧
      h₂.num.natDegree ≤ h₂.denom.natDegree + 1 ∧
      HasPoleAt h₁ 0 ∧ HasPoleAt h₁ 1 ∧ HasPoleAt h₂ 0 ∧ HasPoleAt h₂ 1 ∧
      (0 : K) ≠ 1 ∧
      (RatFunc.derivation K).wronskian ![h₁, h₂] = RatFunc.C (-2) ∧ (-2 : K) ≠ 0 := by
  intro g₁ g₂ h₁ h₂
  have hw : (RatFunc.derivation K).wronskian ![h₁, h₂] = RatFunc.C (-2) := by
    change (RatFunc.derivation K).wronskian ![g₁ + g₂, g₁ - g₂] = RatFunc.C (-2)
    rw [wronskian_add_sub, wronskian_linearPoly_base]
    simp only [map_neg, map_ofNat]
    ring
  have hc : (-2 : K) ≠ 0 := by norm_num
  have hw_ne : (RatFunc.derivation K).wronskian ![h₁, h₂] ≠ 0 := by
    rw [hw, ← RatFunc.algebraMap_eq_C]
    exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
  have hlin : LinearIndependent K ![h₁, h₂] :=
    (RatFunc.derivation K).linearIndependent_of_wronskian_ne_zero hw_ne
  have hg1_ord : RatFunc.inftyOrder g₁ ≤ 0 := by
    have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
    have hX1 : (RatFunc.X : RatFunc K) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero K
    have h3 : (3 : RatFunc K) ≠ 0 := ratFunc_three_ne_zero K
    set q : K[X] := Polynomial.C 3 * Polynomial.X * (Polynomial.X - 1)
    set p : K[X] := q + 1
    have hq_ne : q ≠ 0 := poly_three_mul_ne_zero K
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hev := congrArg (fun r : K[X] ↦ r.eval 0) hp0
      simp [p, q] at hev
    have hg1_eq : g₁ = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q := by
      refine ratFunc_eq_div_of_mul hq_ne ?_
      simp only [g₁, p, q, map_add, map_mul, map_sub, map_one, RatFunc.algebraMap_X, map_ofNat]
      field_simp
    rw [hg1_eq, RatFunc.inftyOrder_div hp_ne hq_ne, ← WithBot.coe_zero, WithBot.coe_le_coe]
    have hq_deg : q.natDegree = 2 := by
      have h3x : (Polynomial.C 3 * Polynomial.X : K[X]) ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) Polynomial.X_ne_zero
      rw [Polynomial.natDegree_mul h3x (poly_X_sub_one_ne_zero K),
        Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (by norm_num)) Polynomial.X_ne_zero]
      have hx1_deg : (Polynomial.X - 1 : K[X]).natDegree = 1 := by
        simpa using Polynomial.natDegree_X_sub_C (1 : K)
      simp [hx1_deg]
    have hp_deg : p.natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le q 1).trans (by simp [hq_deg])
    omega
  have hg2_ord : RatFunc.inftyOrder g₂ ≤ 1 := by
    have hq_ne : (Polynomial.X - 1 : K[X]) ≠ 0 := poly_X_sub_one_ne_zero K
    have hp_ne : (Polynomial.X ^ 2 : K[X]) ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
    have hg2_eq :
        g₂ = algebraMap K[X] (RatFunc K) (Polynomial.X ^ 2) /
          algebraMap K[X] (RatFunc K) (Polynomial.X - 1) := by
      simp [g₂]
    rw [hg2_eq, RatFunc.inftyOrder_div hp_ne hq_ne, ← WithBot.coe_one, WithBot.coe_le_coe]
    have hx1_deg : (Polynomial.X - 1 : K[X]).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : K)
    simp [hx1_deg]
  have hh1_ord : RatFunc.inftyOrder h₁ ≤ 1 :=
    (RatFunc.inftyOrder_add_le g₁ g₂).trans
      (max_le (hg1_ord.trans (by decide)) hg2_ord)
  have hh2_ord : RatFunc.inftyOrder h₂ ≤ 1 := by
    rw [show h₂ = g₁ + -g₂ from sub_eq_add_neg g₁ g₂]
    exact (RatFunc.inftyOrder_add_le g₁ (-g₂)).trans
      (max_le (hg1_ord.trans (by decide)) (by rw [RatFunc.inftyOrder_neg]; exact hg2_ord))
  obtain ⟨hh10, hh11⟩ := hasPoleAt_linearPoly_add K
  obtain ⟨hh20, hh21⟩ := hasPoleAt_linearPoly_sub K
  exact ⟨hlin, natDegree_num_le_denom_add_one_of_inftyOrder_le_one hh1_ord,
    natDegree_num_le_denom_add_one_of_inftyOrder_le_one hh2_ord,
    hh10, hh11, hh20, hh21, zero_ne_one, hw, hc⟩

/-- Explicit disproof of the two-pole impossibility claim as stated, specialized to `ℚ`. -/
theorem not_theorem22_as_stated :
    ¬ (∀ (K : Type) [Field K] [CharZero K] (p : Fin 2 → RatFunc K),
      LinearIndependent K p →
      (∀ i : Fin 2, ∃ α β : K, α ≠ β ∧ HasPoleAt (p i) α ∧ HasPoleAt (p i) β) →
      ¬ ∃ c : K, c ≠ 0 ∧ (RatFunc.derivation K).wronskian p = RatFunc.C c) := by
  intro hclaim
  obtain ⟨hlin, hp10, hp11, hp20, hp21, h01, hw, h12⟩ :=
    theorem22_counterexample_shared_poles (K := ℚ)
  have halg :
      (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) =
        RatFunc.instAlgebraOfPolynomial ℚ ℚ :=
    Algebra.algebra_ext _ _ fun r ↦ (map_ratCast (RatFunc.C (K := ℚ)) r).symm
  refine hclaim ℚ _ ?_ ?_ ⟨12, h12, hw⟩
  · convert hlin
  · intro i
    fin_cases i
    · exact ⟨0, 1, h01, hp10, hp11⟩
    · exact ⟨0, 1, h01, hp20, hp21⟩

/-- Over every field $K$ of characteristic zero (in particular $K = \mathbb{Q}, \mathbb{R},
\mathbb{C}$), the two-pole impossibility claim fails as stated: there exist $K$-linearly
independent rational functions $p_0, p_1 \in K(X)$ each with two distinct poles in $K$ whose
Wronskian is a nonzero constant. -/
theorem not_theorem22_for_field (K : Type*) [Field K] [CharZero K] :
    ¬ (∀ p : Fin 2 → RatFunc K,
      LinearIndependent K p →
      (∀ i : Fin 2, ∃ α β : K, α ≠ β ∧ HasPoleAt (p i) α ∧ HasPoleAt (p i) β) →
      ¬ ∃ c : K, c ≠ 0 ∧ (RatFunc.derivation K).wronskian p = RatFunc.C c) := by
  intro hclaim
  obtain ⟨hlin, hp10, hp11, hp20, hp21, h01, hw, h12⟩ :=
    theorem22_counterexample_shared_poles (K := K)
  refine hclaim _ hlin (fun i ↦ ?_) ⟨12, h12, hw⟩
  fin_cases i
  · exact ⟨0, 1, h01, hp10, hp11⟩
  · exact ⟨0, 1, h01, hp20, hp21⟩

/-- Sharp repaired impossibility theorem for two proper rational functions over any field $K$:
if $\deg p_i.\mathrm{num} < \deg p_i.\mathrm{denom}$ for $i \in \{0, 1\}$, then $W(p_0, p_1)$
cannot be a nonzero constant. -/
theorem theorem22_repaired_proper {K : Type*} [Field K] (p : Fin 2 → RatFunc K)
    (hdeg : ∀ i : Fin 2, (p i).num.natDegree < (p i).denom.natDegree) :
    ¬ ∃ c : K, c ≠ 0 ∧ (RatFunc.derivation K).wronskian p = RatFunc.C c := by
  rintro ⟨c, hc, hw⟩
  exact RatFunc.wronskian_ne_C_of_natDegree_le le_rfl p (fun i ↦ (hdeg i).le) hc hw

/-- Sharp repaired impossibility theorem for two $K$-linearly independent proper rational
functions over a field $K$ of characteristic zero: $W(p_0, p_1) \ne C(c)$ for every $c \in K$. -/
theorem theorem22_repaired_proper_of_linearIndependent {K : Type*} [Field K] [CharZero K]
    (p : Fin 2 → RatFunc K) (hlin : LinearIndependent K p)
    (hdeg : ∀ i : Fin 2, (p i).num.natDegree < (p i).denom.natDegree) (c : K) :
    (RatFunc.derivation K).wronskian p ≠ RatFunc.C c :=
  RatFunc.wronskian_ne_C_of_natDegree_le_of_linearIndependent le_rfl p hlin
    (fun i ↦ (hdeg i).le) c

/-- Sharp repaired impossibility theorem for two rational functions bounded at $\infty$ over any
field $K$: if $\deg p_i.\mathrm{num} \le \deg p_i.\mathrm{denom}$ for $i \in \{0, 1\}$, then
$W(p_0, p_1)$ cannot be a nonzero constant. -/
theorem theorem22_repaired_bounded_at_infty {K : Type*} [Field K] (p : Fin 2 → RatFunc K)
    (hdeg : ∀ i : Fin 2, (p i).num.natDegree ≤ (p i).denom.natDegree) :
    ¬ ∃ c : K, c ≠ 0 ∧ (RatFunc.derivation K).wronskian p = RatFunc.C c := by
  rintro ⟨c, hc, hw⟩
  exact RatFunc.wronskian_ne_C_of_natDegree_le le_rfl p hdeg hc hw

/-- Sharp repaired impossibility theorem for two $K$-linearly independent rational functions
bounded at $\infty$ over a field $K$ of characteristic zero: $W(p_0, p_1) \ne C(c)$ for every
$c \in K$. -/
theorem theorem22_repaired_bounded_at_infty_of_linearIndependent {K : Type*} [Field K] [CharZero K]
    (p : Fin 2 → RatFunc K) (hlin : LinearIndependent K p)
    (hdeg : ∀ i : Fin 2, (p i).num.natDegree ≤ (p i).denom.natDegree) (c : K) :
    (RatFunc.derivation K).wronskian p ≠ RatFunc.C c :=
  RatFunc.wronskian_ne_C_of_natDegree_le_of_linearIndependent le_rfl p hlin hdeg c

/-- Joint non-vacuity witness for `theorem22_repaired_proper` and
`theorem22_repaired_bounded_at_infty`: over any field $K$ of characteristic zero, the proper
two-pole functions $q_0 = X^{-1} + (X - 1)^{-1}$ and $q_1 = X^{-1} - (X - 1)^{-1}$ are
$K$-linearly independent, share two distinct poles $0 \ne 1$, satisfy
$\deg q_i.\mathrm{num} < \deg q_i.\mathrm{denom}$, and have non-constant Wronskian
$2 / (X^2 (X - 1)^2) \ne C(c)$ for all $c \in K$. -/
theorem theorem22_repaired_nonvacuous_witness {K : Type*} [Field K] [CharZero K] :
    let q : Fin 2 → RatFunc K :=
      ![(1 : RatFunc K) / RatFunc.X + 1 / (RatFunc.X - 1),
        (1 : RatFunc K) / RatFunc.X - 1 / (RatFunc.X - 1)]
    LinearIndependent K q ∧
      (∀ i : Fin 2, HasPoleAt (q i) 0 ∧ HasPoleAt (q i) 1) ∧
      (∀ i : Fin 2, (q i).num.natDegree < (q i).denom.natDegree) ∧
      (RatFunc.derivation K).wronskian q =
        2 / ((RatFunc.X : RatFunc K) ^ 2 * (RatFunc.X - 1) ^ 2) ∧
      ∀ c : K, (RatFunc.derivation K).wronskian q ≠ RatFunc.C c := by
  intro q
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hX1 : (RatFunc.X : RatFunc K) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero K
  have h2 : (2 : RatFunc K) ≠ 0 := by
    rw [← map_ofNat (RatFunc.C (K := K)) 2]
    exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num))
  have hw : (RatFunc.derivation K).wronskian q =
      2 / ((RatFunc.X : RatFunc K) ^ 2 * (RatFunc.X - 1) ^ 2) := by
    change (RatFunc.derivation K).wronskian
        ![(1 : RatFunc K) / RatFunc.X + 1 / (RatFunc.X - 1),
          (1 : RatFunc K) / RatFunc.X - 1 / (RatFunc.X - 1)] = _
    rw [wronskian_add_sub, (RatFunc.wronskian_proper_pair (K := K)).2.2]
    ring
  have hw_ne : (RatFunc.derivation K).wronskian q ≠ 0 := by
    rw [hw]
    exact div_ne_zero h2 (mul_ne_zero (pow_ne_zero 2 hX) (pow_ne_zero 2 hX1))
  have hlin : LinearIndependent K q :=
    (RatFunc.derivation K).linearIndependent_of_wronskian_ne_zero hw_ne
  have hpoles : ∀ i : Fin 2, HasPoleAt (q i) 0 ∧ HasPoleAt (q i) 1 := by
    intro i
    fin_cases i
    · refine hasPoleAt_zero_and_one_of_X_mul_sub_one (q 0) (2 * Polynomial.X - 1) ?_ ?_ ?_
      · simp only [q, Matrix.cons_val_zero, map_sub, map_mul, map_ofNat, map_one,
          RatFunc.algebraMap_X]
        field_simp
        ring
      · simp
      · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_one]
        have h1 : (2 : K) * 1 - 1 = 1 := by ring
        rw [h1]
        exact one_ne_zero
    · refine hasPoleAt_zero_and_one_of_X_mul_sub_one (q 1) (-1) ?_ ?_ ?_
      · simp only [q, Matrix.cons_val_one, Matrix.cons_val_zero, map_neg, map_one]
        field_simp
        ring
      · simp
      · simp
  have ha_ord : RatFunc.inftyOrder ((1 : RatFunc K) / RatFunc.X) = (-1 : ℤ) := by
    have ha_eq : (1 : RatFunc K) / RatFunc.X =
        algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) Polynomial.X := by
      simp
    rw [ha_eq, RatFunc.inftyOrder_div one_ne_zero Polynomial.X_ne_zero]
    simp
  have hb_ord : RatFunc.inftyOrder ((1 : RatFunc K) / (RatFunc.X - 1)) = (-1 : ℤ) := by
    have hq_ne : (Polynomial.X - 1 : K[X]) ≠ 0 := poly_X_sub_one_ne_zero K
    have hb_eq : (1 : RatFunc K) / (RatFunc.X - 1) =
        algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) (Polynomial.X - 1) := by
      simp
    rw [hb_eq, RatFunc.inftyOrder_div one_ne_zero hq_ne]
    have hx1_deg : (Polynomial.X - 1 : K[X]).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : K)
    simp [hx1_deg]
  have hdeg : ∀ i : Fin 2, (q i).num.natDegree < (q i).denom.natDegree := by
    intro i
    have hne0 : q i ≠ 0 := by
      intro h0
      have hp0 := (hpoles i).1
      rw [h0, hasPoleAt_def, RatFunc.denom_zero] at hp0
      simp at hp0
    have hord : RatFunc.inftyOrder (q i) ≤ ((-1 : ℤ) : WithBot ℤ) := by
      fin_cases i
      · exact (RatFunc.inftyOrder_add_le _ _).trans (max_le ha_ord.le hb_ord.le)
      · dsimp only [q]
        rw [show (1 : RatFunc K) / RatFunc.X - 1 / (RatFunc.X - 1) =
            1 / RatFunc.X + -(1 / (RatFunc.X - 1)) from sub_eq_add_neg _ _]
        exact (RatFunc.inftyOrder_add_le _ _).trans
          (max_le ha_ord.le (by rw [RatFunc.inftyOrder_neg]; exact hb_ord.le))
    rw [RatFunc.inftyOrder_of_ne_zero hne0, WithBot.coe_le_coe] at hord
    omega
  exact ⟨hlin, hpoles, hdeg, hw, theorem22_repaired_proper_of_linearIndependent q hlin hdeg⟩

end DimTwo

/-! ### Section 4: Multi-pole conjecture for `n ≥ 3`, constructive refutation, and general `n` -/

section GeneralN

/-- The multi-pole constant-Wronskian impossibility conjecture for $n \ge 3$ rational functions
over a characteristic-zero field. -/
def MultiPoleConstantWronskianConjecture : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 3 ≤ n →
    ∀ p : Fin n → RatFunc K,
      LinearIndependent K p →
      (∀ i : Fin n, ∃ α β : K, α ≠ β ∧ HasPoleAt (p i) α ∧ HasPoleAt (p i) β) →
      ¬ ∃ c : K, c ≠ 0 ∧ (RatFunc.derivation K).wronskian p = RatFunc.C c

/-- Definitional unfolding of `MultiPoleConstantWronskianConjecture`. -/
theorem multiPoleConstantWronskianConjecture_def :
    MultiPoleConstantWronskianConjecture ↔
      ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 3 ≤ n →
        ∀ p : Fin n → RatFunc K,
          LinearIndependent K p →
          (∀ i : Fin n, ∃ α β : K, α ≠ β ∧ HasPoleAt (p i) α ∧ HasPoleAt (p i) β) →
          ¬ ∃ c : K, c ≠ 0 ∧ (RatFunc.derivation K).wronskian p = RatFunc.C c :=
  Iff.rfl

/-- Constructive multi-pole constant-Wronskian family for all $n \ge 2$: over any field $K$ of
characteristic zero, there exists a $K$-linearly independent $n$-tuple $p \in K(X)^n$ whose
entries each have two distinct poles and whose Wronskian equals $C(1)$ ($1 \ne 0$). -/
theorem exists_multiPole_constant_wronskian_all_n {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : Fin n → RatFunc K,
      LinearIndependent K p ∧
      (∀ i : Fin n, ∃ α β : K, α ≠ β ∧ HasPoleAt (p i) α ∧ HasPoleAt (p i) β) ∧
      (RatFunc.derivation K).wronskian p = RatFunc.C 1 ∧ (1 : K) ≠ 0 := by
  obtain ⟨p, hlin, hpoles, hw⟩ := RatFunc.exists_wronskian_eq_one_two_poles (K := K) hn
  refine ⟨p, hlin, fun i ↦ ⟨0, 1, zero_ne_one, ?_, ?_⟩, ?_, one_ne_zero⟩
  · rw [hasPoleAt_def]
    exact (hpoles i).1
  · rw [hasPoleAt_def]
    exact (hpoles i).2
  · simpa using hw

/-- Complete refutation of `MultiPoleConstantWronskianConjecture`, specialized at $K = \mathbb{Q}$
and $n = 3$. -/
theorem not_multiPoleConstantWronskianConjecture : ¬ MultiPoleConstantWronskianConjecture := by
  intro hconj
  obtain ⟨p, hlin, hpoles, hw, h1⟩ :=
    exists_multiPole_constant_wronskian_all_n (K := ℚ) (by decide : 2 ≤ 3)
  have halg :
      (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) =
        RatFunc.instAlgebraOfPolynomial ℚ ℚ :=
    Algebra.algebra_ext _ _ fun r ↦ (map_ratCast (RatFunc.C (K := ℚ)) r).symm
  refine hconj ℚ 3 (by decide : 3 ≤ 3) p ?_ hpoles ⟨1, h1, hw⟩
  convert hlin

/-- General-$n$ positive impossibility theorem for bounded-at-infinity rational functions over any
field $K$: for every $n \ge 2$, if $\deg p_i.\mathrm{num} \le \deg p_i.\mathrm{denom}$ for all
$i$, then $W(p_0, \dots, p_{n-1})$ cannot be a nonzero constant. -/
theorem impossibility_bounded_at_infty_all_n {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → RatFunc K)
    (hdeg : ∀ i : Fin n, (p i).num.natDegree ≤ (p i).denom.natDegree) :
    ¬ ∃ c : K, c ≠ 0 ∧ (RatFunc.derivation K).wronskian p = RatFunc.C c := by
  rintro ⟨c, hc, hw⟩
  exact RatFunc.wronskian_ne_C_of_natDegree_le hn p hdeg hc hw

/-- General-$n$ positive impossibility theorem for $K$-linearly independent bounded-at-infinity
rational functions over a field $K$ of characteristic zero: for every $n \ge 2$,
$W(p_0, \dots, p_{n-1}) \ne C(c)$ for every $c \in K$. -/
theorem impossibility_bounded_at_infty_all_n_of_linearIndependent {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (hn : 2 ≤ n) (p : Fin n → RatFunc K)
    (hlin : LinearIndependent K p)
    (hdeg : ∀ i : Fin n, (p i).num.natDegree ≤ (p i).denom.natDegree) (c : K) :
    (RatFunc.derivation K).wronskian p ≠ RatFunc.C c :=
  RatFunc.wronskian_ne_C_of_natDegree_le_of_linearIndependent hn p hlin hdeg c

end GeneralN

end Papers.arxiv_2410_18867
