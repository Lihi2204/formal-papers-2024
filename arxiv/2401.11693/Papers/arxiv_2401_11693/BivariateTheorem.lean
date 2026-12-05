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
public import Papers.arxiv_2401_11693.UniformRootBound

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Papers.arxiv_2401_11693.BivariateCounterexample
import Papers.arxiv_2401_11693.RegionFactor

/-!
# Meissner's Bivariate Positive Representation Theorem

This module completes the formalization of Section 1.4 of Ernst Meissner's 1911 paper *Über
positive Darstellungen von Polynomen* (English translation in `arXiv:2401.11693v1`), proving
Meissner's theorem extending Laguerre's univariate theorem to bivariate polynomials:

* Any bivariate real polynomial `f : MvPolynomial (Fin 2) ℝ` satisfying Meissner's four conditions
  (13) (`HasBivariateInfinityPositivity f`: $f(x, y) > 0$ for $x, y \ge 0$, $f(\infty, y) > 0$
  for $y \ge 0$, $f(x, \infty) > 0$ for $x \ge 0$, and $f(\infty, \infty) > 0$) admits a strict
  positive representation $f(x, y) = f_2(x, y) / f_1(x, y)$, where $f_1(x, y) = G_1(x)^{[n_1/2]}
  G_2(y)^{[n_2/2]}$ and $f_2(x, y) = f(x, y) f_1(x, y)$ both have strictly positive coefficients
  on their coordinate-degree rectangles (`HasPositiveBivariateCoeffs`).
* Consequently, every such `f` also admits a bivariate positive representation
  (`HasBivariatePositiveRepresentation f`) and satisfies $f(x, y) = f_2(x, y) / f_1(x, y)$ on the
  entire closed first quadrant $x, y \ge 0$.
* Every `f` with `HasPositiveBivariateCoeffs f` in turn satisfies
  `HasBivariateInfinityPositivity f`.

## Main declarations

* `Papers.arxiv_2401_11693.bivarCoeffPolyX`
* `Papers.arxiv_2401_11693.hasStrictBivariatePositiveRepresentation_of_infinityPos`
* `Papers.arxiv_2401_11693.hasBivariatePositiveRepresentation_of_infinityPos`
* `Papers.arxiv_2401_11693.HasStrictBivariatePositiveRepresentation.exists_eval_eq_div`
* `Papers.arxiv_2401_11693.HasPositiveBivariateCoeffs.hasBivariateInfinityPositivity`

## Source correspondence

In `Positive_Rational_Polynomials.tex`:

* Section 1.4 (`eq. (10)` and `eq. (13)`, lines 402–479):
  `bivarCoeffPolyX`,
  `hasStrictBivariatePositiveRepresentation_of_infinityPos`,
  `hasBivariatePositiveRepresentation_of_infinityPos`,
  `HasStrictBivariatePositiveRepresentation.exists_eval_eq_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_11693

open Polynomial

section UnivariateEmbedding

private lemma bivarCoeff_toMvPolynomial_zero (p : ℝ[X]) (i j : ℕ) :
    bivarCoeff (p.toMvPolynomial (0 : Fin 2)) i j = if j = 0 then p.coeff i else 0 := by
  have hp : p = ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k) * X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow p
  have hmap :
      p.toMvPolynomial (0 : Fin 2) =
        ∑ k ∈ Finset.range (p.natDegree + 1),
          MvPolynomial.C (p.coeff k) * (MvPolynomial.X (0 : Fin 2)) ^ k := by
    conv_lhs => rw [hp]
    simp only [map_sum, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X]
  rw [bivarCoeff_def, hmap, map_sum]
  dsimp only [MvPolynomial.coeffAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hterm : ∀ k : ℕ,
      (MvPolynomial.C (p.coeff k) * (MvPolynomial.X (0 : Fin 2)) ^ k).coeff
        (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) =
        if k = i ∧ j = 0 then p.coeff k else 0 := by
    intro k
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single (0 : Fin 2) k =
        Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j ↔ k = i ∧ j = 0 := by
      constructor
      · intro h
        have h0 := DFunLike.congr_fun h 0
        have h1 := DFunLike.congr_fun h 1
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
        exact ⟨h0, h1.symm⟩
      · rintro ⟨rfl, rfl⟩
        simp
    by_cases h : k = i ∧ j = 0
    · have h1 := hiff.mpr h
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    · have h1 : Finsupp.single (0 : Fin 2) k ≠
          Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j :=
        fun heq ↦ h (hiff.mp heq)
      rw [ite_eq_right_iff.mpr (fun hp' ↦ (h1 hp').elim),
        ite_eq_right_iff.mpr (fun hp' ↦ (h hp').elim)]
  simp only [hterm]
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i ≤ p.natDegree
    · have himem : i ∈ Finset.range (p.natDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki]
      · intro hnot
        exact False.elim (hnot himem)
    · push Not at hi
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim),
        Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ i := by
        have hk' := Finset.mem_range.mp hk
        omega
      simp [hne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hj]

private lemma bivarCoeff_toMvPolynomial_one (q : ℝ[X]) (i j : ℕ) :
    bivarCoeff (q.toMvPolynomial (1 : Fin 2)) i j = if i = 0 then q.coeff j else 0 := by
  have hq : q = ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k) * X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow q
  have hmap :
      q.toMvPolynomial (1 : Fin 2) =
        ∑ k ∈ Finset.range (q.natDegree + 1),
          MvPolynomial.C (q.coeff k) * (MvPolynomial.X (1 : Fin 2)) ^ k := by
    conv_lhs => rw [hq]
    simp only [map_sum, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X]
  rw [bivarCoeff_def, hmap, map_sum]
  dsimp only [MvPolynomial.coeffAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hterm : ∀ k : ℕ,
      (MvPolynomial.C (q.coeff k) * (MvPolynomial.X (1 : Fin 2)) ^ k).coeff
        (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) =
        if k = j ∧ i = 0 then q.coeff k else 0 := by
    intro k
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single (1 : Fin 2) k =
        Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j ↔ k = j ∧ i = 0 := by
      constructor
      · intro h
        have h0 := DFunLike.congr_fun h 0
        have h1 := DFunLike.congr_fun h 1
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
        exact ⟨h1, h0.symm⟩
      · rintro ⟨rfl, rfl⟩
        simp
    by_cases h : k = j ∧ i = 0
    · have h1 := hiff.mpr h
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    · have h1 : Finsupp.single (1 : Fin 2) k ≠
          Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j :=
        fun heq ↦ h (hiff.mp heq)
      rw [ite_eq_right_iff.mpr (fun hp' ↦ (h1 hp').elim),
        ite_eq_right_iff.mpr (fun hp' ↦ (h hp').elim)]
  simp only [hterm]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j ≤ q.natDegree
    · have hjmem : j ∈ Finset.range (q.natDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · intro hnot
        exact False.elim (hnot hjmem)
    · push Not at hj
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim),
        Polynomial.coeff_eq_zero_of_natDegree_lt hj]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ j := by
        have hk' := Finset.mem_range.mp hk
        omega
      simp [hne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hi]

private lemma bivarCoeff_mul_toMvPolynomial_one (f : MvPolynomial (Fin 2) ℝ) (g : ℝ[X])
    (i j : ℕ) :
    bivarCoeff (f * g.toMvPolynomial (1 : Fin 2)) i j =
      ∑ q ∈ Finset.antidiagonal j, bivarCoeff f i q.1 * g.coeff q.2 := by
  rw [bivarCoeff_mul, Finset.sum_eq_single (i, 0)]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [bivarCoeff_toMvPolynomial_one]
    simp
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hp2 : p.2 ≠ 0 := by
      intro h0
      apply hne
      ext
      · dsimp only
        omega
      · exact h0
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [bivarCoeff_toMvPolynomial_one]
    simp [hp2]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero i)))

private lemma bivarCoeff_mul_toMvPolynomial_zero (P : MvPolynomial (Fin 2) ℝ) (h : ℝ[X])
    (i j : ℕ) :
    bivarCoeff (P * h.toMvPolynomial (0 : Fin 2)) i j =
      ∑ p ∈ Finset.antidiagonal i, bivarCoeff P p.1 j * h.coeff p.2 := by
  rw [bivarCoeff_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single (j, 0)]
  · rw [bivarCoeff_toMvPolynomial_zero]
    simp
  · intro q hq hne
    rw [Finset.mem_antidiagonal] at hq
    have hq2 : q.2 ≠ 0 := by
      intro h0
      apply hne
      ext
      · dsimp only
        omega
      · exact h0
    rw [bivarCoeff_toMvPolynomial_zero]
    simp [hq2]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero j)))

private lemma bivarCoeff_toMvPolynomial_prod (p q : ℝ[X]) (i j : ℕ) :
    bivarCoeff (p.toMvPolynomial (0 : Fin 2) * q.toMvPolynomial (1 : Fin 2)) i j =
      p.coeff i * q.coeff j := by
  rw [bivarCoeff_mul_toMvPolynomial_one, Finset.sum_eq_single (0, j)]
  · rw [bivarCoeff_toMvPolynomial_zero]
    simp
  · intro r hr hne
    rw [Finset.mem_antidiagonal] at hr
    have hr1 : r.1 ≠ 0 := by
      intro h0
      apply hne
      ext
      · exact h0
      · dsimp only
        omega
    rw [bivarCoeff_toMvPolynomial_zero]
    simp [hr1]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add j)))

private lemma degX_le_of_bivarCoeff_eq_zero {P : MvPolynomial (Fin 2) ℝ} {D : ℕ}
    (hP : ∀ i j : ℕ, D < i → bivarCoeff P i j = 0) :
    degX P ≤ D := by
  rw [degX_def, MvPolynomial.degreeOf_le_iff]
  intro m hm
  by_contra hlt
  push Not at hlt
  have hc0 := hP (m 0) (m 1) hlt
  rw [bivarCoeff_def, ← finTwo_finsupp_eq m] at hc0
  exact MvPolynomial.mem_support_iff.mp hm hc0

private lemma degY_le_of_bivarCoeff_eq_zero {P : MvPolynomial (Fin 2) ℝ} {D : ℕ}
    (hP : ∀ i j : ℕ, D < j → bivarCoeff P i j = 0) :
    degY P ≤ D := by
  rw [degY_def, MvPolynomial.degreeOf_le_iff]
  intro m hm
  by_contra hlt
  push Not at hlt
  have hc0 := hP (m 0) (m 1) hlt
  rw [bivarCoeff_def, ← finTwo_finsupp_eq m] at hc0
  exact MvPolynomial.mem_support_iff.mp hm hc0

private lemma le_degX_of_bivarCoeff_ne_zero {P : MvPolynomial (Fin 2) ℝ} {i j : ℕ}
    (h : bivarCoeff P i j ≠ 0) :
    i ≤ degX P := by
  by_contra hlt
  push Not at hlt
  exact h (bivarCoeff_eq_zero_of_degX_lt hlt j)

private lemma le_degY_of_bivarCoeff_ne_zero {P : MvPolynomial (Fin 2) ℝ} {i j : ℕ}
    (h : bivarCoeff P i j ≠ 0) :
    j ≤ degY P := by
  by_contra hlt
  push Not at hlt
  exact h (bivarCoeff_eq_zero_of_degY_lt hlt i)

private lemma hasPositiveBivariateCoeffs_toMvPolynomial_prod {p q : ℝ[X]}
    (hp : HasPositiveCoeffs p) (hq : HasPositiveCoeffs q) :
    HasPositiveBivariateCoeffs (p.toMvPolynomial (0 : Fin 2) * q.toMvPolynomial (1 : Fin 2)) := by
  set f₁ : MvPolynomial (Fin 2) ℝ :=
    p.toMvPolynomial (0 : Fin 2) * q.toMvPolynomial (1 : Fin 2)
  have hc_top : bivarCoeff f₁ p.natDegree q.natDegree ≠ 0 := by
    rw [bivarCoeff_toMvPolynomial_prod]
    exact mul_ne_zero (hp.2 p.natDegree le_rfl).ne' (hq.2 q.natDegree le_rfl).ne'
  have hne : f₁ ≠ 0 := by
    intro h0
    rw [h0, bivarCoeff_def, map_zero] at hc_top
    exact hc_top rfl
  have hdx : degX f₁ = p.natDegree := by
    apply le_antisymm
    · refine degX_le_of_bivarCoeff_eq_zero fun i j hi ↦ ?_
      rw [bivarCoeff_toMvPolynomial_prod, coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    · exact le_degX_of_bivarCoeff_ne_zero hc_top
  have hdy : degY f₁ = q.natDegree := by
    apply le_antisymm
    · refine degY_le_of_bivarCoeff_eq_zero fun i j hj ↦ ?_
      rw [bivarCoeff_toMvPolynomial_prod, coeff_eq_zero_of_natDegree_lt hj, mul_zero]
    · exact le_degY_of_bivarCoeff_ne_zero hc_top
  refine ⟨hne, fun i hi j hj ↦ ?_⟩
  rw [hdx] at hi
  rw [hdy] at hj
  rw [bivarCoeff_toMvPolynomial_prod]
  exact mul_pos (hp.2 i hi) (hq.2 j hj)

end UnivariateEmbedding

section CoefficientPolynomials

/-- The univariate polynomial in `x` forming the coefficient of $y^j$ in a bivariate polynomial
`P : MvPolynomial (Fin 2) ℝ`. -/
@[expose] noncomputable def bivarCoeffPolyX (P : MvPolynomial (Fin 2) ℝ) (j : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (degX P + 1), C (bivarCoeff P i j) * X ^ i

/-- Unfolding equation for `bivarCoeffPolyX`. -/
theorem bivarCoeffPolyX_def (P : MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    bivarCoeffPolyX P j =
      ∑ i ∈ Finset.range (degX P + 1), C (bivarCoeff P i j) * X ^ i :=
  rfl

/-- Every coefficient of `bivarCoeffPolyX P j` coincides with `bivarCoeff P i j`. -/
@[simp]
theorem coeff_bivarCoeffPolyX (P : MvPolynomial (Fin 2) ℝ) (j i : ℕ) :
    (bivarCoeffPolyX P j).coeff i = bivarCoeff P i j := by
  rw [bivarCoeffPolyX_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hi : i ≤ degX P
  · have himem : i ∈ Finset.range (degX P + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hnot
      exact False.elim (hnot himem)
  · push Not at hi
    rw [bivarCoeff_eq_zero_of_degX_lt hi]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hki : i ≠ k := by
      have hk' := Finset.mem_range.mp hk
      omega
    simp [hki]

private lemma eval_bivarCoeffPolyX_mul_toMvPolynomial_one (f : MvPolynomial (Fin 2) ℝ) (g : ℝ[X])
    (j : ℕ) (x : ℝ) :
    (bivarCoeffPolyX (f * g.toMvPolynomial (1 : Fin 2)) j).eval x =
      (bivarYSlice f x * g).coeff j := by
  set P := f * g.toMvPolynomial (1 : Fin 2)
  have hdegX_le : degX P ≤ degX f := by
    refine degX_le_of_bivarCoeff_eq_zero fun i j' hi ↦ ?_
    rw [bivarCoeff_mul_toMvPolynomial_one]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [bivarCoeff_eq_zero_of_degX_lt hi, zero_mul]
  rw [bivarCoeffPolyX_def, eval_finsetSum]
  have hzero : ∀ i ∈ Finset.range (degX f + 1),
      i ∉ Finset.range (degX P + 1) → bivarCoeff P i j * x ^ i = 0 := by
    intro i _ hnot
    rw [Finset.mem_range] at hnot
    have hi : degX P < i := by omega
    rw [bivarCoeff_eq_zero_of_degX_lt hi, zero_mul]
  have hsub : Finset.range (degX P + 1) ⊆ Finset.range (degX f + 1) :=
    Finset.range_mono (Nat.succ_le_succ hdegX_le)
  have hsum_eq :
      (∑ i ∈ Finset.range (degX P + 1), (C (bivarCoeff P i j) * X ^ i).eval x) =
        ∑ i ∈ Finset.range (degX f + 1), bivarCoeff P i j * x ^ i := by
    rw [← Finset.sum_subset hsub hzero]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum_eq]
  dsimp only [P]
  simp_rw [bivarCoeff_mul_toMvPolynomial_one, Finset.sum_mul]
  rw [Finset.sum_comm, coeff_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [coeff_bivarYSlice, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma coeff_degX_bivarCoeffPolyX_mul_toMvPolynomial_one (f : MvPolynomial (Fin 2) ℝ)
    (g : ℝ[X]) (j : ℕ) :
    (bivarCoeffPolyX (f * g.toMvPolynomial (1 : Fin 2)) j).coeff (degX f) =
      (evalXInfty f * g).coeff j := by
  rw [coeff_bivarCoeffPolyX, bivarCoeff_mul_toMvPolynomial_one, coeff_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [coeff_evalXInfty]

private lemma exists_annularSector_containing_finset_poly_roots {N : ℕ} (A : ℕ → ℝ[X])
    (hA_pos : ∀ j ≤ N, ∀ x : ℝ, 0 ≤ x → 0 < (A j).eval x) :
    ∃ r₁ r₂ ψ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ 0 < ψ ∧ ψ < Real.pi / 2 ∧
      ∀ j ≤ N, ∀ z : ℂ, ((A j).map (algebraMap ℝ ℂ)).IsRoot z →
        z ∈ annularSector r₁ r₂ ψ := by
  let Z : Finset ℂ :=
    (Finset.range (N + 1)).biUnion fun j ↦ ((A j).map (algebraMap ℝ ℂ)).roots.toFinset
  have hZ_props : ∀ z ∈ Z, 0 < ‖z‖ ∧ 0 < |Complex.arg z| := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    rcases hz with ⟨j, hj, hz_root⟩
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hAj_ne : (A j).map (algebraMap ℝ ℂ) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval (0 : ℂ)) h0
      rw [Polynomial.eval_zero, Polynomial.eval_map, Polynomial.eval₂_at_zero] at hev
      have h0_eval : (A j).eval 0 = 0 := by
        have hcoe : ((A j).coeff 0 : ℂ) = 0 := by simpa using hev
        have hcoe' : (A j).coeff 0 = 0 := Complex.ofReal_eq_zero.mp hcoe
        simpa [Polynomial.eval_eq_sum_range, Finset.sum_range_succ'] using hcoe'
      exact (hA_pos j hj_le 0 le_rfl).ne' h0_eval
    have hroot : ((A j).map (algebraMap ℝ ℂ)).IsRoot z :=
      (Polynomial.mem_roots hAj_ne).mp (Multiset.mem_toFinset.mp hz_root)
    have hz_ne : z ≠ 0 := by
      rintro rfl
      have h0_eval : (A j).eval 0 = 0 := by
        have hev : ((A j).map (algebraMap ℝ ℂ)).eval 0 = 0 := hroot.eq_zero
        rw [Polynomial.eval_map, Polynomial.eval₂_at_zero] at hev
        have hcoe : ((A j).coeff 0 : ℂ) = 0 := by simpa using hev
        have hcoe' : (A j).coeff 0 = 0 := Complex.ofReal_eq_zero.mp hcoe
        simpa [Polynomial.eval_eq_sum_range, Finset.sum_range_succ'] using hcoe'
      exact (hA_pos j hj_le 0 le_rfl).ne' h0_eval
    have harg_ne : Complex.arg z ≠ 0 := by
      intro harg0
      obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.mp harg0
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
      have hev : ((A j).map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ z.re) = 0 :=
        hz_eq ▸ hroot.eq_zero
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at hev
      have hev' : (A j).eval z.re = 0 := Complex.ofReal_eq_zero.mp (by simpa using hev)
      exact (hA_pos j hj_le z.re hre).ne' hev'
    exact ⟨norm_pos_iff.mpr hz_ne, abs_pos.mpr harg_ne⟩
  by_cases hZ : Z.Nonempty
  · let r₁ : ℝ := (Z.inf' hZ fun z ↦ ‖z‖) / 2
    let r₂ : ℝ := (Z.sup' hZ fun z ↦ ‖z‖) + 1
    let ψ : ℝ := min (Real.pi / 4) ((Z.inf' hZ fun z ↦ |Complex.arg z|) / 2)
    have hmin_norm_pos : 0 < Z.inf' hZ fun z ↦ ‖z‖ :=
      (Finset.lt_inf'_iff hZ).mpr fun z hz ↦ (hZ_props z hz).1
    have hmin_arg_pos : 0 < Z.inf' hZ fun z ↦ |Complex.arg z| :=
      (Finset.lt_inf'_iff hZ).mpr fun z hz ↦ (hZ_props z hz).2
    have hr₁_pos : 0 < r₁ := half_pos hmin_norm_pos
    have hr₁_lt_r₂ : r₁ < r₂ := by
      have ⟨z₀, hz₀⟩ := hZ
      have h1 : Z.inf' hZ (fun z ↦ ‖z‖) ≤ ‖z₀‖ := Finset.inf'_le (fun z ↦ ‖z‖) hz₀
      have h2 : ‖z₀‖ ≤ Z.sup' hZ (fun z ↦ ‖z‖) := Finset.le_sup' (fun z ↦ ‖z‖) hz₀
      dsimp only [r₁, r₂]
      linarith
    have hψ_pos : 0 < ψ :=
      lt_min (by positivity [Real.pi_pos]) (half_pos hmin_arg_pos)
    have hψ_lt : ψ < Real.pi / 2 := by
      have hle : ψ ≤ Real.pi / 4 := min_le_left _ _
      linarith [Real.pi_pos]
    refine ⟨r₁, r₂, ψ, hr₁_pos, hr₁_lt_r₂, hψ_pos, hψ_lt, fun j hj z hz ↦ ?_⟩
    have hAj_ne : (A j).map (algebraMap ℝ ℂ) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval (0 : ℂ)) h0
      rw [Polynomial.eval_zero, Polynomial.eval_map, Polynomial.eval₂_at_zero] at hev
      have h0_eval : (A j).eval 0 = 0 := by
        have hcoe : ((A j).coeff 0 : ℂ) = 0 := by simpa using hev
        have hcoe' : (A j).coeff 0 = 0 := Complex.ofReal_eq_zero.mp hcoe
        simpa [Polynomial.eval_eq_sum_range, Finset.sum_range_succ'] using hcoe'
      exact (hA_pos j hj 0 le_rfl).ne' h0_eval
    have hz_mem : z ∈ Z := by
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hAj_ne).mpr hz)
    have hlo : r₁ < ‖z‖ := by
      have hle : Z.inf' hZ (fun w ↦ ‖w‖) ≤ ‖z‖ := Finset.inf'_le (fun w ↦ ‖w‖) hz_mem
      dsimp only [r₁]
      linarith
    have hhi : ‖z‖ < r₂ := by
      have hle : ‖z‖ ≤ Z.sup' hZ (fun w ↦ ‖w‖) := Finset.le_sup' (fun w ↦ ‖w‖) hz_mem
      dsimp only [r₂]
      linarith
    have hang : ψ < |Complex.arg z| := by
      have hle1 : ψ ≤ (Z.inf' hZ fun w ↦ |Complex.arg w|) / 2 := min_le_right _ _
      have hle2 : Z.inf' hZ (fun w ↦ |Complex.arg w|) ≤ |Complex.arg z| :=
        Finset.inf'_le (fun w ↦ |Complex.arg w|) hz_mem
      linarith
    exact mem_annularSector_iff.mpr ⟨hlo, hhi, hang⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hZ
    refine ⟨1, 2, Real.pi / 4, zero_lt_one, one_lt_two, by positivity [Real.pi_pos],
      by linarith [Real.pi_pos], fun j hj z hz ↦ ?_⟩
    have hAj_ne : (A j).map (algebraMap ℝ ℂ) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval (0 : ℂ)) h0
      rw [Polynomial.eval_zero, Polynomial.eval_map, Polynomial.eval₂_at_zero] at hev
      have h0_eval : (A j).eval 0 = 0 := by
        have hcoe : ((A j).coeff 0 : ℂ) = 0 := by simpa using hev
        have hcoe' : (A j).coeff 0 = 0 := Complex.ofReal_eq_zero.mp hcoe
        simpa [Polynomial.eval_eq_sum_range, Finset.sum_range_succ'] using hcoe'
      exact (hA_pos j hj 0 le_rfl).ne' h0_eval
    have hz_mem : z ∈ Z := by
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hAj_ne).mpr hz)
    rw [hZ] at hz_mem
    exact False.elim (Finset.notMem_empty z hz_mem)

end CoefficientPolynomials

section BivariateMainTheorem

/-- Meissner's bivariate positive representation theorem (Section 1.4, eq. (13)): any bivariate
real polynomial `f : MvPolynomial (Fin 2) ℝ` satisfying `HasBivariateInfinityPositivity f` admits
a strict positive representation $f(x, y) = f_2(x, y) / f_1(x, y)$ where $f_1, f_2$ both have
strictly positive coefficients on their coordinate-degree rectangles. -/
theorem hasStrictBivariatePositiveRepresentation_of_infinityPos
    {f : MvPolynomial (Fin 2) ℝ} (hf : HasBivariateInfinityPositivity f) :
    HasStrictBivariatePositiveRepresentation f := by
  obtain ⟨r₁, r₂, ψ, hr₁, hr₁r₂, hψ₀, hψ₁, hy_roots, hinf_roots⟩ :=
    exists_annularSector_containing_ySlice_and_evalXInfty_roots hf
  let G₂ : ℝ[X] := regionFactorPoly r₁ r₂ ψ
  let m₂ : ℕ := degY f / 2
  have hG₂_pos : HasPositiveCoeffs G₂ := hasPositiveCoeffs_regionFactorPoly hr₁ hr₁r₂ hψ₀ hψ₁
  have hG₂m₂_pos : HasPositiveCoeffs (G₂ ^ m₂) := hG₂_pos.pow m₂
  let N : ℕ := degY f + (G₂ ^ m₂).natDegree
  let P₁ : MvPolynomial (Fin 2) ℝ := f * (G₂ ^ m₂).toMvPolynomial (1 : Fin 2)
  let A : ℕ → ℝ[X] := fun j ↦ bivarCoeffPolyX P₁ j
  have h_evalXInfty_deg : (evalXInfty f).natDegree = degY f := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [coeff_evalXInfty]
      exact bivarCoeff_eq_zero_of_degY_lt hj _
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_evalXInfty, ← evalInftyInfty_def]
      exact hf.evalInftyInfty_pos.ne'
  have h_evalXInfty_lc : 0 < (evalXInfty f).leadingCoeff := by
    rw [leadingCoeff, h_evalXInfty_deg, coeff_evalXInfty, ← evalInftyInfty_def]
    exact hf.evalInftyInfty_pos
  have h_evalXInfty_cleared : HasPositiveCoeffs (evalXInfty f * G₂ ^ m₂) :=
    hasPositiveCoeffs_mul_regionFactorPoly_pow hr₁ hr₁r₂ hψ₀ hψ₁ h_evalXInfty_lc
      (fun y hy ↦ hf.evalXInfty_pos hy) hinf_roots (by rw [h_evalXInfty_deg])
  have h_evalXInfty_cleared_deg : (evalXInfty f * G₂ ^ m₂).natDegree = N := by
    have h1 : evalXInfty f ≠ 0 := by
      intro h0
      rw [h0, leadingCoeff_zero] at h_evalXInfty_lc
      exact lt_irrefl (0 : ℝ) h_evalXInfty_lc
    rw [natDegree_mul h1 hG₂m₂_pos.1, h_evalXInfty_deg]
  have hA_pos_x : ∀ j ≤ N, ∀ x : ℝ, 0 ≤ x → 0 < (A j).eval x := by
    intro j hj x hx
    have hslice_deg : (bivarYSlice f x).natDegree = degY f := natDegree_bivarYSlice_of_pos hf hx
    have hslice_lc : 0 < (bivarYSlice f x).leadingCoeff := leadingCoeff_bivarYSlice_pos hf hx
    have hslice_ne : bivarYSlice f x ≠ 0 := by
      intro h0
      rw [h0, leadingCoeff_zero] at hslice_lc
      exact lt_irrefl (0 : ℝ) hslice_lc
    have hslice_eval : ∀ y : ℝ, 0 ≤ y → 0 < (bivarYSlice f x).eval y := by
      intro y hy
      rw [eval_bivarYSlice]
      exact hf.eval_pos hx hy
    have hcleared := hasPositiveCoeffs_mul_regionFactorPoly_pow hr₁ hr₁r₂ hψ₀ hψ₁ hslice_lc
      hslice_eval (hy_roots x hx) (by rw [hslice_deg])
    have hdeg_cleared : (bivarYSlice f x * G₂ ^ m₂).natDegree = N := by
      rw [natDegree_mul hslice_ne hG₂m₂_pos.1, hslice_deg]
    rw [show (A j).eval x = (bivarYSlice f x * G₂ ^ m₂).coeff j from
      eval_bivarCoeffPolyX_mul_toMvPolynomial_one f (G₂ ^ m₂) j x]
    exact hcleared.2 j (by rw [hdeg_cleared]; exact hj)
  have hA_top : ∀ j ≤ N, 0 < (A j).coeff (degX f) := by
    intro j hj
    dsimp only [A]
    rw [coeff_degX_bivarCoeffPolyX_mul_toMvPolynomial_one]
    exact h_evalXInfty_cleared.2 j (by rw [h_evalXInfty_cleared_deg]; exact hj)
  have hA_deg : ∀ j ≤ N, (A j).natDegree = degX f := by
    intro j hj
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      dsimp only [A, P₁]
      rw [coeff_bivarCoeffPolyX, bivarCoeff_mul_toMvPolynomial_one]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [bivarCoeff_eq_zero_of_degX_lt hi, zero_mul]
    · refine le_natDegree_of_ne_zero ?_
      exact (hA_top j hj).ne'
  have hA_lc : ∀ j ≤ N, 0 < (A j).leadingCoeff := by
    intro j hj
    rw [leadingCoeff, hA_deg j hj]
    exact hA_top j hj
  obtain ⟨r₁', r₂', ψ', hr₁', hr₁r₂', hψ₀', hψ₁', hA_roots⟩ :=
    exists_annularSector_containing_finset_poly_roots A hA_pos_x
  let G₁ : ℝ[X] := regionFactorPoly r₁' r₂' ψ'
  let m₁ : ℕ := degX f / 2
  have hG₁_pos : HasPositiveCoeffs G₁ := hasPositiveCoeffs_regionFactorPoly hr₁' hr₁r₂' hψ₀' hψ₁'
  have hG₁m₁_pos : HasPositiveCoeffs (G₁ ^ m₁) := hG₁_pos.pow m₁
  let M : ℕ := degX f + (G₁ ^ m₁).natDegree
  have hAjG₁_pos : ∀ j ≤ N, HasPositiveCoeffs (A j * G₁ ^ m₁) := fun j hj ↦
    hasPositiveCoeffs_mul_regionFactorPoly_pow hr₁' hr₁r₂' hψ₀' hψ₁' (hA_lc j hj)
      (hA_pos_x j hj) (hA_roots j hj) (by rw [hA_deg j hj])
  have hAjG₁_deg : ∀ j ≤ N, (A j * G₁ ^ m₁).natDegree = M := by
    intro j hj
    have hAj_ne : A j ≠ 0 := by
      intro h0
      have hlc := hA_lc j hj
      rw [h0, leadingCoeff_zero] at hlc
      exact lt_irrefl (0 : ℝ) hlc
    rw [natDegree_mul hAj_ne hG₁m₁_pos.1, hA_deg j hj]
  let f₁ : MvPolynomial (Fin 2) ℝ :=
    (G₁ ^ m₁).toMvPolynomial (0 : Fin 2) * (G₂ ^ m₂).toMvPolynomial (1 : Fin 2)
  let f₂ : MvPolynomial (Fin 2) ℝ := f * f₁
  have hf₁_pos : HasPositiveBivariateCoeffs f₁ :=
    hasPositiveBivariateCoeffs_toMvPolynomial_prod hG₁m₁_pos hG₂m₂_pos
  have hf₂_eq : f₂ = P₁ * (G₁ ^ m₁).toMvPolynomial (0 : Fin 2) := by
    dsimp only [f₂, f₁, P₁]
    ring
  have hf₂_coeff : ∀ i j : ℕ, bivarCoeff f₂ i j = (A j * G₁ ^ m₁).coeff i := by
    intro i j
    rw [hf₂_eq, bivarCoeff_mul_toMvPolynomial_zero, coeff_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_bivarCoeffPolyX]
  have hf₂_zero_of_degY : ∀ i j : ℕ, N < j → bivarCoeff f₂ i j = 0 := by
    intro i j hj
    rw [hf₂_eq, bivarCoeff_mul_toMvPolynomial_zero]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hP₁0 : bivarCoeff P₁ p.1 j = 0 := by
      dsimp only [P₁]
      rw [bivarCoeff_mul_toMvPolynomial_one]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [Finset.mem_antidiagonal] at hq
      by_cases hq1 : degY f < q.1
      · rw [bivarCoeff_eq_zero_of_degY_lt hq1, zero_mul]
      · have hq2 : (G₂ ^ m₂).natDegree < q.2 := by
          dsimp only [N] at hj
          omega
        rw [coeff_eq_zero_of_natDegree_lt hq2, mul_zero]
    rw [hP₁0, zero_mul]
  have hf₂_zero_of_degX : ∀ i j : ℕ, M < i → bivarCoeff f₂ i j = 0 := by
    intro i j hi
    rw [hf₂_eq, bivarCoeff_mul_toMvPolynomial_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : degX f < p.1
    · have hP₁0 : bivarCoeff P₁ p.1 j = 0 := by
        dsimp only [P₁]
        rw [bivarCoeff_mul_toMvPolynomial_one]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [bivarCoeff_eq_zero_of_degX_lt hp1, zero_mul]
      rw [hP₁0, zero_mul]
    · have hp2 : (G₁ ^ m₁).natDegree < p.2 := by
        dsimp only [M] at hi
        omega
      rw [coeff_eq_zero_of_natDegree_lt hp2, mul_zero]
  have hf₂_top_pos : 0 < bivarCoeff f₂ M N := by
    rw [hf₂_coeff M N]
    exact (hAjG₁_pos N le_rfl).2 M (by rw [hAjG₁_deg N le_rfl])
  have hf₂_ne : f₂ ≠ 0 := by
    intro h0
    rw [h0, bivarCoeff_def, map_zero] at hf₂_top_pos
    exact lt_irrefl (0 : ℝ) hf₂_top_pos
  have hf₂_degX : degX f₂ = M :=
    le_antisymm (degX_le_of_bivarCoeff_eq_zero hf₂_zero_of_degX)
      (le_degX_of_bivarCoeff_ne_zero hf₂_top_pos.ne')
  have hf₂_degY : degY f₂ = N :=
    le_antisymm (degY_le_of_bivarCoeff_eq_zero hf₂_zero_of_degY)
      (le_degY_of_bivarCoeff_ne_zero hf₂_top_pos.ne')
  have hf₂_pos : HasPositiveBivariateCoeffs f₂ := by
    refine ⟨hf₂_ne, fun i hi j hj ↦ ?_⟩
    rw [hf₂_degX] at hi
    rw [hf₂_degY] at hj
    rw [hf₂_coeff i j]
    exact (hAjG₁_pos j hj).2 i (by rw [hAjG₁_deg j hj]; exact hi)
  exact ⟨f₁, f₂, hf₁_pos, hf₂_pos, rfl⟩

/-- Any bivariate real polynomial satisfying `HasBivariateInfinityPositivity f` admits a bivariate
positive representation (Section 1.4, eqs. (10) and (13)). -/
theorem hasBivariatePositiveRepresentation_of_infinityPos
    {f : MvPolynomial (Fin 2) ℝ} (hf : HasBivariateInfinityPositivity f) :
    HasBivariatePositiveRepresentation f :=
  (hasStrictBivariatePositiveRepresentation_of_infinityPos
    hf).hasBivariatePositiveRepresentation

/-- A bivariate polynomial with strictly positive coefficients on its coordinate-degree rectangle
takes strictly positive values on the entire closed first quadrant `x ≥ 0, y ≥ 0`. -/
theorem HasPositiveBivariateCoeffs.eval_pos_nonneg {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasPositiveBivariateCoeffs f) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < MvPolynomial.eval ![x, y] f := by
  rw [← eval_bivarYSlice, bivarYSlice_def, eval_finsetSum]
  refine Finset.sum_pos' (fun j hj ↦ ?_) ?_
  · rw [eval_mul, eval_C, eval_pow, eval_X]
    refine mul_nonneg (Finset.sum_nonneg fun i hi ↦ ?_) (pow_nonneg hy j)
    have hi' : i ≤ degX f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ degY f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_nonneg (hf.2 i hi' j hj').le (pow_nonneg hx i)
  · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    simp only [eval_C, pow_zero, mul_one]
    refine Finset.sum_pos' (fun i hi ↦ ?_) ?_
    · have hi' : i ≤ degX f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_nonneg (hf.2 i hi' 0 (Nat.zero_le _)).le (pow_nonneg hx i)
    · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
      simpa using hf.2 0 (Nat.zero_le _) 0 (Nat.zero_le _)

/-- If `f` admits a strict bivariate positive representation `f * f₁ = f₂`, then
`f(x, y) = f₂(x, y) / f₁(x, y)` for all `x ≥ 0` and `y ≥ 0` (eq. (10)). -/
theorem HasStrictBivariatePositiveRepresentation.exists_eval_eq_div
    {f : MvPolynomial (Fin 2) ℝ} (hf : HasStrictBivariatePositiveRepresentation f) :
    ∃ f₁ f₂ : MvPolynomial (Fin 2) ℝ,
      HasPositiveBivariateCoeffs f₁ ∧ HasPositiveBivariateCoeffs f₂ ∧
        ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
          MvPolynomial.eval ![x, y] f =
            MvPolynomial.eval ![x, y] f₂ / MvPolynomial.eval ![x, y] f₁ := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hmul⟩ := hf
  refine ⟨f₁, f₂, hf₁, hf₂, fun x y hx hy ↦ ?_⟩
  have h1 : MvPolynomial.eval ![x, y] f₁ ≠ 0 := (hf₁.eval_pos_nonneg hx hy).ne'
  rw [eq_div_iff h1, ← map_mul, hmul]

/-- Every bivariate polynomial with strictly positive coefficients on its coordinate-degree
rectangle satisfies Meissner's four infinity positivity conditions (13). -/
theorem HasPositiveBivariateCoeffs.hasBivariateInfinityPositivity {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasPositiveBivariateCoeffs f) :
    HasBivariateInfinityPositivity f := by
  refine ⟨fun _ _ hx hy ↦ hf.eval_pos_nonneg hx hy, ?_, ?_, ?_⟩
  · intro y hy
    rw [evalXInfty_def, eval_finsetSum]
    refine Finset.sum_pos' (fun j hj ↦ ?_) ?_
    · have hj' : j ≤ degY f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [eval_mul, eval_C, eval_pow, eval_X]
      exact mul_nonneg (hf.2 (degX f) le_rfl j hj').le (pow_nonneg hy j)
    · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
      simpa using hf.2 (degX f) le_rfl 0 (Nat.zero_le _)
  · intro x hx
    rw [evalYInfty_def, eval_finsetSum]
    refine Finset.sum_pos' (fun i hi ↦ ?_) ?_
    · have hi' : i ≤ degX f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [eval_mul, eval_C, eval_pow, eval_X]
      exact mul_nonneg (hf.2 i hi' (degY f) le_rfl).le (pow_nonneg hx i)
    · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
      simpa using hf.2 0 (Nat.zero_le _) (degY f) le_rfl
  · rw [evalInftyInfty_def]
    exact hf.2 (degX f) le_rfl (degY f) le_rfl

end BivariateMainTheorem

end Papers.arxiv_2401_11693
