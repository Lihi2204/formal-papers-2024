module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Du, "$2$-superirreducibility of
   univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$", arXiv:2409.16206 (v7),
   https://arxiv.org/abs/2409.16206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2409_16206.Defs

import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Odd-Degree Weakly $2$-Superirreducible Trinomials $X^{2k+1} + 2X + 1$

This module formalizes the odd-degree trinomial family $f_k(X) = X^{2k+1} + 2X + 1$ ($k \ge 2$)
studied in Theorem 1.5 and Section 6 of Lara Du's paper
*$2$-superirreducibility of univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$*
(`arXiv:2409.16206`, `v7`). All results in this file are proved under standard Lean axioms.

## Main declarations

* `trinomialInt`, `trinomialRat`: the polynomials $f_k(X) = X^{2k+1} + 2X + 1$ over $\mathbb{Z}$
  and $\mathbb{Q}$, with `@[simp]` degree, monicity ($k \ge 1$), evaluation, and base-change
  lemmas.
* `irreducible_trinomialInt`, `irreducible_trinomialRat`: irreducibility of $f_k(X)$ over
  $\mathbb{Z}$ and $\mathbb{Q}$ for all $k \ge 2$, proved via Pellet's root-separation theorem and
  an exterior-root norm product argument.
* `discr_trinomialInt`, `odd_discr_trinomialInt`: exact discriminant formula
  $\mathrm{disc}(f_k) = (-1)^k ((2k+1)^{2k+1} + 2^{2k+1} (2k)^{2k})$ for $k \ge 1$ and proof
  that $\mathrm{disc}(f_k)$ is odd.
* `exists_odd_denom_ringOfIntegers_adjoin`, `exists_odd_denom_isIntegral_adjoinRoot`,
  `cor_algint_splittingField_counterexample`: repaired stem-field form of Corollary 6.3 showing
  that every element of $\mathcal{O}_{\mathbb{Q}(\theta)}$ has the form
  $m^{-1} \sum_{i=0}^{2k} a_i \theta^i$ for a fixed positive odd $m$, paired with a counterexample
  showing that the splitting field of $f_2$ does not admit such a representation.
* `irreducible_rat_trinomialInt_comp_quad`, `irreducible_rat_trinomialRat_comp_rat_int_quad`,
  `irreducible_rat_trinomialRat_comp_linear`: mod-$2$ / mod-$4$ descent in $\mathbb{Z}[\theta]$
  showing $f_k(a X^2 + b)$ is irreducible over $\mathbb{Q}$ for all $k \ge 2$, $a \in \mathbb{Q}
  \setminus \{0\}$, and $b \in \mathbb{Z}$ (in particular for all $a, b \in \mathbb{Z}$ with
  $a \neq 0$), as well as for all linear substitutions over $\mathbb{Q}$.
* `irreducible_int_trinomialInt_comp_quad_iff`, `irreducible_int_trinomialInt_comp_monic_quad`,
  `thm_deg5v1_and_mainweak_int_counterexample`: exact primitivity/coprimality characterization
  $\mathrm{Irreducible}(f_k(a X^2 + b)) \iff \mathrm{IsCoprime}(a, f_k(b))$ over $\mathbb{Z}$,
  unconditional irreducibility for monic $X^2 + b$, and the counterexample $g(X) = 2 X^2 + 1$
  disproving literal irreducibility and weak $2$-superirreducibility over $\mathbb{Z}$.

## Source correspondence

Source file: `Superirreducibility_over_Z,_Q_v7.tex`

* Section 1, Theorem 1.5 and Section 6, Theorem 6.2:
  `irreducible_rat_trinomialInt_comp_quad` (over $\mathbb{Q}$),
  `irreducible_int_trinomialInt_comp_quad_iff` (sharp $\mathbb{Z}$ characterization),
  `irreducible_int_trinomialInt_comp_monic_quad` ($a = 1$ over $\mathbb{Z}$), and
  `thm_deg5v1_and_mainweak_int_counterexample` ($a = 2, b = 1$ counterexample over $\mathbb{Z}$).
* Section 6 (Perron/Pellet irreducibility of $f_k$): `irreducible_trinomialInt`,
  `irreducible_trinomialRat`.
* Section 6 (Trinomial discriminant): `discr_trinomialInt`, `odd_discr_trinomialInt`.
* Section 6, Corollary 6.3: `exists_odd_denom_ringOfIntegers_adjoin` and
  `exists_odd_denom_isIntegral_adjoinRoot` (stem-field repair) and
  `cor_algint_splittingField_counterexample` (splitting-field counterexample).

## Formalization Notes

* Corollary 6.3 of `arXiv:2409.16206v7` states that all algebraic integers in the
  splitting field of $f_k(X) = X^{2k+1} + 2X + 1$ lie in $m^{-1} \mathbb{Z}[\theta]$ for a fixed
  odd $m$. For $k = 2$, $\mathbb{Q}(\theta)$ embeds into $\mathbb{R}$ (via the Intermediate Value
  Theorem on $[-1, 0]$), whereas $f_2$ does not split over $\mathbb{R}$ since its roots sum to
  $0$ and have pairwise product sum $0$, which would force all five real roots to vanish
  (`cor_algint_splittingField_counterexample`). The statement holds for the stem field
  $\mathbb{Q}(\theta) \cong \mathbb{Q}[X]/(f_k)$ (`exists_odd_denom_ringOfIntegers_adjoin`,
  `exists_odd_denom_isIntegral_adjoinRoot`).
* Theorem 1.5 and Theorem 6.2 of `arXiv:2409.16206v7`
  claim that $f_k(a X^2 + b)$ is irreducible over $\mathbb{Z}$ for all $a, b \in \mathbb{Z}$ with
  $a \neq 0$. When $2 \mid \gcd(a, f_k(b))$ (e.g., $a = 2, b = 1$, where
  $f_k(2 X^2 + 1) \equiv 1 + 0 + 1 \equiv 0 \pmod{2}$), $f_k(a X^2 + b)$ has even content and
  factors over $\mathbb{Z}$ (`thm_deg5v1_and_mainweak_int_counterexample`). Over $\mathbb{Q}$,
  $f_k(a X^2 + b)$ is indeed irreducible (`irreducible_rat_trinomialInt_comp_quad`), and over
  $\mathbb{Z}$ it is irreducible if and only if $\gcd(a, f_k(b)) = 1$
  (`irreducible_int_trinomialInt_comp_quad_iff`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16206

open Polynomial IntermediateField
open scoped NumberField

section TrinomialFamily

/-- The odd-degree trinomial `X ^ (2 * k + 1) + 2 * X + 1` over `ℤ`. -/
def trinomialInt (k : ℕ) : ℤ[X] :=
  X ^ (2 * k + 1) + C 2 * X + 1

/-- The odd-degree trinomial `X ^ (2 * k + 1) + 2 * X + 1` over `ℚ`. -/
def trinomialRat (k : ℕ) : ℚ[X] :=
  X ^ (2 * k + 1) + C 2 * X + 1

private lemma degree_two_mul_X_add_one_lt {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (hk : 1 ≤ k) :
    (C (2 : R) * X + 1).degree < (X ^ (2 * k + 1) : R[X]).degree := by
  have h1 : (C (2 : R) * X + 1).degree ≤ ((1 : ℕ) : WithBot ℕ) :=
    (degree_add_le _ _).trans (max_le (degree_C_mul_X_le 2) (degree_one_le.trans (by decide)))
  rw [degree_X_pow]
  exact h1.trans_lt (Nat.cast_lt.mpr (by omega))

private lemma monic_trinomialPoly {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (hk : 1 ≤ k) :
    (X ^ (2 * k + 1) + C (2 : R) * X + 1).Monic := by
  rw [add_assoc]
  exact (monic_X_pow (R := R) (2 * k + 1)).add_of_left (degree_two_mul_X_add_one_lt hk)

private lemma natDegree_trinomialPoly {R : Type*} [CommRing R] [CharZero R] (k : ℕ) :
    (X ^ (2 * k + 1) + C (2 : R) * X + 1).natDegree = 2 * k + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hlin : (X ^ (2 * 0 + 1) + C (2 : R) * X + 1 : R[X]) = C (3 : R) * X + 1 := by
      simp only [mul_zero, zero_add, pow_one]
      rw [show (3 : R) = 1 + 2 by norm_num, map_add, map_one]
      ring
    have hlt : (1 : R[X]).degree < (C (3 : R) * X).degree := by
      rw [degree_C_mul_X (by norm_num : (3 : R) ≠ 0)]
      exact degree_one_le.trans_lt (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)
    rw [hlin, natDegree_add_eq_left_of_degree_lt hlt, natDegree_C_mul_X _ (by norm_num)]
  · rw [add_assoc, natDegree_add_eq_left_of_degree_lt (degree_two_mul_X_add_one_lt hk),
      natDegree_X_pow]

/-- The natural degree of `trinomialInt k` is `2 * k + 1`. -/
@[simp] theorem natDegree_trinomialInt (k : ℕ) : (trinomialInt k).natDegree = 2 * k + 1 :=
  natDegree_trinomialPoly k

/-- The natural degree of `trinomialRat k` is `2 * k + 1`. -/
@[simp] theorem natDegree_trinomialRat (k : ℕ) : (trinomialRat k).natDegree = 2 * k + 1 :=
  natDegree_trinomialPoly k

/-- For `1 ≤ k`, `trinomialInt k` is monic. -/
@[simp] theorem monic_trinomialInt {k : ℕ} (hk : 1 ≤ k) : (trinomialInt k).Monic :=
  monic_trinomialPoly hk

/-- For `1 ≤ k`, `trinomialRat k` is monic. -/
@[simp] theorem monic_trinomialRat {k : ℕ} (hk : 1 ≤ k) : (trinomialRat k).Monic :=
  monic_trinomialPoly hk

/-- For every `k`, `trinomialInt k` is nonzero. -/
@[simp] theorem trinomialInt_ne_zero (k : ℕ) : trinomialInt k ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by simp)

/-- For every `k`, `trinomialRat k` is nonzero. -/
@[simp] theorem trinomialRat_ne_zero (k : ℕ) : trinomialRat k ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by simp)

/-- Mapping `trinomialInt k` along `Int.castRingHom ℚ` yields `trinomialRat k`. -/
@[simp]
theorem map_trinomialInt_rat (k : ℕ) :
    (trinomialInt k).map (Int.castRingHom ℚ) = trinomialRat k := by
  rw [trinomialInt, trinomialRat, Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, map_ofNat]

/-- The constant coefficient of `trinomialInt k` is `1`. -/
@[simp] theorem coeff_trinomialInt_zero (k : ℕ) : (trinomialInt k).coeff 0 = 1 := by
  simp [trinomialInt, coeff_X]

/-- The constant coefficient of `trinomialRat k` is `1`. -/
@[simp] theorem coeff_trinomialRat_zero (k : ℕ) : (trinomialRat k).coeff 0 = 1 := by
  simp [trinomialRat, coeff_X]

/-- Evaluation formula for `trinomialInt k`. -/
@[simp] theorem eval_trinomialInt (k : ℕ) (x : ℤ) :
    (trinomialInt k).eval x = x ^ (2 * k + 1) + 2 * x + 1 := by simp [trinomialInt]

/-- Evaluation formula for `trinomialRat k`. -/
@[simp] theorem eval_trinomialRat (k : ℕ) (x : ℚ) :
    (trinomialRat k).eval x = x ^ (2 * k + 1) + 2 * x + 1 := by simp [trinomialRat]

private lemma adjoinRoot_trinomialRat_rel (k : ℕ) :
    let θ := AdjoinRoot.root (trinomialRat k)
    θ ^ (2 * k + 1) + 2 * θ + 1 = 0 := by
  intro θ
  have h0 : AdjoinRoot.mk (trinomialRat k) (X ^ (2 * k + 1) + C 2 * X + 1) = 0 :=
    AdjoinRoot.mk_self
  rw [map_add, map_add, map_pow, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one,
    map_ofNat (AdjoinRoot.of (trinomialRat k)) 2] at h0
  exact h0

end TrinomialFamily

section TrinomialIrreducibility

private lemma coeff_trinomialComplex (k j : ℕ) :
    ((trinomialInt k).map (Int.castRingHom ℂ)).coeff j =
      (if j = 2 * k + 1 then 1 else 0) + (if j = 1 then 2 else 0) +
        (if j = 0 then 1 else 0) := by
  have hmap : (trinomialInt k).map (Int.castRingHom ℂ) =
      X ^ (2 * k + 1) + C (2 : ℂ) * X ^ 1 + 1 := by
    rw [trinomialInt, Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, pow_one,
      map_ofNat]
  rw [hmap, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_one]

private lemma pellet_sum_trinomialComplex {k : ℕ} (hk : 2 ≤ k) (r : ℝ) :
    ∑ j ∈ (Finset.range (2 * k + 2)).erase 1,
      ‖((trinomialInt k).map (Int.castRingHom ℂ)).coeff j‖ * r ^ j = 1 + r ^ (2 * k + 1) := by
  set s := (Finset.range (2 * k + 2)).erase 1
  have h0 : 0 ∈ s := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have h2k1 : 2 * k + 1 ∈ s.erase 0 :=
    Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h2k1]
  have hrest : ∑ j ∈ (s.erase 0).erase (2 * k + 1),
      ‖((trinomialInt k).map (Int.castRingHom ℂ)).coeff j‖ * r ^ j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ 2 * k + 1 := (Finset.mem_erase.mp hj).1
    have hj2 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj3 : j ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
    simp [coeff_trinomialComplex k j, hj1, hj2, hj3]
  have hc0 : ‖((trinomialInt k).map (Int.castRingHom ℂ)).coeff 0‖ * r ^ 0 = 1 := by
    simp [coeff_trinomialComplex k 0]
  have hc2k1 : ‖((trinomialInt k).map (Int.castRingHom ℂ)).coeff (2 * k + 1)‖ * r ^ (2 * k + 1) =
      r ^ (2 * k + 1) := by
    simp [coeff_trinomialComplex k (2 * k + 1), show k ≠ 0 by omega]
  rw [hrest, hc0, hc2k1, add_zero]

private lemma pellet_dominant_trinomialComplex {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hdom : 1 + r ^ (2 * k + 1) < 2 * r) :
    ∑ j ∈ (Finset.range (2 * k + 2)).erase 1,
      ‖((trinomialInt k).map (Int.castRingHom ℂ)).coeff j‖ * r ^ j <
        ‖((trinomialInt k).map (Int.castRingHom ℂ)).coeff 1‖ * r ^ 1 := by
  have hc1 : ‖((trinomialInt k).map (Int.castRingHom ℂ)).coeff 1‖ * r ^ 1 = 2 * r := by
    have hcoeff : ((trinomialInt k).map (Int.castRingHom ℂ)).coeff 1 = 2 := by
      simp [coeff_trinomialComplex k 1, show k ≠ 0 by omega]
    rw [hcoeff]
    norm_num
  rw [pellet_sum_trinomialComplex hk r, hc1]
  exact hdom

private lemma eval_trinomialComplex_ne_zero_of_norm_eq_one (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ((trinomialInt k).map (Int.castRingHom ℂ)).eval z ≠ 0 := by
  intro heval
  have hnsq_z : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have heval_eq : z ^ (2 * k + 1) + 2 * z + 1 = 0 := by
    simpa [trinomialInt] using heval
  have h2z1 : 2 * z + 1 = -z ^ (2 * k + 1) :=
    eq_neg_of_add_eq_zero_right (by linear_combination heval_eq)
  have hnsq_2z1 : Complex.normSq (2 * z + 1) = 1 := by
    rw [h2z1, Complex.normSq_neg, map_pow, hnsq_z, one_pow]
  have hnsq_expand : Complex.normSq (2 * z + 1) = 4 * Complex.normSq z + 4 * z.re + 1 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.one_re, Complex.add_im, Complex.mul_im, Complex.one_im]
    ring
  have hre : z.re = -1 := by linarith
  have him_sq : z.im * z.im = 0 := by
    have h := hnsq_z
    rw [Complex.normSq_apply, hre] at h
    linarith
  have him : z.im = 0 := mul_self_eq_zero.mp him_sq
  have hz_eq : z = -1 := Complex.ext (by simpa using hre) (by simpa using him)
  rw [hz_eq, Odd.neg_one_pow ⟨k, rfl⟩] at heval_eq
  norm_num at heval_eq

private lemma card_roots_le_one_trinomialComplex {k : ℕ} (hk : 2 ≤ k) :
    (((trinomialInt k).map (Int.castRingHom ℂ)).roots.filter fun z ↦ ‖z‖ ≤ 1).card = 1 := by
  set P := (trinomialInt k).map (Int.castRingHom ℂ)
  have hdeg : ∀ j > 2 * k + 1, P.coeff j = 0 := fun j hj ↦ by
    rw [show P.coeff j = ((trinomialInt k).map (Int.castRingHom ℂ)).coeff j from rfl,
      coeff_trinomialComplex k j, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    norm_num
  have hdom_lt : ∑ j ∈ (Finset.range (2 * k + 2)).erase 1, ‖P.coeff j‖ * (3 / 4 : ℝ) ^ j <
      ‖P.coeff 1‖ * (3 / 4 : ℝ) ^ 1 := by
    refine pellet_dominant_trinomialComplex hk ?_
    have hpow : (3 / 4 : ℝ) ^ (2 * k + 1) ≤ (3 / 4 : ℝ) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hcard_lt : (P.roots.filter fun z ↦ ‖z‖ < 3 / 4).card = 1 :=
    card_roots_lt_eq_of_pellet hdeg (by omega) (by norm_num : (0 : ℝ) < 3 / 4) hdom_lt
  have hfilter : (P.roots.filter fun z ↦ ‖z‖ ≤ 1) = P.roots.filter fun z ↦ ‖z‖ < 3 / 4 := by
    refine Multiset.filter_congr fun z hz ↦ ⟨fun hle ↦ ?_, fun hlt ↦ by linarith⟩
    by_contra! hge
    have hpz : P.eval z = 0 := (mem_roots (ne_zero_of_pellet (by norm_num) hdom_lt)).mp hz
    rcases lt_or_eq_of_le hle with hlt1 | heq1
    · set r := ‖z‖
      have hpow : r ^ (2 * k + 1) ≤ r ^ 5 :=
        pow_le_pow_of_le_one (norm_nonneg z) hlt1.le (by omega)
      have h1 : 0 < 1 - r := sub_pos.mpr hlt1
      have h4 : (3 / 4 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
      have h3 : (3 / 4 : ℝ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      have h2 : (3 / 4 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
      have hpoly : 0 < (1 - r) * (r ^ 4 + r ^ 3 + r ^ 2 + r - 1) :=
        mul_pos h1 (by linarith)
      have hdom_r : 1 + r ^ (2 * k + 1) < 2 * r := by nlinarith
      exact eval_ne_zero_of_pellet hdeg (by omega)
        (pellet_dominant_trinomialComplex hk hdom_r) rfl hpz
    · exact eval_trinomialComplex_ne_zero_of_norm_eq_one k heq1 hpz
  rw [hfilter, hcard_lt]

private lemma false_of_monic_factor_no_small_roots {g : ℤ[X]} (hg : g.Monic)
    (hg_pos : 0 < g.natDegree) (hg0 : IsUnit (g.coeff 0))
    (hcard : ((g.map (Int.castRingHom ℂ)).roots.filter fun z ↦ ‖z‖ ≤ 1).card = 0) :
    False := by
  set G := g.map (Int.castRingHom ℂ)
  have hG : G.Monic := hg.map _
  have hG_roots_ne : G.roots ≠ 0 :=
    (IsAlgClosed.splits G).roots_ne_zero (by rw [hg.natDegree_map]; omega)
  have hgt : ∀ z ∈ G.roots, (1 : ℝ) < ‖z‖ := by
    intro z hz
    by_contra! hle
    have hmem : z ∈ G.roots.filter fun w ↦ ‖w‖ ≤ 1 := Multiset.mem_filter.mpr ⟨hz, hle⟩
    have hpos := Multiset.card_pos_iff_exists_mem.mpr ⟨z, hmem⟩
    omega
  have hprod_gt : (1 : ℝ) < (G.roots.map norm).prod := by
    simpa using Multiset.prod_map_lt_prod_map hG_roots_ne (fun _ ↦ (1 : ℝ)) norm
      (fun _ _ ↦ zero_lt_one) hgt
  have hconst := (IsAlgClosed.splits G).coeff_zero_eq_prod_roots_of_monic hG
  have hnorm : ‖(g.coeff 0 : ℂ)‖ = (G.roots.map norm).prod := by
    simpa [G, norm_mul, norm_pow, Multiset.norm_prod] using congrArg norm hconst
  rcases Int.isUnit_iff.mp hg0 with h | h <;> simp [h] at hnorm <;> linarith

/-- For `2 ≤ k`, `trinomialInt k = X ^ (2 * k + 1) + 2 * X + 1` is irreducible over `ℤ`. -/
theorem irreducible_trinomialInt {k : ℕ} (hk : 2 ≤ k) : Irreducible (trinomialInt k) := by
  set f := trinomialInt k
  have hf : f.Monic := monic_trinomialInt (by omega)
  have hf_deg : f.natDegree = 2 * k + 1 := natDegree_trinomialInt k
  have hf_ne1 : f ≠ 1 := ne_of_apply_ne natDegree (by simp [hf_deg])
  refine hf.irreducible_iff_natDegree.mpr ⟨hf_ne1, fun g h hg hh hmul ↦ ?_⟩
  by_contra! hdeg
  have hcard : ((f.map (Int.castRingHom ℂ)).roots.filter fun z ↦ ‖z‖ ≤ 1).card = 1 :=
    card_roots_le_one_trinomialComplex hk
  have hmul_C : f.map (Int.castRingHom ℂ) =
      g.map (Int.castRingHom ℂ) * h.map (Int.castRingHom ℂ) := by
    rw [← hmul, Polynomial.map_mul]
  have hne_C : f.map (Int.castRingHom ℂ) ≠ 0 := (hf.map _).ne_zero
  rw [hmul_C, roots_mul (hmul_C ▸ hne_C), Multiset.filter_add, Multiset.card_add] at hcard
  have hc0 : g.coeff 0 * h.coeff 0 = 1 := by
    rw [← mul_coeff_zero, hmul, coeff_trinomialInt_zero]
  have hg0 : IsUnit (g.coeff 0) := IsUnit.of_mul_eq_one _ hc0
  have hh0 : IsUnit (h.coeff 0) := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hc0)
  rcases (by omega :
      ((g.map (Int.castRingHom ℂ)).roots.filter fun z ↦ ‖z‖ ≤ 1).card = 0 ∨
      ((h.map (Int.castRingHom ℂ)).roots.filter fun z ↦ ‖z‖ ≤ 1).card = 0) with hg_c | hh_c
  · exact false_of_monic_factor_no_small_roots hg (Nat.pos_of_ne_zero hdeg.1) hg0 hg_c
  · exact false_of_monic_factor_no_small_roots hh (Nat.pos_of_ne_zero hdeg.2) hh0 hh_c

/-- For `2 ≤ k`, `trinomialRat k = X ^ (2 * k + 1) + 2 * X + 1` is irreducible over `ℚ`. -/
theorem irreducible_trinomialRat {k : ℕ} (hk : 2 ≤ k) : Irreducible (trinomialRat k) := by
  have hprim : (trinomialInt k).IsPrimitive := (monic_trinomialInt (by omega)).isPrimitive
  have hirr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
    (irreducible_trinomialInt hk)
  rwa [map_trinomialInt_rat] at hirr

end TrinomialIrreducibility

section TrinomialDiscriminant

private lemma norm_adjoinRoot_of {g : ℚ[X]} (hg : g.Monic) (q : ℚ) :
    Algebra.norm ℚ (AdjoinRoot.of g q) = q ^ g.natDegree := by
  rw [← AdjoinRoot.algebraMap_eq,
    Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' hg).basis,
    Fintype.card_fin, AdjoinRoot.powerBasis'_dim]

/-- Exact discriminant formula for `trinomialInt k` (`1 ≤ k`):
`disc(X ^ (2 * k + 1) + 2 * X + 1) =`
`(-1) ^ k * ((2 * k + 1) ^ (2 * k + 1) + 2 ^ (2 * k + 1) * (2 * k) ^ (2 * k))`. -/
theorem discr_trinomialInt {k : ℕ} (hk : 1 ≤ k) :
    (trinomialInt k).discr =
      (-1 : ℤ) ^ k * ((2 * k + 1 : ℤ) ^ (2 * k + 1) + 2 ^ (2 * k + 1) * (2 * k : ℤ) ^ (2 * k)) := by
  apply Int.cast_injective (α := ℚ)
  rw [← eq_intCast (Int.castRingHom ℚ), ← (monic_trinomialInt hk).discr_map,
    map_trinomialInt_rat]
  push_cast
  set f := trinomialRat k
  have hf : f.Monic := monic_trinomialRat hk
  set K := AdjoinRoot f
  set θ := AdjoinRoot.root f
  have hres : Algebra.norm ℚ (AdjoinRoot.mk f f.derivative) =
      (-1 : ℚ) ^ ((2 * k + 1) * (2 * k) / 2) * f.discr := by
    rw [AdjoinRoot.norm_mk_eq_resultant_of_natDegree_le hf (natDegree_derivative_le f),
      natDegree_trinomialRat]
    have hres_deriv := hf.resultant_deriv
    rw [natDegree_trinomialRat] at hres_deriv
    simpa [show 2 * k + 1 - 1 = 2 * k by omega] using hres_deriv
  have hdf : f.derivative = C (2 * (k : ℚ) + 1) * X ^ (2 * k) + C 2 := by
    simp only [f, trinomialRat, derivative_add, derivative_X_pow, derivative_C_mul,
      derivative_X, derivative_one, mul_one, add_zero]
    push_cast
    ring
  have hmk_df : AdjoinRoot.mk f f.derivative =
      AdjoinRoot.of f (2 * (k : ℚ) + 1) * θ ^ (2 * k) + AdjoinRoot.of f 2 := by
    rw [hdf, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; rfl
  have hθ_eq : θ ^ (2 * k + 1) = -AdjoinRoot.of f 2 * θ - 1 := by
    have hθ_rel : θ ^ (2 * k + 1) + 2 * θ + 1 = 0 := adjoinRoot_trinomialRat_rel k
    have h2_of : (2 : K) = AdjoinRoot.of f 2 := (map_ofNat (AdjoinRoot.of f) 2).symm
    rw [← h2_of]; linear_combination hθ_rel
  have h4k_ne : (4 * (k : ℚ)) ≠ 0 := by positivity
  have hmul_eq : θ * AdjoinRoot.mk f f.derivative =
      AdjoinRoot.of f (4 * (k : ℚ)) *
        (AdjoinRoot.of f (-(2 * (k : ℚ) + 1) / (4 * (k : ℚ))) - θ) := by
    calc
      θ * AdjoinRoot.mk f f.derivative
          = AdjoinRoot.of f (2 * (k : ℚ) + 1) * θ ^ (2 * k + 1) + θ * AdjoinRoot.of f 2 := by
              rw [hmk_df]; ring
      _ = AdjoinRoot.of f (2 * (k : ℚ) + 1) * (-AdjoinRoot.of f 2 * θ - 1) +
            θ * AdjoinRoot.of f 2 := by rw [hθ_eq]
      _ = AdjoinRoot.of f (-(2 * (k : ℚ) + 1)) - AdjoinRoot.of f (4 * (k : ℚ)) * θ := by
              simp only [map_neg, map_add, map_mul, map_ofNat, map_natCast, map_one]; ring
      _ = AdjoinRoot.of f ((4 * (k : ℚ)) * (-(2 * (k : ℚ) + 1) / (4 * (k : ℚ)))) -
            AdjoinRoot.of f (4 * (k : ℚ)) * θ := by rw [mul_div_cancel₀ _ h4k_ne]
      _ = AdjoinRoot.of f (4 * (k : ℚ)) *
            (AdjoinRoot.of f (-(2 * (k : ℚ) + 1) / (4 * (k : ℚ))) - θ) := by rw [map_mul, mul_sub]
  have hnorm_θ : Algebra.norm ℚ θ = -1 := by
    have hθ_sub : θ = AdjoinRoot.of f (-1) * (AdjoinRoot.of f 0 - θ) := by simp
    rw [hθ_sub, map_mul, norm_adjoinRoot_of hf, AdjoinRoot.norm_algebraMap_sub_root hf,
      natDegree_trinomialRat, eval_trinomialRat, Odd.neg_one_pow ⟨k, rfl⟩]
    norm_num
  have hnorm_eq := congrArg (Algebra.norm ℚ) hmul_eq
  rw [map_mul, map_mul, hnorm_θ, norm_adjoinRoot_of hf, AdjoinRoot.norm_algebraMap_sub_root hf,
    natDegree_trinomialRat, hres] at hnorm_eq
  set n : ℚ := 2 * (k : ℚ) + 1
  set m : ℚ := 4 * (k : ℚ)
  have heval_simp : m ^ (2 * k + 1) * f.eval (-n / m) =
      -(n ^ (2 * k + 1) + 2 ^ (2 * k + 1) * (2 * (k : ℚ)) ^ (2 * k)) := by
    rw [eval_trinomialRat]
    have h1 : m ^ (2 * k + 1) * (-n / m) ^ (2 * k + 1) = -(n ^ (2 * k + 1)) := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ h4k_ne), Odd.neg_pow ⟨k, rfl⟩]
    have h2 : m ^ (2 * k + 1) * (2 * (-n / m)) = -2 * n * m ^ (2 * k) := by
      rw [pow_succ]; field_simp [h4k_ne]
    have h3 : m ^ (2 * k + 1) * 1 = m * m ^ (2 * k) := by rw [pow_succ]; ring
    have hm_pow : 2 * m ^ (2 * k) = 2 ^ (2 * k + 1) * (2 * (k : ℚ)) ^ (2 * k) := by
      rw [show m = 2 * (2 * (k : ℚ)) by ring, mul_pow, pow_succ]; ring
    have hzero : (m - 2 * n + 2) * m ^ (2 * k) = 0 := by simp only [m, n]; ring
    linear_combination h1 + h2 + h3 - hm_pow + hzero
  have hdiv2 : (2 * k + 1) * (2 * k) / 2 = k * (2 * k + 1) := by
    rw [show (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) by ring,
      Nat.mul_div_right _ (by decide)]
  have hsign : (-1 : ℚ) ^ ((2 * k + 1) * (2 * k) / 2) = (-1 : ℚ) ^ k := by
    rw [hdiv2, mul_comm k (2 * k + 1), pow_mul, Odd.neg_one_pow ⟨k, rfl⟩]
  rw [hsign] at hnorm_eq
  have hneg_discr : (-1 : ℚ) ^ k * f.discr =
      n ^ (2 * k + 1) + 2 ^ (2 * k + 1) * (2 * (k : ℚ)) ^ (2 * k) := by linarith
  have hsign_sq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul k)]
  calc
    f.discr = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) * f.discr := by rw [hsign_sq, one_mul]
    _ = (-1 : ℚ) ^ k * ((-1 : ℚ) ^ k * f.discr) := by ring
    _ = (-1 : ℚ) ^ k * (n ^ (2 * k + 1) + 2 ^ (2 * k + 1) * (2 * (k : ℚ)) ^ (2 * k)) := by
      rw [hneg_discr]

/-- For every `1 ≤ k`, the discriminant of `trinomialInt k` is odd. -/
theorem odd_discr_trinomialInt {k : ℕ} (hk : 1 ≤ k) : Odd (trinomialInt k).discr := by
  rw [discr_trinomialInt hk]
  have h1 : Odd ((-1 : ℤ) ^ k) := (by decide : Odd (-1 : ℤ)).pow
  have h2 : Odd ((2 * k + 1 : ℤ) ^ (2 * k + 1)) := Odd.pow ⟨k, by ring⟩
  have h3 : Even (2 ^ (2 * k + 1) * (2 * k : ℤ) ^ (2 * k)) := by
    rw [pow_succ']
    exact (even_two.mul_right _).mul_right _
  exact h1.mul (h2.add_even h3)

end TrinomialDiscriminant

section RingOfIntegersDenominator

private lemma exists_modByMonic_trinomialInt_eq {R : Type*} [CommRing R] (k : ℕ) (hk : 1 ≤ k)
    (x : R) (hx : aeval x (trinomialInt k) = 0) (G : ℤ[X]) :
    ∃ P : ℤ[X], P.natDegree < 2 * k + 1 ∧ aeval x P = aeval x G := by
  have hfInt : (trinomialInt k).Monic := monic_trinomialInt hk
  refine ⟨G %ₘ trinomialInt k,
    by simpa using natDegree_modByMonic_lt G hfInt (ne_of_apply_ne natDegree (by simp)), ?_⟩
  have hG_eq : G = G %ₘ trinomialInt k + trinomialInt k * (G /ₘ trinomialInt k) :=
    (modByMonic_add_div G (trinomialInt k)).symm
  conv_rhs => rw [hG_eq, map_add, map_mul, hx, zero_mul, add_zero]

private lemma exists_odd_denom_field {F : Type*} [Field F] [NumberField F]
    {k : ℕ} (hk : 2 ≤ k) (α : F) (hα : α ^ (2 * k + 1) + 2 * α + 1 = 0)
    (htop : Algebra.adjoin ℚ ({α} : Set F) = ⊤) :
    ∃ m : ℕ, 0 < m ∧ Odd m ∧
      ∀ y : F, IsIntegral ℤ y → ∃ a : Fin (2 * k + 1) → ℤ,
        ((m : ℤ) : F) * y = ∑ i : Fin (2 * k + 1), (a i : F) * α ^ (i : ℕ) := by
  have hα_aeval : aeval α (trinomialInt k) = 0 := by
    rw [trinomialInt, map_add, map_add, map_pow, map_mul, aeval_X, aeval_C, map_one,
      eq_intCast, Int.cast_ofNat]
    exact hα
  let α_int : 𝓞 F := ⟨α, ⟨trinomialInt k, monic_trinomialInt (by omega), by rwa [← aeval_def]⟩⟩
  have hmin_rat : minpoly ℚ α = trinomialRat k := by
    refine (minpoly.eq_of_irreducible_of_monic (irreducible_trinomialRat hk) ?_
      (monic_trinomialRat (by omega))).symm
    rw [trinomialRat, map_add, map_add, map_pow, map_mul, aeval_X, aeval_C, map_one,
      eq_ratCast, Rat.cast_ofNat]
    exact hα
  have hmin_int : minpoly ℤ α_int = trinomialInt k := by
    refine Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ) ?_
    rw [← NumberField.RingOfIntegers.minpoly_rat_coe]
    change minpoly ℚ α = (trinomialInt k).map (algebraMap ℤ ℚ)
    rw [hmin_rat, show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, map_trinomialInt_rat]
  obtain ⟨m, hm_pos, hm_odd, hm_spec⟩ : ∃ m : ℕ, 0 < m ∧ Odd m ∧
      ∀ y : F, IsIntegral ℤ y → ∃ G : ℤ[X], aeval α G = ((m : ℤ) : F) * y := by
    let α_ipe : TauCeti.NumberField.IntegralPrimitiveElement F := ⟨α_int, htop⟩
    have hndvd2 : ¬ (2 : ℤ) ∣ (minpoly ℤ α_ipe.1).discr := by
      change ¬ (2 : ℤ) ∣ (minpoly ℤ α_int).discr
      rw [hmin_int, ← even_iff_two_dvd, Int.not_even_iff_odd]
      exact odd_discr_trinomialInt (by omega)
    have hndvd_idx : ¬ 2 ∣ α_ipe.index := α_ipe.not_dvd_index_of_not_dvd_discr_minpoly hndvd2
    refine ⟨α_ipe.index, α_ipe.index_pos,
      Nat.not_even_iff_odd.mp (fun hev ↦ hndvd_idx (even_iff_two_dvd.mp hev)), fun y hy ↦ ?_⟩
    let y_int : 𝓞 F := ⟨y, hy⟩
    have hord : addOrderOf (α_ipe.adjoin.toSubmodule.mkQ y_int) ∣ α_ipe.index := by
      rw [α_ipe.index_def]; exact addOrderOf_dvd_natCard _
    obtain ⟨G, hG⟩ := (α_ipe.mem_adjoin_iff _).mp
      ((α_ipe.nsmul_mkQ_eq_zero_iff α_ipe.index y_int).mp
        (addOrderOf_dvd_iff_nsmul_eq_zero.mp hord))
    have hcoe := congrArg (algebraMap (𝓞 F) F) hG
    rw [show algebraMap (𝓞 F) F (aeval α_ipe.1 G) = aeval α G from by
      change (IsScalarTower.toAlgHom ℤ (𝓞 F) F) (aeval α_int G) = aeval α G
      rw [← Polynomial.aeval_algHom_apply]; rfl,
      show algebraMap (𝓞 F) F ((α_ipe.index : 𝓞 F) * y_int) =
        ((α_ipe.index : ℤ) : F) * y from by
        rw [map_mul, map_natCast, Int.cast_natCast]; rfl] at hcoe
    exact ⟨G, hcoe⟩
  refine ⟨m, hm_pos, hm_odd, fun y hy ↦ ?_⟩
  obtain ⟨G, hG⟩ := hm_spec y hy
  obtain ⟨P, hP_deg, hP_aeval⟩ := exists_modByMonic_trinomialInt_eq k (by omega) α hα_aeval G
  refine ⟨fun i ↦ P.coeff i, ?_⟩
  rw [← hG, ← hP_aeval]
  conv_lhs =>
    rw [as_sum_range' P (2 * k + 1) hP_deg,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ monomial i (P.coeff i)) (2 * k + 1)]
  simp only [← C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]

private lemma exists_odd_denom_of_ringEquiv {K F : Type*} [CommRing K] [Field F]
    [hnfF : NumberField F] {k : ℕ} (hk : 2 ≤ k) (e : K ≃+* F) (θ : K)
    (hθ : e θ ^ (2 * k + 1) + 2 * e θ + 1 = 0)
    (htop : Algebra.adjoin ℚ ({e θ} : Set F) = ⊤) :
    ∃ m : ℕ, 0 < m ∧ Odd m ∧
      ∀ x : K, IsIntegral ℤ x → ∃ a : Fin (2 * k + 1) → ℤ,
        ((m : ℤ) : K) * x = ∑ i : Fin (2 * k + 1), (a i : K) * θ ^ (i : ℕ) := by
  obtain ⟨m, hm_pos, hm_odd, hm_spec⟩ := exists_odd_denom_field hk (e θ) hθ htop
  refine ⟨m, hm_pos, hm_odd, fun x ⟨p, hp_monic, hp_eval⟩ ↦ ?_⟩
  have hcomp : e.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ F := by ext n; simp
  obtain ⟨a, ha⟩ := hm_spec (e x) ⟨p, hp_monic, by
    rw [← hcomp]; change p.eval₂ (e.toRingHom.comp (algebraMap ℤ K)) (e.toRingHom x) = 0
    rw [← Polynomial.hom_eval₂, hp_eval, map_zero]⟩
  refine ⟨a, e.injective ?_⟩
  rw [map_mul, map_intCast, map_sum]; simp_rw [map_mul, map_pow, map_intCast]; exact ha

/-- For `2 ≤ k`, let `K = AdjoinRoot (trinomialRat k)` and `θ = AdjoinRoot.root (trinomialRat k)`.
There exists a positive odd integer `m` such that every algebraic integer `x : K` satisfies
`m * x = ∑ i : Fin (2 * k + 1), a i * θ ^ i` for some integers `a : Fin (2 * k + 1) → ℤ`. -/
theorem exists_odd_denom_isIntegral_adjoinRoot {k : ℕ} (hk : 2 ≤ k) :
    let K := AdjoinRoot (trinomialRat k)
    let θ := AdjoinRoot.root (trinomialRat k)
    ∃ m : ℕ, 0 < m ∧ Odd m ∧
      ∀ x : K, IsIntegral ℤ x → ∃ a : Fin (2 * k + 1) → ℤ,
        ((m : ℤ) : K) * x = ∑ i : Fin (2 * k + 1), (a i : K) * θ ^ (i : ℕ) := by
  intro K θ
  set L := (trinomialRat k).SplittingField
  let hnfL : NumberField L :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L).injective,
      to_finiteDimensional := IsSplittingField.finiteDimensional L (trinomialRat k) }
  have hfL_pos : 0 < ((trinomialRat k).map (algebraMap ℚ L)).roots.card := by
    rw [← (IsSplittingField.splits L (trinomialRat k)).natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap ℚ L).injective, natDegree_trinomialRat]
    omega
  obtain ⟨r, hr_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hfL_pos
  have hr_eval : aeval r (trinomialRat k) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact (mem_roots (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective |>.mpr
      (trinomialRat_ne_zero k))).mp hr_mem
  set F := IntermediateField.adjoin ℚ ({r} : Set L)
  let r₀ : F := ⟨r, IntermediateField.subset_adjoin ℚ {r} (Set.mem_singleton r)⟩
  have hr₀_eval₂ : (trinomialRat k).eval₂ (algebraMap ℚ F) r₀ = 0 := by
    rw [← aeval_def]; apply Subtype.ext; change F.val (aeval r₀ (trinomialRat k)) = 0
    rw [← Polynomial.aeval_algHom_apply F.val r₀ (trinomialRat k)]; exact hr_eval
  let φ : K →ₐ[ℚ] F :=
    AdjoinRoot.liftAlgHom (trinomialRat k) (Algebra.algHom ℚ ℚ F) r₀ hr₀_eval₂
  have hmin_r : minpoly ℚ r = trinomialRat k :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_trinomialRat hk) hr_eval
      (monic_trinomialRat (by omega))).symm
  let pbF := IntermediateField.adjoin.powerBasis (IsAlgebraic.of_finite ℚ r).isIntegral
  have hgenF : (pbF.gen : L) = r := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.coe_gen]
  let ψ : F →ₐ[ℚ] K := pbF.lift θ (by
    rw [IntermediateField.minpoly_eq, hgenF, hmin_r, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  have hφθ : φ θ = r₀ :=
    AdjoinRoot.liftAlgHom_root (trinomialRat k) (Algebra.algHom ℚ ℚ F) r₀ hr₀_eval₂
  have hψr₀ : ψ r₀ = θ := pbF.lift_gen _ _
  have hpb_eq : pbF.gen = r₀ := Subtype.ext hgenF
  let e : K ≃+* F :=
    { toFun := φ, invFun := ψ,
      left_inv := DFunLike.congr_fun (by
        apply AdjoinRoot.algHom_ext; rw [AlgHom.comp_apply, AlgHom.id_apply]
        change ψ (φ θ) = θ; rw [hφθ, hψr₀] : ψ.comp φ = AlgHom.id ℚ K),
      right_inv := DFunLike.congr_fun (by
        apply pbF.algHom_ext; rw [AlgHom.comp_apply, AlgHom.id_apply, hpb_eq, hψr₀, hφθ] :
          φ.comp ψ = AlgHom.id ℚ F),
      map_mul' := φ.map_mul, map_add' := φ.map_add }
  exact exists_odd_denom_of_ringEquiv
    (hnfF := { to_charZero := inferInstance, to_finiteDimensional := inferInstance })
    hk e θ (by
      rw [← map_pow, ← map_ofNat e 2, ← map_mul, ← map_one e, ← map_add, ← map_add,
        adjoinRoot_trinomialRat_rel k, map_zero])
    (by rw [show e θ = r₀ from hφθ, ← hpb_eq]; exact pbF.adjoin_gen_eq_top)

/-- For `2 ≤ k` and any root `θ` of `trinomialRat k` in a characteristic-zero field `L`, there
exists a positive odd integer `m` such that every element `x` of the ring of integers `𝓞 ℚ⟮θ⟯` of
the stem field `ℚ⟮θ⟯` satisfies `m * x = ∑ i : Fin (2 * k + 1), a i * θ ^ i` for some `a i : ℤ`. -/
theorem exists_odd_denom_ringOfIntegers_adjoin {L : Type*} [Field L] [CharZero L] {k : ℕ}
    (hk : 2 ≤ k) {θ : L} (hθ : aeval θ (trinomialRat k) = 0) :
    ∃ m : ℕ, 0 < m ∧ Odd m ∧ ∀ x : 𝓞 ℚ⟮θ⟯, ∃ a : Fin (2 * k + 1) → ℤ,
      (m : L) * ((x : ℚ⟮θ⟯) : L) = ∑ i : Fin (2 * k + 1), (a i : L) * θ ^ (i : ℕ) := by
  have hθ_int : IsIntegral ℚ θ :=
    ⟨trinomialRat k, monic_trinomialRat (by omega), by rwa [← aeval_def]⟩
  let pb := IntermediateField.adjoin.powerBasis hθ_int
  have hgen : (pb.gen : L) = θ := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.coe_gen]
  have hmin : minpoly ℚ θ = trinomialRat k :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_trinomialRat hk) hθ
      (monic_trinomialRat (by omega))).symm
  let ψ : ℚ⟮θ⟯ →ₐ[ℚ] AdjoinRoot (trinomialRat k) := pb.lift (AdjoinRoot.root (trinomialRat k))
    (by rw [IntermediateField.minpoly_eq, hgen, hmin, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  let φ : AdjoinRoot (trinomialRat k) →ₐ[ℚ] L := AdjoinRoot.liftAlgHom (trinomialRat k)
    (Algebra.algHom ℚ ℚ L) θ (by change eval₂ (algebraMap ℚ L) θ _ = 0; rwa [← aeval_def])
  have hφ_root : φ (AdjoinRoot.root (trinomialRat k)) = θ := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hφψ : φ.comp ψ = (ℚ⟮θ⟯).val := pb.algHom_ext (by
    rw [AlgHom.comp_apply, pb.lift_gen, hφ_root, IntermediateField.coe_val, hgen])
  obtain ⟨m, hm_pos, hm_odd, hm_spec⟩ := exists_odd_denom_isIntegral_adjoinRoot hk
  refine ⟨m, hm_pos, hm_odd, fun x ↦ ?_⟩
  rcases x.2 with ⟨p, hp_monic, hp_eval⟩
  have hψ_int : IsIntegral ℤ (ψ x.1) := ⟨p, hp_monic, by
    have hc : ψ.toRingHom.comp (algebraMap ℤ ℚ⟮θ⟯) = algebraMap ℤ _ := by ext; simp
    change p.eval₂ (algebraMap ℤ _) (ψ.toRingHom x.1) = 0
    rw [← hc, ← Polynomial.hom_eval₂, hp_eval, map_zero]⟩
  obtain ⟨a, ha⟩ := hm_spec (ψ x.1) hψ_int
  have hx : φ (ψ x.1) = ((x : ℚ⟮θ⟯) : L) := DFunLike.congr_fun hφψ x.1
  exact ⟨a, by simpa [map_mul, map_sum, map_pow, hx, hφ_root] using congrArg φ ha⟩

/-- Counterexample showing that the splitting field of `trinomialRat 2 = X ^ 5 + 2 * X + 1` does
not admit a uniform odd-denominator power-basis representation over any root `θ`. -/
theorem cor_algint_splittingField_counterexample :
    let L := (trinomialRat 2).SplittingField
    ∀ θ : L, aeval θ (trinomialRat 2) = 0 →
      ∃ η : 𝓞 L, ∀ (a : Fin 5 → ℤ) (m : ℤ),
        m ≠ 0 → (m : L) * (η : L) ≠ ∑ i : Fin 5, (a i : L) * θ ^ (i : ℕ) := by
  intro L θ hθ
  by_contra! h
  set f := trinomialRat 2
  have hf_irr : Irreducible f := irreducible_trinomialRat (by decide)
  have hf_monic : f.Monic := monic_trinomialRat (by decide)
  have hchar : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  set K₀ := IntermediateField.adjoin ℚ ({θ} : Set L)
  have hmem_K₀ : ∀ r : L, aeval r f = 0 → r ∈ K₀ := by
    intro r hr
    have hr_int : IsIntegral ℤ r := by
      refine ⟨trinomialInt 2, monic_trinomialInt (by decide), ?_⟩
      have hmap : (trinomialInt 2).map (algebraMap ℤ ℚ) = f := by
        rw [show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, map_trinomialInt_rat]
      change aeval r (trinomialInt 2) = 0
      rwa [← aeval_map_algebraMap ℚ, hmap]
    obtain ⟨a, m, hm0, hm_eq⟩ := h ⟨r, hr_int⟩
    have hmL : (m : L) ≠ 0 := Int.cast_ne_zero.mpr hm0
    have hsum_mem : (∑ i : Fin 5, (a i : L) * θ ^ (i : ℕ)) ∈ K₀ :=
      K₀.sum_mem fun i _ ↦ K₀.mul_mem (by simp)
        (pow_mem (IntermediateField.subset_adjoin ℚ {θ} (Set.mem_singleton θ)) _)
    have hinv_mem : (m : L)⁻¹ ∈ K₀ := by
      rw [show (m : L)⁻¹ = algebraMap ℚ L (m : ℚ)⁻¹ by simp]
      exact K₀.algebraMap_mem _
    have hr_eq : r = (m : L)⁻¹ * ∑ i : Fin 5, (a i : L) * θ ^ (i : ℕ) := by
      rw [← hm_eq]; change r = (m : L)⁻¹ * ((m : L) * r); rw [inv_mul_cancel_left₀ hmL]
    rw [hr_eq]
    exact K₀.mul_mem hinv_mem hsum_mem
  have hsplits_K₀ : Splits (f.map (algebraMap ℚ K₀)) := by
    have htop : (⊤ : Subalgebra K₀ L) = ⊥ := by
      rw [eq_bot_iff, ← IsSplittingField.adjoin_rootSet L (f.map (algebraMap ℚ K₀)),
        Algebra.adjoin_le_iff]
      intro r hr
      have hr_eval : aeval r f = 0 := by
        have h1 := (mem_rootSet.mp hr).2; rwa [aeval_map_algebraMap] at h1
      exact Algebra.mem_bot.mpr ⟨⟨r, hmem_K₀ r hr_eval⟩, rfl⟩
    exact (IsSplittingField.splits_iff (L := L) (f.map (algebraMap ℚ K₀))).mpr htop
  let g : ℝ → ℝ := fun x ↦ (f.map (algebraMap ℚ ℝ)).eval x
  have hg_cont : Continuous g := (f.map (algebraMap ℚ ℝ)).continuous
  have hg_neg : g (-1) = -2 := by
    simp only [g, f, trinomialRat, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_one, eq_ratCast, Rat.cast_ofNat,
      eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    norm_num
  have hg_pos : g 0 = 1 := by simp [g, f, trinomialRat]
  have hmem_Icc : (0 : ℝ) ∈ Set.Icc (g (-1)) (g 0) := by
    rw [hg_neg, hg_pos]; exact ⟨by norm_num, by norm_num⟩
  obtain ⟨r₀, _, hr₀⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
    hg_cont.continuousOn hmem_Icc
  have hr₀_aeval : aeval r₀ f = 0 := by rwa [aeval_def, ← eval_map]
  have hmin_θ : minpoly ℚ θ = f := (minpoly.eq_of_irreducible_of_monic hf_irr hθ hf_monic).symm
  let pb := IntermediateField.adjoin.powerBasis (IsAlgebraic.of_finite ℚ θ).isIntegral
  have hgen : (pb.gen : L) = θ := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.coe_gen]
  let φ : K₀ →ₐ[ℚ] ℝ := pb.lift r₀ (by
    rw [IntermediateField.minpoly_eq, hgen, hmin_θ]; exact hr₀_aeval)
  have hmap_eq : (f.map (algebraMap ℚ K₀)).map φ.toRingHom = f.map (algebraMap ℚ ℝ) := by
    rw [Polynomial.map_map]; congr 1; ext q; simp
  have hsplits_R : Splits (f.map (algebraMap ℚ ℝ)) := hmap_eq ▸ hsplits_K₀.map φ.toRingHom
  set F : ℝ[X] := f.map (algebraMap ℚ ℝ)
  have hF_monic : F.Monic := hf_monic.map _
  have hF_deg : F.natDegree = 5 := by rw [hf_monic.natDegree_map, natDegree_trinomialRat]
  have hroots_card : F.roots.card = 5 := by rw [← hsplits_R.natDegree_eq_card_roots, hF_deg]
  let l : List ℝ := F.roots.toList
  have hl_len : l.length = 5 := by simp [l, hroots_card]
  let r : Fin 5 → ℝ := fun i ↦ l.get (finCongr hl_len.symm i)
  have hF_prod : F = ∏ i : Fin 5, (X - C (r i)) := by
    have h1 := hsplits_R.eq_prod_roots; rw [hF_monic.leadingCoeff, C_1, one_mul] at h1
    refine h1.trans ?_
    conv_lhs => rw [← Multiset.coe_toList F.roots]
    rw [Multiset.map_coe, Multiset.prod_coe, ← List.ofFn_get (l.map fun a ↦ X - C a),
      List.prod_ofFn]
    exact Fintype.prod_equiv (finCongr (by simp [hl_len])) _ _ fun i ↦ by simp [r]
  have hF_trinom : F = X ^ 5 + C 2 * X + 1 := by simp [F, f, trinomialRat]
  have hF_eq : X ^ 5 + C 2 * X + 1 =
      X ^ 5 - C (r 0 + r 1 + r 2 + r 3 + r 4) * X ^ 4 +
        C (r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 0 * r 4 + r 1 * r 2 +
          r 1 * r 3 + r 1 * r 4 + r 2 * r 3 + r 2 * r 4 + r 3 * r 4) * X ^ 3 -
        C (r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 1 * r 4 + r 0 * r 2 * r 3 +
          r 0 * r 2 * r 4 + r 0 * r 3 * r 4 + r 1 * r 2 * r 3 + r 1 * r 2 * r 4 +
          r 1 * r 3 * r 4 + r 2 * r 3 * r 4) * X ^ 2 +
        C (r 0 * r 1 * r 2 * r 3 + r 0 * r 1 * r 2 * r 4 + r 0 * r 1 * r 3 * r 4 +
          r 0 * r 2 * r 3 * r 4 + r 1 * r 2 * r 3 * r 4) * X -
        C (r 0 * r 1 * r 2 * r 3 * r 4) := by
    rw [← hF_trinom, hF_prod, Fin.prod_univ_five]; simp only [map_add, map_mul]; ring
  have hc4 := congrArg (fun p : ℝ[X] ↦ p.coeff 4) hF_eq
  have hc3 := congrArg (fun p : ℝ[X] ↦ p.coeff 3) hF_eq
  have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hF_eq
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow,
    show (C (2 : ℝ) * X) = C 2 * X ^ 1 by simp, coeff_one, coeff_C] at hc4 hc3 hc0
  norm_num at hc4 hc3 hc0
  have hsum_sq : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 = 0 := by
    linear_combination (r 0 + r 1 + r 2 + r 3 + r 4) * hc4 + 2 * hc3
  have hr0_zero : r 0 = 0 := by
    nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2), sq_nonneg (r 3), sq_nonneg (r 4)]
  rw [hr0_zero] at hc0; norm_num at hc0

end RingOfIntegersDenominator

section WeakSuperirreducibility

private lemma adjoinRoot_trinomialRat_pow_add (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    let θ := AdjoinRoot.root (trinomialRat k)
    θ ^ (2 * k + m) = -2 * θ ^ m - θ ^ (m - 1) := by
  intro θ
  have h0 : θ ^ (2 * k + 1) + 2 * θ + 1 = 0 := adjoinRoot_trinomialRat_rel k
  have hexp : 2 * k + m = (2 * k + 1) + (m - 1) := by omega
  have hθ1 : θ ^ (2 * k + 1) = -2 * θ - 1 := by linear_combination h0
  have hm1 : (m - 1) + 1 = m := by omega
  rw [hexp, pow_add, hθ1]
  calc
    (-2 * θ - 1) * θ ^ (m - 1) = -2 * (θ ^ (m - 1) * θ) - θ ^ (m - 1) := by ring
    _ = -2 * θ ^ m - θ ^ (m - 1) := by rw [← pow_succ, hm1]

private lemma adjoinRoot_trinomialRat_linear_indep {k : ℕ} (hk : 1 ≤ k)
    (c : Fin (2 * k + 1) → ℤ) :
    (∑ i : Fin (2 * k + 1),
      (c i : AdjoinRoot (trinomialRat k)) * (AdjoinRoot.root (trinomialRat k)) ^ (i : ℕ)) = 0 →
      ∀ i, c i = 0 := by
  intro hsum i
  set f := trinomialRat k
  have hf : f.Monic := monic_trinomialRat hk
  let b := (AdjoinRoot.powerBasis' hf).basis.reindex (finCongr (natDegree_trinomialRat k))
  have hb_eq : ∀ j : Fin (2 * k + 1), b j = AdjoinRoot.root f ^ (j : ℕ) := fun j ↦ by
    rw [Module.Basis.reindex_apply, (AdjoinRoot.powerBasis' hf).basis_eq_pow]
    change AdjoinRoot.root f ^ ((finCongr (natDegree_trinomialRat k)).symm j : ℕ) =
      AdjoinRoot.root f ^ (j : ℕ)
    simp
  have hsum_smul : ∑ j : Fin (2 * k + 1), (c j : ℚ) • b j = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hsum
    rw [hb_eq j, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    simp
  exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum_smul i)

private def quadSum (k : ℕ) (A : Fin (2 * k + 1) → ℤ) (s : ℕ) : ℤ :=
  ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
    if (i : ℕ) + (j : ℕ) = s then A i * A j else 0

private def reducedSqCoeff (k : ℕ) (A : Fin (2 * k + 1) → ℤ) (r : ℕ) : ℤ :=
  quadSum k A r - (if 1 ≤ r then 2 * quadSum k A (2 * k + r) else 0) -
    (if r < 2 * k then quadSum k A (2 * k + r + 1) else 0)

private lemma sum_ite_eq_self {n : ℕ} (i : Fin n) (a : ℤ) :
    (∑ j : Fin n, if i = j then a else 0) = a := by
  have h : (∑ j : Fin n, if i = j then a else 0) = ∑ j : Fin n, if j = i then a else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [eq_comm]
  rw [h, Finset.sum_ite_eq' Finset.univ i (fun _ ↦ a)]
  exact ite_eq_left_iff.mpr fun hm ↦ absurd (Finset.mem_univ i) hm

private lemma quadSum_eq_diag_add_two_offDiag (k : ℕ) (A : Fin (2 * k + 1) → ℤ) (s : ℕ) :
    quadSum k A s = (∑ i : Fin (2 * k + 1), if 2 * (i : ℕ) = s then A i ^ 2 else 0) +
      2 * ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        if i < j then (if (i : ℕ) + (j : ℕ) = s then A i * A j else 0) else 0 := by
  unfold quadSum
  have hsplit : ∀ i j : Fin (2 * k + 1),
      (if (i : ℕ) + (j : ℕ) = s then A i * A j else 0) =
        (if i = j then (if 2 * (i : ℕ) = s then A i ^ 2 else 0) else 0) +
        (if i < j then (if (i : ℕ) + (j : ℕ) = s then A i * A j else 0) else 0) +
        (if j < i then (if (j : ℕ) + (i : ℕ) = s then A j * A i else 0) else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.ne, hij, not_lt.mpr hij.le]
    · simp [two_mul, sq]
    · have hji_ne : i ≠ j := hij.ne'
      have hnot_ij : ¬ i < j := not_lt.mpr hij.le
      simp only [hji_ne, ↓reduceIte, hnot_ij, hij, zero_add, add_zero]
      rw [add_comm (j : ℕ) (i : ℕ), mul_comm (A j) (A i)]
  have hsum_split : (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
      if (i : ℕ) + (j : ℕ) = s then A i * A j else 0) =
      (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        if i = j then (if 2 * (i : ℕ) = s then A i ^ 2 else 0) else 0) +
      (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        if i < j then (if (i : ℕ) + (j : ℕ) = s then A i * A j else 0) else 0) +
      (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        if j < i then (if (j : ℕ) + (i : ℕ) = s then A j * A i else 0) else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
  rw [hsum_split]
  have hdiag : (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
      if i = j then (if 2 * (i : ℕ) = s then A i ^ 2 else 0) else 0) =
      ∑ i : Fin (2 * k + 1), if 2 * (i : ℕ) = s then A i ^ 2 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ sum_ite_eq_self i _
  have hoff : (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
      if j < i then (if (j : ℕ) + (i : ℕ) = s then A j * A i else 0) else 0) =
      ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        if i < j then (if (i : ℕ) + (j : ℕ) = s then A i * A j else 0) else 0 :=
    Finset.sum_comm
  rw [hdiag, hoff]
  ring

private lemma two_dvd_quadSum_odd (k : ℕ) (A : Fin (2 * k + 1) → ℤ) (m : ℕ) :
    (2 : ℤ) ∣ quadSum k A (2 * m + 1) := by
  rw [quadSum_eq_diag_add_two_offDiag]
  have hdiag : (∑ i : Fin (2 * k + 1), if 2 * (i : ℕ) = 2 * m + 1 then A i ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [show 2 * (i : ℕ) ≠ 2 * m + 1 by omega]
  rw [hdiag, zero_add]
  exact dvd_mul_right _ _

private lemma quadSum_two_mul (k : ℕ) (A : Fin (2 * k + 1) → ℤ) {m : ℕ} (hm : m < 2 * k + 1) :
    ∃ off : ℤ, quadSum k A (2 * m) = A ⟨m, hm⟩ ^ 2 + 2 * off := by
  refine ⟨∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
    if i < j then (if (i : ℕ) + (j : ℕ) = 2 * m then A i * A j else 0) else 0, ?_⟩
  rw [quadSum_eq_diag_add_two_offDiag]
  congr 1
  have hdiag : ∀ i : Fin (2 * k + 1),
      (if 2 * (i : ℕ) = 2 * m then A i ^ 2 else 0) =
        if (⟨m, hm⟩ : Fin (2 * k + 1)) = i then A ⟨m, hm⟩ ^ 2 else 0 := fun i ↦ by
    by_cases hi : (⟨m, hm⟩ : Fin (2 * k + 1)) = i
    · subst hi
      simp
    · have hval : m ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h)
      simp [hi, show 2 * (i : ℕ) ≠ 2 * m by omega]
  simp_rw [hdiag]
  exact sum_ite_eq_self ⟨m, hm⟩ _

private lemma sq_sum_eq_reducedSqCoeff {k : ℕ} (A : Fin (2 * k + 1) → ℤ) :
    let θ := AdjoinRoot.root (trinomialRat k)
    (∑ i : Fin (2 * k + 1), (A i : AdjoinRoot (trinomialRat k)) * θ ^ (i : ℕ)) ^ 2 =
      ∑ r : Fin (2 * k + 1),
        (reducedSqCoeff k A r : AdjoinRoot (trinomialRat k)) * θ ^ (r : ℕ) := by
  dsimp only
  set K := AdjoinRoot (trinomialRat k)
  set θ := AdjoinRoot.root (trinomialRat k)
  have hsq : (∑ i : Fin (2 * k + 1), (A i : K) * θ ^ (i : ℕ)) ^ 2 =
      ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
        ((A i * A j : ℤ) : K) * θ ^ ((i : ℕ) + (j : ℕ)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Int.cast_mul, pow_add]
    ring
  have hrange : (∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
      ((A i * A j : ℤ) : K) * θ ^ ((i : ℕ) + (j : ℕ))) =
      ∑ s ∈ Finset.range (4 * k + 1), (quadSum k A s : K) * θ ^ s := by
    simp_rw [quadSum, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.range (4 * k + 1))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.range (4 * k + 1))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : (i : ℕ) + (j : ℕ) ∈ Finset.range (4 * k + 1) :=
      Finset.mem_range.mpr (by omega)
    have hite : ∀ s : ℕ, ((if (i : ℕ) + (j : ℕ) = s then A i * A j else 0 : ℤ) : K) * θ ^ s =
        if (i : ℕ) + (j : ℕ) = s then ((A i * A j : ℤ) : K) * θ ^ s else 0 := fun s ↦ by
      split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_ite_eq (Finset.range (4 * k + 1)) ((i : ℕ) + (j : ℕ))
      (fun s ↦ ((A i * A j : ℤ) : K) * θ ^ s)]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hlt h).symm
  have hsplit_range : (∑ s ∈ Finset.range (4 * k + 1), (quadSum k A s : K) * θ ^ s) =
      (∑ r ∈ Finset.range (2 * k + 1), (quadSum k A r : K) * θ ^ r) +
      (∑ m ∈ Finset.range (2 * k), (-2 * quadSum k A (2 * k + (m + 1)) : K) * θ ^ (m + 1)) +
      (∑ m ∈ Finset.range (2 * k), (-quadSum k A (2 * k + m + 1) : K) * θ ^ m) := by
    rw [show 4 * k + 1 = (2 * k + 1) + 2 * k by omega, Finset.sum_range_add]
    have htail : (∑ m ∈ Finset.range (2 * k),
        (quadSum k A (2 * k + 1 + m) : K) * θ ^ (2 * k + 1 + m)) =
        (∑ m ∈ Finset.range (2 * k), (-2 * quadSum k A (2 * k + (m + 1)) : K) * θ ^ (m + 1)) +
        (∑ m ∈ Finset.range (2 * k), (-quadSum k A (2 * k + m + 1) : K) * θ ^ m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hexp : 2 * k + 1 + m = 2 * k + (m + 1) := by omega
      rw [hexp, adjoinRoot_trinomialRat_pow_add k (Nat.succ_pos m)]
      change (quadSum k A (2 * k + (m + 1)) : K) * (-2 * θ ^ (m + 1) - θ ^ m) =
        (-2 * quadSum k A (2 * k + (m + 1)) : K) * θ ^ (m + 1) +
          (-quadSum k A (2 * k + m + 1) : K) * θ ^ m
      rw [show 2 * k + (m + 1) = 2 * k + m + 1 by omega]
      ring
    rw [htail, add_assoc]
  have hrhs : (∑ r : Fin (2 * k + 1), (reducedSqCoeff k A r : K) * θ ^ (r : ℕ)) =
      (∑ r ∈ Finset.range (2 * k + 1), (quadSum k A r : K) * θ ^ r) +
      (∑ m ∈ Finset.range (2 * k), (-2 * quadSum k A (2 * k + (m + 1)) : K) * θ ^ (m + 1)) +
      (∑ m ∈ Finset.range (2 * k), (-quadSum k A (2 * k + m + 1) : K) * θ ^ m) := by
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ (reducedSqCoeff k A r : K) * θ ^ r) (2 * k + 1)]
    have hterm : ∀ r : ℕ, (reducedSqCoeff k A r : K) * θ ^ r =
        (quadSum k A r : K) * θ ^ r +
        (if 1 ≤ r then (-2 * quadSum k A (2 * k + r) : K) * θ ^ r else 0) +
        (if r < 2 * k then (-quadSum k A (2 * k + r + 1) : K) * θ ^ r else 0) := fun r ↦ by
      simp only [reducedSqCoeff]
      split_ifs <;> simp <;> ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have ht2 : (∑ r ∈ Finset.range (2 * k + 1),
        if 1 ≤ r then (-2 * quadSum k A (2 * k + r) : K) * θ ^ r else 0) =
        ∑ m ∈ Finset.range (2 * k), (-2 * quadSum k A (2 * k + (m + 1)) : K) * θ ^ (m + 1) := by
      rw [Finset.sum_range_succ']
      simp
    have ht3 : (∑ r ∈ Finset.range (2 * k + 1),
        if r < 2 * k then (-quadSum k A (2 * k + r + 1) : K) * θ ^ r else 0) =
        ∑ m ∈ Finset.range (2 * k), (-quadSum k A (2 * k + m + 1) : K) * θ ^ m := by
      rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < 2 * k := Finset.mem_range.mp hm
      simp [hm_lt]
    rw [ht2, ht3]
  exact hsq.trans (hrange.trans (hsplit_range.trans hrhs.symm))

private lemma reducedSqCoeff_eq_of_sq_eq_linear {k : ℕ} (hk : 2 ≤ k)
    (A : Fin (2 * k + 1) → ℤ) (M₀ N₀ : ℤ)
    (heq : (∑ i : Fin (2 * k + 1),
        (A i : AdjoinRoot (trinomialRat k)) * (AdjoinRoot.root (trinomialRat k)) ^ (i : ℕ)) ^ 2 =
      (M₀ : AdjoinRoot (trinomialRat k)) * AdjoinRoot.root (trinomialRat k) +
        (N₀ : AdjoinRoot (trinomialRat k))) :
    ∀ r : Fin (2 * k + 1),
      reducedSqCoeff k A r = if (r : ℕ) = 1 then M₀ else if (r : ℕ) = 0 then N₀ else 0 := by
  set K := AdjoinRoot (trinomialRat k)
  set θ := AdjoinRoot.root (trinomialRat k)
  let tgt : ℕ → ℤ := fun r ↦ if r = 1 then M₀ else if r = 0 then N₀ else 0
  have hrhs_sum : (M₀ : K) * θ + (N₀ : K) =
      ∑ r : Fin (2 * k + 1), (tgt (r : ℕ) : K) * θ ^ (r : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ (tgt r : K) * θ ^ r) (2 * k + 1),
      show 2 * k + 1 = (2 * k - 1) + 1 + 1 by omega,
      Finset.sum_range_succ', Finset.sum_range_succ']
    have hzero : (∑ x ∈ Finset.range (2 * k - 1), (tgt (x + 1 + 1) : K) * θ ^ (x + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [tgt]
    rw [hzero]
    simp [tgt]
  have hdiff : (∑ r : Fin (2 * k + 1),
      ((reducedSqCoeff k A r - tgt (r : ℕ) : ℤ) : K) * θ ^ (r : ℕ)) = 0 := by
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← sq_sum_eq_reducedSqCoeff A, ← hrhs_sum, heq, sub_self]
  intro r
  exact sub_eq_zero.mp (adjoinRoot_trinomialRat_linear_indep (by omega) _ hdiff r)

private lemma two_dvd_coeffs_of_sq_eq_linear {k : ℕ} (hk : 2 ≤ k)
    (A : Fin (2 * k + 1) → ℤ) (M₀ N₀ : ℤ) (hdvd : M₀ ∣ N₀)
    (heq : (∑ i : Fin (2 * k + 1),
        (A i : AdjoinRoot (trinomialRat k)) * (AdjoinRoot.root (trinomialRat k)) ^ (i : ℕ)) ^ 2 =
      (M₀ : AdjoinRoot (trinomialRat k)) * AdjoinRoot.root (trinomialRat k) +
        (N₀ : AdjoinRoot (trinomialRat k))) :
    ∀ i : Fin (2 * k + 1), (2 : ℤ) ∣ A i := by
  have hcoeff := reducedSqCoeff_eq_of_sq_eq_linear hk A M₀ N₀ heq
  have hmid : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * k → reducedSqCoeff k A r = 0 := fun r hr2 hr2k ↦ by
    have hr_lt : r < 2 * k + 1 := by omega
    simpa [show r ≠ 1 by omega, show r ≠ 0 by omega] using hcoeff ⟨r, hr_lt⟩
  have hdvd_sq : ∀ i : Fin (2 * k + 1), (2 : ℤ) ∣ A i ^ 2 → (2 : ℤ) ∣ A i := fun i hsq ↦
    Int.Prime.dvd_pow' Nat.prime_two hsq
  have hhigh : ∀ i : Fin (2 * k + 1), k + 2 ≤ (i : ℕ) → (2 : ℤ) ∣ A i := by
    intro i hi
    set r := 2 * (i : ℕ) - 2 * k - 1
    have hr1 : 1 ≤ r := by omega
    have hr_lt : r < 2 * k := by omega
    have hred := hmid r (by omega) (by omega)
    simp only [reducedSqCoeff, hr1, ↓reduceIte, hr_lt] at hred
    have hexp : 2 * k + r + 1 = 2 * (i : ℕ) := by omega
    rw [hexp] at hred
    obtain ⟨m, hm⟩ : ∃ m : ℕ, r = 2 * m + 1 := ⟨(i : ℕ) - k - 1, by omega⟩
    have hSr : (2 : ℤ) ∣ quadSum k A r := hm ▸ two_dvd_quadSum_odd k A m
    have hS2i : (2 : ℤ) ∣ quadSum k A (2 * (i : ℕ)) := by
      have heqS : quadSum k A (2 * (i : ℕ)) = quadSum k A r - 2 * quadSum k A (2 * k + r) := by
        linarith
      rw [heqS]
      exact dvd_sub hSr (dvd_mul_right _ _)
    obtain ⟨off, hoff⟩ := quadSum_two_mul k A i.isLt
    rw [hoff] at hS2i
    exact hdvd_sq i ((dvd_add_left (dvd_mul_right 2 off)).mp hS2i)
  have hlow : ∀ i : Fin (2 * k + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ k → (2 : ℤ) ∣ A i := by
    intro i hi1 hik
    set r := 2 * (i : ℕ)
    have hr1 : 1 ≤ r := by omega
    have hred := hmid r (by omega) (by omega)
    simp only [reducedSqCoeff, hr1, ↓reduceIte] at hred
    have htail : (2 : ℤ) ∣ if r < 2 * k then quadSum k A (2 * k + r + 1) else 0 := by
      split_ifs
      · rw [show 2 * k + r + 1 = 2 * (k + (i : ℕ)) + 1 by omega]
        exact two_dvd_quadSum_odd k A (k + (i : ℕ))
      · exact dvd_zero 2
    have hS2i : (2 : ℤ) ∣ quadSum k A (2 * (i : ℕ)) := by
      have heqS : quadSum k A (2 * (i : ℕ)) =
          2 * quadSum k A (2 * k + r) + (if r < 2 * k then quadSum k A (2 * k + r + 1) else 0) := by
        linarith
      rw [heqS]
      exact dvd_add (dvd_mul_right _ _) htail
    obtain ⟨off, hoff⟩ := quadSum_two_mul k A i.isLt
    rw [hoff] at hS2i
    exact hdvd_sq i ((dvd_add_left (dvd_mul_right 2 off)).mp hS2i)
  have hk1 : (2 : ℤ) ∣ A ⟨k + 1, by omega⟩ := by
    have hj2 : ∀ i j : Fin (2 * k + 1), i < j → (i : ℕ) + (j : ℕ) = 2 → (j : ℕ) = 2 := by
      intro i j hij hs; obtain ⟨iv, _⟩ := i; obtain ⟨jv, _⟩ := j
      simp only [Fin.lt_def] at hij hs ⊢; omega
    have hred2 := hmid 2 le_rfl (by omega)
    have h12 : 1 ≤ 2 := by decide
    have h2lt : 2 < 2 * k := by omega
    simp only [reducedSqCoeff, h12, ↓reduceIte, h2lt] at hred2
    have h4_S2 : (4 : ℤ) ∣ quadSum k A 2 := by
      rw [quadSum_eq_diag_add_two_offDiag]
      have hdiag2 : (∑ i : Fin (2 * k + 1), if 2 * (i : ℕ) = 2 then A i ^ 2 else 0) =
          A ⟨1, by omega⟩ ^ 2 := by
        have hif : ∀ i : Fin (2 * k + 1),
            (if 2 * (i : ℕ) = 2 then A i ^ 2 else 0) =
              if (⟨1, by omega⟩ : Fin (2 * k + 1)) = i then A ⟨1, by omega⟩ ^ 2 else 0 := fun i ↦ by
          by_cases hi : (⟨1, by omega⟩ : Fin (2 * k + 1)) = i
          · subst hi; simp
          · have hval : 1 ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h)
            simp [hi, show 2 * (i : ℕ) ≠ 2 by omega]
        simp_rw [hif]; exact sum_ite_eq_self ⟨1, by omega⟩ _
      rw [hdiag2]
      have hA1 : (2 : ℤ) ∣ A ⟨1, by omega⟩ := hlow ⟨1, by omega⟩ le_rfl (by simp; omega)
      have hsq1 : (4 : ℤ) ∣ A ⟨1, by omega⟩ ^ 2 := by rw [sq]; exact mul_dvd_mul hA1 hA1
      have hoff_dvd : (2 : ℤ) ∣ ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
          if i < j then if (i : ℕ) + (j : ℕ) = 2 then A i * A j else 0 else 0 := by
        refine Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j _ ↦ ?_
        split_ifs with hij hs
        · have hj2' : (j : ℕ) = 2 := hj2 i j hij hs
          exact dvd_mul_of_dvd_right (hlow j (by rw [hj2']; decide) (by rw [hj2']; exact hk)) (A i)
        · exact dvd_zero 2
        · exact dvd_zero 2
      exact dvd_add hsq1 (mul_dvd_mul_left 2 hoff_dvd)
    have h4_S2k3 : (4 : ℤ) ∣ quadSum k A (2 * k + 3) := by
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, quadSum_eq_diag_add_two_offDiag]
      have hdiag0 : (∑ i : Fin (2 * k + 1),
          if 2 * (i : ℕ) = 2 * (k + 1) + 1 then A i ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [show 2 * (i : ℕ) ≠ 2 * (k + 1) + 1 by omega]
      rw [hdiag0, zero_add]
      have hoff_dvd : (2 : ℤ) ∣ ∑ i : Fin (2 * k + 1), ∑ j : Fin (2 * k + 1),
          if i < j then if (i : ℕ) + (j : ℕ) = 2 * (k + 1) + 1 then A i * A j else 0 else 0 := by
        refine Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j _ ↦ ?_
        split_ifs with hij hs
        · have hnot : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = k + 1) ∨
              ¬ ((j : ℕ) = 0 ∨ (j : ℕ) = k + 1) := by omega
          rcases hnot with hi_ne | hj_ne
          · have hAi : (2 : ℤ) ∣ A i := by
              rcases (by omega : (1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k) ∨ k + 2 ≤ (i : ℕ)) with
                ⟨hi1, hik⟩ | hik2
              · exact hlow i hi1 hik
              · exact hhigh i hik2
            exact dvd_mul_of_dvd_left hAi (A j)
          · have hAj : (2 : ℤ) ∣ A j := by
              rcases (by omega : (1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ k) ∨ k + 2 ≤ (j : ℕ)) with
                ⟨hj1, hjk⟩ | hjk2
              · exact hlow j hj1 hjk
              · exact hhigh j hjk2
            exact dvd_mul_of_dvd_right hAj (A i)
        · exact dvd_zero 2
        · exact dvd_zero 2
      exact mul_dvd_mul_left 2 hoff_dvd
    have h4_2S : (4 : ℤ) ∣ 2 * quadSum k A (2 * k + 2) := by
      rw [show 2 * quadSum k A (2 * k + 2) = quadSum k A 2 - quadSum k A (2 * k + 3) by linarith]
      exact dvd_sub h4_S2 h4_S2k3
    have h2_S : (2 : ℤ) ∣ quadSum k A (2 * k + 2) := by
      obtain ⟨q, hq⟩ := h4_2S; exact ⟨q, by omega⟩
    obtain ⟨off, hoff⟩ := quadSum_two_mul k A (by omega : k + 1 < 2 * k + 1)
    rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hoff; rw [hoff] at h2_S
    exact hdvd_sq ⟨k + 1, by omega⟩ ((dvd_add_left (dvd_mul_right 2 off)).mp h2_S)
  have hM₀ : (2 : ℤ) ∣ M₀ := by
    have hred1 := hcoeff ⟨1, by omega⟩
    have h1lt : 1 < 2 * k := by omega
    simp only [↓reduceIte, reducedSqCoeff, le_rfl, h1lt] at hred1; rw [← hred1]
    refine dvd_sub (dvd_sub ?_ (dvd_mul_right 2 _)) ?_
    · simpa using two_dvd_quadSum_odd k A 0
    · obtain ⟨off, hoff⟩ := quadSum_two_mul k A (by omega : k + 1 < 2 * k + 1)
      rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hoff; rw [hoff]
      exact dvd_add (dvd_pow hk1 two_ne_zero) (dvd_mul_right 2 off)
  have hN₀ : (2 : ℤ) ∣ N₀ := hM₀.trans hdvd
  have hA0 : (2 : ℤ) ∣ A ⟨0, by omega⟩ := by
    have hred0 := hcoeff ⟨0, by omega⟩
    have h0lt : 0 < 2 * k := by omega
    simp only [zero_ne_one, ↓reduceIte, reducedSqCoeff, show ¬ (1 ≤ 0) by omega, h0lt] at hred0
    have h2S0 : (2 : ℤ) ∣ quadSum k A 0 := by
      rw [show quadSum k A 0 = N₀ + quadSum k A (2 * k + 1) by linarith]
      exact dvd_add hN₀ (two_dvd_quadSum_odd k A k)
    obtain ⟨off, hoff⟩ := quadSum_two_mul k A (by omega : 0 < 2 * k + 1)
    rw [mul_zero] at hoff; rw [hoff] at h2S0
    exact hdvd_sq ⟨0, by omega⟩ ((dvd_add_left (dvd_mul_right 2 off)).mp h2S0)
  intro i
  rcases (by omega : (i : ℕ) = 0 ∨ (1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k) ∨
      (i : ℕ) = k + 1 ∨ k + 2 ≤ (i : ℕ)) with
    hi0 | ⟨hi1, hik⟩ | hik1 | hik2
  · convert hA0 using 2; exact Fin.ext hi0
  · exact hlow i hi1 hik
  · convert hk1 using 2; exact Fin.ext hik1
  · exact hhigh i hik2

private lemma adjoinRoot_trinomialRat_mul_intCast_inj (k : ℕ) {n : ℤ} (hn : n ≠ 0)
    {x y : AdjoinRoot (trinomialRat k)}
    (h : ((n : ℤ) : AdjoinRoot (trinomialRat k)) * x =
      ((n : ℤ) : AdjoinRoot (trinomialRat k)) * y) : x = y := by
  let u := AdjoinRoot.of (trinomialRat k) ((n : ℚ)⁻¹)
  have hinv : u * ((n : ℤ) : AdjoinRoot (trinomialRat k)) = 1 := by
    dsimp only [u]
    rw [← AdjoinRoot.algebraMap_eq,
      ← map_intCast (algebraMap ℚ (AdjoinRoot (trinomialRat k))), ← map_mul,
      inv_mul_cancel₀ (Int.cast_ne_zero.mpr hn), map_one]
  calc x = (u * ((n : ℤ) : AdjoinRoot (trinomialRat k))) * x := by rw [hinv, one_mul]
    _ = u * (((n : ℤ) : AdjoinRoot (trinomialRat k)) * y) := by rw [mul_assoc, h]
    _ = y := by rw [← mul_assoc, hinv, one_mul]

private lemma trinomial_sq_eq_linear_imp_zero {k : ℕ} (hk : 2 ≤ k)
    (A : Fin (2 * k + 1) → ℤ) (M₀ N₀ : ℤ) (hdvd : M₀ ∣ N₀)
    (heq : (∑ i : Fin (2 * k + 1),
        (A i : AdjoinRoot (trinomialRat k)) * (AdjoinRoot.root (trinomialRat k)) ^ (i : ℕ)) ^ 2 =
      (M₀ : AdjoinRoot (trinomialRat k)) * AdjoinRoot.root (trinomialRat k) +
        (N₀ : AdjoinRoot (trinomialRat k))) :
    ∀ i, A i = 0 := by
  suffices h : ∀ (n : ℕ) (A : Fin (2 * k + 1) → ℤ) (M₀ N₀ : ℤ),
      M₀ ∣ N₀ →
      (∑ i : Fin (2 * k + 1),
        (A i : AdjoinRoot (trinomialRat k)) * (AdjoinRoot.root (trinomialRat k)) ^ (i : ℕ)) ^ 2 =
        (M₀ : AdjoinRoot (trinomialRat k)) * AdjoinRoot.root (trinomialRat k) +
          (N₀ : AdjoinRoot (trinomialRat k)) →
      (∀ i, (A i).natAbs ≤ n) → ∀ i, A i = 0 from
    h (Finset.univ.sup fun i ↦ (A i).natAbs) A M₀ N₀ hdvd heq
      (fun i ↦ Finset.le_sup (f := fun j : Fin (2 * k + 1) ↦ (A j).natAbs) (Finset.mem_univ i))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A M₀ N₀ hdvd heq hle
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun i ↦ Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (hle i))
    · have h2A : ∀ i, (2 : ℤ) ∣ A i := two_dvd_coeffs_of_sq_eq_linear hk A M₀ N₀ hdvd heq
      have h4S : ∀ s : ℕ, (4 : ℤ) ∣ quadSum k A s := fun s ↦
        Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j _ ↦ by
          split_ifs
          · rw [show (4 : ℤ) = 2 * 2 by norm_num]; exact mul_dvd_mul (h2A i) (h2A j)
          · exact dvd_zero 4
      have hcoeff := reducedSqCoeff_eq_of_sq_eq_linear hk A M₀ N₀ heq
      have h4N₀ : (4 : ℤ) ∣ N₀ := by
        have hred0 := hcoeff ⟨0, by omega⟩
        have h0lt : 0 < 2 * k := by omega
        simp only [zero_ne_one, ↓reduceIte, reducedSqCoeff, show ¬ (1 ≤ 0) by omega, h0lt] at hred0
        rw [← hred0, sub_zero]; exact dvd_sub (h4S 0) (h4S (2 * k + 1))
      have h4M₀ : (4 : ℤ) ∣ M₀ := by
        have hred1 := hcoeff ⟨1, by omega⟩
        have h1lt : 1 < 2 * k := by omega
        simp only [↓reduceIte, reducedSqCoeff, le_rfl, h1lt] at hred1; rw [← hred1]
        exact dvd_sub (dvd_sub (h4S 1) (dvd_mul_of_dvd_right (h4S (2 * k + 1)) 2)) (h4S (2 * k + 2))
      let B : Fin (2 * k + 1) → ℤ := fun i ↦ A i / 2
      let M₁ : ℤ := M₀ / 4
      let N₁ : ℤ := N₀ / 4
      have hA_eq : ∀ i, A i = 2 * B i := fun i ↦ (Int.mul_ediv_cancel' (h2A i)).symm
      have hM_eq : M₀ = 4 * M₁ := (Int.mul_ediv_cancel' h4M₀).symm
      have hN_eq : N₀ = 4 * N₁ := (Int.mul_ediv_cancel' h4N₀).symm
      have hdvd₁ : M₁ ∣ N₁ := by
        obtain ⟨q, hq⟩ := hdvd
        exact ⟨q, mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
          (by linear_combination -hN_eq + hq + q * hM_eq)⟩
      set K := AdjoinRoot (trinomialRat k)
      set θ := AdjoinRoot.root (trinomialRat k)
      have heq₁ : (∑ i : Fin (2 * k + 1), (B i : K) * θ ^ (i : ℕ)) ^ 2 =
          (M₁ : K) * θ + (N₁ : K) := by
        apply adjoinRoot_trinomialRat_mul_intCast_inj k (by decide : (4 : ℤ) ≠ 0)
        have hsum_A : (∑ i : Fin (2 * k + 1), (A i : K) * θ ^ (i : ℕ)) =
            2 * ∑ i : Fin (2 * k + 1), (B i : K) * θ ^ (i : ℕ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hA_eq i, Int.cast_mul, Int.cast_ofNat, mul_assoc]
        have h4eq : ((4 : ℤ) : K) * (∑ i : Fin (2 * k + 1), (B i : K) * θ ^ (i : ℕ)) ^ 2 =
            (∑ i : Fin (2 * k + 1), (A i : K) * θ ^ (i : ℕ)) ^ 2 := by
          rw [hsum_A]; push_cast; ring
        rw [h4eq, heq, hM_eq, hN_eq]; push_cast; ring
      have hB_le : ∀ i, (B i).natAbs ≤ n - 1 := fun i ↦ by
        have habs : (A i).natAbs = 2 * (B i).natAbs := by rw [hA_eq i, Int.natAbs_mul]; rfl
        have hi := hle i
        omega
      have hB0 := ih (n - 1) (Nat.sub_lt hn one_pos) B M₁ N₁ hdvd₁ heq₁ hB_le
      exact fun i ↦ by rw [hA_eq i, hB0 i, mul_zero]

private lemma natDegree_C_mul_X_sq_add_C {R : Type*} [CommRing R]
    {a : R} (b : R) (ha : a ≠ 0) : (C a * X ^ 2 + C b).natDegree = 2 := by
  have hlt : (C b).degree < (C a * X ^ 2).degree := by
    rw [degree_C_mul_X_pow 2 ha]; exact degree_C_le.trans_lt (by decide)
  exact natDegree_eq_of_degree_eq_some
    ((degree_add_eq_left_of_degree_lt hlt).trans (degree_C_mul_X_pow 2 ha))

private lemma natDegree_pos_of_ne_zero_of_not_isUnit {p : ℚ[X]}
    (hp0 : p ≠ 0) (hp : ¬ IsUnit p) : 0 < p.natDegree := by
  by_contra! hle
  have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hle
  have hc0 : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by rw [eq_C_of_natDegree_eq_zero hdeg0, h, C_0])
  exact hp (by rw [eq_C_of_natDegree_eq_zero hdeg0]; exact isUnit_C.mpr hc0.isUnit)

private lemma exists_adjoinRoot_sq_eq_of_reducible_comp_quad {k : ℕ} (hk : 2 ≤ k)
    {a b : ℚ} (ha : a ≠ 0)
    (hred : ¬ Irreducible ((trinomialRat k).comp (C a * X ^ 2 + C b))) :
    ∃ β₁ : AdjoinRoot (trinomialRat k),
      AdjoinRoot.of (trinomialRat k) a * β₁ ^ 2 + AdjoinRoot.of (trinomialRat k) b =
        AdjoinRoot.root (trinomialRat k) := by
  set f := trinomialRat k
  set g : ℚ[X] := C a * X ^ 2 + C b
  have hf_irr : Irreducible f := irreducible_trinomialRat hk
  have hf_monic : f.Monic := monic_trinomialRat (by omega)
  have hg_deg : g.natDegree = 2 := natDegree_C_mul_X_sq_add_C b ha
  have hfg_deg : (f.comp g).natDegree = 2 * (2 * k + 1) := by
    rw [natDegree_comp, natDegree_trinomialRat, hg_deg, mul_comm]
  have hfg_nu : ¬ IsUnit (f.comp g) := not_isUnit_of_natDegree_pos _ (by omega)
  rw [irreducible_iff] at hred; push Not at hred
  obtain ⟨p, q, hpq, hp_nu, hq_nu⟩ := hred hfg_nu
  have hfg_ne : f.comp g ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hp0 : p ≠ 0 := fun h ↦ hfg_ne (by simp [hpq, h])
  have hq0 : q ≠ 0 := fun h ↦ hfg_ne (by simp [hpq, h])
  have hp_pos : 0 < p.natDegree := natDegree_pos_of_ne_zero_of_not_isUnit hp0 hp_nu
  have hq_pos : 0 < q.natDegree := natDegree_pos_of_ne_zero_of_not_isUnit hq0 hq_nu
  have hdeg_sum : p.natDegree + q.natDegree = 2 * (2 * k + 1) := by
    rw [← natDegree_mul hp0 hq0, ← hpq, hfg_deg]
  wlog hp_le : p.natDegree ≤ q.natDegree generalizing p q
  · exact this q p (hpq.trans (mul_comm p q)) hq_nu hp_nu hq0 hp0 hq_pos hp_pos
      (add_comm q.natDegree p.natDegree ▸ hdeg_sum) (by omega)
  have hp_le_2k1 : p.natDegree ≤ 2 * k + 1 := by omega
  set E := p.SplittingField
  have hPE_ne : p.map (algebraMap ℚ E) ≠ 0 :=
    Polynomial.map_ne_zero_iff (algebraMap ℚ E).injective |>.mpr hp0
  have hPE_splits : Splits (p.map (algebraMap ℚ E)) := IsSplittingField.splits E p
  have hPE_pos : 0 < (p.map (algebraMap ℚ E)).roots.card := by
    rw [← hPE_splits.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap ℚ E).injective]
    exact hp_pos
  obtain ⟨β, hβ_mem_roots⟩ := Multiset.card_pos_iff_exists_mem.mp hPE_pos
  have hβ_eval : aeval β p = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hPE_ne).mp hβ_mem_roots
  have hθ'_eval : aeval (g.aeval β) f = 0 := by
    rw [← aeval_comp, hpq, map_mul, hβ_eval, zero_mul]
  set θ' : E := g.aeval β
  have hmin_θ' : minpoly ℚ θ' = f :=
    (minpoly.eq_of_irreducible_of_monic hf_irr hθ'_eval hf_monic).symm
  have hfin_θ' : Module.finrank ℚ (IntermediateField.adjoin ℚ ({θ'} : Set E)).toSubmodule =
      2 * k + 1 := by
    change Module.finrank ℚ (IntermediateField.adjoin ℚ ({θ'} : Set E)) = 2 * k + 1
    rw [IntermediateField.adjoin.finrank (IsAlgebraic.of_finite ℚ θ').isIntegral, hmin_θ',
      natDegree_trinomialRat]
  have hfin_β : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set E)).toSubmodule ≤
      2 * k + 1 := by
    change Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set E)) ≤ 2 * k + 1
    rw [IntermediateField.adjoin.finrank (IsAlgebraic.of_finite ℚ β).isIntegral]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ β hβ_eval) hp0).trans hp_le_2k1
  have hθ'_in_β : θ' ∈ IntermediateField.adjoin ℚ ({β} : Set E) := by
    rw [show θ' = algebraMap ℚ E a * β ^ 2 + algebraMap ℚ E b by simp [θ', g]]
    exact (IntermediateField.adjoin ℚ ({β} : Set E)).add_mem
      ((IntermediateField.adjoin ℚ ({β} : Set E)).mul_mem (IntermediateField.algebraMap_mem _ _)
        (pow_mem (IntermediateField.subset_adjoin ℚ {β} (Set.mem_singleton β)) 2))
      (IntermediateField.algebraMap_mem _ _)
  have hadj_le : IntermediateField.adjoin ℚ ({θ'} : Set E) ≤
      IntermediateField.adjoin ℚ ({β} : Set E) :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hθ'_in_β)
  have hfin_mono : Module.finrank ℚ (IntermediateField.adjoin ℚ ({θ'} : Set E)).toSubmodule ≤
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set E)).toSubmodule :=
    Submodule.finrank_mono hadj_le
  have hadj_eq : IntermediateField.adjoin ℚ ({θ'} : Set E) =
      IntermediateField.adjoin ℚ ({β} : Set E) := by
    apply IntermediateField.toSubalgebra_injective; apply Subalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_eq hadj_le (by omega)
  have hβ_in_θ' : β ∈ IntermediateField.adjoin ℚ ({θ'} : Set E) :=
    hadj_eq ▸ IntermediateField.subset_adjoin ℚ {β} (Set.mem_singleton β)
  let pb₁ := IntermediateField.adjoin.powerBasis (IsAlgebraic.of_finite ℚ θ').isIntegral
  have hgen : (pb₁.gen : E) = θ' := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.coe_gen]
  let e : IntermediateField.adjoin ℚ ({θ'} : Set E) →ₐ[ℚ] AdjoinRoot f :=
    pb₁.lift (AdjoinRoot.root f) (by
      rw [IntermediateField.minpoly_eq, hgen, hmin_θ', AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  refine ⟨e ⟨β, hβ_in_θ'⟩, ?_⟩
  have he_θ' : e ⟨θ', IntermediateField.subset_adjoin ℚ {θ'} (Set.mem_singleton θ')⟩ =
      AdjoinRoot.root f := pb₁.lift_gen _ _
  have hrel_sub : algebraMap ℚ (IntermediateField.adjoin ℚ ({θ'} : Set E)) a *
      (⟨β, hβ_in_θ'⟩ : IntermediateField.adjoin ℚ ({θ'} : Set E)) ^ 2 +
      algebraMap ℚ (IntermediateField.adjoin ℚ ({θ'} : Set E)) b =
      ⟨θ', IntermediateField.subset_adjoin ℚ {θ'} (Set.mem_singleton θ')⟩ := by ext; simp [θ', g]
  have hrel_K := congrArg e hrel_sub
  rw [map_add, map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, he_θ'] at hrel_K
  simpa [f] using hrel_K

/-- For `2 ≤ k`, `a : ℚ` with `a ≠ 0`, and `b : ℤ`, the rational polynomial
`trinomialRat k` composed with `a * X ^ 2 + b` is irreducible over `ℚ`. -/
theorem irreducible_rat_trinomialRat_comp_rat_int_quad {k : ℕ} (hk : 2 ≤ k)
    {a : ℚ} (ha : a ≠ 0) (b : ℤ) :
    Irreducible ((trinomialRat k).comp (C a * X ^ 2 + C (b : ℚ))) := by
  by_contra hred
  let K := AdjoinRoot (trinomialRat k)
  let θ := AdjoinRoot.root (trinomialRat k)
  obtain ⟨β₁, hβ₁⟩ := exists_adjoinRoot_sq_eq_of_reducible_comp_quad hk ha hred
  change AdjoinRoot.of (trinomialRat k) a * (β₁ : K) ^ 2 +
    AdjoinRoot.of (trinomialRat k) (b : ℚ) = θ at hβ₁
  set p₁ : ℤ := a.num
  set q₁ : ℤ := (a.den : ℤ)
  have hp₁ : p₁ ≠ 0 := Rat.num_ne_zero.mpr ha
  have hq₁ : q₁ ≠ 0 := Int.natCast_ne_zero.mpr a.den_ne_zero
  have hqa : (q₁ : ℚ) * a = (p₁ : ℚ) := by
    have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
    rw [show a = a.num / a.den from (Rat.num_div_den a).symm, show (q₁ : ℚ) = a.den from rfl,
      mul_div_cancel₀ _ hden]
  set β₀ : K := ((p₁ : ℤ) : K) * (β₁ : K)
  have hβ₀_sq : β₀ ^ 2 = ((p₁ * q₁ : ℤ) : K) * θ + ((-(p₁ * q₁ * b) : ℤ) : K) := by
    have hqa_K : ((q₁ : ℤ) : K) * AdjoinRoot.of (trinomialRat k) a = ((p₁ : ℤ) : K) := by
      rw [← AdjoinRoot.algebraMap_eq, ← map_intCast (algebraMap ℚ K),
        ← map_intCast (algebraMap ℚ K), ← map_mul, hqa]
    have h1 : ((p₁ : ℤ) : K) ^ 2 = ((p₁ * q₁ : ℤ) : K) * AdjoinRoot.of (trinomialRat k) a := by
      calc ((p₁ : ℤ) : K) ^ 2 = ((p₁ : ℤ) : K) * ((p₁ : ℤ) : K) := sq _
        _ = ((p₁ : ℤ) : K) * (((q₁ : ℤ) : K) * AdjoinRoot.of (trinomialRat k) a) := by rw [← hqa_K]
        _ = ((p₁ * q₁ : ℤ) : K) * AdjoinRoot.of (trinomialRat k) a := by push_cast; ring
    have hb_eq : AdjoinRoot.of (trinomialRat k) (b : ℚ) = ((b : ℤ) : K) := by
      rw [← AdjoinRoot.algebraMap_eq, map_intCast]
    calc β₀ ^ 2 = ((p₁ : ℤ) : K) ^ 2 * (β₁ : K) ^ 2 := by simp [β₀]; ring
      _ = ((p₁ * q₁ : ℤ) : K) * (AdjoinRoot.of (trinomialRat k) a * (β₁ : K) ^ 2) := by
          rw [h1, mul_assoc]
      _ = ((p₁ * q₁ : ℤ) : K) * (θ - AdjoinRoot.of (trinomialRat k) (b : ℚ)) := by
          rw [eq_sub_of_add_eq hβ₁]
      _ = ((p₁ * q₁ : ℤ) : K) * θ + ((-(p₁ * q₁ * b) : ℤ) : K) := by rw [hb_eq]; push_cast; ring
  have hθ_rel : θ ^ (2 * k + 1) + 2 * θ + 1 = 0 := adjoinRoot_trinomialRat_rel k
  have hθ_int : IsIntegral ℤ θ := by
    refine ⟨trinomialInt k, monic_trinomialInt (by omega), ?_⟩
    rw [← aeval_def, trinomialInt, map_add, map_add, map_pow, map_mul, aeval_X, aeval_C,
      map_one, eq_intCast, Int.cast_ofNat]
    exact hθ_rel
  have hβ₀_int : IsIntegral ℤ β₀ := by
    refine IsIntegral.of_pow (by decide : 0 < 2) ?_
    rw [hβ₀_sq]
    exact IsIntegral.add (IsIntegral.mul (isIntegral_intCast (R := ℤ) (B := K) (p₁ * q₁)) hθ_int)
      (isIntegral_intCast (R := ℤ) (B := K) _)
  obtain ⟨m, hm_pos, _, hm_spec⟩ := exists_odd_denom_isIntegral_adjoinRoot hk
  obtain ⟨A, hA⟩ := hm_spec β₀ hβ₀_int
  set M₀ : ℤ := (m : ℤ) ^ 2 * (p₁ * q₁)
  set N₀ : ℤ := -((m : ℤ) ^ 2 * (p₁ * q₁) * b)
  have heq : (∑ i : Fin (2 * k + 1), (A i : K) * θ ^ (i : ℕ)) ^ 2 =
      (M₀ : K) * θ + (N₀ : K) := by
    rw [← hA, mul_pow, hβ₀_sq]; simp only [M₀, N₀, Int.cast_mul, Int.cast_pow, Int.cast_neg]; ring
  have hA0 := trinomial_sq_eq_linear_imp_zero hk A M₀ N₀ ⟨-b, by ring⟩ heq
  have hmβ₀ : ((m : ℤ) : K) * β₀ = ((m : ℤ) : K) * 0 := by
    rw [mul_zero, hA]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hA0 i]
  have hβ₀_zero : β₀ = 0 := adjoinRoot_trinomialRat_mul_intCast_inj k (by omega) hmβ₀
  rw [hβ₀_zero, zero_pow two_ne_zero] at hβ₀_sq
  have hθ_eq : θ = ((b : ℤ) : K) := by
    have hsub : ((p₁ * q₁ : ℤ) : K) * (θ - ((b : ℤ) : K)) = ((p₁ * q₁ : ℤ) : K) * 0 := by
      rw [mul_zero, hβ₀_sq]; push_cast; ring
    exact sub_eq_zero.mp (adjoinRoot_trinomialRat_mul_intCast_inj k (mul_ne_zero hp₁ hq₁) hsub)
  have hmk0 : AdjoinRoot.mk (trinomialRat k) (X - C (b : ℚ)) = 0 := by
    rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    change θ - AdjoinRoot.of (trinomialRat k) (b : ℚ) = 0
    have hb_eq : AdjoinRoot.of (trinomialRat k) (b : ℚ) = ((b : ℤ) : K) := by
      rw [← AdjoinRoot.algebraMap_eq, map_intCast]
    rw [hb_eq, hθ_eq, sub_self]
  have hdvd : trinomialRat k ∣ X - C (b : ℚ) := AdjoinRoot.mk_eq_zero.mp hmk0
  have hle : (trinomialRat k).natDegree ≤ (X - C (b : ℚ)).natDegree :=
    natDegree_le_of_dvd hdvd (X_sub_C_ne_zero _)
  rw [natDegree_trinomialRat, natDegree_X_sub_C] at hle
  omega

/-- For `2 ≤ k` and integers `a ≠ 0`, `b`, the composition `f_k(a * X ^ 2 + b)` is irreducible
over `ℚ`. -/
theorem irreducible_rat_trinomialInt_comp_quad {k : ℕ} (hk : 2 ≤ k) {a b : ℤ} (ha : a ≠ 0) :
    Irreducible (((trinomialInt k).comp (C a * X ^ 2 + C b)).map (Int.castRingHom ℚ)) := by
  have hmap : ((trinomialInt k).comp (C a * X ^ 2 + C b)).map (Int.castRingHom ℚ) =
      (trinomialRat k).comp (C (a : ℚ) * X ^ 2 + C (b : ℚ)) := by simp [Polynomial.map_comp]
  rw [hmap]
  exact irreducible_rat_trinomialRat_comp_rat_int_quad hk (Int.cast_ne_zero.mpr ha) b

/-- For `2 ≤ k` and rationals `a ≠ 0`, `b`, the linear composition `f_k(a * X + b)` is
irreducible over `ℚ`. -/
theorem irreducible_rat_trinomialRat_comp_linear {k : ℕ} (hk : 2 ≤ k) {a b : ℚ} (ha : a ≠ 0) :
    Irreducible ((trinomialRat k).comp (C a * X + C b)) :=
  have : Invertible a := invertibleOfNonzero ha
  (MulEquiv.irreducible_iff (f := (algEquivCMulXAddC a b).toMulEquiv)).mpr
    (irreducible_trinomialRat hk)

private lemma C_dvd_comp_sub_comp_of_C_dvd {f p q : ℤ[X]} {d : ℤ} (hd : C d ∣ p - q) :
    C d ∣ f.comp p - f.comp q := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_comp, add_comp, show f₁.comp p + f₂.comp p - (f₁.comp q + f₂.comp q) =
      (f₁.comp p - f₁.comp q) + (f₂.comp p - f₂.comp q) by ring]
    exact dvd_add ih₁ ih₂
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, mul_comp, pow_comp, C_comp, X_comp]
    rw [← mul_sub]; exact dvd_mul_of_dvd_right (hd.trans (sub_dvd_pow_sub_pow p q n)) (C a)

/-- Characterization of irreducibility of `f_k(a * X ^ 2 + b)` over `ℤ`: for `2 ≤ k` and `a ≠ 0`,
`f_k(a * X ^ 2 + b)` is irreducible in `ℤ[X]` if and only if `IsCoprime a (f_k.eval b)`. -/
theorem irreducible_int_trinomialInt_comp_quad_iff {k : ℕ} (hk : 2 ≤ k) {a b : ℤ} (ha : a ≠ 0) :
    Irreducible ((trinomialInt k).comp (C a * X ^ 2 + C b)) ↔
      IsCoprime a ((trinomialInt k).eval b) := by
  set f := trinomialInt k; set g : ℤ[X] := C a * X ^ 2 + C b; set h := f.comp g
  have hf_monic : f.Monic := monic_trinomialInt (by omega)
  have hg_deg : g.natDegree = 2 := natDegree_C_mul_X_sq_add_C b ha
  have hh_deg : h.natDegree = (2 * k + 1) * 2 := by
    rw [natDegree_comp, natDegree_trinomialInt, hg_deg]
  rw [show (Irreducible h ↔ h.IsPrimitive) from ⟨fun hirr ↦ hirr.isPrimitive (by omega),
    fun hprim ↦ (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr
      (irreducible_rat_trinomialInt_comp_quad hk ha)⟩]
  have hh_c0 : h.coeff 0 = f.eval b := by rw [coeff_zero_eq_eval_zero, eval_comp]; simp [g]
  have hh_lc : h.leadingCoeff = a ^ (2 * k + 1) := by
    have hg_lc : g.leadingCoeff = a := by
      have hlt : (C b).degree < (C a * X ^ 2).degree := by
        rw [degree_C_mul_X_pow 2 ha]; exact degree_C_le.trans_lt (by decide)
      rw [show g = C b + C a * X ^ 2 from add_comm _ _,
        leadingCoeff_add_of_degree_lt hlt, leadingCoeff_C_mul_X_pow]
    rw [leadingCoeff_comp (by omega), hf_monic.leadingCoeff, one_mul, hg_lc, natDegree_trinomialInt]
  constructor
  · intro hprim
    refine isCoprime_of_dvd a (f.eval b) (fun h0 ↦ ha h0.1) fun d hd_nu _ hda hdb ↦ ?_
    have hd_sub : C d ∣ g - C b :=
      (show g - C b = C a * X ^ 2 by simp only [g]; ring) ▸
        dvd_mul_of_dvd_left (map_dvd C hda) (X ^ 2)
    have hd_comp : C d ∣ h - C (f.eval b) := by
      have hcomp_C : f.comp (C b) = C (f.eval b) := by
        rw [show f = X ^ (2 * k + 1) + C 2 * X + 1 from rfl]
        simp only [add_comp, mul_comp, C_comp, X_comp, pow_comp, one_comp, eval_add, eval_pow,
          eval_X, eval_mul, eval_C, eval_one, map_add, map_mul, map_pow, map_one]
      rw [← hcomp_C]; exact C_dvd_comp_sub_comp_of_C_dvd hd_sub
    exact hd_nu (hprim d (by simpa using dvd_add hd_comp (map_dvd C hdb)))
  · intro hcop d ⟨q, hq⟩
    exact hcop.pow_left.isUnit_of_dvd'
      ⟨q.coeff h.natDegree, by rw [← hh_lc, leadingCoeff, hq, coeff_C_mul]⟩
      ⟨q.coeff 0, by rw [← hh_c0, hq, coeff_C_mul]⟩

/-- For `2 ≤ k` and every integer `b`, `f_k(X ^ 2 + b)` is irreducible over `ℤ`. -/
theorem irreducible_int_trinomialInt_comp_monic_quad {k : ℕ} (hk : 2 ≤ k) (b : ℤ) :
    Irreducible ((trinomialInt k).comp (X ^ 2 + C b)) := by
  simpa using (irreducible_int_trinomialInt_comp_quad_iff hk one_ne_zero).mpr isCoprime_one_left

/-- Counterexample over `ℤ`: for every `2 ≤ k`, `f_k(2 * X ^ 2 + 1)` has even content and is
reducible in `ℤ[X]`, so `trinomialInt k` is not weakly `2`-superirreducible over `ℤ`. -/
theorem thm_deg5v1_and_mainweak_int_counterexample {k : ℕ} (hk : 2 ≤ k) :
    ¬ Irreducible ((trinomialInt k).comp (C 2 * X ^ 2 + 1)) ∧
      ¬ IsWeaklyKSuperirreducible 2 (trinomialInt k) := by
  have hnot : ¬ Irreducible ((trinomialInt k).comp (C 2 * X ^ 2 + 1)) := by
    rw [show (1 : ℤ[X]) = C 1 from rfl,
      irreducible_int_trinomialInt_comp_quad_iff hk (by decide) (b := 1)]
    intro hcop; rw [show (trinomialInt k).eval 1 = 4 by simp] at hcop
    have hu : IsUnit (2 : ℤ) := hcop.isUnit_of_dvd' dvd_rfl ⟨2, by norm_num⟩
    rw [Int.isUnit_iff] at hu; norm_num at hu
  exact ⟨hnot, fun hw ↦
    hnot (hw.comp_monomial (a := 2) (b := 1) (j := 2) (by decide) (by decide) le_rfl)⟩

end WeakSuperirreducibility
end Papers.arxiv_2409_16206
