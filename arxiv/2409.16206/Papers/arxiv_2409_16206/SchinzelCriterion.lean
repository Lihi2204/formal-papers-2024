module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Du, "$2$-superirreducibility of
   univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$", arXiv:2409.16206 (v2),
   https://arxiv.org/abs/2409.16206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16206.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.IsField
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Defs

import PaperLib.FieldTheory.Minpoly.Charpoly
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-!
# Schinzel's Non-Existence Criterion and Quadratic-Composition Factorization

This module formalizes Sections 3 and 4 of Lara Du's paper
*$2$-superirreducibility of univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$*
(arXiv:2409.16206v2): Schinzel's non-existence criterion for $(d - 1)$-superirreducible
polynomials of degree $d \ge 3$, together with the relative polynomial norm criterion governing
compositions $f \circ g$ over $\mathbb{Q}$. All results in this file are proved under standard Lean
axioms.

## Main declarations

* `not_isKSuperirreducible_pred_of_field`: over any field $F$ of arbitrary characteristic, no
  polynomial $f \in F[X]$ of degree $d \ge 3$ is $(d - 1)$-superirreducible.
* `not_isKSuperirreducible_pred_of_cast_ne_zero`, `not_isKSuperirreducible_pred_of_domain`,
  `not_isKSuperirreducible_pred`: over any integral domain $R$ whose characteristic does not
  divide $d - 1$ (and over any field of arbitrary characteristic), no polynomial of degree $d \ge 3$
  is $(d - 1)$-superirreducible.
* `not_isKSuperirreducible_pred_rat`, `not_isKSuperirreducible_pred_int`,
  `not_isKSuperirreducible_two_cubic_rat`, `not_isKSuperirreducible_two_cubic_int`,
  `not_isKSuperirreducible_two_of_natDegree_lt_four`: specialization to $\mathbb{Q}$ and
  $\mathbb{Z}$, ruling out $2$-superirreducible polynomials of degree $< 4$.
* `polynomialAlgebra`, `polyNorm`, `polyNorm_def`, `polyNorm_one`, `polyNorm_mul`, `polyNorm_pow`,
  `polyNorm_prod`, `polyNorm_algebraMap`, `polyNorm_sub_C_apply`,
  `polyNorm_monic_irreducible_eq_minpoly`: relative polynomial norm $N_{K/F} : K[X] \to F[X]$ for
  a finite field extension $K / F$ and its identification with characteristic and minimal
  polynomials.
* `not_irreducible_comp_iff_exists_root_of_adjoin_eq_top`,
  `not_irreducible_comp_iff_exists_root_quadratic`,
  `isKSuperirreducible_two_iff_forall_quadratic_ne_root`: for a monic irreducible
  $f \in \mathbb{Q}[X]$ with root $\alpha$ and a quadratic $g \in \mathbb{Q}[X]$, $f \circ g$ is
  reducible over $\mathbb{Q}$ if and only if $g(t) = \alpha$ has a solution in
  $\mathbb{Q}(\alpha)$, yielding the equivalent root-free characterization of
  $2$-superirreducibility over $\mathbb{Q}$.
* `eq_of_polyNorm_eq_of_dvd_sub`, `comp_quadratic_eq_prod_polyNorm`,
  `comp_eq_prod_polyNorm_distinct`: Schinzel's factorization theorem expressing $f \circ g$ as
  $a^d \prod_p N_{\mathbb{Q}(\alpha)/\mathbb{Q}}(h_p)^{e_p}$ when
  $g(t) - \alpha = a \prod_p h_p^{e_p}$ into distinct monic irreducibles over
  $\mathbb{Q}(\alpha)$, with distinct monic irreducible polynomial norms over $\mathbb{Q}$.
* `irreducible_comp_of_irreducible_sub`, `not_irreducible_comp_of_splits_sub`,
  `cor_4_3_2_counterexample`: irreducibility of $f \circ g$ when $g(t) - \alpha$ is irreducible
  over $\mathbb{Q}(\alpha)$, repaired reducibility conclusion when $g(t) - \alpha$ splits over
  $\mathbb{Q}(\alpha)$, and explicit counterexample $f(X) = X^2 - 2$, $g(X) = X^2 - X - 2$ to the
  claim that $f(g(X))$ splits over $\mathbb{Q}$.

## Source correspondence

* Section 3, Theorem 3.1: `not_isKSuperirreducible_pred_of_field`.
* Section 1 & Section 3, Theorem 1.1:
  `not_isKSuperirreducible_pred_of_cast_ne_zero`, `not_isKSuperirreducible_pred_of_domain`,
  `not_isKSuperirreducible_pred`.
* Section 1 & Section 3, Corollary 1.2 & degree-$< 4$ summary:
  `not_isKSuperirreducible_pred_rat`, `not_isKSuperirreducible_pred_int`,
  `not_isKSuperirreducible_two_cubic_rat`, `not_isKSuperirreducible_two_cubic_int`,
  `not_isKSuperirreducible_two_of_natDegree_lt_four`.
* Section 4, Lemma 4.1 & equivalent $2$-superirreducibility definition:
  `not_irreducible_comp_iff_exists_root_of_adjoin_eq_top`,
  `not_irreducible_comp_iff_exists_root_quadratic`,
  `isKSuperirreducible_two_iff_forall_quadratic_ne_root`.
* Section 4, Theorem 4.2: `eq_of_polyNorm_eq_of_dvd_sub`,
  `comp_quadratic_eq_prod_polyNorm`, `comp_eq_prod_polyNorm_distinct`.
* Section 4, Corollary 4.3(1): `irreducible_comp_of_irreducible_sub`.
* Section 4, Corollary 4.3(2) (repaired + counterexample): `not_irreducible_comp_of_splits_sub`,
  `cor_4_3_2_counterexample`.

## Formalization Notes

* Corollary 4.3(2) of arXiv:2409.16206v2 states that for a monic irreducible
  $f \in \mathbb{Q}[X]$ with root $\alpha$ in its splitting field and a quadratic
  $g \in \mathbb{Q}[X]$, if $g(t) - \alpha$ splits over $\mathbb{Q}(\alpha)$, then $f(g(t))$
  splits over $\mathbb{Q}$. In fact, $g(t) - \alpha$ splitting over $\mathbb{Q}(\alpha)$ implies
  that $f(g(t))$ factors into irreducible polynomials over $\mathbb{Q}$ of degree dividing
  $[\mathbb{Q}(\alpha) : \mathbb{Q}]$ (hence is reducible over $\mathbb{Q}$, formalized in
  `not_irreducible_comp_of_splits_sub`), not that $f(g(t))$ splits into linear factors over
  $\mathbb{Q}$. For $f(X) = X^2 - 2$ and $g(X) = X^2 - X - 2$,
  $g(X) - \alpha = (X - (1 + \alpha))(X + \alpha)$ splits over $\mathbb{Q}(\alpha)$, whereas
  $f(g(X)) = (X^2 - 2X - 1)(X^2 - 2)$ does not split over $\mathbb{Q}$ (`cor_4_3_2_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16206

open Polynomial IntermediateField

section DivisibilityHelpers

private lemma not_irreducible_of_dvd_of_natDegree_lt {R : Type*} [CommRing R] [IsDomain R]
    {p h : R[X]} (hh : h ≠ 0) (hdvd : p ∣ h) (hp0 : 0 < p.natDegree)
    (hph : p.natDegree < h.natDegree) : ¬ Irreducible h := by
  intro hirr
  obtain ⟨q, rfl⟩ := hdvd
  have hp_ne : p ≠ 0 := left_ne_zero_of_mul hh
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul hh
  have hdeg : p.natDegree + q.natDegree = (p * q).natDegree := (natDegree_mul hp_ne hq_ne).symm
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · exact not_isUnit_of_natDegree_pos p hp0 hu
  · exact not_isUnit_of_natDegree_pos q (by omega) hu

private lemma coeff_zero_ne_zero_of_irreducible_of_one_lt_natDegree {R : Type*}
    [CommRing R] [IsDomain R] {f : R[X]} (hirr : Irreducible f) (hd : 1 < f.natDegree) :
    f.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨q, hfq⟩ := X_dvd_iff.mpr h0
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hfq ▸ hf0)
  have hdeg : 1 + q.natDegree = f.natDegree := by
    rw [hfq, natDegree_mul X_ne_zero hq0, natDegree_X]
  rcases hirr.isUnit_or_isUnit hfq with hu | hu
  · exact not_isUnit_of_natDegree_pos X (by simp) hu
  · exact not_isUnit_of_natDegree_pos q (by omega) hu

private lemma dvd_of_coeff_zero_ne_zero_of_dvd_X_mul {R : Type*} [CommRing R] [IsDomain R]
    {H P : R[X]} (h0 : H.coeff 0 ≠ 0) (hdvd : H ∣ X * P) : H ∣ P := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hev0 := congrArg (fun u : R[X] => u.coeff 0) hQ
  have h00 : Finset.antidiagonal 0 = {(0, 0)} := rfl
  rw [coeff_mul, coeff_mul, h00, Finset.sum_singleton, Finset.sum_singleton, coeff_X_zero,
    zero_mul] at hev0
  have hQ0 : Q.coeff 0 = 0 := (mul_eq_zero.mp hev0.symm).resolve_left h0
  obtain ⟨Q', rfl⟩ := X_dvd_iff.mpr hQ0
  refine ⟨Q', mul_left_cancel₀ X_ne_zero ?_⟩
  rw [hQ]
  ring

private lemma dvd_of_coeff_zero_ne_zero_of_dvd_X_pow_mul {R : Type*} [CommRing R] [IsDomain R]
    {H P : R[X]} (h0 : H.coeff 0 ≠ 0) (k : ℕ) (hdvd : H ∣ X ^ k * P) : H ∣ P := by
  induction k generalizing P with
  | zero => simpa using hdvd
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hdvd
    exact ih (dvd_of_coeff_zero_ne_zero_of_dvd_X_mul h0 hdvd)

private lemma dvd_of_coeff_zero_eq_one_of_dvd_C_mul {R : Type*} [CommRing R] [IsDomain R]
    {H P : R[X]} (h1 : H.coeff 0 = 1) {α : R} (hα : α ≠ 0) (hdvd : H ∣ C α * P) : H ∣ P := by
  classical
  obtain ⟨Q, hQ⟩ := hdvd
  have hdiv : ∀ k : ℕ, α ∣ Q.coeff k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hk := congrArg (fun u : R[X] => u.coeff k) hQ
      have hmem0k : ((0, k) : ℕ × ℕ) ∈ Finset.antidiagonal k :=
        Finset.mem_antidiagonal.mpr (zero_add k)
      rw [coeff_C_mul, coeff_mul, ← Finset.add_sum_erase _ _ hmem0k, h1, one_mul] at hk
      have hsum : α ∣ ∑ x ∈ (Finset.antidiagonal k).erase (0, k), H.coeff x.1 * Q.coeff x.2 := by
        refine Finset.dvd_sum fun x hx => ?_
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hx
        have hx2 : x.2 < k := by
          by_contra hge
          have hx2_eq : x.2 = k := by omega
          have hx1_eq : x.1 = 0 := by omega
          exact hx.1 (Prod.ext hx1_eq hx2_eq)
        exact dvd_mul_of_dvd_right (ih x.2 hx2) _
      have hsub : α ∣ α * P.coeff k -
          ∑ x ∈ (Finset.antidiagonal k).erase (0, k), H.coeff x.1 * Q.coeff x.2 :=
        dvd_sub (dvd_mul_right α _) hsum
      rwa [hk, add_sub_cancel_right] at hsub
  choose q hq using hdiv
  let Q' : R[X] := ∑ k ∈ Q.support, C (q k) * X ^ k
  have hQQ' : C α * Q' = Q := by
    ext k
    simp only [Q', Finset.mul_sum, ← mul_assoc, ← C_mul, finsetSum_coeff, coeff_C_mul,
      coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hk0
    · exact (hq k).symm
    · simp [notMem_support_iff.mp hk0]
  refine ⟨Q', mul_left_cancel₀ (C_ne_zero.mpr hα) ?_⟩
  rw [hQ, ← hQQ']
  ring

private lemma comp_eq_zero_of_natDegree_pos {R : Type*} [CommRing R] [IsDomain R]
    {P ξ : R[X]} (hξ : 0 < ξ.natDegree) (h : P.comp ξ = 0) : P = 0 := by
  by_contra hP
  have hξ_ne : ξ ≠ 0 := ne_zero_of_natDegree_gt hξ
  have hlc : P.leadingCoeff * ξ.leadingCoeff ^ P.natDegree ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hξ_ne))
  have hcomp_lc : (P.comp ξ).leadingCoeff = P.leadingCoeff * ξ.leadingCoeff ^ P.natDegree :=
    leadingCoeff_comp (Nat.ne_of_gt hξ)
  rw [h, leadingCoeff_zero] at hcomp_lc
  exact hlc hcomp_lc.symm

end DivisibilityHelpers

section SchinzelNonExistence

/-- Over any field `F` of arbitrary characteristic, no polynomial `f : F[X]` of degree `d ≥ 3` is
`(d - 1)`-superirreducible. -/
theorem not_isKSuperirreducible_pred_of_field {F : Type*} [Field F] {d : ℕ}
    (hd : 3 ≤ d) (f : F[X]) (hf : f.natDegree = d) : ¬ IsKSuperirreducible (d - 1) f := by
  rw [isKSuperirreducible_iff]
  rintro ⟨hirr, hcomp⟩
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  let a : ℕ → F := f.coeff
  let ad : F := f.leadingCoeff
  have had : ad ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have ha0 : a 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_of_one_lt_natDegree hirr (by omega)
  have had_eq : a d = ad := hf ▸ coeff_natDegree
  let h : F[X] := ∑ i ∈ Finset.range (d + 1), C (a (d - i)) * X ^ i
  let g : F[X] := -∑ j ∈ Finset.range d, C (a (d - 1 - j) / ad) * X ^ j
  have hg_coeff : ∀ n : ℕ, g.coeff n = if n < d then -(a (d - 1 - n) / ad) else 0 := by
    intro n
    simp only [g, coeff_neg, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs <;> simp
  have hg_deg : g.natDegree = d - 1 := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [hg_coeff]
      split_ifs with hlt
      · omega
      · rfl
    · rw [hg_coeff]
      split_ifs with hlt
      · simp [div_ne_zero ha0 had]
      · omega
  have hh_coeff : ∀ n : ℕ, h.coeff n = if n < d + 1 then a (d - n) else 0 := by
    intro n
    simp only [h, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
  have hh_deg : h.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [hh_coeff]
      split_ifs with hlt
      · omega
      · rfl
    · rw [hh_coeff]
      split_ifs with hlt
      · simp [ha0]
      · omega
  have hh0 : h.coeff 0 ≠ 0 := by
    rw [hh_coeff]
    split_ifs with hlt
    · simp [had_eq, had]
    · omega
  have hrel : C ad * X * g = C ad - h := by
    have hsum_g : C ad * X * g = -∑ j ∈ Finset.range d, C (a (d - 1 - j)) * X ^ (j + 1) := by
      simp only [g, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        C ad * X * (C (a (d - 1 - j) / ad) * X ^ j) =
            (C ad * C (a (d - 1 - j) / ad)) * (X * X ^ j) := by ring
        _ = C (a (d - 1 - j)) * X ^ (j + 1) := by
            rw [← C_mul, mul_div_cancel₀ _ had, ← pow_succ']
    have hsum_h : h = (∑ j ∈ Finset.range d, C (a (d - 1 - j)) * X ^ (j + 1)) + C ad := by
      rw [show h = ∑ i ∈ Finset.range (d + 1), C (a (d - i)) * X ^ i from rfl,
        Finset.sum_range_succ']
      simp only [Nat.sub_zero, had_eq, pow_zero, mul_one, Nat.sub_add_eq, Nat.sub_right_comm]
    rw [hsum_g, hsum_h]
    ring
  have hdvd_pow_comp : h ∣ C (ad ^ d) * (X ^ d * f.comp g) := by
    have hf_sum : f = ∑ i ∈ Finset.range (d + 1), C (a i) * X ^ i := by
      simpa only [C_mul_X_pow_eq_monomial] using as_sum_range' f (d + 1) (by omega)
    have hcomp_sum : (C ad * X) ^ d * f.comp g =
        ∑ i ∈ Finset.range (d + 1), C (a i) * (C ad * X) ^ (d - i) * (C ad * X * g) ^ i := by
      nth_rw 1 [hf_sum]
      rw [sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hpow : (C ad * X) ^ d = (C ad * X) ^ (d - i) * (C ad * X) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      simp only [mul_comp, C_comp, X_comp, pow_comp]
      rw [hpow]
      ring
    have hCadh : C (ad ^ d) * h =
        ∑ i ∈ Finset.range (d + 1), C (a i) * (C ad * X) ^ (d - i) * C ad ^ i := by
      have hrefl : ∑ i ∈ Finset.range (d + 1), C (a i) * (C ad * X) ^ (d - i) * C ad ^ i =
          ∑ i ∈ Finset.range (d + 1), C (a (d - i)) * (C ad * X) ^ i * C ad ^ (d - i) := by
        rw [← Finset.sum_range_reflect
          (fun i => C (a i) * (C ad * X) ^ (d - i) * C ad ^ i) (d + 1)]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hdi1 : d + 1 - 1 - i = d - i := by omega
        have hdi2 : d - (d - i) = i := by omega
        rw [hdi1, hdi2]
      rw [hrefl, show h = ∑ i ∈ Finset.range (d + 1), C (a (d - i)) * X ^ i from rfl,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hpow : ad ^ d = ad ^ i * ad ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [mul_pow, ← C_pow, ← C_pow, hpow, C_mul]
      ring
    have hdvd_diff : h ∣ (C ad * X) ^ d * f.comp g - C (ad ^ d) * h := by
      rw [hcomp_sum, hCadh, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ?_ _
      have hsub : (C ad * X * g) - C ad = -h := by
        rw [hrel]
        ring
      have hpow := sub_dvd_pow_sub_pow (C ad * X * g) (C ad) i
      rwa [hsub, neg_dvd] at hpow
    have hdvd_lhs : h ∣ (C ad * X) ^ d * f.comp g := by
      simpa using dvd_add hdvd_diff (dvd_mul_left h (C (ad ^ d)))
    have hrew : (C ad * X) ^ d * f.comp g = C (ad ^ d) * (X ^ d * f.comp g) := by
      rw [mul_pow, ← C_pow, mul_assoc]
    rwa [hrew] at hdvd_lhs
  have hdvd_comp : h ∣ f.comp g := by
    have hu : IsUnit (C (ad ^ d)) := isUnit_C.mpr (pow_ne_zero d had).isUnit
    exact dvd_of_coeff_zero_ne_zero_of_dvd_X_pow_mul hh0 d (hu.dvd_mul_left.mp hdvd_pow_comp)
  have hcomp_deg : (f.comp g).natDegree = d * (d - 1) := by
    rw [natDegree_comp, hf, hg_deg]
  have hd_sub : 2 ≤ d - 1 := by omega
  have hcomp_ne : f.comp g ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by nlinarith)
  have hlt : h.natDegree < (f.comp g).natDegree := by
    rw [hh_deg, hcomp_deg]
    nlinarith
  exact not_irreducible_of_dvd_of_natDegree_lt hcomp_ne hdvd_comp (by omega) hlt
    (hcomp g (by omega) (by omega))

/-- Over any integral domain `R` and for any `d ≥ 3` such that `((d - 1 : ℕ) : R) ≠ 0`, no
polynomial `f : R[X]` of degree `d` is `(d - 1)`-superirreducible. -/
theorem not_isKSuperirreducible_pred_of_cast_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {d : ℕ} (hd : 3 ≤ d) (hchar : ((d - 1 : ℕ) : R) ≠ 0) (f : R[X])
    (hf : f.natDegree = d) : ¬ IsKSuperirreducible (d - 1) f := by
  rw [isKSuperirreducible_iff]
  rintro ⟨hirr, hcomp⟩
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  let a : ℕ → R := f.coeff
  let ad : R := f.leadingCoeff
  have had : ad ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have ha0 : a 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_of_one_lt_natDegree hirr (by omega)
  have had_eq : a d = ad := hf ▸ coeff_natDegree
  let c : R := ((d - 1 : ℕ) : R)
  have hc : c ≠ 0 := hchar
  have hc_sub : (d : R) - 1 = c := by
    simp only [c, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  let L : R[X] := 1 - C (c * ad * a (d - 1)) * X
  let ξ : R[X] := C (c ^ 2 * ad ^ 2) * X
  let H₁ : R[X] := L ^ d + ∑ i ∈ Finset.range d,
    C (a i * c ^ (2 * (d - i)) * ad ^ (2 * (d - i) - 1)) * X ^ (d - i) * L ^ i
  let G₀ : R[X] :=
    -(∑ k ∈ Finset.Ico 2 (d + 1),
      C ((Nat.choose d k : R) * (-1) ^ k * c ^ (k - 2) * ad ^ (k - 2) * a (d - 1) ^ k) *
        X ^ (k - 2)) +
    C (c * a (d - 1) ^ 2) * (∑ j ∈ Finset.range (d - 1), L ^ j) -
    ∑ i ∈ Finset.range (d - 1),
      C (a i * c ^ (2 * (d - i) - 2) * ad ^ (2 * (d - i) - 3)) * X ^ (d - i - 2) * L ^ i
  let G_tilde : R[X] := X * G₀
  have hLH₁ : L - H₁ = ξ * G_tilde := by
    have hLd : L ^ d = 1 - C ((d : R) * c * ad * a (d - 1)) * X +
        C (c ^ 2 * ad ^ 2) * X ^ 2 * ∑ k ∈ Finset.Ico 2 (d + 1),
          C ((Nat.choose d k : R) * (-1) ^ k * c ^ (k - 2) * ad ^ (k - 2) * a (d - 1) ^ k) *
            X ^ (k - 2) := by
      have hbin : L ^ d = ∑ k ∈ Finset.range (d + 1),
          (-C (c * ad * a (d - 1)) * X) ^ k * (1 : R[X]) ^ (d - k) * (Nat.choose d k : R[X]) := by
        rw [show L = -C (c * ad * a (d - 1)) * X + 1 by simp only [L]; ring, add_pow]
      rw [hbin, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < d + 1),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < d + 1)]
      simp only [pow_zero, mul_one, one_pow, Nat.choose_zero_right, Nat.cast_one, pow_one,
        Nat.choose_one_right, Finset.mul_sum]
      have hico : ∑ k ∈ Finset.Ico 2 (d + 1),
          (-C (c * ad * a (d - 1)) * X) ^ k * (Nat.choose d k : R[X]) =
          ∑ k ∈ Finset.Ico 2 (d + 1), C (c ^ 2 * ad ^ 2) * X ^ 2 *
            (C ((Nat.choose d k : R) * (-1) ^ k * c ^ (k - 2) * ad ^ (k - 2) * a (d - 1) ^ k) *
              X ^ (k - 2)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        have hk_eq : 2 + (k - 2) = k := by omega
        have hneg : (-C (c * ad * a (d - 1)) * X) ^ k =
            C ((-1) ^ k * c ^ k * ad ^ k * a (d - 1) ^ k) * X ^ k := by
          rw [show -C (c * ad * a (d - 1)) * X = C (-1 * c * ad * a (d - 1)) * X by
            simp only [map_mul, map_neg, map_one]; ring, mul_pow, ← C_pow]
          congr 1
          simp only [mul_pow, mul_assoc]
        have hc_pow : c ^ k = c ^ 2 * c ^ (k - 2) := by rw [← pow_add, hk_eq]
        have had_pow : ad ^ k = ad ^ 2 * ad ^ (k - 2) := by rw [← pow_add, hk_eq]
        have hX_pow : (X : R[X]) ^ k = X ^ 2 * X ^ (k - 2) := by rw [← pow_add, hk_eq]
        rw [hneg, hc_pow, had_pow, hX_pow]
        simp only [map_mul, map_natCast]
        ring
      rw [show (1 + 1 : ℕ) = 2 from rfl, hico]
      simp only [map_mul, map_natCast]
      ring
    have hH₁_sum : ∑ i ∈ Finset.range d,
        C (a i * c ^ (2 * (d - i)) * ad ^ (2 * (d - i) - 1)) * X ^ (d - i) * L ^ i =
        C (c ^ 2 * ad * a (d - 1)) * X * L ^ (d - 1) +
        C (c ^ 2 * ad ^ 2) * X ^ 2 * ∑ i ∈ Finset.range (d - 1),
          C (a i * c ^ (2 * (d - i) - 2) * ad ^ (2 * (d - i) - 3)) *
            X ^ (d - i - 2) * L ^ i := by
      have hd_eq : (d - 1) + 1 = d := by omega
      nth_rw 1 [← hd_eq]
      rw [Finset.sum_range_succ, Finset.mul_sum, add_comm]
      congr 1
      · have hd1 : d - (d - 1) = 1 := by omega
        rw [hd1, show (2 : ℕ) - 1 = 1 from rfl]
        simp only [mul_one, pow_one, map_mul]
        ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hdi : 2 + (d - i - 2) = d - i := by omega
        have h2c : 2 + (2 * (d - i) - 2) = 2 * (d - i) := by omega
        have h2a : 2 + (2 * (d - i) - 3) = 2 * (d - i) - 1 := by omega
        have hpow_c : c ^ (2 * (d - i)) = c ^ 2 * c ^ (2 * (d - i) - 2) := by
          rw [← pow_add, h2c]
        have hpow_ad : ad ^ (2 * (d - i) - 1) = ad ^ 2 * ad ^ (2 * (d - i) - 3) := by
          rw [← pow_add, h2a]
        have hpow_X : (X : R[X]) ^ (d - i) = X ^ 2 * X ^ (d - i - 2) := by
          rw [← pow_add, hdi]
        rw [hpow_c, hpow_ad, hpow_X]
        simp only [map_mul]
        ring
    have hgeom : C (c ^ 2 * ad * a (d - 1)) * X * (L ^ (d - 1) - 1) =
        -(C (c ^ 2 * ad ^ 2) * X ^ 2 * (C (c * a (d - 1) ^ 2) *
          ∑ j ∈ Finset.range (d - 1), L ^ j)) := by
      have hLsub : L - 1 = -C (c * ad * a (d - 1)) * X := by
        simp only [L]
        ring
      have hpow_sub : L ^ (d - 1) - 1 = (L - 1) * ∑ j ∈ Finset.range (d - 1), L ^ j :=
        (geom_sum_mul L (d - 1)).symm.trans (mul_comm _ _)
      rw [hpow_sub, hLsub]
      simp only [map_mul, map_pow]
      ring
    have hlin : L - (1 - C ((d : R) * c * ad * a (d - 1)) * X) -
        C (c ^ 2 * ad * a (d - 1)) * X * L ^ (d - 1) =
        C (c ^ 2 * ad ^ 2) * X ^ 2 * (C (c * a (d - 1) ^ 2) *
          ∑ j ∈ Finset.range (d - 1), L ^ j) := by
      have h1 : L - (1 - C ((d : R) * c * ad * a (d - 1)) * X) =
          C (((d : R) - 1) * c * ad * a (d - 1)) * X := by
        simp only [L, map_mul, map_sub, map_one]
        ring
      rw [h1, hc_sub]
      calc
        C (c * c * ad * a (d - 1)) * X - C (c ^ 2 * ad * a (d - 1)) * X * L ^ (d - 1) =
            -(C (c ^ 2 * ad * a (d - 1)) * X * (L ^ (d - 1) - 1)) := by
          simp only [map_mul, map_pow]
          ring
        _ = C (c ^ 2 * ad ^ 2) * X ^ 2 * (C (c * a (d - 1) ^ 2) *
            ∑ j ∈ Finset.range (d - 1), L ^ j) := by rw [hgeom, neg_neg]
    have hxiG : ξ * G_tilde = C (c ^ 2 * ad ^ 2) * X ^ 2 * G₀ := by
      simp only [ξ, G_tilde]
      ring
    rw [hxiG]
    simp only [H₁, G₀]
    rw [hLd, hH₁_sum]
    linear_combination hlin
  have hCadH₁ : C ad * H₁ = ∑ i ∈ Finset.range (d + 1), C (a i) * ξ ^ (d - i) * L ^ i := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, had_eq]
    simp only [H₁, mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hexp : (2 * (d - i) - 1) + 1 = 2 * (d - i) := by omega
    have had_pow : ad * ad ^ (2 * (d - i) - 1) = (ad ^ 2) ^ (d - i) := by
      calc
        ad * ad ^ (2 * (d - i) - 1) = ad ^ ((2 * (d - i) - 1) + 1) := (pow_succ' ad _).symm
        _ = ad ^ (2 * (d - i)) := by rw [hexp]
        _ = (ad ^ 2) ^ (d - i) := pow_mul ad 2 (d - i)
    have hc_pow : c ^ (2 * (d - i)) = (c ^ 2) ^ (d - i) :=
      pow_mul c 2 (d - i)
    simp only [ξ, mul_pow, ← C_pow]
    rw [← hc_pow, ← had_pow]
    simp only [map_mul]
    ring
  have hH₁0 : H₁.coeff 0 = 1 := by
    have hL0 : L.coeff 0 = 1 := by simp [L]
    have hpow0 : ∀ n : ℕ, (L ^ n).coeff 0 = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_coeff_zero, hL0, mul_one, ih]
    have hLd0 : (L ^ d).coeff 0 = 1 := hpow0 d
    have hsum0 : (∑ i ∈ Finset.range d,
        C (a i * c ^ (2 * (d - i)) * ad ^ (2 * (d - i) - 1)) * X ^ (d - i) * L ^ i).coeff 0 =
        0 := by
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hcoeff0 : (X ^ (d - i) * L ^ i).coeff 0 = 0 := by
        have hd1 : d - i = (d - i - 1) + 1 := by omega
        rw [hd1, pow_succ, mul_assoc, mul_coeff_zero, mul_coeff_zero, coeff_X_zero, zero_mul,
          mul_zero]
      rw [mul_assoc, coeff_C_mul, hcoeff0, mul_zero]
    simp only [H₁, coeff_add, hLd0, hsum0, add_zero]
  have hdvd_comp : H₁ ∣ f.comp G_tilde := by
    have hf_sum : f = ∑ i ∈ Finset.range (d + 1), C (a i) * X ^ i := by
      simpa only [C_mul_X_pow_eq_monomial] using as_sum_range' f (d + 1) (by omega)
    have hcomp_sum : ξ ^ d * f.comp G_tilde =
        ∑ i ∈ Finset.range (d + 1), C (a i) * ξ ^ (d - i) * (ξ * G_tilde) ^ i := by
      nth_rw 1 [hf_sum]
      rw [sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hpow : ξ ^ d = ξ ^ (d - i) * ξ ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      simp only [mul_comp, C_comp, X_comp, pow_comp, mul_pow]
      rw [hpow]
      ring
    have hdvd_diff : H₁ ∣ ξ ^ d * f.comp G_tilde - C ad * H₁ := by
      rw [hcomp_sum, hCadH₁, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ?_ _
      have hsub : ξ * G_tilde - L = -H₁ := by
        rw [← hLH₁]
        ring
      have hpow := sub_dvd_pow_sub_pow (ξ * G_tilde) L i
      rwa [hsub, neg_dvd] at hpow
    have hdvd_lhs : H₁ ∣ ξ ^ d * f.comp G_tilde := by
      simpa using dvd_add hdvd_diff (dvd_mul_left H₁ (C ad))
    have hxi_pow : ξ ^ d = C ((c ^ 2 * ad ^ 2) ^ d) * X ^ d := by
      simp only [ξ, mul_pow, ← C_pow]
    rw [hxi_pow, mul_assoc] at hdvd_lhs
    have hcoeff_ne : (c ^ 2 * ad ^ 2) ^ d ≠ 0 :=
      pow_ne_zero d (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 had))
    exact dvd_of_coeff_zero_ne_zero_of_dvd_X_pow_mul (by simp [hH₁0]) d
      (dvd_of_coeff_zero_eq_one_of_dvd_C_mul hH₁0 hcoeff_ne hdvd_lhs)
  have hxi_deg : ξ.natDegree = 1 :=
    natDegree_C_mul_X _ (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 had))
  have hG_pos : 1 ≤ G_tilde.natDegree := by
    by_contra hlt
    have hG0 : G_tilde.natDegree = 0 := by omega
    obtain ⟨γ, hG_eq⟩ : ∃ γ : R, G_tilde = C γ := ⟨G_tilde.coeff 0, eq_C_of_natDegree_eq_zero hG0⟩
    have hfev : f.eval γ ≠ 0 := by
      intro hev
      obtain ⟨q, hfq⟩ := dvd_iff_isRoot.mpr hev
      have hq0 : q ≠ 0 := right_ne_zero_of_mul (hfq ▸ hf0)
      have hqdeg : (X - C γ).natDegree + q.natDegree = f.natDegree := by
        rw [hfq, natDegree_mul (X_sub_C_ne_zero γ) hq0]
      rw [natDegree_X_sub_C] at hqdeg
      rcases hirr.isUnit_or_isUnit hfq with hu | hu
      · exact not_isUnit_of_natDegree_pos (X - C γ) (by simp) hu
      · exact not_isUnit_of_natDegree_pos q (by omega) hu
    have hcomp_C : f.comp G_tilde = C (f.eval γ) := by rw [hG_eq, comp_C]
    obtain ⟨K, hHK⟩ := hdvd_comp
    rw [hcomp_C] at hHK
    have hC_ne : C (f.eval γ) ≠ 0 := C_ne_zero.mpr hfev
    have hH₁_ne : H₁ ≠ 0 := left_ne_zero_of_mul (hHK ▸ hC_ne)
    have hK_ne : K ≠ 0 := right_ne_zero_of_mul (hHK ▸ hC_ne)
    have hdeg_HK : H₁.natDegree + K.natDegree = 0 := by
      rw [← natDegree_mul hH₁_ne hK_ne, ← hHK, natDegree_C]
    have hH₁_deg0 : H₁.natDegree = 0 := by omega
    have hH₁_eq : H₁ = 1 := by
      rw [eq_C_of_natDegree_eq_zero hH₁_deg0, hH₁0, map_one]
    have hxi_C : ξ * C γ = L - 1 := by
      rw [← hG_eq, ← hLH₁, hH₁_eq]
    have hgam_eq : c ^ 2 * ad ^ 2 * γ = -(c * ad * a (d - 1)) := by
      have hc1 := congrArg (fun u : R[X] => u.coeff 1) hxi_C
      simp only [ξ, L, coeff_mul_C, coeff_C_mul_X, coeff_sub, coeff_one, one_ne_zero, ↓reduceIte,
        zero_sub] at hc1
      simpa only [sub_zero] using hc1
    have hL_eq : L = 1 + C γ * ξ := by
      simp only [L, ξ]
      rw [← mul_assoc, ← C_mul, mul_comm γ, hgam_eq, map_neg, neg_mul, sub_eq_add_neg]
    let Q : R[X] := ∑ i ∈ Finset.range (d + 1), C (a i) * X ^ (d - i) * (1 + C γ * X) ^ i
    have hQ_comp : Q.comp ξ = (C ad : R[X]).comp ξ := by
      simp only [Q, sum_comp, mul_comp, C_comp, X_comp, pow_comp, add_comp, one_comp, ← hL_eq,
        ← hCadH₁, hH₁_eq, mul_one]
    have hQ_eq : Q = C ad :=
      sub_eq_zero.mp (comp_eq_zero_of_natDegree_pos (hxi_deg ▸ zero_lt_one)
        (by rw [sub_comp, hQ_comp, sub_self]))
    have hQd := congrArg (fun u : R[X] => u.coeff d) hQ_eq
    have hd_ne : d ≠ 0 := by omega
    have hCd : (C ad : R[X]).coeff d = 0 := coeff_C_of_ne_zero hd_ne
    have hpow_coeff : ∀ k : ℕ, ((1 + C γ * X : R[X]) ^ k).coeff k = γ ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hle : (1 + C γ * X : R[X]).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
        have hdeg : ((1 + C γ * X : R[X]) ^ k).natDegree ≤ k :=
          natDegree_pow_le.trans (mul_le_of_le_one_right (Nat.zero_le k) hle)
        rw [pow_succ', one_add_mul, coeff_add,
          coeff_eq_zero_of_natDegree_lt (by omega : ((1 + C γ * X : R[X]) ^ k).natDegree < k + 1),
          zero_add, mul_assoc, coeff_C_mul, coeff_X_mul, ih, pow_succ']
    have hQd_sum : Q.coeff d = f.eval γ := by
      rw [eval_eq_sum_range' (by omega : f.natDegree < d + 1) γ]
      simp only [Q, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hdi : i + (d - i) = d := by omega
      have hcoeff : (X ^ (d - i) * (1 + C γ * X) ^ i).coeff d = ((1 + C γ * X) ^ i).coeff i := by
        nth_rw 2 [← hdi]
        exact coeff_X_pow_mul ((1 + C γ * X : R[X]) ^ i) (d - i) i
      rw [mul_assoc, coeff_C_mul, hcoeff, hpow_coeff]
    exact hfev (hQd_sum ▸ hQd.trans hCd)
  have hxi_ne : ξ ≠ 0 := ne_zero_of_natDegree_gt (hxi_deg ▸ zero_lt_one)
  have hG_ne : G_tilde ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < G_tilde.natDegree)
  have hxiG_deg : (-(ξ * G_tilde)).natDegree = 1 + G_tilde.natDegree := by
    rw [natDegree_neg, natDegree_mul hxi_ne hG_ne, hxi_deg]
  have hL_deg : L.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hH₁_eq : H₁ = -(ξ * G_tilde) + L := by
    rw [← hLH₁]
    ring
  have hL_lt : L.natDegree < (-(ξ * G_tilde)).natDegree := by omega
  have hH₁_deg : H₁.natDegree = 1 + G_tilde.natDegree := by
    rw [hH₁_eq, natDegree_add_eq_left_of_natDegree_lt hL_lt, hxiG_deg]
  have hH₁_le : H₁.natDegree ≤ d := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_sum_le _ _).trans
      (Finset.sup_le fun i hi => ?_)))
    · exact natDegree_pow_le.trans (by nlinarith)
    · rw [Finset.mem_range] at hi
      have h1 : (C (a i * c ^ (2 * (d - i)) * ad ^ (2 * (d - i) - 1)) * X ^ (d - i)).natDegree ≤
          d - i := (natDegree_C_mul_le _ _).trans (by simp)
      have h2 : (L ^ i).natDegree ≤ i := natDegree_pow_le.trans (by nlinarith)
      exact natDegree_mul_le.trans (by omega)
  have hcomp_deg : (f.comp G_tilde).natDegree = d * G_tilde.natDegree := by
    rw [natDegree_comp, hf]
  have hcomp_ne : f.comp G_tilde ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by nlinarith)
  have hlt : H₁.natDegree < (f.comp G_tilde).natDegree := by
    rw [hH₁_deg, hcomp_deg]
    nlinarith
  exact not_irreducible_of_dvd_of_natDegree_lt hcomp_ne hdvd_comp (by omega) hlt
    (hcomp G_tilde (by omega) (by omega))

/-- Over any integral domain `R` whose characteristic does not divide `d - 1`, no polynomial
`f : R[X]` of degree `d ≥ 3` is `(d - 1)`-superirreducible. -/
theorem not_isKSuperirreducible_pred_of_domain {R : Type*} [CommRing R] [IsDomain R]
    {d : ℕ} (hd : 3 ≤ d) (hchar : ¬ ringChar R ∣ d - 1) (f : R[X])
    (hf : f.natDegree = d) : ¬ IsKSuperirreducible (d - 1) f :=
  not_isKSuperirreducible_pred_of_cast_ne_zero hd (mt ringChar.dvd hchar) f hf

/-- Over any integral domain `R` whose characteristic does not divide `d - 1`, and over any field
of arbitrary characteristic, no polynomial `f : R[X]` of degree `d ≥ 3` is
`(d - 1)`-superirreducible. -/
theorem not_isKSuperirreducible_pred {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (hd : 3 ≤ d) (hR : ¬ ringChar R ∣ d - 1 ∨ IsField R) (f : R[X])
    (hf : f.natDegree = d) : ¬ IsKSuperirreducible (d - 1) f := by
  rcases hR with hchar | hfield
  · exact not_isKSuperirreducible_pred_of_domain hd hchar f hf
  · let _ : Field R := hfield.toField
    exact not_isKSuperirreducible_pred_of_field hd f hf

/-- Over `ℚ`, no polynomial of degree `d ≥ 3` is `(d - 1)`-superirreducible. -/
theorem not_isKSuperirreducible_pred_rat {d : ℕ} (hd : 3 ≤ d) (f : ℚ[X])
    (hf : f.natDegree = d) : ¬ IsKSuperirreducible (d - 1) f :=
  not_isKSuperirreducible_pred_of_field hd f hf

/-- Over `ℤ`, no polynomial of degree `d ≥ 3` is `(d - 1)`-superirreducible. -/
theorem not_isKSuperirreducible_pred_int {d : ℕ} (hd : 3 ≤ d) (f : ℤ[X])
    (hf : f.natDegree = d) : ¬ IsKSuperirreducible (d - 1) f :=
  not_isKSuperirreducible_pred_of_cast_ne_zero hd (by exact_mod_cast (by omega : d - 1 ≠ 0)) f hf

/-- No cubic polynomial over `ℚ` is `2`-superirreducible. -/
theorem not_isKSuperirreducible_two_cubic_rat (f : ℚ[X]) (hf : f.natDegree = 3) :
    ¬ IsKSuperirreducible 2 f :=
  not_isKSuperirreducible_pred_rat (by omega) f hf

/-- No cubic polynomial over `ℤ` is `2`-superirreducible. -/
theorem not_isKSuperirreducible_two_cubic_int (f : ℤ[X]) (hf : f.natDegree = 3) :
    ¬ IsKSuperirreducible 2 f :=
  not_isKSuperirreducible_pred_int (by omega) f hf

/-- Over any integral domain `R` with `¬ ringChar R ∣ 2` (or any field of arbitrary
characteristic), no polynomial `f : R[X]` with `1 ≤ f.natDegree < 4` is `2`-superirreducible
(Section 1, line 330). -/
theorem not_isKSuperirreducible_two_of_natDegree_lt_four {R : Type*} [CommRing R] [IsDomain R]
    (hR : ¬ ringChar R ∣ 2 ∨ IsField R) {f : R[X]} (h1 : 1 ≤ f.natDegree)
    (h4 : f.natDegree < 4) : ¬ IsKSuperirreducible 2 f := by
  rcases (by omega : f.natDegree = 1 ∨ f.natDegree = 2 ∨ f.natDegree = 3) with hd1 | hd2 | hd3
  · exact not_isKSuperirreducible_two_linear hd1
  · exact not_isKSuperirreducible_two_quadratic hd2
  · exact not_isKSuperirreducible_pred (d := 3) (by decide) hR f hd3

end SchinzelNonExistence

section PolynomialNormAndComposition

/-- The `F[X]`-algebra structure on `K[X]` induced by `Polynomial.mapRingHom (algebraMap F K)`. -/
scoped instance polynomialAlgebra {F K : Type*} [CommRing F] [CommRing K] [Algebra F K] :
    Algebra F[X] K[X] :=
  (Polynomial.mapRingHom (algebraMap F K)).toAlgebra

/-- Relative polynomial norm `N_{K/F}(h) : F[X]` of a polynomial `h : K[X]` for a finite field
extension `K / F`, defined as `Algebra.norm F[X] h`. -/
def polyNorm (K : Type*) {F : Type*} [Field K] [Field F] [Algebra F K] (h : K[X]) : F[X] :=
  Algebra.norm F[X] h

/-- Unfolding lemma for `polyNorm`. -/
theorem polyNorm_def (K : Type*) {F : Type*} [Field K] [Field F] [Algebra F K] (h : K[X]) :
    polyNorm K h = Algebra.norm F[X] h := by
  rfl

/-- The polynomial norm of `1` is `1`. -/
@[simp]
theorem polyNorm_one {K F : Type*} [Field K] [Field F] [Algebra F K] :
    (polyNorm K (1 : K[X]) : F[X]) = 1 :=
  map_one _

/-- The polynomial norm is multiplicative. -/
@[simp]
theorem polyNorm_mul {K F : Type*} [Field K] [Field F] [Algebra F K] (h₁ h₂ : K[X]) :
    (polyNorm K (h₁ * h₂) : F[X]) = polyNorm K h₁ * polyNorm K h₂ :=
  map_mul _ h₁ h₂

/-- The polynomial norm commutes with natural-number powers. -/
@[simp]
theorem polyNorm_pow {K F : Type*} [Field K] [Field F] [Algebra F K] (h : K[X]) (n : ℕ) :
    (polyNorm K (h ^ n) : F[X]) = polyNorm K h ^ n :=
  map_pow _ h n

/-- The polynomial norm commutes with finite products. -/
theorem polyNorm_prod {K F ι : Type*} [Field K] [Field F] [Algebra F K]
    (s : Finset ι) (h : ι → K[X]) :
    (polyNorm K (∏ i ∈ s, h i) : F[X]) = ∏ i ∈ s, polyNorm K (h i) :=
  map_prod _ h s

private def polyCoord {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    (b : Module.Basis ι F K) (i : ι) (h : K[X]) : F[X] :=
  ∑ n ∈ h.support, C (b.coord i (h.coeff n)) * X ^ n

private lemma polyCoord_coeff {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    (b : Module.Basis ι F K) (i : ι) (h : K[X]) (n : ℕ) :
    (polyCoord b i h).coeff n = b.coord i (h.coeff n) := by
  simp only [polyCoord, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  by_cases hn : n ∈ h.support
  · simp [hn]
  · simp [hn, notMem_support_iff.mp hn]

private def polyBasis {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] (b : Module.Basis ι F K) : Module.Basis ι F[X] K[X] :=
  Module.Basis.ofEquivFun
    { toFun := fun h i => polyCoord b i h
      invFun := fun v => ∑ i : ι, (v i).map (algebraMap F K) * C (b i)
      map_add' := fun h₁ h₂ => funext fun i => by
        ext n
        simp [polyCoord_coeff, map_add]
      map_smul' := fun P h => funext fun i => by
        ext n
        change (polyCoord b i (P.map (algebraMap F K) * h)).coeff n =
          (P * polyCoord b i h).coeff n
        rw [polyCoord_coeff, coeff_mul, coeff_mul, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul, polyCoord_coeff]
      left_inv := fun h => by
        ext n
        simp only [finsetSum_coeff, coeff_mul_C, coeff_map, polyCoord_coeff, ← Algebra.smul_def]
        exact b.sum_repr (h.coeff n)
      right_inv := fun v => funext fun j => by
        ext n
        rw [polyCoord_coeff]
        have hcoeff :
            (∑ i : ι, (v i).map (algebraMap F K) * C (b i)).coeff n =
              ∑ i : ι, (v i).coeff n • b i := by
          simp [Algebra.smul_def]
        change b.equivFun ((∑ i : ι, (v i).map (algebraMap F K) * C (b i)).coeff n) j =
          (v j).coeff n
        rw [hcoeff, ← b.equivFun_symm_apply, b.equivFun.apply_symm_apply] }

/-- The polynomial norm of `P.map (algebraMap F K)` equals `P ^ Module.finrank F K`. -/
theorem polyNorm_algebraMap {K F : Type*} [Field K] [Field F] [Algebra F K]
    [FiniteDimensional F K] (P : F[X]) :
    polyNorm K (P.map (algebraMap F K)) = P ^ Module.finrank F K := by
  classical
  let b := Module.Free.chooseBasis F K
  change Algebra.norm F[X] (algebraMap F[X] K[X] P) = P ^ Module.finrank F K
  rw [Algebra.norm_algebraMap_of_basis (polyBasis b) P, Module.finrank_eq_card_chooseBasisIndex]

/-- For a finite field extension `K / F`, `P : F[X]`, and `α : K`, the polynomial norm of
`P.map (algebraMap F K) - C α` equals `(Algebra.lmul F K α).charpoly.comp P`. -/
theorem polyNorm_sub_C_apply {K F : Type*} [Field K] [Field F] [Algebra F K]
    [FiniteDimensional F K] (P : F[X]) (α : K) :
    polyNorm K (P.map (algebraMap F K) - C α) = (Algebra.lmul F K α).charpoly.comp P := by
  classical
  let b := Module.Free.chooseBasis F K
  let bP := polyBasis b
  have hbP_apply : ∀ i, bP i = C (b i) := by
    intro i
    apply bP.repr.injective
    ext j n
    rw [Module.Basis.repr_self]
    have hrepr : bP.repr (C (b i)) j = polyCoord b j (C (b i)) :=
      Module.Basis.ofEquivFun_repr_apply _ (C (b i)) j
    rw [hrepr, polyCoord_coeff]
    cases n with
    | zero =>
      rw [coeff_C_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, Finsupp.single_apply]
      by_cases hij : i = j <;> simp [hij]
    | succ n =>
      rw [coeff_C_succ, map_zero, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij
        simp [coeff_one]
      · simp [hij]
  have hmat : Algebra.leftMulMatrix bP (P.map (algebraMap F K) - C α) =
      (Matrix.charmatrix (Algebra.leftMulMatrix b α)).map (eval₂RingHom C P) := by
    refine Matrix.ext fun i j => ?_
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, hbP_apply j]
    change (bP.repr ((P.map (algebraMap F K) - C α) * C (b j))) i = _
    rw [sub_mul, map_sub]
    have h1 : (bP.repr (P.map (algebraMap F K) * C (b j))) i = if i = j then P else 0 := by
      have hsmul : P.map (algebraMap F K) * C (b j) = P • bP j := by
        rw [hbP_apply j]
        rfl
      rw [hsmul, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    have h2 : (bP.repr (C α * C (b j))) i = C (Algebra.leftMulMatrix b α i j) := by
      rw [← C_mul]
      ext n
      have hrepr : bP.repr (C (α * b j)) i = polyCoord b i (C (α * b j)) :=
        Module.Basis.ofEquivFun_repr_apply _ (C (α * b j)) i
      rw [hrepr, polyCoord_coeff]
      cases n with
      | zero => simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      | succ n => simp
    rw [Finsupp.sub_apply, h1, h2]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix_apply_eq]
    · simp [hij]
  rw [polyNorm, Algebra.norm_eq_matrix_det bP, hmat, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← Matrix.charpoly]
  change (eval₂RingHom C P) (LinearMap.toMatrix b b (Algebra.lmul F K α)).charpoly =
    (Algebra.lmul F K α).charpoly.comp P
  rw [LinearMap.charpoly_toMatrix]
  rfl

/-- For a monic irreducible polynomial `h : K[X]` in a finite field extension `K / F`, the
polynomial norm `polyNorm K h` equals `minpoly F β ^ Module.finrank F⟮β⟯ (AdjoinRoot h)`, where
`β = AdjoinRoot.root h`. -/
theorem polyNorm_monic_irreducible_eq_minpoly {K F : Type*} [Field K] [Field F]
    [Algebra F K] [FiniteDimensional F K] {h : K[X]} (hmon : h.Monic)
    (hirr : Irreducible h) :
    let _ : Fact (Irreducible h) := ⟨hirr⟩
    polyNorm K h =
      minpoly F (AdjoinRoot.root h) ^ Module.finrank F⟮AdjoinRoot.root h⟯ (AdjoinRoot h) := by
  classical
  dsimp only
  have : Fact (Irreducible h) := ⟨hirr⟩
  let M := AdjoinRoot h
  let β : M := AdjoinRoot.root h
  have : Module.Finite K M := hmon.finite_adjoinRoot
  have : FiniteDimensional F M := FiniteDimensional.trans F K M
  have htower : IsScalarTower F[X] K[X] M[X] := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    ext p
    · simp [IsScalarTower.algebraMap_apply F K M]
    · simp
  let bM := Module.Free.chooseBasis K M
  have : Module.Free F[X] K[X] := Module.Free.of_basis (polyBasis (Module.Free.chooseBasis F K))
  have : Module.Free K[X] M[X] := Module.Free.of_basis (polyBasis bM)
  have hnorm_K : Algebra.norm K[X] (X - C β) = h := by
    have h1 : Algebra.norm K[X] (X - C β) = (Algebra.lmul K M β).charpoly := by
      have hsub := polyNorm_sub_C_apply (K := M) (F := K) X β
      simpa [polyNorm] using hsub
    have h2 : (Algebra.lmul K M β).charpoly = h := by
      rw [Algebra.charpoly_lmul_eq_minpoly_pow β, AdjoinRoot.minpoly_root hmon.ne_zero,
        hmon.leadingCoeff, inv_one, map_one, mul_one]
      have htopK : K⟮β⟯ = ⊤ := by
        rw [eq_top_iff]
        rintro x -
        have hx : x ∈ (⊤ : Subalgebra K M) := trivial
        rw [← AdjoinRoot.adjoinRoot_eq_top] at hx
        exact Algebra.adjoin_le
          (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self K β)) hx
      rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr htopK, pow_one]
    exact h1.trans h2
  have hnorm_F : Algebra.norm F[X] (X - C β) =
      minpoly F β ^ Module.finrank F⟮β⟯ M := by
    have h1 : Algebra.norm F[X] (X - C β) = (Algebra.lmul F M β).charpoly := by
      have hsub := polyNorm_sub_C_apply (K := M) (F := F) X β
      simpa [polyNorm] using hsub
    exact h1.trans (Algebra.charpoly_lmul_eq_minpoly_pow β)
  have hLHS : polyNorm K h = Algebra.norm F[X] (X - C β) :=
    (congrArg (Algebra.norm F[X]) hnorm_K.symm).trans
      (Algebra.norm_norm (R := F[X]) (S := K[X]) (a := X - C β))
  exact hLHS.trans hnorm_F

private def adjoinRootEquivOfAdjoinEqTop {E : Type*} [Field E] [Algebra ℚ E]
    {f : ℚ[X]} (hf_irr : Irreducible f) {x : E} (hx : aeval x f = 0)
    (hx_top : ℚ⟮x⟯ = ⊤) : AdjoinRoot f ≃ₐ[ℚ] E := by
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  let φ : AdjoinRoot f →ₐ[ℚ] E := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ E) x hx
  have hsurj : Function.Surjective φ := by
    have hrange : φ.fieldRange = ⊤ := by
      rw [eq_top_iff, ← hx_top, IntermediateField.adjoin_simple_le_iff]
      exact ⟨AdjoinRoot.root f, AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ E) x hx⟩
    intro y
    exact (hrange ▸ Set.mem_univ y : y ∈ φ.fieldRange)
  exact AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, hsurj⟩

private lemma isUnit_of_natDegree_eq_zero_of_ne_zero {F : Type*} [Field F] {p : F[X]}
    (hp0 : p ≠ 0) (hp : p.natDegree = 0) : IsUnit p := by
  rw [eq_C_of_natDegree_eq_zero hp]
  exact isUnit_C.mpr (Ne.isUnit (fun h => hp0 (by rw [eq_C_of_natDegree_eq_zero hp, h, map_zero])))

private lemma adjoin_coe_eq_top {f : ℚ[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    {α : f.SplittingField} (hα : aeval α f = 0) :
    let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
    aeval α₀ f = 0 ∧ minpoly ℚ α₀ = f ∧ ℚ⟮α₀⟯ = ⊤ := by
  intro α₀
  have hα₀ : aeval α₀ f = 0 := by
    apply Subtype.ext
    change (ℚ⟮α⟯).val (aeval α₀ f) = 0
    rw [← aeval_algHom_apply]
    exact hα
  have hα_int : IsIntegral ℚ α := ⟨f, hf_mon, hα⟩
  have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int
  have hmin0 : minpoly ℚ α₀ = f := (minpoly.eq_of_irreducible_of_monic hf_irr hα₀ hf_mon).symm
  have hfin : Module.finrank ℚ ℚ⟮α⟯ = f.natDegree := by
    rw [IntermediateField.adjoin.finrank hα_int,
      ← minpoly.eq_of_irreducible_of_monic hf_irr hα hf_mon]
  have hmul := minpoly.natDegree_mul_finrank_adjoin (K := ℚ) α₀
  rw [hmin0, hfin] at hmul
  have h1 : Module.finrank ℚ⟮α₀⟯ ℚ⟮α⟯ = 1 :=
    Nat.eq_of_mul_eq_mul_left hf_irr.natDegree_pos (hmul.trans (mul_one _).symm)
  exact ⟨hα₀, hmin0, IntermediateField.finrank_eq_one_iff_eq_top.mp h1⟩

private lemma natDegree_map_sub_C_eq_two {K : Type*} [Field K] [Algebra ℚ K]
    (g : ℚ[X]) (hg : g.natDegree = 2) (α₀ : K) :
    (g.map (algebraMap ℚ K) - C α₀).natDegree = 2 := by
  have hmap_deg : (g.map (algebraMap ℚ K)).natDegree = 2 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, hg]
  have hC_lt : (C α₀).natDegree < (g.map (algebraMap ℚ K)).natDegree := by
    rw [natDegree_C, hmap_deg]
    omega
  exact (natDegree_sub_eq_left_of_natDegree_lt hC_lt).trans hmap_deg

/-- For a monic irreducible polynomial `f : ℚ[X]`, a primitive element `α : K` (`ℚ⟮α⟯ = ⊤`)
with `aeval α f = 0`, and a quadratic polynomial `g : ℚ[X]`, the composition `f.comp g` is
reducible over `ℚ` if and only if `g(t) = α` has a root in `K`. -/
theorem not_irreducible_comp_iff_exists_root_of_adjoin_eq_top {K : Type*} [Field K]
    [Algebra ℚ K] {f : ℚ[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    {α : K} (hα : aeval α f = 0) (hadj : ℚ⟮α⟯ = ⊤) {g : ℚ[X]} (hg : g.natDegree = 2) :
    ¬ Irreducible (f.comp g) ↔ ∃ β : K, aeval β g = α := by
  have hα_int : IsIntegral ℚ α := ⟨f, hf_mon, hα⟩
  have hfd_adj : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int
  let e_top : ℚ⟮α⟯ ≃ₗ[ℚ] K :=
    { toFun := (↑)
      invFun := fun x => ⟨x, hadj ▸ trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℚ K := Module.Finite.equiv e_top
  have hfinK : Module.finrank ℚ K = f.natDegree := by
    rw [← e_top.finrank_eq, IntermediateField.adjoin.finrank hα_int,
      ← minpoly.eq_of_irreducible_of_monic hf_irr hα hf_mon]
  have hf_pos : 0 < f.natDegree := hf_irr.natDegree_pos
  have hcomp_deg : (f.comp g).natDegree = f.natDegree * 2 := by rw [natDegree_comp, hg]
  have hcomp_ne : f.comp g ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  constructor
  · intro hnot
    have hcomp_nu : ¬ IsUnit (f.comp g) := not_isUnit_of_natDegree_pos _ (by omega)
    rw [irreducible_iff, not_and_or] at hnot
    rcases hnot with hu | hfac
    · exact absurd (not_not.mp hu) hcomp_nu
    · push Not at hfac
      obtain ⟨p, q, hpq, hpu, hqu⟩ := hfac
      have hp0 : p ≠ 0 := left_ne_zero_of_mul (hpq ▸ hcomp_ne)
      have hq0 : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hcomp_ne)
      have hpq_deg : p.natDegree + q.natDegree = f.natDegree * 2 := by
        rw [← natDegree_mul hp0 hq0, ← hpq, hcomp_deg]
      have hp_pos : 0 < p.natDegree :=
        Nat.pos_of_ne_zero fun h => hpu (isUnit_of_natDegree_eq_zero_of_ne_zero hp0 h)
      have hq_pos : 0 < q.natDegree :=
        Nat.pos_of_ne_zero fun h => hqu (isUnit_of_natDegree_eq_zero_of_ne_zero hq0 h)
      let r : ℚ[X] := if p.natDegree ≤ f.natDegree then p else q
      have hr_dvd : r ∣ f.comp g := by
        dsimp only [r]
        split_ifs
        · exact ⟨q, hpq⟩
        · exact ⟨p, hpq.trans (mul_comm p q)⟩
      have hr0 : r ≠ 0 := by
        dsimp only [r]
        split_ifs <;> assumption
      have hr_nu : ¬ IsUnit r := by
        dsimp only [r]
        split_ifs <;> assumption
      have hr_le : r.natDegree ≤ f.natDegree := by
        dsimp only [r]
        split_ifs <;> omega
      obtain ⟨P, hP_irr, hPr⟩ := WfDvdMonoid.exists_irreducible_factor hr_nu hr0
      have hP_dvd : P ∣ f.comp g := hPr.trans hr_dvd
      have hP_le : P.natDegree ≤ f.natDegree := (natDegree_le_of_dvd hPr hr0).trans hr_le
      have : Fact (Irreducible P) := ⟨hP_irr⟩
      let L := AdjoinRoot P
      let β₀ : L := AdjoinRoot.root P
      let α₀ : L := aeval β₀ g
      have hα₀ : aeval α₀ f = 0 := by
        obtain ⟨Q, hQ⟩ := hP_dvd
        dsimp only [α₀, β₀]
        rw [← aeval_comp, hQ, map_mul, aeval_def,
          Subsingleton.elim (algebraMap ℚ L) (AdjoinRoot.of P), AdjoinRoot.eval₂_root, zero_mul]
      have hmin₀ : minpoly ℚ α₀ = f := (minpoly.eq_of_irreducible_of_monic hf_irr hα₀ hf_mon).symm
      have hfinL : Module.finrank ℚ L = P.natDegree := by
        rw [PowerBasis.finrank (AdjoinRoot.powerBasis hP_irr.ne_zero), AdjoinRoot.powerBasis_dim]
      have : FiniteDimensional ℚ L := (AdjoinRoot.powerBasis hP_irr.ne_zero).finite
      have hmul := minpoly.natDegree_mul_finrank_adjoin (K := ℚ) α₀
      rw [hmin₀, hfinL] at hmul
      have hfin_pos : 0 < Module.finrank ℚ⟮α₀⟯ L := Module.finrank_pos
      have hfin1 : Module.finrank ℚ⟮α₀⟯ L = 1 := by nlinarith
      have hadj₀ : ℚ⟮α₀⟯ = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp hfin1
      let eK := adjoinRootEquivOfAdjoinEqTop hf_irr hα hadj
      let eL := adjoinRootEquivOfAdjoinEqTop hf_irr hα₀ hadj₀
      refine ⟨eK (eL.symm β₀), ?_⟩
      have hφ_α₀ : eK (eL.symm α₀) = α := by
        have h1 : eL (AdjoinRoot.root f) = α₀ :=
          AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ L) α₀ hα₀
        rw [← h1, eL.symm_apply_apply]
        exact AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ K) α hα
      rw [← AlgEquiv.coe_toAlgHom, aeval_algHom_apply, ← AlgEquiv.coe_toAlgHom, aeval_algHom_apply]
      exact hφ_α₀
  · rintro ⟨β, rfl⟩
    have hβ_int : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
    let m := minpoly ℚ β
    have hm_irr : Irreducible m := minpoly.irreducible hβ_int
    have hm_pos : 0 < m.natDegree := hm_irr.natDegree_pos
    have hm_le : m.natDegree ≤ f.natDegree := by
      rw [← hfinK]
      exact Nat.le_of_dvd Module.finrank_pos (minpoly.natDegree_dvd_finrank β)
    have hm_dvd : m ∣ f.comp g := minpoly.dvd ℚ β (by rw [aeval_comp]; exact hα)
    exact not_irreducible_of_dvd_of_natDegree_lt hcomp_ne hm_dvd hm_pos (by omega)

/-- For a monic irreducible polynomial `f : ℚ[X]` with root `α : f.SplittingField` and a
quadratic polynomial `g : ℚ[X]`, the composition `f.comp g` is reducible over `ℚ` if and only
if `g(t) = α` has a solution in `ℚ⟮α⟯`. -/
theorem not_irreducible_comp_iff_exists_root_quadratic {f : ℚ[X]} (hf_mon : f.Monic)
    (hf_irr : Irreducible f) {α : f.SplittingField} (hα : aeval α f = 0) {g : ℚ[X]}
    (hg : g.natDegree = 2) :
    ¬ Irreducible (f.comp g) ↔ ∃ β : ℚ⟮α⟯, aeval (β : f.SplittingField) g = α := by
  obtain ⟨hα₀, _, hadj⟩ := adjoin_coe_eq_top hf_mon hf_irr hα
  rw [not_irreducible_comp_iff_exists_root_of_adjoin_eq_top hf_mon hf_irr hα₀ hadj hg]
  refine exists_congr fun β => ?_
  rw [← Subtype.coe_inj]
  change (ℚ⟮α⟯).val (aeval β g) = α ↔ aeval (β : f.SplittingField) g = α
  rw [← aeval_algHom_apply]
  rfl

/-- Equivalent characterization of `2`-superirreducibility over `ℚ` (Section 4): a monic
irreducible polynomial `f : ℚ[X]` with root `α : f.SplittingField` is `2`-superirreducible over
`ℚ` if and only if for every quadratic `g : ℚ[X]`, `g(t) = α` has no solution in `ℚ⟮α⟯`. -/
theorem isKSuperirreducible_two_iff_forall_quadratic_ne_root {f : ℚ[X]} (hf_mon : f.Monic)
    (hf_irr : Irreducible f) {α : f.SplittingField} (hα : aeval α f = 0) :
    IsKSuperirreducible 2 f ↔
      ∀ g : ℚ[X], g.natDegree = 2 → ∀ β : ℚ⟮α⟯, aeval (β : f.SplittingField) g ≠ α := by
  constructor
  · intro hsup g hg β hβ
    exact (not_irreducible_comp_iff_exists_root_quadratic hf_mon hf_irr hα hg).mpr ⟨β, hβ⟩
      (((isKSuperirreducible_iff 2 f).mp hsup).2 g (by omega) (by omega))
  · intro hno
    rw [isKSuperirreducible_iff]
    refine ⟨hf_irr, fun g hg0 hg2 => ?_⟩
    rcases (by omega : g.natDegree = 1 ∨ g.natDegree = 2) with hg1 | hg2'
    · exact ((isKSuperirreducible_iff 1 f).mp (Irreducible.isKSuperirreducible_one hf_irr)).2
        g (by omega) (by omega)
    · by_contra hred
      obtain ⟨β, hβ⟩ :=
        (not_irreducible_comp_iff_exists_root_quadratic hf_mon hf_irr hα hg2').mp hred
      exact hno g hg2' β hβ

private lemma polyNorm_sub_root_eq_comp {f : ℚ[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    {α : f.SplittingField} (hα : aeval α f = 0) (g : ℚ[X]) :
    (polyNorm ℚ⟮α⟯ (g.map (algebraMap ℚ ℚ⟮α⟯) -
      C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯)) : ℚ[X]) = f.comp g := by
  have hα_int : IsIntegral ℚ α := ⟨f, hf_mon, hα⟩
  have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int
  let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
  obtain ⟨_, hmin₀, hadj⟩ := adjoin_coe_eq_top hf_mon hf_irr hα
  have h1 : Module.finrank ℚ⟮α₀⟯ ℚ⟮α⟯ = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr hadj
  rw [polyNorm_sub_C_apply, Algebra.charpoly_lmul_eq_minpoly_pow, hmin₀, h1, pow_one]

private lemma mem_adjoin_simple_aeval {F E : Type*} [Field F] [Field E] [Algebra F E]
    (x : E) (p : F[X]) : aeval x p ∈ F⟮x⟯ := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact F⟮x⟯.algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact mul_mem (F⟮x⟯.algebraMap_mem a)
      (pow_mem (IntermediateField.mem_adjoin_simple_self F x) (n + 1))

private lemma monic_and_irreducible_polyNorm_of_dvd_sub {f : ℚ[X]} (hf_mon : f.Monic)
    (hf_irr : Irreducible f) {α : f.SplittingField} (hα : aeval α f = 0) (g : ℚ[X])
    {h₀ : ℚ⟮α⟯[X]} (hmon : h₀.Monic) (hirr : Irreducible h₀)
    (hdvd : h₀ ∣ g.map (algebraMap ℚ ℚ⟮α⟯) -
      C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯)) :
    let _ : Fact (Irreducible h₀) := ⟨hirr⟩
    ℚ⟮AdjoinRoot.root h₀⟯ = (⊤ : IntermediateField ℚ (AdjoinRoot h₀)) ∧
      (polyNorm ℚ⟮α⟯ h₀ : ℚ[X]) = minpoly ℚ (AdjoinRoot.root h₀) ∧
      (polyNorm ℚ⟮α⟯ h₀ : ℚ[X]).Monic ∧ Irreducible (polyNorm ℚ⟮α⟯ h₀ : ℚ[X]) := by
  dsimp only
  have hα_int : IsIntegral ℚ α := ⟨f, hf_mon, hα⟩
  have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int
  have : Fact (Irreducible h₀) := ⟨hirr⟩
  let M := AdjoinRoot h₀
  let β : M := AdjoinRoot.root h₀
  have hnorm_eq : polyNorm ℚ⟮α⟯ h₀ = minpoly ℚ β ^ Module.finrank ℚ⟮β⟯ M :=
    polyNorm_monic_irreducible_eq_minpoly hmon hirr
  have hβ_int : IsIntegral ℚ β := by
    have : Module.Finite ℚ⟮α⟯ M := hmon.finite_adjoinRoot
    have : FiniteDimensional ℚ M := FiniteDimensional.trans ℚ ℚ⟮α⟯ M
    exact Algebra.IsIntegral.isIntegral β
  let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
  obtain ⟨hα₀, _, hadj₀⟩ := adjoin_coe_eq_top hf_mon hf_irr hα
  let e := adjoinRootEquivOfAdjoinEqTop hf_irr hα₀ hadj₀
  have hmk : ∀ q : ℚ[X], e (AdjoinRoot.mk f q) = aeval α₀ q := fun q =>
    AdjoinRoot.liftAlgHom_mk f (Algebra.ofId ℚ ℚ⟮α⟯) α₀ hα₀ q
  have htop : ℚ⟮β⟯ = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hα₀_mem : algebraMap ℚ⟮α⟯ M α₀ ∈ ℚ⟮β⟯ := by
      have hev : aeval β (g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀) = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
        exact hdvd
      rw [map_sub, aeval_map_algebraMap, aeval_C, sub_eq_zero] at hev
      rw [← hev]
      exact mem_adjoin_simple_aeval β g
    have hK_mem : ∀ k : ℚ⟮α⟯, algebraMap ℚ⟮α⟯ M k ∈ ℚ⟮β⟯ := by
      intro k
      obtain ⟨y, rfl⟩ := e.surjective k
      induction y using AdjoinRoot.induction_on with
      | ih q =>
        rw [hmk]
        induction q using Polynomial.induction_on with
        | C r =>
          rw [aeval_C, ← IsScalarTower.algebraMap_apply ℚ ℚ⟮α⟯ M]
          exact ℚ⟮β⟯.algebraMap_mem r
        | add p q hp hq =>
          rw [map_add, map_add]
          exact add_mem hp hq
        | monomial n r _ =>
          rw [map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow,
            ← IsScalarTower.algebraMap_apply ℚ ℚ⟮α⟯ M]
          exact mul_mem (ℚ⟮β⟯.algebraMap_mem r) (pow_mem hα₀_mem (n + 1))
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      rw [← AdjoinRoot.aeval_eq]
      induction q using Polynomial.induction_on with
      | C a =>
        rw [aeval_C]
        exact hK_mem a
      | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | monomial n a _ =>
        rw [map_mul, map_pow, aeval_C, aeval_X]
        exact mul_mem (hK_mem a) (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ β) (n + 1))
  have hfin1 : Module.finrank ℚ⟮β⟯ M = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr htop
  rw [hnorm_eq, hfin1, pow_one]
  exact ⟨htop, rfl, minpoly.monic hβ_int, minpoly.irreducible hβ_int⟩

/-- Distinct monic irreducible divisors of `g(t) - α` over `ℚ⟮α⟯` have distinct polynomial norms
over `ℚ` (Theorem 4.2). -/
theorem eq_of_polyNorm_eq_of_dvd_sub {f : ℚ[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    {α : f.SplittingField} (hα : aeval α f = 0) (g : ℚ[X]) {h₁ h₂ : ℚ⟮α⟯[X]}
    (hmon₁ : h₁.Monic) (hirr₁ : Irreducible h₁)
    (hdvd₁ : h₁ ∣ g.map (algebraMap ℚ ℚ⟮α⟯) -
      C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯))
    (hmon₂ : h₂.Monic) (hirr₂ : Irreducible h₂)
    (hdvd₂ : h₂ ∣ g.map (algebraMap ℚ ℚ⟮α⟯) -
      C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯))
    (hnorm : (polyNorm ℚ⟮α⟯ h₁ : ℚ[X]) = polyNorm ℚ⟮α⟯ h₂) : h₁ = h₂ := by
  have : Fact (Irreducible h₁) := ⟨hirr₁⟩
  have : Fact (Irreducible h₂) := ⟨hirr₂⟩
  obtain ⟨htop₁, hmin₁, _, hP_irr⟩ :=
    monic_and_irreducible_polyNorm_of_dvd_sub hf_mon hf_irr hα g hmon₁ hirr₁ hdvd₁
  obtain ⟨htop₂, hmin₂, _, _⟩ :=
    monic_and_irreducible_polyNorm_of_dvd_sub hf_mon hf_irr hα g hmon₂ hirr₂ hdvd₂
  let P : ℚ[X] := polyNorm ℚ⟮α⟯ h₁
  let M₁ := AdjoinRoot h₁
  let M₂ := AdjoinRoot h₂
  let β₁ : M₁ := AdjoinRoot.root h₁
  let β₂ : M₂ := AdjoinRoot.root h₂
  have hβ₁_P : aeval β₁ P = 0 := by rw [show P = minpoly ℚ β₁ from hmin₁, minpoly.aeval]
  have hβ₂_P : aeval β₂ P = 0 := by
    rw [show P = minpoly ℚ β₂ from hnorm.trans hmin₂, minpoly.aeval]
  let e₁ := adjoinRootEquivOfAdjoinEqTop hP_irr hβ₁_P htop₁
  let e₂ := adjoinRootEquivOfAdjoinEqTop hP_irr hβ₂_P htop₂
  let ψ : M₁ ≃ₐ[ℚ] M₂ := e₁.symm.trans e₂
  have hψ_β₁ : ψ β₁ = β₂ := by
    have he₁ : e₁ (AdjoinRoot.root P) = β₁ :=
      AdjoinRoot.liftAlgHom_root P (Algebra.ofId ℚ M₁) β₁ hβ₁_P
    rw [show ψ β₁ = e₂ (e₁.symm β₁) from rfl, ← he₁, e₁.symm_apply_apply]
    exact AdjoinRoot.liftAlgHom_root P (Algebra.ofId ℚ M₂) β₂ hβ₂_P
  let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
  have hev₁ : aeval β₁ g = algebraMap ℚ⟮α⟯ M₁ α₀ := by
    have h0 : aeval β₁ (g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hdvd₁
    rwa [map_sub, aeval_map_algebraMap, aeval_C, sub_eq_zero] at h0
  have hev₂ : aeval β₂ g = algebraMap ℚ⟮α⟯ M₂ α₀ := by
    have h0 : aeval β₂ (g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hdvd₂
    rwa [map_sub, aeval_map_algebraMap, aeval_C, sub_eq_zero] at h0
  have hψ_aeval : ∀ (x : M₁) (q : ℚ[X]), ψ (aeval x q) = aeval (ψ x) q :=
    fun x q => (aeval_algHom_apply ψ.toAlgHom x q).symm
  have hψ_α₀ : ψ (algebraMap ℚ⟮α⟯ M₁ α₀) = algebraMap ℚ⟮α⟯ M₂ α₀ := by
    rw [← hev₁, hψ_aeval, hψ_β₁, hev₂]
  obtain ⟨hα₀, _, hadj₀⟩ := adjoin_coe_eq_top hf_mon hf_irr hα
  let eα := adjoinRootEquivOfAdjoinEqTop hf_irr hα₀ hadj₀
  have hcomp_alg : ψ.toRingHom.comp (algebraMap ℚ⟮α⟯ M₁) = algebraMap ℚ⟮α⟯ M₂ := by
    ext k
    obtain ⟨y, rfl⟩ := eα.surjective k
    induction y using AdjoinRoot.induction_on with
    | ih q =>
      have hmk_q : eα (AdjoinRoot.mk f q) =
          @aeval ℚ ↥ℚ⟮α⟯ _ _ DivisionRing.toRatAlgebra α₀ q :=
        AdjoinRoot.liftAlgHom_mk f (Algebra.ofId ℚ ℚ⟮α⟯) α₀ hα₀ q
      have halg : (ℚ⟮α⟯.algebra' : Algebra ℚ ↥ℚ⟮α⟯) = DivisionRing.toRatAlgebra :=
        Subsingleton.elim _ _
      have hmk_q' : eα (AdjoinRoot.mk f q) = aeval α₀ q := by
        rw [hmk_q, ← halg]
      have hm₁ : algebraMap ℚ⟮α⟯ M₁ (aeval α₀ q) = aeval (algebraMap ℚ⟮α⟯ M₁ α₀) q :=
        (aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℚ⟮α⟯ M₁) α₀ q).symm
      have hm₂ : algebraMap ℚ⟮α⟯ M₂ (aeval α₀ q) = aeval (algebraMap ℚ⟮α⟯ M₂ α₀) q :=
        (aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℚ⟮α⟯ M₂) α₀ q).symm
      change ψ (algebraMap ℚ⟮α⟯ M₁ (eα (AdjoinRoot.mk f q))) =
        algebraMap ℚ⟮α⟯ M₂ (eα (AdjoinRoot.mk f q))
      rw [hmk_q', hm₁, hm₂, hψ_aeval, hψ_α₀]
  have hmk₂ : AdjoinRoot.mk h₂ h₁ = 0 := by
    rw [← AdjoinRoot.aeval_eq, aeval_def, ← hcomp_alg]
    change eval₂ (ψ.toRingHom.comp (algebraMap ℚ⟮α⟯ M₁)) β₂ h₁ = 0
    rw [← hψ_β₁]
    change eval₂ (ψ.toRingHom.comp (algebraMap ℚ⟮α⟯ M₁)) (ψ.toRingHom β₁) h₁ = 0
    rw [← Polynomial.hom_eval₂, ← aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hdvd_21 : h₂ ∣ h₁ := AdjoinRoot.mk_eq_zero.mp hmk₂
  exact (eq_of_monic_of_associated hmon₂ hmon₁
    (associated_of_dvd_dvd hdvd_21 (hirr₂.dvd_symm hirr₁ hdvd_21))).symm

/-- **Schinzel's factorization theorem for compositions**: for a monic irreducible polynomial
`f : ℚ[X]` with root `α : f.SplittingField` and `g : ℚ[X]`, if `g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀`
factors as `∏ p, h p ^ e p` into monic irreducible polynomials `h p : ℚ⟮α⟯[X]` with `1 ≤ e p`,
then `f.comp g = ∏ p, polyNorm ℚ⟮α⟯ (h p) ^ e p` and each `polyNorm ℚ⟮α⟯ (h p)` is monic and
irreducible over `ℚ`. -/
theorem comp_quadratic_eq_prod_polyNorm {f : ℚ[X]} (hf_mon : f.Monic)
    (hf_irr : Irreducible f) {α : f.SplittingField} (hα : aeval α f = 0) (g : ℚ[X])
    {r : ℕ} (h : Fin r → ℚ⟮α⟯[X]) (e : Fin r → ℕ) (hmon : ∀ p, (h p).Monic)
    (hirr : ∀ p, Irreducible (h p)) (he : ∀ p, 1 ≤ e p)
    (hfac : g.map (algebraMap ℚ ℚ⟮α⟯) -
      C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯) = ∏ p, h p ^ e p) :
    f.comp g = ∏ p, (polyNorm ℚ⟮α⟯ (h p) : ℚ[X]) ^ e p ∧
      ∀ p, (polyNorm ℚ⟮α⟯ (h p) : ℚ[X]).Monic ∧ Irreducible (polyNorm ℚ⟮α⟯ (h p) : ℚ[X]) := by
  have hα_int : IsIntegral ℚ α := ⟨f, hf_mon, hα⟩
  have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int
  refine ⟨?_, fun p => ?_⟩
  · rw [← polyNorm_sub_root_eq_comp hf_mon hf_irr hα g, hfac, polyNorm_prod (F := ℚ)]
    exact Finset.prod_congr rfl fun p _ => polyNorm_pow (h p) (e p)
  · have hdvd : h p ∣ g.map (algebraMap ℚ ℚ⟮α⟯) -
        C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯) := by
      rw [hfac]
      exact dvd_trans (dvd_pow_self (h p) (Nat.ne_of_gt (he p)))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ p))
    exact (monic_and_irreducible_polyNorm_of_dvd_sub hf_mon hf_irr hα g (hmon p) (hirr p)
      hdvd).2.2

/-- Full canonical factorization form of Theorem 4.2: when the monic
irreducible factors `h p` of `g(t) - α` over `ℚ⟮α⟯` are pairwise distinct (`Function.Injective h`),
their norms `polyNorm ℚ⟮α⟯ (h p)` are also pairwise distinct monic irreducibles over `ℚ`. -/
theorem comp_eq_prod_polyNorm_distinct {f : ℚ[X]} (hf_mon : f.Monic)
    (hf_irr : Irreducible f) {α : f.SplittingField} (hα : aeval α f = 0) (g : ℚ[X])
    {r : ℕ} (h : Fin r → ℚ⟮α⟯[X]) (e : Fin r → ℕ) (hinj : Function.Injective h)
    (hmon : ∀ p, (h p).Monic) (hirr : ∀ p, Irreducible (h p)) (he : ∀ p, 1 ≤ e p)
    (hfac : g.map (algebraMap ℚ ℚ⟮α⟯) -
      C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯) = ∏ p, h p ^ e p) :
    f.comp g = ∏ p, (polyNorm ℚ⟮α⟯ (h p) : ℚ[X]) ^ e p ∧
      Function.Injective (fun p => (polyNorm ℚ⟮α⟯ (h p) : ℚ[X])) ∧
      ∀ p, (polyNorm ℚ⟮α⟯ (h p) : ℚ[X]).Monic ∧ Irreducible (polyNorm ℚ⟮α⟯ (h p) : ℚ[X]) := by
  obtain ⟨hprod, hmi⟩ := comp_quadratic_eq_prod_polyNorm hf_mon hf_irr hα g h e hmon hirr he hfac
  refine ⟨hprod, fun p q hpq => hinj ?_, hmi⟩
  have hdvd_fn : ∀ i, h i ∣ g.map (algebraMap ℚ ℚ⟮α⟯) -
      C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯) := fun i => by
    rw [hfac]
    exact dvd_trans (dvd_pow_self (h i) (Nat.ne_of_gt (he i)))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  exact eq_of_polyNorm_eq_of_dvd_sub hf_mon hf_irr hα g (hmon p) (hirr p) (hdvd_fn p)
    (hmon q) (hirr q) (hdvd_fn q) hpq

/-- If `f : ℚ[X]` is monic and irreducible with root `α : f.SplittingField`, `g : ℚ[X]` is
quadratic, and `g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀` is irreducible over `ℚ⟮α⟯`, then `f.comp g` is
irreducible over `ℚ`. -/
theorem irreducible_comp_of_irreducible_sub {f : ℚ[X]} (hf_mon : f.Monic)
    (hf_irr : Irreducible f) {α : f.SplittingField} (hα : aeval α f = 0) {g : ℚ[X]}
    (hg : g.natDegree = 2)
    (hirr : Irreducible (g.map (algebraMap ℚ ℚ⟮α⟯) -
      C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯))) :
    Irreducible (f.comp g) := by
  have hα_int : IsIntegral ℚ α := ⟨f, hf_mon, hα⟩
  have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int
  let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
  let P : ℚ⟮α⟯[X] := g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀
  have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  let a : ℚ := g.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  let a' : ℚ⟮α⟯ := algebraMap ℚ ℚ⟮α⟯ a
  have ha' : a' ≠ 0 := by
    dsimp only [a']
    rw [← map_zero (algebraMap ℚ ℚ⟮α⟯)]
    exact (algebraMap ℚ ℚ⟮α⟯).injective.ne ha
  let h₀ : ℚ⟮α⟯[X] := C a'⁻¹ * P
  have hP_lc : P.leadingCoeff = a' := by
    have hmap_deg : (g.map (algebraMap ℚ ℚ⟮α⟯)).natDegree = 2 := by
      rw [natDegree_map_eq_of_injective (algebraMap ℚ ℚ⟮α⟯).injective, hg]
    have hC_lt : (C α₀).degree < (g.map (algebraMap ℚ ℚ⟮α⟯)).degree := by
      refine degree_C_le.trans_lt ?_
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (n := 0) (by omega)), hmap_deg]
      exact WithBot.coe_pos.mpr (by omega)
    rw [leadingCoeff_sub_of_degree_lt hC_lt, leadingCoeff_map_of_injective
      (algebraMap ℚ ℚ⟮α⟯).injective]
  have hh₀_mon : h₀.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hP_lc, inv_mul_cancel₀ ha']
  have hh₀_irr : Irreducible h₀ :=
    (associated_unit_mul_left P _ (isUnit_C.mpr (inv_ne_zero ha').isUnit)).irreducible_iff.mpr hirr
  have hP_eq : P = (C a).map (algebraMap ℚ ℚ⟮α⟯) * h₀ := by
    simp only [h₀, map_C]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha', map_one, one_mul]
  have hh₀_dvd : h₀ ∣ P := ⟨(C a).map (algebraMap ℚ ℚ⟮α⟯), hP_eq.trans (mul_comm _ _)⟩
  have hirr_norm : Irreducible (polyNorm ℚ⟮α⟯ h₀ : ℚ[X]) :=
    (monic_and_irreducible_polyNorm_of_dvd_sub hf_mon hf_irr hα g hh₀_mon hh₀_irr hh₀_dvd).2.2.2
  have hP_def : g.map (algebraMap ℚ ℚ⟮α⟯) -
      C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯) = P := rfl
  have hcomp_eq : f.comp g = C (a ^ Module.finrank ℚ ℚ⟮α⟯) * polyNorm ℚ⟮α⟯ h₀ := by
    rw [← polyNorm_sub_root_eq_comp hf_mon hf_irr hα g, hP_def, hP_eq, polyNorm_mul,
      polyNorm_algebraMap, C_pow]
  have hu : IsUnit (C (a ^ Module.finrank ℚ ℚ⟮α⟯)) :=
    isUnit_C.mpr (pow_ne_zero _ ha).isUnit
  exact hcomp_eq ▸ (associated_unit_mul_left _ _ hu).irreducible_iff.mpr hirr_norm

/-- If `f : ℚ[X]` is monic and irreducible with root `α : f.SplittingField`, `g : ℚ[X]` is
quadratic, and `g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀` splits over `ℚ⟮α⟯`, then `f.comp g` is reducible
over `ℚ`. -/
theorem not_irreducible_comp_of_splits_sub {f : ℚ[X]} (hf_mon : f.Monic)
    (hf_irr : Irreducible f) {α : f.SplittingField} (hα : aeval α f = 0) {g : ℚ[X]}
    (hg : g.natDegree = 2)
    (hsplit : (g.map (algebraMap ℚ ℚ⟮α⟯) -
      C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯)).Splits) :
    ¬ Irreducible (f.comp g) := by
  let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
  let P : ℚ⟮α⟯[X] := g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀
  have hP_deg : P.natDegree = 2 := natDegree_map_sub_C_eq_two g hg α₀
  have hcard : P.roots.card = 2 := by
    rw [← hsplit.natDegree_eq_card_roots, hP_deg]
  have hcard_pos : 0 < P.roots.card := by omega
  obtain ⟨β, hβ⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcard_pos)
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hev : P.eval β = 0 := (mem_roots hP0).mp hβ
  have hβ_eq : aeval (β : f.SplittingField) g = α := by
    have hev' : aeval β g = α₀ := by
      have h1 : eval β (g.map (algebraMap ℚ ℚ⟮α⟯)) - α₀ = 0 := by
        simpa [P] using hev
      simpa [aeval_def, eval_map] using sub_eq_zero.mp h1
    have hmap := congrArg (ℚ⟮α⟯).val hev'
    simpa [α₀, aeval_algHom_apply] using hmap
  exact (not_irreducible_comp_iff_exists_root_quadratic hf_mon hf_irr hα hg).mpr ⟨β, hβ_eq⟩

private lemma not_rat_sq_eq_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro hr2
  have hnum_den : (r.num : ℚ) / r.den = r := Rat.num_div_den r
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have hq_eq : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    calc
      (r.num : ℚ) ^ 2 = ((r.num : ℚ) / r.den) ^ 2 * (r.den : ℚ) ^ 2 := by field_simp
      _ = 2 * (r.den : ℚ) ^ 2 := by rw [hnum_den, hr2]
  have hnat_eq : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have hint_eq : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hq_eq
    zify
    simpa [sq_abs] using hint_eq
  have heven_num : Even r.num.natAbs :=
    (Nat.even_pow' (by decide : 2 ≠ 0)).mp ⟨r.den ^ 2, hnat_eq.trans (two_mul (r.den ^ 2))⟩
  obtain ⟨k, hk⟩ := id heven_num
  have hden_eq : r.den ^ 2 = 2 * k ^ 2 := by nlinarith
  have heven_den : Even r.den :=
    (Nat.even_pow' (by decide : 2 ≠ 0)).mp ⟨k ^ 2, hden_eq.trans (two_mul (k ^ 2))⟩
  have h2_num : 2 ∣ r.num.natAbs := even_iff_two_dvd.mp heven_num
  have h2_den : 2 ∣ r.den := even_iff_two_dvd.mp heven_den
  have h2_one : 2 ∣ 1 := r.reduced ▸ Nat.dvd_gcd h2_num h2_den
  omega

/-- Counterexample showing that splitting of `g(t) - α` over `ℚ⟮α⟯` does not imply splitting of
`f.comp g` over `ℚ`: for `f = X ^ 2 - C 2` and `g = X ^ 2 - X - C 2`, `f` is monic and
irreducible over `ℚ`, `g` has degree `2`, and for any root `α` of `f` in `f.SplittingField`,
`g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀` splits over `ℚ⟮α⟯`, whereas `f.comp g` does not split over
`ℚ`. -/
theorem cor_4_3_2_counterexample :
    let f : ℚ[X] := X ^ 2 - C 2
    let g : ℚ[X] := X ^ 2 - X - C 2
    f.Monic ∧ Irreducible f ∧ g.natDegree = 2 ∧
      ∀ α : f.SplittingField, aeval α f = 0 →
        (g.map (algebraMap ℚ ℚ⟮α⟯) -
          C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯)).Splits ∧
        ¬ (f.comp g).Splits := by
  intro f g
  have hf_mon : f.Monic := monic_X_pow_sub_C 2 (by decide)
  have hf_deg : f.natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (2 : ℚ)
  have hg_deg : g.natDegree = 2 := by
    dsimp only [g]
    compute_degree!
  have hf_irr : Irreducible f := by
    refine hf_mon.irreducible_iff_natDegree.mpr
      ⟨ne_of_apply_ne natDegree (by simp [hf_deg]), fun p q hp_mon hq_mon hpq => ?_⟩
    by_contra hdeg
    push Not at hdeg
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← natDegree_mul hp_mon.ne_zero hq_mon.ne_zero, hpq, hf_deg]
    have hp1 : p.natDegree = 1 := by omega
    obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp hp1
    have hp_eval : (C a * X + C b).eval (-b / a) = 0 := by simp [mul_div_cancel₀ _ ha]
    have hf_eval : f.eval (-b / a) = 0 := by rw [← hpq, eval_mul, hp_eval, zero_mul]
    exact not_rat_sq_eq_two (-b / a) (sub_eq_zero.mp (by simpa [f] using hf_eval))
  refine ⟨hf_mon, hf_irr, hg_deg, fun α hα => ?_⟩
  let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
  have hα_sq : α₀ ^ 2 = algebraMap ℚ ℚ⟮α⟯ 2 := by
    apply (algebraMap ℚ⟮α⟯ f.SplittingField).injective
    have hα2 : α ^ 2 = algebraMap ℚ f.SplittingField 2 := by
      have h := hα
      simp only [f, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
      exact h
    rw [map_pow, ← IsScalarTower.algebraMap_apply ℚ ℚ⟮α⟯ f.SplittingField]
    exact hα2
  refine ⟨?_, ?_⟩
  · have hfac : g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀ = (X - C (1 + α₀)) * (X - C (-α₀)) := by
      simp only [g, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      rw [← hα_sq, C_pow]
      simp only [map_add, map_one, map_neg]
      ring
    rw [hfac]
    exact Splits.mul (Splits.X_sub_C _) (Splits.X_sub_C _)
  · intro hsplit
    have hfg_deg : (f.comp g).natDegree = 4 := by rw [natDegree_comp, hf_deg, hg_deg]
    have hcard : (f.comp g).roots.card = 4 := by
      rw [← hsplit.natDegree_eq_card_roots, hfg_deg]
    have hcard_pos : 0 < (f.comp g).roots.card := by omega
    obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcard_pos)
    have hfg0 : f.comp g ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    have hroot : (f.comp g).IsRoot q := (mem_roots hfg0).mp hq
    set r : ℚ := q ^ 2 - q - 2
    have hr2 : r ^ 2 = 2 := by
      have hev := hroot
      simp only [f, g, IsRoot, eval_comp, eval_sub, eval_pow, eval_X, eval_C] at hev
      exact sub_eq_zero.mp hev
    exact not_rat_sq_eq_two r hr2

end PolynomialNormAndComposition

end Papers.arxiv_2409_16206
