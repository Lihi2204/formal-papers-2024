module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumandeep Kaur, Surender Kumar, László
   Remete, "On the index of power compositional polynomials", arXiv:2404.17351,
   https://arxiv.org/abs/2404.17351, DOI: https://doi.org/10.1016/j.ffa.2025.102642. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17351.PrimePowerTheorems
public import Mathlib.Algebra.Polynomial.Splits

import PaperLib.RingTheory.AdjoinRoot.Uchida
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Splitting-Type Power-Compositional Polynomial Families

This module formalizes the pure-polynomial family and the splitting-modulo-`p` power-compositional
polynomial criterion of Section 4 of Sumandeep Kaur, Surender Kumar, and László Remete, *On the
index of power compositional polynomials* (`arXiv:2404.17351`, DOI
`10.1016/j.ffa.2025.102642`), together with non-vacuity and sharpness witnesses and a formal
counterexample documenting a missing `1 < k` hypothesis in Proposition `\label{split}`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_17351.isMonogenic_X_sub_C`: every linear monic integer polynomial `X - C A`
  is monogenic.
* `Papers.arxiv_2404_17351.not_dvd_intIndex_comp_X_pow_X_sub_C_prime_iff`: for a prime `p`,
  `p ∤ intIndex (X ^ p - C A)` if and only if `(p : ℤ) ^ 2 ∤ A ^ p - A`.
* `Papers.arxiv_2404_17351.isMonogenic_comp_X_pow_X_sub_C_iff`,
  `Papers.arxiv_2404_17351.isMonogenic_X_pow_sub_C_iff`: characterization of monogenicity for
  `X ^ k - C A` (`1 < k`).
* `Papers.arxiv_2404_17351.isMonogenic_X_cube_sub_two`,
  `Papers.arxiv_2404_17351.not_isMonogenic_X_cube_sub_ten`: monogenic and non-monogenic
  witnesses for pure polynomials.
* `Papers.arxiv_2404_17351.not_dvd_intIndex_comp_X_pow_prime_iff_of_splits`,
  `Papers.arxiv_2404_17351.not_dvd_intIndex_comp_X_pow_prime_pow_iff_of_splits`: modular root
  criterion for prime and prime-power exponents when `f mod p` splits.
* `Papers.arxiv_2404_17351.isMonogenic_comp_X_pow_of_splits`: repaired Proposition
  `\label{split}` under the necessary hypothesis `1 < k`.
* `Papers.arxiv_2404_17351.isMonogenic_X_pow_four_add_one`,
  `Papers.arxiv_2404_17351.not_isMonogenic_X_pow_six_add_six_X_cube_add_two`: positive and
  negative witnesses illustrating Proposition `\label{split}`.
* `Papers.arxiv_2404_17351.counterexample_split_at_one`,
  `Papers.arxiv_2404_17351.not_isMonogenic_comp_X_pow_of_splits_pos`: counterexample at
  `k = 1` using `f(X) = X ^ 2 + X + 4`.

## Source correspondence

* `main.tex` (`arXiv:2404.17351`), Section 4:
  - Proposition `\label{abbb}` (lines 788–798): `isMonogenic_X_sub_C`,
    `not_dvd_intIndex_comp_X_pow_X_sub_C_prime_iff`, `isMonogenic_comp_X_pow_X_sub_C_iff`,
    `isMonogenic_X_pow_sub_C_iff`;
  - Splitting discussion (lines 800–801):
    `not_dvd_intIndex_comp_X_pow_prime_iff_of_splits`,
    `not_dvd_intIndex_comp_X_pow_prime_pow_iff_of_splits`;
  - Proposition `\label{split}` (lines 802–809, repaired for `1 < k`):
    `isMonogenic_comp_X_pow_of_splits`.

## Formalization Notes

* `main.tex` (`arXiv:2404.17351`), Section 4, Proposition
  `\label{split}` (lines 802–809): the source statement asks only for `k` to be a positive
  integer (`0 < k`), omitting `1 < k` (required in Theorem `\label{sufnec}`). At `k = 1`, the
  conditions modulo prime divisors `p ∣ 1` are vacuously satisfied and `f(X ^ 1) = f(X)` is
  monogenic whenever `f` is monogenic, even if `f(0)` is not squarefree. The polynomial
  `f(X) = X ^ 2 + X + 4` has discriminant `-15` (hence is irreducible over `ℚ` and monogenic)
  with `f(0) = 4` not squarefree, refuting the `k = 1` case (`counterexample_split_at_one`,
  `not_isMonogenic_comp_X_pow_of_splits_pos`). Requiring `1 < k` repairs the proposition
  (`isMonogenic_comp_X_pow_of_splits`).
-/

public section

namespace Papers.arxiv_2404_17351

open Polynomial
open PaperLib.Polynomial

/-! ### 1. Pure power-compositional polynomials `X ^ k - A` -/

section PurePolynomialFamily

/-- Every linear monic integer polynomial `X - C A` is monogenic. -/
theorem isMonogenic_X_sub_C (A : ℤ) : IsMonogenic (X - C A : ℤ[X]) := by
  have hf : (X - C A : ℤ[X]).Monic := monic_X_sub_C A
  have hirr : Irreducible ((X - C A : ℤ[X]).map (algebraMap ℤ ℚ)) := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact irreducible_X_sub_C (algebraMap ℤ ℚ A)
  have hdiscr : (X - C A : ℤ[X]).discr = 1 := discr_of_degree_eq_one (degree_X_sub_C A)
  exact isMonogenic_of_squarefree_discr hf hirr (hdiscr ▸ squarefree_one)

private lemma span_prime_eq_span_X_sub_C {p : ℕ} (hp : p.Prime) (A : ℤ) {g : ℤ[X]}
    (hg_mon : g.Monic) (hg_irr : Irreducible (g.map (Int.castRingHom (ZMod p))))
    (hmem : (X - C A : ℤ[X]).comp (X ^ p) ∈ Ideal.span {(p : ℤ[X]), g} ^ 2) :
    Ideal.span {(p : ℤ[X]), g} = Ideal.span {(p : ℤ[X]), X - C A} := by
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  have hmem_sq := (Ideal.mem_span_int_prime_monic_sq_iff hg_mon).mp hmem
  have hdvd_p : (g.map π) ^ 2 ∣ ((X - C A : ℤ[X]).map π) ^ p := by
    rw [← map_zmod_comp_X_pow_prime]
    exact hmem_sq.2
  have hdvd_lin : g.map π ∣ (X - C A : ℤ[X]).map π :=
    hg_irr.prime.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ two_ne_zero) hdvd_p)
  have hlin_irr : Irreducible ((X - C A : ℤ[X]).map π) := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact irreducible_X_sub_C (π A)
  have hmap_eq : g.map π = (X - C A : ℤ[X]).map π :=
    Polynomial.eq_of_monic_of_associated (hg_mon.map π) ((monic_X_sub_C A).map π)
      (hg_irr.associated_of_dvd hlin_irr hdvd_lin)
  apply le_antisymm
  · rw [Ideal.span_le, Set.pair_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    rw [SetLike.mem_coe, Ideal.mem_span_int_prime_monic_iff_dvd (monic_X_sub_C A), ← hmap_eq]
  · rw [Ideal.span_le, Set.pair_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    rw [SetLike.mem_coe, Ideal.mem_span_int_prime_monic_iff_dvd hg_mon, hmap_eq]

/-- For any prime `p` and integer `A` such that `X ^ p - C A` is irreducible over `ℚ`, `p` does
not divide `intIndex ((X - C A).comp (X ^ p))` if and only if `(p : ℤ) ^ 2 ∤ A ^ p - A`. -/
theorem not_dvd_intIndex_comp_X_pow_X_sub_C_prime_iff {p : ℕ} (hp : p.Prime) (A : ℤ)
    (hirr : Irreducible (((X - C A : ℤ[X]).comp (X ^ p)).map (algebraMap ℤ ℚ))) :
    ¬ p ∣ intIndex
        (monic_comp_X_pow (monic_X_sub_C A) hp.pos) hirr ↔
      ¬ (p : ℤ) ^ 2 ∣ A ^ p - A := by
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  set f : ℤ[X] := X - C A
  have hf_mon : f.Monic := monic_X_sub_C A
  have hf_irr : Irreducible (f.map π) := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact irreducible_X_sub_C (π A)
  rw [dvd_intIndex_iff_exists_mem_span_sq (monic_comp_X_pow hf_mon hp.pos) hirr hp]
  refine not_congr ⟨?_, fun hp2 ↦ ⟨f, hf_mon, hf_irr, ?_⟩⟩
  · rintro ⟨g, hg_mon, hg_irr, hmem⟩
    have hspan_eq := span_prime_eq_span_X_sub_C hp A hg_mon hg_irr hmem
    rw [hspan_eq, Ideal.mem_span_int_prime_monic_sq_iff hf_mon] at hmem
    have hmod : (f.comp (X ^ p)) %ₘ f = C (A ^ p - A) := by
      rw [modByMonic_X_sub_C_eq_C_eval]
      simp [f]
    rw [hmod] at hmem
    obtain ⟨q, hq⟩ := hmem.1
    rw [← C_eq_natCast, ← C_pow] at hq
    have h0 := congrArg (fun r : ℤ[X] ↦ r.coeff 0) hq
    rw [coeff_C_zero, coeff_C_mul] at h0
    exact ⟨q.coeff 0, h0⟩
  · rw [Ideal.mem_span_int_prime_monic_sq_iff hf_mon]
    constructor
    · have hmod : (f.comp (X ^ p)) %ₘ f = C (A ^ p - A) := by
        rw [modByMonic_X_sub_C_eq_C_eval]
        simp [f]
      obtain ⟨q, hq⟩ := hp2
      refine ⟨C q, ?_⟩
      rw [hmod, hq, ← C_eq_natCast, map_mul, map_pow]
    · rw [map_zmod_comp_X_pow_prime]
      exact pow_dvd_pow (f.map π) hp.two_le

/-- **Proposition `\label{abbb}` (composition form).** Let `1 < k` and `A : ℤ` such that
`(X - C A).comp (X ^ k)` is irreducible over `ℚ`. Then `(X - C A).comp (X ^ k)` is monogenic if
and only if `(p : ℤ) ^ 2 ∤ A ^ p - A` for every prime `p ∣ k` and `A` is squarefree. -/
theorem isMonogenic_comp_X_pow_X_sub_C_iff {k : ℕ} (hk : 1 < k) {A : ℤ}
    (hirr : Irreducible (((X - C A : ℤ[X]).comp (X ^ k)).map (algebraMap ℤ ℚ))) :
    IsMonogenic ((X - C A : ℤ[X]).comp (X ^ k)) ↔
      (∀ p : ℕ, p.Prime → p ∣ k → ¬ (p : ℤ) ^ 2 ∣ A ^ p - A) ∧ Squarefree A := by
  rw [isMonogenic_comp_X_pow_iff (monic_X_sub_C A) hk hirr]
  have hsqf_iff : Squarefree ((X - C A : ℤ[X]).eval 0) ↔ Squarefree A := by
    have hev : (X - C A : ℤ[X]).eval 0 = -A := by simp
    rw [hev]
    exact ⟨fun h x hx ↦ h x (dvd_neg.mpr hx), fun h x hx ↦ h x (dvd_neg.mp hx)⟩
  refine ⟨fun ⟨_, hpidx, hsq⟩ ↦ ⟨fun p hp hpk ↦ ?_, hsqf_iff.mp hsq⟩,
    fun ⟨hpA, hsq⟩ ↦ ⟨isMonogenic_X_sub_C A, fun p hp hpk ↦ ?_, hsqf_iff.mpr hsq⟩⟩
  · exact (not_dvd_intIndex_comp_X_pow_X_sub_C_prime_iff hp A
      (irreducible_map_rat_comp_X_pow_of_dvd hpk hirr)).mp (hpidx p hp hpk)
  · exact (not_dvd_intIndex_comp_X_pow_X_sub_C_prime_iff hp A
      (irreducible_map_rat_comp_X_pow_of_dvd hpk hirr)).mpr (hpA p hp hpk)

/-- **Proposition `\label{abbb}` (pure-polynomial form).** Let `1 < k` and `A : ℤ` such that
`X ^ k - C A` is irreducible over `ℚ`. Then `X ^ k - C A` is monogenic if and only if
`(p : ℤ) ^ 2 ∤ A ^ p - A` for every prime `p ∣ k` and `A` is squarefree. -/
theorem isMonogenic_X_pow_sub_C_iff {k : ℕ} (hk : 1 < k) {A : ℤ}
    (hirr : Irreducible ((X ^ k - C A : ℤ[X]).map (algebraMap ℤ ℚ))) :
    IsMonogenic (X ^ k - C A : ℤ[X]) ↔
      (∀ p : ℕ, p.Prime → p ∣ k → ¬ (p : ℤ) ^ 2 ∣ A ^ p - A) ∧ Squarefree A := by
  have heq : (X - C A : ℤ[X]).comp (X ^ k) = X ^ k - C A := by
    simp only [sub_comp, X_comp, C_comp]
  rw [← heq]
  exact isMonogenic_comp_X_pow_X_sub_C_iff hk (heq ▸ hirr)

private lemma irreducible_map_rat_X_cube_sub_C {A : ℤ} (h2 : (2 : ℤ) ∣ A)
    (h4 : ¬ (2 : ℤ) ^ 2 ∣ A) :
    Irreducible ((X ^ 3 - C A : ℤ[X]).map (algebraMap ℤ ℚ)) := by
  have hf : (X ^ 3 - C A : ℤ[X]).Monic := monic_X_pow_sub_C A (by decide)
  have hdeg : (X ^ 3 - C A : ℤ[X]).natDegree = 3 := natDegree_X_pow_sub_C A
  refine irreducible_map_rat_of_eisenstein hf Nat.prime_two (by rw [hdeg]; decide)
    (fun i hi ↦ ?_) ?_
  · rw [hdeg] at hi
    interval_cases i
    · simpa using dvd_neg.mpr h2
    · rw [coeff_sub, coeff_X_pow, coeff_C]; norm_num
    · rw [coeff_sub, coeff_X_pow, coeff_C]; norm_num
  · simpa using mt dvd_neg.mp h4

/-- Non-vacuity witness for Proposition `\label{abbb}`: `X ^ 3 - 2 : ℤ[X]` is monogenic. -/
theorem isMonogenic_X_cube_sub_two : IsMonogenic (X ^ 3 - 2 : ℤ[X]) := by
  have hC : (X ^ 3 - 2 : ℤ[X]) = X ^ 3 - C (2 : ℤ) := by rw [← C_ofNat]
  have hirr : Irreducible ((X ^ 3 - C (2 : ℤ) : ℤ[X]).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_X_cube_sub_C dvd_rfl (by decide)
  rw [hC, isMonogenic_X_pow_sub_C_iff (by decide : 1 < 3) hirr]
  refine ⟨fun p hp hpk ↦ ?_, (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree⟩
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hpk
  subst hp3
  decide

/-- Sharpness witness for Proposition `\label{abbb}`: `X ^ 3 - 10 : ℤ[X]` is irreducible over `ℚ`
with squarefree constant term, yet is not monogenic because `3 ^ 2 ∣ 10 ^ 3 - 10`. -/
theorem not_isMonogenic_X_cube_sub_ten : ¬ IsMonogenic (X ^ 3 - 10 : ℤ[X]) := by
  have hC : (X ^ 3 - 10 : ℤ[X]) = X ^ 3 - C (10 : ℤ) := by rw [← C_ofNat]
  have hirr : Irreducible ((X ^ 3 - C (10 : ℤ) : ℤ[X]).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_X_cube_sub_C (by decide) (by decide)
  rw [hC, isMonogenic_X_pow_sub_C_iff (by decide : 1 < 3) hirr]
  rintro ⟨h, -⟩
  exact h 3 Nat.prime_three dvd_rfl (by decide)

end PurePolynomialFamily

/-! ### 2. Splitting-modulo-`p` power-compositional families (repaired for `1 < k`) -/

section SplittingFamilies

private lemma monic_of_monic_comp_X_pow {f : ℤ[X]} {k : ℕ} (hk : 0 < k)
    (hf : (f.comp (X ^ k)).Monic) : f.Monic := by
  have hdeg : (X ^ k : ℤ[X]).natDegree ≠ 0 := by
    rw [natDegree_X_pow]
    exact hk.ne'
  have hlc : (f.comp (X ^ k)).leadingCoeff = f.leadingCoeff := by
    rw [leadingCoeff_comp hdeg, (monic_X_pow k).leadingCoeff, one_pow, mul_one]
  rw [Monic, ← hlc]
  exact hf.leadingCoeff

/-- When `p` is prime and `f : ℤ[X]` is monic with `f mod p` splitting in `(ZMod p)[X]` and
`f(X ^ p)` irreducible over `ℚ`, `p ∤ intIndex (f(X ^ p))` holds if and only if
`(p : ℤ) ^ 2 ∤ f.eval ((r : ℤ) ^ p)` for every `0 ≤ r < p`. -/
theorem not_dvd_intIndex_comp_X_pow_prime_iff_of_splits {p : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hf : f.Monic) (hsplit : (f.map (Int.castRingHom (ZMod p))).Splits)
    (hirr : Irreducible ((f.comp (X ^ p)).map (algebraMap ℤ ℚ))) :
    ¬ p ∣ intIndex (monic_comp_X_pow hf hp.pos) hirr ↔
      ∀ r : ℕ, r < p → ¬ (p : ℤ) ^ 2 ∣ f.eval ((r : ℤ) ^ p) := by
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  set c : ℤ[X] := intDiv p (f.comp (X ^ p) - f ^ p)
  have hc_eq : C (p : ℤ) * c = f.comp (X ^ p) - f ^ p := by
    rw [C_eq_natCast]
    exact C_mul_intDiv_of_dvd (dvd_comp_X_pow_sub_pow hp f)
  have heval_rel : ∀ z : ℤ, (p : ℤ) * c.eval z = f.eval (z ^ p) - (f.eval z) ^ p := by
    intro z
    have h := congrArg (eval z) hc_eq
    simpa [eval_sub, eval_mul, eval_C, eval_comp, eval_pow, eval_X] using h
  have hroot_both : ∀ r : ℕ, (p : ℤ) ^ 2 ∣ f.eval ((r : ℤ) ^ p) ↔
      (f.map π).eval (r : ZMod p) = 0 ∧ (c.map π).eval (r : ZMod p) = 0 := by
    intro r
    have hfermat : ((r : ℤ) : ZMod p) ^ p = (r : ZMod p) := by
      rw [Int.cast_natCast, ZMod.pow_card]
    constructor
    · intro hp2
      have hp1 : (p : ℤ) ∣ f.eval ((r : ℤ) ^ p) :=
        dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hp2
      have hfp : (f.map π).eval (r : ZMod p) = 0 := by
        have hz : π (f.eval ((r : ℤ) ^ p)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp1
        rw [← hfermat]
        change (f.map π).eval (π (r : ℤ) ^ p) = 0
        rw [← map_pow, eval_map_apply]
        exact hz
      have hfr_dvd : (p : ℤ) ∣ f.eval (r : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [π, eval_map] using hfp
      have hfrp_dvd : (p : ℤ) ^ 2 ∣ (f.eval (r : ℤ)) ^ p :=
        dvd_trans (pow_dvd_pow (p : ℤ) hp.two_le) (pow_dvd_pow_of_dvd hfr_dvd p)
      have hpc_dvd : (p : ℤ) ^ 2 ∣ (p : ℤ) * c.eval (r : ℤ) := by
        rw [heval_rel (r : ℤ)]
        exact dvd_sub hp2 hfrp_dvd
      have hc_dvd : (p : ℤ) ∣ c.eval (r : ℤ) := by
        rw [pow_two] at hpc_dvd
        exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hpc_dvd
      refine ⟨hfp, ?_⟩
      simpa [π, eval_map] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc_dvd
    · rintro ⟨hfr, hcr⟩
      have hfr_dvd : (p : ℤ) ∣ f.eval (r : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [π, eval_map] using hfr
      have hcr_dvd : (p : ℤ) ∣ c.eval (r : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [π, eval_map] using hcr
      have hfrp_dvd : (p : ℤ) ^ 2 ∣ (f.eval (r : ℤ)) ^ p :=
        dvd_trans (pow_dvd_pow (p : ℤ) hp.two_le) (pow_dvd_pow_of_dvd hfr_dvd p)
      have hpc_dvd : (p : ℤ) ^ 2 ∣ (p : ℤ) * c.eval (r : ℤ) := by
        rw [pow_two]
        exact mul_dvd_mul_left (p : ℤ) hcr_dvd
      have hsum : f.eval ((r : ℤ) ^ p) = (p : ℤ) * c.eval (r : ℤ) + (f.eval (r : ℤ)) ^ p :=
        eq_add_of_sub_eq (heval_rel (r : ℤ)).symm
      rw [hsum]
      exact dvd_add hpc_dvd hfrp_dvd
  rw [not_dvd_intIndex_comp_X_pow_prime_iff_isCoprime hp hf hirr]
  constructor
  · rintro ⟨a, b, hab⟩ r _ hp2
    obtain ⟨hfr, hcr⟩ := (hroot_both r).mp hp2
    have hfr' : (f.map (Int.castRingHom (ZMod p))).eval (r : ZMod p) = 0 := hfr
    have hcr' : ((intDiv p (f.comp (X ^ p) - f ^ p)).map
        (Int.castRingHom (ZMod p))).eval (r : ZMod p) = 0 := hcr
    have hev := congrArg (eval (r : ZMod p)) hab
    rw [eval_add, eval_mul, eval_mul, hcr', hfr', mul_zero, mul_zero, add_zero, eval_one] at hev
    exact zero_ne_one hev
  · intro hno
    by_contra hnot_cop
    set g := EuclideanDomain.gcd (c.map π) (f.map π)
    have hg_nu : ¬ IsUnit g := fun hu ↦ hnot_cop ((EuclideanDomain.gcd_isUnit_iff).mp hu)
    have hf_bar_ne : f.map π ≠ 0 := (hf.map π).ne_zero
    have hg_ne : g ≠ 0 := fun hg0 ↦ by
      have hd := EuclideanDomain.gcd_dvd_right (c.map π) (f.map π)
      rw [show EuclideanDomain.gcd (c.map π) (f.map π) = g from rfl, hg0, zero_dvd_iff] at hd
      exact hf_bar_ne hd
    have hg_split : g.Splits := hsplit.of_dvd hf_bar_ne (EuclideanDomain.gcd_dvd_right _ _)
    have hg_deg_ne : g.degree ≠ 0 := fun hd0 ↦
      hg_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
    obtain ⟨r₀, hr₀⟩ := hg_split.exists_eval_eq_zero hg_deg_ne
    have hcr₀ : (c.map π).eval r₀ = 0 :=
      eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left _ _) hr₀
    have hfr₀ : (f.map π).eval r₀ = 0 :=
      eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right _ _) hr₀
    have hval : (r₀.val : ZMod p) = r₀ := ZMod.natCast_zmod_val r₀
    refine hno r₀.val r₀.val_lt ((hroot_both r₀.val).mpr ⟨?_, ?_⟩)
    · rwa [hval]
    · rwa [hval]

/-- Prime-power extension of `not_dvd_intIndex_comp_X_pow_prime_iff_of_splits` for `0 < u`. -/
theorem not_dvd_intIndex_comp_X_pow_prime_pow_iff_of_splits {u : ℕ} (hu : 0 < u) {p : ℕ}
    (hp : p.Prime) {f : ℤ[X]} (hf : f.Monic)
    (hsplit : (f.map (Int.castRingHom (ZMod p))).Splits)
    (hirr : Irreducible ((f.comp (X ^ (p ^ u))).map (algebraMap ℤ ℚ))) :
    ¬ p ∣ intIndex (monic_comp_X_pow hf (pow_pos hp.pos u)) hirr ↔
      ∀ r : ℕ, r < p → ¬ (p : ℤ) ^ 2 ∣ f.eval ((r : ℤ) ^ p) := by
  rw [← (dvd_intIndex_comp_X_pow_prime_pow_iff hf hp hu hirr).not]
  exact not_dvd_intIndex_comp_X_pow_prime_iff_of_splits hp hf hsplit
    (irreducible_map_rat_comp_X_pow_of_dvd (dvd_pow_self p hu.ne') hirr)

/-- **Proposition `\label{split}` (repaired for `1 < k`).** Let `f : ℤ[X]`, `1 < k`, suppose
`f mod p` splits in `(ZMod p)[X]` for every prime `p ∣ k`, and assume `f(X ^ k)` is irreducible
over `ℚ`. Then `f(X ^ k)` is monogenic if and only if:
1. `f` is monogenic;
2. `(p : ℤ) ^ 2 ∤ f.eval ((r : ℤ) ^ p)` for every prime `p ∣ k` and every `0 ≤ r < p`; and
3. `f(0)` is squarefree. -/
theorem isMonogenic_comp_X_pow_of_splits {f : ℤ[X]} {k : ℕ} (hk : 1 < k)
    (hsplit : ∀ p : ℕ, p.Prime → p ∣ k → (f.map (Int.castRingHom (ZMod p))).Splits)
    (hirr : Irreducible ((f.comp (X ^ k)).map (algebraMap ℤ ℚ))) :
    IsMonogenic (f.comp (X ^ k)) ↔
      IsMonogenic f ∧
        (∀ p : ℕ, p.Prime → p ∣ k → ∀ r : ℕ, r < p → ¬ (p : ℤ) ^ 2 ∣ f.eval ((r : ℤ) ^ p)) ∧
        Squarefree (f.eval 0) := by
  constructor
  · intro hmono_k
    have hf_mon_k : (f.comp (X ^ k)).Monic := by
      rw [isMonogenic_def] at hmono_k
      exact hmono_k.1
    have hf_mon : f.Monic := monic_of_monic_comp_X_pow (lt_trans zero_lt_one hk) hf_mon_k
    obtain ⟨hmono, hpidx, hsqf⟩ := (isMonogenic_comp_X_pow_iff hf_mon hk hirr).mp hmono_k
    refine ⟨hmono, fun p hp hpk ↦ ?_, hsqf⟩
    exact (not_dvd_intIndex_comp_X_pow_prime_iff_of_splits hp hf_mon (hsplit p hp hpk)
      (irreducible_map_rat_comp_X_pow_of_dvd hpk hirr)).mp (hpidx p hp hpk)
  · rintro ⟨hmono, hpvals, hsqf⟩
    have hf_mon : f.Monic := by
      rw [isMonogenic_def] at hmono
      exact hmono.1
    refine (isMonogenic_comp_X_pow_iff hf_mon hk hirr).mpr ⟨hmono, fun p hp hpk ↦ ?_, hsqf⟩
    exact (not_dvd_intIndex_comp_X_pow_prime_iff_of_splits hp hf_mon (hsplit p hp hpk)
      (irreducible_map_rat_comp_X_pow_of_dvd hpk hirr)).mpr (hpvals p hp hpk)

/-- Non-vacuity witness for Proposition `\label{split}`: `X ^ 4 + 1 = (X ^ 2 + 1)(X ^ 2)` is
monogenic, since `X ^ 2 + 1` is monogenic, splits modulo `2` as `(X + 1) ^ 2`, has squarefree
constant term `1`, and `4 ∤ 1, 2`. -/
theorem isMonogenic_X_pow_four_add_one : IsMonogenic (X ^ 4 + 1 : ℤ[X]) := by
  have hcomp : ((X ^ 2 + 1 : ℤ[X]).comp (X ^ 2)) = X ^ 4 + 1 := by
    simp only [add_comp, pow_comp, X_comp, one_comp, ← pow_mul]
  have hirr : Irreducible (((X ^ 2 + 1 : ℤ[X]).comp (X ^ 2)).map (algebraMap ℤ ℚ)) := by
    have hcyc : cyclotomic 8 ℚ = X ^ 4 + 1 := by
      rw [show (8 : ℕ) = 2 ^ (2 + 1) by norm_num,
        cyclotomic_prime_pow_eq_geom_sum (n := 2) Nat.prime_two]
      norm_num [Finset.sum_range_succ]
      ring
    rw [hcomp, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      ← hcyc]
    exact cyclotomic.irreducible_rat (by decide)
  have hsplit : ∀ p : ℕ, p.Prime → p ∣ 2 →
      ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod p))).Splits := by
    intro p hp hp2
    have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst hp_eq
    have hfac : ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))) =
        (X + 1 : (ZMod 2)[X]) ^ 2 := by
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      rw [add_sq, one_pow, mul_one,
        show (2 : (ZMod 2)[X]) = 0 by rw [← C_ofNat, show (2 : ZMod 2) = 0 by decide, C_0],
        zero_mul, add_zero]
    rw [hfac]
    exact (Splits.X_add_C (1 : ZMod 2)).pow 2
  rw [← hcomp, isMonogenic_comp_X_pow_of_splits (by decide : 1 < 2) hsplit hirr]
  refine ⟨isMonogenic_X_sq_add_one, fun p hp hp2 r hr ↦ ?_, by simp⟩
  have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  subst hp_eq
  interval_cases r <;> norm_num

/-- Sharpness witness for Proposition `\label{split}`: for `f(X) = X ^ 2 + 6 X + 2`, `f mod 3`
splits and `f(X ^ 3) = X ^ 6 + 6 X ^ 3 + 2` is irreducible over `ℚ` (being `2`-Eisenstein), yet
`X ^ 6 + 6 X ^ 3 + 2` is not monogenic because `3 ^ 2 ∣ f(1 ^ 3) = 9`. -/
theorem not_isMonogenic_X_pow_six_add_six_X_cube_add_two :
    ¬ IsMonogenic (X ^ 6 + 6 * X ^ 3 + 2 : ℤ[X]) := by
  set f : ℤ[X] := X ^ 2 + 6 * X + 2
  have hcomp : f.comp (X ^ 3) = X ^ 6 + 6 * X ^ 3 + 2 := by
    simp only [f, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp, ← pow_mul]
    norm_num
  have hf3_mon : (f.comp (X ^ 3)).Monic := by
    rw [hcomp]
    have hdeg : (6 * X ^ 3 + 2 : ℤ[X]).degree < (6 : ℕ) := by compute_degree!
    simpa [add_assoc] using monic_X_pow_add hdeg
  have hf3_deg : (f.comp (X ^ 3)).natDegree = 6 := by rw [hcomp]; compute_degree!
  have hirr : Irreducible ((f.comp (X ^ 3)).map (algebraMap ℤ ℚ)) := by
    refine irreducible_map_rat_of_eisenstein hf3_mon Nat.prime_two (by rw [hf3_deg]; decide)
      (fun i hi ↦ ?_) ?_
    · rw [hf3_deg] at hi
      rw [hcomp, show (6 : ℤ[X]) = C 6 by rw [← C_ofNat],
        show (2 : ℤ[X]) = C 2 by rw [← C_ofNat],
        coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow, coeff_C]
      split_ifs <;> omega
    · rw [hcomp]
      change ¬ (2 : ℤ) ^ 2 ∣ (X ^ 6 + 6 * X ^ 3 + 2 : ℤ[X]).coeff 0; norm_num
  have hsplit : ∀ p : ℕ, p.Prime → p ∣ 3 → (f.map (Int.castRingHom (ZMod p))).Splits := by
    intro p hp hp3
    have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst hp_eq
    have hfac : f.map (Int.castRingHom (ZMod 3)) =
        (X - C (1 : ZMod 3)) * (X - C (2 : ZMod 3)) := by
      simp only [f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_ofNat]
      have h6 : (6 : (ZMod 3)[X]) = 0 := by
        rw [← C_ofNat, show (6 : ZMod 3) = 0 by decide, C_0]
      have h3 : (C (1 : ZMod 3) + C (2 : ZMod 3)) * X = 0 := by
        rw [← C_add, show (1 + 2 : ZMod 3) = 0 by decide, C_0, zero_mul]
      rw [h6, zero_mul, add_zero, show (2 : (ZMod 3)[X]) = C (1 : ZMod 3) * C (2 : ZMod 3) by
        rw [← C_mul, ← C_ofNat]; congr 1]
      linear_combination h3
    rw [hfac]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  rw [← hcomp, isMonogenic_comp_X_pow_of_splits (by decide : 1 < 3) hsplit hirr]
  rintro ⟨-, hno, -⟩
  exact hno 3 Nat.prime_three dvd_rfl 1 (by decide) (by norm_num [f])

end SplittingFamilies

/-! ### 3. Counterexample to Proposition `\label{split}` at `k = 1` (`Source discrepancies`) -/

section CounterexampleAtOne

/-- Genuine counterexample showing that Proposition `\label{split}` in the source paper fails at
`k = 1`: `f(X) = X ^ 2 + X + 4` satisfies all hypotheses at `k = 1`, and `f(X ^ 1) = f(X)` is
monogenic (having squarefree discriminant `-15`), yet `f(0) = 4` is not squarefree. -/
theorem counterexample_split_at_one :
    (X ^ 2 + X + 4 : ℤ[X]).Monic ∧
      (∀ p : ℕ, p.Prime → p ∣ 1 →
        ((X ^ 2 + X + 4 : ℤ[X]).map (Int.castRingHom (ZMod p))).Splits) ∧
      Irreducible (((X ^ 2 + X + 4 : ℤ[X]).comp (X ^ 1)).map (algebraMap ℤ ℚ)) ∧
      IsMonogenic ((X ^ 2 + X + 4 : ℤ[X]).comp (X ^ 1)) ∧
      IsMonogenic (X ^ 2 + X + 4 : ℤ[X]) ∧
      (∀ p : ℕ, p.Prime → p ∣ 1 → ∀ r : ℕ, r < p →
        ¬ (p : ℤ) ^ 2 ∣ (X ^ 2 + X + 4 : ℤ[X]).eval ((r : ℤ) ^ p)) ∧
      ¬ Squarefree ((X ^ 2 + X + 4 : ℤ[X]).eval 0) := by
  set f : ℤ[X] := X ^ 2 + X + 4
  have hcomp1 : f.comp (X ^ 1) = f := by simp only [pow_one, comp_X]
  have hf_mon : f.Monic := by
    have hdeg : (X + 4 : ℤ[X]).degree < (2 : ℕ) := by compute_degree!
    simpa [f, add_assoc] using monic_X_pow_add hdeg
  have hf_deg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hirr : Irreducible (f.map (algebraMap ℤ ℚ)) := by
    rw [show f.map (algebraMap ℤ ℚ) = X ^ 2 + X + 4 by simp [f]]
    have hdegQ : (X ^ 2 + X + 4 : ℚ[X]).natDegree = 2 := by compute_degree!
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdegQ]; decide)
      fun q hq ↦ ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat] at hq
    nlinarith [sq_nonneg (2 * q + 1)]
  have hmono : IsMonogenic f := by
    have hdeg2 : f.degree = 2 := by rw [degree_eq_natDegree hf_mon.ne_zero, hf_deg]; rfl
    have hdiscr : f.discr = -15 := by
      rw [discr_of_degree_eq_two hdeg2]
      have hc0 : f.coeff 0 = 4 := by change (X ^ 2 + X + 4 : ℤ[X]).coeff 0 = 4; norm_num
      have hc1 : f.coeff 1 = 1 := by change (X ^ 2 + X + 4 : ℤ[X]).coeff 1 = 1; simp [coeff_X]
      have hc2 : f.coeff 2 = 1 := by change (X ^ 2 + X + 4 : ℤ[X]).coeff 2 = 1; simp [coeff_X]
      rw [hc0, hc1, hc2]; norm_num
    have hsqf_discr : Squarefree (-15 : ℤ) := by
      rw [int_squarefree_iff_forall_prime (by decide : (-15 : ℤ) ≠ 0)]
      intro p hp hp2
      have hp2_nat : p ^ 2 ∣ 15 := Int.natCast_dvd_natCast.mp (dvd_neg.mp hp2)
      have hp_le : p ≤ 3 := by
        have hle : p ^ 2 ≤ 15 := Nat.le_of_dvd (by decide) hp2_nat
        nlinarith
      have hp_cases : p = 2 ∨ p = 3 := by have := hp.two_le; omega
      rcases hp_cases with rfl | rfl <;> norm_num at hp2_nat
    exact isMonogenic_of_squarefree_discr hf_mon hirr (hdiscr ▸ hsqf_discr)
  refine ⟨hf_mon, fun p hp hp1 ↦ absurd hp1 hp.not_dvd_one, ?_, ?_, hmono,
    fun p hp hp1 ↦ absurd hp1 hp.not_dvd_one, ?_⟩
  · simpa [hcomp1] using hirr
  · simpa [hcomp1] using hmono
  · rw [show f.eval 0 = 4 by simp [f]]
    exact fun hsq ↦ absurd (hsq 2 (by norm_num)) (by decide)

/-- Formal refutation of the `0 < k` version of Proposition `\label{split}` as literally stated in
`main.tex` lines 802–809. -/
theorem not_isMonogenic_comp_X_pow_of_splits_pos :
    ¬ ∀ (f : ℤ[X]) (k : ℕ), f.Monic → 0 < k →
      (∀ p : ℕ, p.Prime → p ∣ k → (f.map (Int.castRingHom (ZMod p))).Splits) →
      Irreducible ((f.comp (X ^ k)).map (algebraMap ℤ ℚ)) →
      (IsMonogenic (f.comp (X ^ k)) ↔
        IsMonogenic f ∧
          (∀ p : ℕ, p.Prime → p ∣ k → ∀ r : ℕ, r < p →
            ¬ (p : ℤ) ^ 2 ∣ f.eval ((r : ℤ) ^ p)) ∧
          Squarefree (f.eval 0)) := by
  intro h
  obtain ⟨hmon, hs, hirr, hmc, -, -, hnsq⟩ := counterexample_split_at_one
  exact hnsq ((h (X ^ 2 + X + 4) 1 hmon zero_lt_one hs hirr).mp hmc).2.2

end CounterexampleAtOne

end Papers.arxiv_2404_17351

end
