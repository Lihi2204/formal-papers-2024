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

public import Papers.arxiv_2404_17351.MainTheorems
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

import PaperLib.RingTheory.AdjoinRoot.Uchida
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.MapZMod

/-!
# Prime-Power Index Structure, Eisenstein Stability, and Perturbed Monomials

This module formalizes the prime-power index structure, modular coprimality criterion, Eisenstein
power-composition stability, and perturbed-monomial monogenicity criterion of Sections 1 and 3 of
Sumandeep Kaur, Surender Kumar, and László Remete, *On the index of power compositional
polynomials* (`arXiv:2404.17351`, DOI `10.1016/j.ffa.2025.102642`), together with a concrete
infinite-family non-vacuity witness, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_17351.exists_intIndex_comp_X_pow_prime_pow_eq_pow`
* `Papers.arxiv_2404_17351.not_dvd_intIndex_comp_X_pow_prime_iff_isCoprime`
* `Papers.arxiv_2404_17351.not_dvd_intIndex_comp_X_pow_prime_pow_iff_isCoprime`
* `Papers.arxiv_2404_17351.isMonogenic_iff_isMonogenic_comp_X_pow_prime_pow_of_eisenstein`
* `Papers.arxiv_2404_17351.isMonogenic_comp_X_pow_perturbed_monomial_iff`
* `Papers.arxiv_2404_17351.isMonogenic_X_cube_add_two_X_add_two_comp_two_pow`

## Source correspondence

* `main.tex` (`arXiv:2404.17351`), Sections 1 and 3:
  - Theorem `\label{uvw}` (lines 410–416, proof lines 704–712):
    `exists_intIndex_comp_X_pow_prime_pow_eq_pow`,
    `not_dvd_intIndex_comp_X_pow_prime_pow_iff_isCoprime`;
  - Remark `\label{remcop}` (lines 417–419):
    `not_dvd_intIndex_comp_X_pow_prime_iff_isCoprime`;
  - Corollary `\label{xyz}` (lines 423–425):
    `isMonogenic_iff_isMonogenic_comp_X_pow_prime_pow_of_eisenstein`;
  - Theorem `\label{abc}` (lines 428–432, proof lines 714–729):
    `isMonogenic_comp_X_pow_perturbed_monomial_iff`.

## Formalization Notes

None in the results covered by this module.
-/

public section

namespace Papers.arxiv_2404_17351

open Polynomial
open PaperLib.Polynomial
open scoped NumberField

section PrimePowerAndPerturbedMonomials

/-- Let `0 < u`, `p` a prime, and `f : ℤ[X]` a monic polynomial such that `f(X ^ (p ^ u))` is
irreducible over `ℚ`. If `f` is monogenic and `f(0)` is squarefree, then
`intIndex (f(X ^ (p ^ u))) = p ^ s` for some `s : ℕ`. -/
theorem exists_intIndex_comp_X_pow_prime_pow_eq_pow {u : ℕ} (hu : 0 < u) {p : ℕ} (hp : p.Prime)
    {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible ((f.comp (X ^ (p ^ u))).map (algebraMap ℤ ℚ)))
    (hmono : IsMonogenic f) (hsqf : Squarefree (f.eval 0)) :
    ∃ s : ℕ, intIndex (monic_comp_X_pow hf (pow_pos hp.pos u)) hirr =
      p ^ s := by
  set idx := intIndex (monic_comp_X_pow hf (pow_pos hp.pos u)) hirr
  have hidx_pos : 0 < idx := intIndex_pos _ hirr
  have hpu_gt1 : 1 < p ^ u := by
    calc 1 < 2 := one_lt_two
      _ ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ u := Nat.pow_le_pow_right hp.pos hu
  have hf0_ne : f.eval 0 ≠ 0 := eval_zero_ne_zero_of_irreducible_comp_X_pow hpu_gt1 hirr
  have hirr_f := irreducible_map_rat_of_comp_X_pow hirr
  have hidx_f : intIndex hf hirr_f = 1 := (isMonogenic_iff_index_eq_one hf hirr_f).mp hmono
  have hall : ∀ q : ℕ, q.Prime → q ∣ idx → q = p := by
    intro q hq hq_dvd
    by_contra hqp
    have hq_not_pu : ¬ q ∣ p ^ u := fun hdvd ↦
      hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))
    rw [dvd_intIndex_comp_X_pow_iff_of_not_dvd hf hpu_gt1 hirr hq hq_not_pu] at hq_dvd
    rcases hq_dvd with h1 | h2
    · rw [hidx_f] at h1
      exact hq.not_dvd_one h1
    · exact (int_squarefree_iff_forall_prime hf0_ne).mp hsqf q hq h2
  refine ⟨idx.factorization p, ?_⟩
  have hsub : idx.factorization.support ⊆ {p} := by
    intro q hq
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
    exact Finset.mem_singleton.mpr (hall q hq.1 hq.2.1)
  have hidx_prod : idx.factorization.prod (· ^ ·) = p ^ idx.factorization p := by
    rcases Finset.subset_singleton_iff.mp hsub with hemp | hsing
    · rw [Finsupp.prod, hemp, Finset.prod_empty]
      have hp0 : idx.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, hemp]
        simp
      rw [hp0, pow_zero]
    · rw [Finsupp.prod, hsing, Finset.prod_singleton]
  have hfac_val : idx.factorization.prod (· ^ ·) = idx :=
    Nat.prod_factorization_pow_eq_self hidx_pos.ne'
  exact hfac_val.symm.trans hidx_prod

private lemma pow_prime_mem_span_prime_sq_monic {p : ℕ} (hp : p.Prime) {f g : ℤ[X]}
    (hf_mem : f ∈ Ideal.span {(p : ℤ[X]), g}) :
    f ^ p ∈ Ideal.span {(p : ℤ[X]) ^ 2, g} := by
  let J : Ideal ℤ[X] := Ideal.span {(p : ℤ[X]) ^ 2, g}
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf_mem
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_add, map_mul, map_mul]
  have hgJ : Ideal.Quotient.mk J g = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton g)))
  rw [hgJ, mul_zero, add_zero, mul_pow]
  have hp2J : Ideal.Quotient.mk J ((p : ℤ[X]) ^ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hp_pow : (p : ℤ[X]) ^ p = (p : ℤ[X]) ^ 2 * (p : ℤ[X]) ^ (p - 2) := by
    rw [← pow_add, Nat.add_sub_of_le hp.two_le]
  have hp_zero : (Ideal.Quotient.mk J (p : ℤ[X])) ^ p = 0 := by
    rw [← (Ideal.Quotient.mk J).map_pow, hp_pow, map_mul, hp2J, zero_mul]
  rw [hp_zero, mul_zero]

/-- For `p` a prime and `f : ℤ[X]` monic with `f(X ^ p)` irreducible over `ℚ`, `p` does not divide
`intIndex (f(X ^ p))` if and only if `\frac{1}{p}(f(X ^ p) - f(X) ^ p)` is coprime to `f(X)`
modulo `p`. -/
theorem not_dvd_intIndex_comp_X_pow_prime_iff_isCoprime {p : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible ((f.comp (X ^ p)).map (algebraMap ℤ ℚ))) :
    ¬ p ∣ intIndex (monic_comp_X_pow hf hp.pos) hirr ↔
      IsCoprime ((intDiv p (f.comp (X ^ p) - f ^ p)).map (Int.castRingHom (ZMod p)))
        (f.map (Int.castRingHom (ZMod p))) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  set c := intDiv p (f.comp (X ^ p) - f ^ p)
  have hc_eq : (p : ℤ[X]) * c = f.comp (X ^ p) - f ^ p := by
    rw [← C_eq_natCast]
    exact C_mul_intDiv_of_dvd (dvd_comp_X_pow_sub_pow hp f)
  rw [dvd_intIndex_iff_exists_mem_span_sq (monic_comp_X_pow hf hp.pos) hirr hp]
  constructor
  · intro hnone
    by_contra hnot_cop
    have hnot_gcd : ¬ IsUnit (EuclideanDomain.gcd (c.map π) (f.map π)) :=
      fun hu ↦ hnot_cop ((EuclideanDomain.gcd_isUnit_iff).mp hu)
    have hgcd_ne : EuclideanDomain.gcd (c.map π) (f.map π) ≠ 0 := by
      intro h0
      have hd := EuclideanDomain.gcd_dvd_right (c.map π) (f.map π)
      rw [h0, zero_dvd_iff] at hd
      exact (hf.map π).ne_zero hd
    obtain ⟨r, hr_irr, hr_gcd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_gcd hgcd_ne
    have hq_c : r ∣ c.map π := hr_gcd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hq_f : r ∣ f.map π := hr_gcd.trans (EuclideanDomain.gcd_dvd_right _ _)
    let q_mon := normalize r
    have hqm_irr : Irreducible q_mon := (associated_normalize r).irreducible_iff.mp hr_irr
    have hqm_mon : q_mon.Monic := monic_normalize hr_irr.ne_zero
    have hqm_c : q_mon ∣ c.map π := normalize_dvd_iff.mpr hq_c
    have hqm_f : q_mon ∣ f.map π := normalize_dvd_iff.mpr hq_f
    obtain ⟨g, hg_map, -, hg_mon⟩ :=
      Polynomial.lifts_and_natDegree_eq_and_monic
        (Polynomial.map_surjective π ZMod.intCast_surjective q_mon) hqm_mon
    refine hnone ⟨g, hg_mon, hg_map.symm ▸ hqm_irr, ?_⟩
    rw [Ideal.span_int_prime_monic_sq_eq_inf p hg_mon, Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · have hf_mem : f ∈ Ideal.span {(p : ℤ[X]), g} := by
        rw [Ideal.mem_span_int_prime_monic_iff_dvd hg_mon, hg_map]
        exact hqm_f
      have hfp_mem : f ^ p ∈ Ideal.span {(p : ℤ[X]) ^ 2, g} :=
        pow_prime_mem_span_prime_sq_monic hp hf_mem
      have hpc_mem : (p : ℤ[X]) * c ∈ Ideal.span {(p : ℤ[X]) ^ 2, g} := by
        rw [Ideal.mem_span_int_prime_sq_monic_iff hg_mon]
        have hmz : (c %ₘ g).map π = 0 := by
          rw [Polynomial.map_modByMonic _ hg_mon,
            Polynomial.modByMonic_eq_zero_iff_dvd (hg_mon.map π), hg_map]
          exact hqm_c
        have hmod : (p : ℤ[X]) ∣ c %ₘ g :=
          (Polynomial.map_intCastRingHom_zmod_eq_zero_iff (c %ₘ g)).mp hmz
        rw [← C_eq_natCast, ← smul_eq_C_mul, Polynomial.smul_modByMonic, smul_eq_C_mul,
          C_eq_natCast, pow_two]
        exact mul_dvd_mul_left (p : ℤ[X]) hmod
      have hsum := (Ideal.span {(p : ℤ[X]) ^ 2, g}).add_mem hpc_mem hfp_mem
      rwa [hc_eq, sub_add_cancel] at hsum
    · rw [Ideal.mem_span_int_prime_monic_pow_iff_dvd hg_mon, map_zmod_comp_X_pow_prime, hg_map]
      exact dvd_trans (pow_dvd_pow q_mon hp.two_le) (pow_dvd_pow_of_dvd hqm_f p)
  · rintro hcop ⟨g, hg_mon, hg_irr, hmem⟩
    rw [Ideal.span_int_prime_monic_sq_eq_inf p hg_mon, Submodule.mem_inf] at hmem
    obtain ⟨hmem_p2, hmem_g2⟩ := hmem
    rw [Ideal.mem_span_int_prime_monic_pow_iff_dvd hg_mon, map_zmod_comp_X_pow_prime] at hmem_g2
    have hg_dvd_f : g.map π ∣ f.map π :=
      hg_irr.prime.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ two_ne_zero) hmem_g2)
    have hf_mem : f ∈ Ideal.span {(p : ℤ[X]), g} :=
      (Ideal.mem_span_int_prime_monic_iff_dvd hg_mon).mpr hg_dvd_f
    have hfp_mem : f ^ p ∈ Ideal.span {(p : ℤ[X]) ^ 2, g} :=
      pow_prime_mem_span_prime_sq_monic hp hf_mem
    have hpc_mem : (p : ℤ[X]) * c ∈ Ideal.span {(p : ℤ[X]) ^ 2, g} := by
      rw [hc_eq]
      exact (Ideal.span {(p : ℤ[X]) ^ 2, g}).sub_mem hmem_p2 hfp_mem
    rw [Ideal.mem_span_int_prime_sq_monic_iff hg_mon, ← C_eq_natCast, ← smul_eq_C_mul,
      Polynomial.smul_modByMonic, smul_eq_C_mul, C_eq_natCast, pow_two] at hpc_mem
    have hmod : (p : ℤ[X]) ∣ c %ₘ g :=
      (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hpc_mem
    have hmz : (c %ₘ g).map π = 0 :=
      (Polynomial.map_intCastRingHom_zmod_eq_zero_iff (c %ₘ g)).mpr hmod
    rw [Polynomial.map_modByMonic _ hg_mon,
      Polynomial.modByMonic_eq_zero_iff_dvd (hg_mon.map π)] at hmz
    exact hg_irr.not_isUnit (hcop.isUnit_of_dvd' hmz hg_dvd_f)

/-- Let `0 < u`, `p` a prime, and `f : ℤ[X]` a monic polynomial such that `f(X ^ (p ^ u))` is
irreducible over `ℚ`. Then `p` does not divide `intIndex (f(X ^ (p ^ u)))` if and only if
`\frac{1}{p}(f(X ^ p) - f(X) ^ p)` is coprime to `f(X)` modulo `p`. -/
theorem not_dvd_intIndex_comp_X_pow_prime_pow_iff_isCoprime {u : ℕ} (hu : 0 < u) {p : ℕ}
    (hp : p.Prime) {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible ((f.comp (X ^ (p ^ u))).map (algebraMap ℤ ℚ))) :
    ¬ p ∣ intIndex (monic_comp_X_pow hf (pow_pos hp.pos u)) hirr ↔
      IsCoprime ((intDiv p (f.comp (X ^ p) - f ^ p)).map (Int.castRingHom (ZMod p)))
        (f.map (Int.castRingHom (ZMod p))) := by
  rw [← (dvd_intIndex_comp_X_pow_prime_pow_iff hf hp hu hirr).not]
  exact not_dvd_intIndex_comp_X_pow_prime_iff_isCoprime hp hf
    (irreducible_map_rat_comp_X_pow_of_dvd (dvd_pow_self p hu.ne') hirr)

/-- Let `p` be a prime and `f : ℤ[X]` a monic polynomial that is Eisenstein at `(p)`. If `f(0)` is
squarefree, then for every `0 < u`, `f` is monogenic if and only if `f(X ^ (p ^ u))` is
monogenic. -/
theorem isMonogenic_iff_isMonogenic_comp_X_pow_prime_pow_of_eisenstein {p : ℕ} (hp : p.Prime)
    {f : ℤ[X]} (hf : f.Monic) (heis : f.IsEisensteinAt (Ideal.span {(p : ℤ)}))
    (hsqf : Squarefree (f.eval 0)) {u : ℕ} (hu : 0 < u) :
    IsMonogenic f ↔ IsMonogenic (f.comp (X ^ (p ^ u))) := by
  rcases Nat.eq_zero_or_pos f.natDegree with hd0 | hd_pos
  · obtain rfl := eq_one_of_monic_natDegree_zero hf hd0
    simp
  · have : Fact p.Prime := ⟨hp⟩
    have hcoeff : ∀ {l : ℕ}, 0 < l → ∀ i < (f.comp (X ^ l)).natDegree,
        (p : ℤ) ∣ (f.comp (X ^ l)).coeff i := by
      intro l hl i hi
      rw [natDegree_comp_X_pow] at hi
      have hexp : f.comp (X ^ l) = expand ℤ l f := (expand_eq_comp_X_pow l).symm
      rw [hexp, coeff_expand hl]
      split_ifs with hli
      · refine Ideal.mem_span_singleton.mp (heis.mem ?_)
        exact Nat.div_lt_of_lt_mul (mul_comm f.natDegree l ▸ hi)
      · exact dvd_zero _
    have h0 : ∀ {l : ℕ}, 0 < l → ¬ (p : ℤ) ^ 2 ∣ (f.comp (X ^ l)).coeff 0 := by
      intro l hl
      rw [coeff_zero_eq_eval_zero, eval_zero_comp_X_pow f hl, ← coeff_zero_eq_eval_zero]
      intro hp2
      apply heis.notMem
      rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hirr_pu : Irreducible ((f.comp (X ^ (p ^ u))).map (algebraMap ℤ ℚ)) :=
      irreducible_map_rat_of_eisenstein
        (monic_comp_X_pow hf (pow_pos hp.pos u)) hp
        (by rw [natDegree_comp_X_pow]; exact Nat.mul_pos hd_pos (pow_pos hp.pos u))
        (hcoeff (pow_pos hp.pos u)) (h0 (pow_pos hp.pos u))
    have h2le : 2 ≤ p ^ u := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ u := Nat.pow_le_pow_right hp.pos hu
    rw [isMonogenic_comp_X_pow_iff hf h2le hirr_pu]
    refine ⟨fun hmono ↦ ⟨hmono, fun q hq hqpu ↦ ?_, hsqf⟩, fun ⟨hmono, _, _⟩ ↦ hmono⟩
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpu)
    subst hqp
    have : Fact q.Prime := ⟨hq⟩
    exact not_dvd_intIndex_of_eisenstein (monic_comp_X_pow hf hq.pos)
      (irreducible_map_rat_comp_X_pow_of_dvd (dvd_pow_self q hu.ne') hirr_pu)
      (hcoeff hq.pos) (h0 hq.pos)

private lemma dvd_C_mul_comp_X_pow_add_neg_C_mul_pow {p : ℕ} (hp : p.Prime) (A : ℤ) (h : ℤ[X]) :
    (p : ℤ[X]) ∣ C A * h.comp (X ^ p) + (-C A * h) ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  rw [← Polynomial.map_intCastRingHom_zmod_eq_zero_iff]
  rw [Polynomial.map_add, Polynomial.map_mul, map_zmod_comp_X_pow_prime, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C]
  have hneg : (-C (π A) * h.map π) ^ p = (-1 : (ZMod p)[X]) ^ p * C (π A) ^ p * (h.map π) ^ p := by
    rw [show -C (π A) * h.map π = (-1) * C (π A) * h.map π by ring, mul_pow, mul_pow]
  rw [hneg, ← C_pow, ZMod.pow_card]
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have htwo : (1 + 1 : ZMod 2) = 0 := rfl
    have hneg1 : (-1 : (ZMod 2)[X]) ^ 2 = 1 := by ring
    have hsum2 : C (π A) * (h.map π) ^ 2 + (-1 : (ZMod 2)[X]) ^ 2 * C (π A) * (h.map π) ^ 2 =
        C ((1 + 1 : ZMod 2) * π A) * (h.map π) ^ 2 := by
      rw [hneg1, C_mul, C_add, C_1]
      ring
    rw [hsum2, htwo, zero_mul, C_0, zero_mul]
  · rw [Odd.neg_one_pow hodd]
    ring

private lemma exists_C_mul_mul_eq_comp_sub_pow_perturbed {p : ℕ} (hp : p.Prime) (d : ℕ) (A : ℤ)
    (h : ℤ[X]) :
    ∃ r : ℤ[X],
      (X ^ d + C A * h).comp (X ^ p) - (X ^ d + C A * h) ^ p =
        (C A * h.comp (X ^ p) + (-C A * h) ^ p) + C (p : ℤ) * ((X ^ d + C A * h) * r) := by
  set f : ℤ[X] := X ^ d + C A * h
  set B : ℤ[X] := -C A * h
  have hXd : (X : ℤ[X]) ^ d = f + B := by simp [f, B]
  have hcomp : f.comp (X ^ p) = (f + B) ^ p + C A * h.comp (X ^ p) := by
    rw [show f.comp (X ^ p) = (X ^ p) ^ d + C A * h.comp (X ^ p) by
      simp only [f, add_comp, pow_comp, X_comp, mul_comp, C_comp]]
    rw [← pow_mul, mul_comm, pow_mul, hXd]
  have hbin : (f + B) ^ p =
      ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ[X]) * f ^ i * B ^ (p - i) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsplit : ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ[X]) * f ^ i * B ^ (p - i) =
      B ^ p + ∑ i ∈ Finset.Ico 1 p, (p.choose i : ℤ[X]) * f ^ i * B ^ (p - i) + f ^ p := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
      mul_one]
    congr 1
    have hp0 : 0 < p := hp.pos
    have h0 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h0, Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
      one_mul, Nat.sub_zero]
  have hmid : ∀ i ∈ Finset.Ico 1 p,
      ∃ t : ℤ[X], (p.choose i : ℤ[X]) * f ^ i * B ^ (p - i) = C (p : ℤ) * (f * t) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    obtain ⟨m, hm⟩ := hp.dvd_choose_self (Nat.ne_of_gt hi.1) hi.2
    refine ⟨C (m : ℤ) * f ^ (i - 1) * B ^ (p - i), ?_⟩
    have hfi : f ^ i = f * f ^ (i - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi.1, pow_succ']
    rw [hm, Nat.cast_mul, C_eq_natCast, C_eq_natCast, hfi]
    ring
  choose t ht using hmid
  refine ⟨∑ i ∈ Finset.Ico 1 p, if hi : i ∈ Finset.Ico 1 p then t i hi else 0, ?_⟩
  have hsum_eq : ∑ i ∈ Finset.Ico 1 p, (p.choose i : ℤ[X]) * f ^ i * B ^ (p - i) =
      C (p : ℤ) * (f * ∑ i ∈ Finset.Ico 1 p, if hi : i ∈ Finset.Ico 1 p then t i hi else 0) := by
    rw [mul_comm f _, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [hi, ↓reduceDIte, mul_comm _ f, ht i hi]
  rw [hcomp, hbin, hsplit, hsum_eq]
  ring

/-- Let `f(X) = X ^ d + A h(X) ∈ ℤ[X]` with `1 < d`, `|h(0)| = 1`, and `deg h < d`, and let
`0 < k` with `f(X ^ k)` irreducible over `ℚ`. Then `f(X ^ k)` is monogenic if and only if:
1. `f` is monogenic; and
2. `\frac{1}{p}(A h(X ^ p) + (-A h(X)) ^ p)` is coprime to `f(X)` modulo `p` for every prime
   `p ∣ k`. -/
theorem isMonogenic_comp_X_pow_perturbed_monomial_iff {d : ℕ} (hd : 1 < d) {A : ℤ} {h : ℤ[X]}
    (hh0 : (h.eval 0).natAbs = 1) (hhdeg : h.degree < d) {k : ℕ} (hk : 0 < k)
    (hirr : Irreducible (((X ^ d + C A * h).comp (X ^ k)).map (algebraMap ℤ ℚ))) :
    IsMonogenic ((X ^ d + C A * h).comp (X ^ k)) ↔
      IsMonogenic (X ^ d + C A * h) ∧
        ∀ p : ℕ, p.Prime → p ∣ k →
          IsCoprime
            ((intDiv p (C A * h.comp (X ^ p) + (-C A * h) ^ p)).map (Int.castRingHom (ZMod p)))
            ((X ^ d + C A * h).map (Int.castRingHom (ZMod p))) := by
  set f := X ^ d + C A * h
  have hf_mon : f.Monic := monic_X_pow_add_C_mul hhdeg
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk2
  · simp only [pow_one, comp_X, iff_self_and]
    intro _ p hp hp1
    exact absurd hp1 hp.not_dvd_one
  · rw [isMonogenic_comp_X_pow_iff hf_mon hk2 hirr]
    have hcop_equiv : ∀ (p : ℕ) (hp : p.Prime) (hpk : p ∣ k),
        ¬ p ∣ intIndex (monic_comp_X_pow hf_mon hp.pos)
            (irreducible_map_rat_comp_X_pow_of_dvd hpk hirr) ↔
          IsCoprime
            ((intDiv p (C A * h.comp (X ^ p) + (-C A * h) ^ p)).map (Int.castRingHom (ZMod p)))
            (f.map (Int.castRingHom (ZMod p))) := by
      intro p hp hpk
      rw [not_dvd_intIndex_comp_X_pow_prime_iff_isCoprime hp hf_mon
        (irreducible_map_rat_comp_X_pow_of_dvd hpk hirr)]
      obtain ⟨r, hr⟩ := exists_C_mul_mul_eq_comp_sub_pow_perturbed hp d A h
      exact isCoprime_map_zmod_intDiv_add_mul hp.ne_zero
        (dvd_C_mul_comp_X_pow_add_neg_C_mul_pow hp A h) hr
    constructor
    · rintro ⟨hmono, hpidx, -⟩
      exact ⟨hmono, fun p hp hpk ↦ (hcop_equiv p hp hpk).mp (hpidx p hp hpk)⟩
    · rintro ⟨hmono, hcop⟩
      have hsqA : Squarefree A := squarefree_of_isMonogenic_X_pow_add_C_mul hd hmono
      have hsqf0 : Squarefree (f.eval 0) := by
        rw [coeff_zero_X_pow_add_C_mul (by omega) A h]
        exact squarefree_mul_iff.mpr ⟨(Int.isUnit_iff_natAbs_eq.mpr hh0).isRelPrime_right,
          hsqA, (Int.isUnit_iff_natAbs_eq.mpr hh0).squarefree⟩
      exact ⟨hmono, fun p hp hpk ↦ (hcop_equiv p hp hpk).mpr (hcop p hp hpk), hsqf0⟩

/-- Non-vacuity witness: for the `2`-Eisenstein cubic `f(X) = X ^ 3 + 2 X + 2 ∈ ℤ[X]` (whose
discriminant `-140 = -2 ^ 2 * 5 * 7` is not squarefree), the power composition
`(X ^ 3 + 2 X + 2).comp (X ^ (2 ^ u))` is monogenic for every `0 < u`. -/
theorem isMonogenic_X_cube_add_two_X_add_two_comp_two_pow {u : ℕ} (hu : 0 < u) :
    IsMonogenic ((X ^ 3 + 2 * X + 2 : ℤ[X]).comp (X ^ (2 ^ u))) := by
  set f : ℤ[X] := X ^ 3 + 2 * X + 2
  have hf_mon : f.Monic := by
    have hdeg : (2 * X + 2 : ℤ[X]).degree < (3 : ℕ) := by compute_degree!
    simpa [f, add_assoc] using monic_X_pow_add hdeg
  have hf_deg : f.natDegree = 3 := by
    dsimp [f]
    compute_degree!
  have heis : f.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    refine ⟨?_, fun {n} hn ↦ ?_, ?_⟩
    · rw [hf_mon.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · rw [hf_deg] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n
      · change (2 : ℤ) ∣ (X ^ 3 + 2 * X + 2 : ℤ[X]).coeff 0
        norm_num
      · change (2 : ℤ) ∣ (X ^ 3 + 2 * X + 2 : ℤ[X]).coeff 1
        norm_num
      · change (2 : ℤ) ∣ (X ^ 3 + 2 * X + 2 : ℤ[X]).coeff 2
        norm_num
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      change ¬ (2 : ℤ) ^ 2 ∣ (X ^ 3 + 2 * X + 2 : ℤ[X]).coeff 0
      norm_num
  have hsqf0 : Squarefree (f.eval 0) := by
    have hev : f.eval 0 = 2 := by simp [f]
    rw [hev]
    exact (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree
  have hirr_f : Irreducible (f.map (algebraMap ℤ ℚ)) := by
    refine irreducible_map_rat_of_eisenstein hf_mon Nat.prime_two (by rw [hf_deg]; decide)
      (fun i hi ↦ Ideal.mem_span_singleton.mp (heis.mem hi)) ?_
    intro h4
    apply heis.notMem
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hmono_f : IsMonogenic f := by
    rw [isMonogenic_iff_index_eq_one hf_mon hirr_f]
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hdiscr : f.discr = -140 := by
      have hf_deg3 : f.degree = 3 := by
        rw [degree_eq_natDegree hf_mon.ne_zero, hf_deg]
        rfl
      rw [discr_of_degree_eq_three hf_deg3]
      have hc0 : f.coeff 0 = 2 := by
        change (X ^ 3 + 2 * X + 2 : ℤ[X]).coeff 0 = 2; norm_num
      have hc1 : f.coeff 1 = 2 := by
        change (X ^ 3 + 2 * X + 2 : ℤ[X]).coeff 1 = 2; norm_num
      have hc2 : f.coeff 2 = 0 := by
        change (X ^ 3 + 2 * X + 2 : ℤ[X]).coeff 2 = 0
        simp [coeff_X]
      have hc3 : f.coeff 3 = 1 := by
        change (X ^ 3 + 2 * X + 2 : ℤ[X]).coeff 3 = 1
        simp [coeff_X]
      rw [hc0, hc1, hc2, hc3]
      norm_num
    have hidx_eq := discr_eq_intIndex_sq_mul_discr hf_mon hirr_f
    rw [hdiscr] at hidx_eq
    have hp2_dvd : (p : ℤ) ^ 2 ∣ -140 := by
      rw [hidx_eq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpdvd) 2) _
    have hp2_nat : p ^ 2 ∣ 140 := Int.natCast_dvd_natCast.mp (dvd_neg.mp hp2_dvd)
    have hp_le : p ≤ 12 := by
      have hle : p ^ 2 ≤ 140 := Nat.le_of_dvd (by decide) hp2_nat
      nlinarith
    have hp2 : p = 2 := by
      have hp_cases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
          p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by
        have := hp.two_le; omega
      rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | norm_num at hp2_nat
    subst hp2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (not_dvd_intIndex_of_eisenstein hf_mon hirr_f
      (fun i hi ↦ Ideal.mem_span_singleton.mp (heis.mem hi)) (by
        intro h4; apply heis.notMem
        rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton])) hpdvd
  exact (isMonogenic_iff_isMonogenic_comp_X_pow_prime_pow_of_eisenstein Nat.prime_two hf_mon heis
    hsqf0 hu).mp hmono_f

end PrimePowerAndPerturbedMonomials

end Papers.arxiv_2404_17351

end
