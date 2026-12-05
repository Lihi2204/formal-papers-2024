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

public import Papers.arxiv_2404_17351.PowerDiscriminant

import PaperLib.RingTheory.AdjoinRoot.Uchida
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Perfect
import TauCeti.Algebra.Polynomial.MapZMod

/-!
# Frobenius Ideal-Square Invariance and Prime-Index Transfer

This module formalizes the prime-index transfer theorems, propositions, lemmas, and corollaries of
Section 2 of Sumandeep Kaur, Surender Kumar, and László Remete, *On the index of power
compositional polynomials* (`arXiv:2404.17351`, DOI `10.1016/j.ffa.2025.102642`), under standard
Lean axioms:
* the constant-term square obstruction (`dvd_intIndex_comp_X_pow_of_sq_dvd_eval_zero`);
* Frobenius ideal-square invariance (`comp_X_pow_mem_span_sq_iff`) and prime-power index stability
  (`dvd_intIndex_comp_X_pow_prime_pow_iff`);
* downward transfer of prime divisors of the index (`dvd_intIndex_comp_X_pow_of_dvd_intIndex`);
* the complete coprime-exponent prime-index characterization
  (`dvd_intIndex_comp_X_pow_iff_of_not_dvd`) and the Eisenstein prime-index non-divisibility
  lemma (`not_dvd_index_of_eisenstein_minpoly`).

## Main declarations

* `Papers.arxiv_2404_17351.dvd_intIndex_comp_X_pow_of_sq_dvd_eval_zero`
* `Papers.arxiv_2404_17351.comp_X_pow_mem_span_sq_iff`
* `Papers.arxiv_2404_17351.dvd_intIndex_comp_X_pow_prime_pow_iff`
* `Papers.arxiv_2404_17351.dvd_intIndex_comp_X_pow_of_dvd_intIndex`
* `Papers.arxiv_2404_17351.not_dvd_intIndex_comp_X_pow_of_not_dvd_of_not_dvd_eval_zero`
* `Papers.arxiv_2404_17351.dvd_intIndex_comp_X_pow_iff_of_not_dvd`
* `Papers.arxiv_2404_17351.not_dvd_index_of_eisenstein_minpoly`

## Source correspondence

* `main.tex` (`arXiv:2404.17351`), Section 2:
  - Proposition `\label{re}` (lines 483–488): `dvd_intIndex_comp_X_pow_of_sq_dvd_eval_zero`;
  - Theorem `\label{T1}` (lines 492–522): `comp_X_pow_mem_span_sq_iff`;
  - Corollary `\label{C1}` (lines 543–552): `dvd_intIndex_comp_X_pow_prime_pow_iff`;
  - Lemma `\label{L1}` (lines 554–559): `dvd_intIndex_comp_X_pow_of_dvd_intIndex`;
  - Proposition `\label{C2}` (lines 601–645):
    `not_dvd_intIndex_comp_X_pow_of_not_dvd_of_not_dvd_eval_zero`,
    `dvd_intIndex_comp_X_pow_iff_of_not_dvd`;
  - Lemma `\label{th2.1}` (lines 657–659): `not_dvd_index_of_eisenstein_minpoly`.

## Formalization Notes

None in the results covered by this module.
-/

public section

namespace Papers.arxiv_2404_17351

open Polynomial
open PaperLib.Polynomial
open scoped NumberField

/-! ### 1. Frobenius ideal-square invariance and prime-power / downward index transfer -/

section IdealSquareAndIndexTransfer

private lemma exists_monic_lift_zmod (p : ℕ) {q : (ZMod p)[X]} (hq : q.Monic) :
    ∃ g : ℤ[X], g.Monic ∧ g.map (Int.castRingHom (ZMod p)) = q := by
  have hlifts : q ∈ Polynomial.lifts (Int.castRingHom (ZMod p)) :=
    Polynomial.map_surjective _ ZMod.intCast_surjective q
  obtain ⟨g, hmap, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts hq
  exact ⟨g, hmon, hmap⟩

private lemma natCast_mul_mem_span_sq_iff {p : ℕ} (hp : p.Prime) {g u : ℤ[X]} (hg : g.Monic) :
    (p : ℤ[X]) * u ∈ Ideal.span {(p : ℤ[X]), g} ^ 2 ↔
      g.map (Int.castRingHom (ZMod p)) ∣ u.map (Int.castRingHom (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Ideal.mem_span_int_prime_monic_sq_iff hg]
  have hmap_zero : ((p : ℤ[X]) * u).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_mul, Polynomial.map_natCast, ← C_eq_natCast, ZMod.natCast_self, C_0,
      zero_mul]
  rw [hmap_zero]
  refine ⟨fun ⟨hdvd, _⟩ ↦ ?_, fun hdvd ↦ ⟨?_, dvd_zero _⟩⟩
  · have hmod : (p : ℤ[X]) ∣ u %ₘ g := by
      rw [← C_eq_natCast, ← smul_eq_C_mul, Polynomial.smul_modByMonic, smul_eq_C_mul,
        C_eq_natCast, pow_two] at hdvd
      exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hdvd
    have hmz : (u %ₘ g).map (Int.castRingHom (ZMod p)) = 0 :=
      (Polynomial.map_intCastRingHom_zmod_eq_zero_iff (u %ₘ g)).mpr hmod
    rwa [Polynomial.map_modByMonic _ hg,
      Polynomial.modByMonic_eq_zero_iff_dvd (hg.map (Int.castRingHom (ZMod p)))] at hmz
  · have hmz : (u %ₘ g).map (Int.castRingHom (ZMod p)) = 0 := by
      rwa [Polynomial.map_modByMonic _ hg,
        Polynomial.modByMonic_eq_zero_iff_dvd (hg.map (Int.castRingHom (ZMod p)))]
    have hmod : (p : ℤ[X]) ∣ u %ₘ g :=
      (Polynomial.map_intCastRingHom_zmod_eq_zero_iff (u %ₘ g)).mp hmz
    rw [← C_eq_natCast, ← smul_eq_C_mul, Polynomial.smul_modByMonic, smul_eq_C_mul,
      C_eq_natCast, pow_two]
    exact mul_dvd_mul_left (p : ℤ[X]) hmod

/-- If `f : ℤ[X]` is monic, `1 < l`, `f(X ^ l)` is irreducible over `ℚ`, and `p ^ 2 ∣ f.eval 0`
for a prime `p`, then `p` divides `intIndex (f(X ^ l))`. -/
theorem dvd_intIndex_comp_X_pow_of_sq_dvd_eval_zero {f : ℤ[X]} (hf : f.Monic) {l : ℕ}
    (hl : 1 < l) (hirr : Irreducible ((f.comp (X ^ l)).map (algebraMap ℤ ℚ))) {p : ℕ}
    (hp : p.Prime) (hp2 : (p : ℤ) ^ 2 ∣ f.eval 0) :
    p ∣ intIndex (monic_comp_X_pow hf (lt_trans zero_lt_one hl)) hirr := by
  have : Fact p.Prime := ⟨hp⟩
  refine (dvd_intIndex_iff_exists_mem_span_sq (monic_comp_X_pow hf (lt_trans zero_lt_one hl))
      hirr hp).mpr ⟨X, monic_X, by rw [Polynomial.map_X]; exact irreducible_X, ?_⟩
  rw [Ideal.mem_span_int_prime_monic_sq_iff monic_X]
  constructor
  · have hmodX : (f.comp (X ^ l)) %ₘ X = C (f.eval 0) := by
      conv_lhs => rhs; rw [show (X : ℤ[X]) = X - C 0 by simp]
      rw [modByMonic_X_sub_C_eq_C_eval, eval_zero_comp_X_pow f (lt_trans zero_lt_one hl)]
    obtain ⟨k, hk⟩ := hp2
    refine ⟨C k, ?_⟩
    rw [hmodX, hk, map_mul, map_pow, map_natCast]
  · have hdvdX : (X - C (0 : ℤ)) ∣ f - C (f.eval 0) := dvd_iff_isRoot.mpr (by simp)
    rw [C_0, sub_zero] at hdvdX
    obtain ⟨q, hq⟩ := hdvdX
    have hcomp : f.comp (X ^ l) = X ^ l * q.comp (X ^ l) + C (f.eval 0) := by
      have hfeq : f = X * q + C (f.eval 0) := eq_add_of_sub_eq hq
      conv_lhs => rw [hfeq]
      simp only [add_comp, mul_comp, X_comp, C_comp]
    have hmap_c : (C (f.eval 0)).map (Int.castRingHom (ZMod p)) = 0 := by
      have hz : Int.castRingHom (ZMod p) (f.eval 0) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans (dvd_pow_self _ two_ne_zero) hp2)
      rw [Polynomial.map_C, hz, C_0]
    rw [hcomp, Polynomial.map_add, hmap_c, add_zero, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X]
    exact dvd_mul_of_dvd_left (pow_dvd_pow X hl) _

/-- Let `p` be a prime and `g : ℤ[X]` a monic polynomial irreducible modulo `p`. If
`f ∈ Ideal.span {(p : ℤ[X]), g ^ 2}`, then
`f ∈ Ideal.span {(p : ℤ[X]), g} ^ 2 ↔ f.comp (X ^ p) ∈ Ideal.span {(p : ℤ[X]), g} ^ 2`. -/
theorem comp_X_pow_mem_span_sq_iff {f g : ℤ[X]} {p : ℕ} (hp : p.Prime) (hg : g.Monic)
    (hirr : Irreducible (g.map (Int.castRingHom (ZMod p))))
    (hf : f ∈ Ideal.span {(p : ℤ[X]), g ^ 2}) :
    f ∈ Ideal.span {(p : ℤ[X]), g} ^ 2 ↔ f.comp (X ^ p) ∈ Ideal.span {(p : ℤ[X]), g} ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Ideal ℤ[X] := Ideal.span {(p : ℤ[X]), g}
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hf
  set q := v
  set t := u
  have hfg : f = g ^ 2 * q + (p : ℤ[X]) * t := by
    rw [← huv]
    ring
  have hf_equiv : f ∈ M ^ 2 ↔ (p : ℤ[X]) * t ∈ M ^ 2 := by
    have hg_mem : g ∈ M := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton g))
    have hq_mem : g ^ 2 * q ∈ M ^ 2 := (M ^ 2).mul_mem_right q (Ideal.pow_mem_pow hg_mem 2)
    rw [hfg]
    exact (M ^ 2).add_mem_iff_right hq_mem
  have hgp_mem : g.comp (X ^ p) ∈ M := by
    rw [Ideal.mem_span_int_prime_monic_iff_dvd hg, map_zmod_comp_X_pow_prime]
    exact dvd_pow_self _ hp.ne_zero
  have hfc_equiv : f.comp (X ^ p) ∈ M ^ 2 ↔ (p : ℤ[X]) * t.comp (X ^ p) ∈ M ^ 2 := by
    have hfcomp : f.comp (X ^ p) = (g.comp (X ^ p)) ^ 2 * q.comp (X ^ p) +
        (p : ℤ[X]) * t.comp (X ^ p) := by
      conv_lhs => rw [hfg]
      simp only [add_comp, mul_comp, pow_comp, natCast_comp]
    have hqc_mem : (g.comp (X ^ p)) ^ 2 * q.comp (X ^ p) ∈ M ^ 2 :=
      (M ^ 2).mul_mem_right _ (Ideal.pow_mem_pow hgp_mem 2)
    rw [hfcomp]
    exact (M ^ 2).add_mem_iff_right hqc_mem
  rw [hf_equiv, hfc_equiv, natCast_mul_mem_span_sq_iff hp hg,
    natCast_mul_mem_span_sq_iff hp hg, map_zmod_comp_X_pow_prime]
  exact hirr.prime.dvd_pow_iff_dvd hp.ne_zero |>.symm

private lemma comp_X_pow_prime_pow_mem_span_sq_iff {f g : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hg : g.Monic) (hirr : Irreducible (g.map (Int.castRingHom (ZMod p))))
    (hdvd : g.map (Int.castRingHom (ZMod p)) ∣ f.map (Int.castRingHom (ZMod p))) :
    ∀ u : ℕ, 0 < u →
      (f.comp (X ^ p) ∈ Ideal.span {(p : ℤ[X]), g} ^ 2 ↔
        f.comp (X ^ (p ^ u)) ∈ Ideal.span {(p : ℤ[X]), g} ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    have hstep : f.comp (X ^ (p ^ (u + 1))) = (f.comp (X ^ (p ^ u))).comp (X ^ p) := by
      rw [pow_succ', pow_mul, ← X_pow_comp, ← comp_assoc]
    have hmem_sq : f.comp (X ^ (p ^ u)) ∈ Ideal.span {(p : ℤ[X]), g ^ 2} := by
      rw [Ideal.mem_span_int_prime_monic_pow_iff_dvd hg]
      have hpu_ge : 2 ≤ p ^ u := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ u := Nat.pow_le_pow_right hp.pos hu
      rw [map_zmod_comp_X_pow_prime_pow hp u f]
      exact dvd_trans (pow_dvd_pow _ hpu_ge) (pow_dvd_pow_of_dvd hdvd (p ^ u))
    rw [ih, hstep]
    exact comp_X_pow_mem_span_sq_iff hp hg hirr hmem_sq

/-- For a monic polynomial `f : ℤ[X]`, prime `p`, and `0 < u` with `f(X ^ (p ^ u))` irreducible
over `ℚ`, `p ∣ intIndex (f(X ^ p))` if and only if `p ∣ intIndex (f(X ^ (p ^ u)))`. -/
theorem dvd_intIndex_comp_X_pow_prime_pow_iff {f : ℤ[X]} (hf : f.Monic) {p u : ℕ}
    (hp : p.Prime) (hu : 0 < u)
    (hirr : Irreducible ((f.comp (X ^ (p ^ u))).map (algebraMap ℤ ℚ))) :
    p ∣ intIndex (monic_comp_X_pow hf hp.pos)
        (irreducible_map_rat_comp_X_pow_of_dvd (dvd_pow_self p hu.ne') hirr) ↔
      p ∣ intIndex (monic_comp_X_pow hf (pow_pos hp.pos u)) hirr := by
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  have hirr_p := irreducible_map_rat_comp_X_pow_of_dvd (dvd_pow_self p hu.ne') hirr
  rw [dvd_intIndex_iff_exists_mem_span_sq (monic_comp_X_pow hf hp.pos) hirr_p hp,
    dvd_intIndex_iff_exists_mem_span_sq (monic_comp_X_pow hf (pow_pos hp.pos u)) hirr hp]
  constructor
  · rintro ⟨g, hg_mon, hg_irr, hmem⟩
    have hdvd_p : (g.map π) ^ 2 ∣ (f.comp (X ^ p)).map π :=
      (Ideal.mem_span_int_prime_monic_sq_iff hg_mon).mp hmem |>.2
    rw [map_zmod_comp_X_pow_prime] at hdvd_p
    have hdvd_f : g.map π ∣ f.map π :=
      hg_irr.prime.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ two_ne_zero) hdvd_p)
    exact ⟨g, hg_mon, hg_irr,
      (comp_X_pow_prime_pow_mem_span_sq_iff hp hg_mon hg_irr hdvd_f u hu).mp hmem⟩
  · rintro ⟨g, hg_mon, hg_irr, hmem⟩
    have hdvd_pu : (g.map π) ^ 2 ∣ (f.comp (X ^ (p ^ u))).map π :=
      (Ideal.mem_span_int_prime_monic_sq_iff hg_mon).mp hmem |>.2
    rw [map_zmod_comp_X_pow_prime_pow hp u f] at hdvd_pu
    have hdvd_f : g.map π ∣ f.map π :=
      hg_irr.prime.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ two_ne_zero) hdvd_pu)
    exact ⟨g, hg_mon, hg_irr,
      (comp_X_pow_prime_pow_mem_span_sq_iff hp hg_mon hg_irr hdvd_f u hu).mpr hmem⟩

/-- If `p` is a prime dividing `intIndex f` and `f(X ^ l)` (`0 < l`) is irreducible over `ℚ`,
then `p` divides `intIndex (f(X ^ l))`. -/
theorem dvd_intIndex_comp_X_pow_of_dvd_intIndex {f : ℤ[X]} (hf : f.Monic) {l : ℕ}
    (hl : 0 < l) (hirr : Irreducible ((f.comp (X ^ l)).map (algebraMap ℤ ℚ))) {p : ℕ}
    (hp : p.Prime)
    (hpdvd : p ∣ intIndex hf (irreducible_map_rat_of_comp_X_pow hirr)) :
    p ∣ intIndex (monic_comp_X_pow hf hl) hirr := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  obtain ⟨g, hg_mon, hg_irr, hf_mem⟩ :=
    (dvd_intIndex_iff_exists_mem_span_sq hf (irreducible_map_rat_of_comp_X_pow hirr) hp).mp hpdvd
  have hf_comp_mem : f.comp (X ^ l) ∈ Ideal.span {(p : ℤ[X]), g.comp (X ^ l)} ^ 2 := by
    have hmap : f.comp (X ^ l) ∈ (Ideal.span {(p : ℤ[X]), g} ^ 2).map (compRingHom (X ^ l)) :=
      Ideal.mem_map_of_mem _ hf_mem
    rwa [Ideal.map_pow, Ideal.map_span, Set.image_pair, coe_compRingHom_apply,
      coe_compRingHom_apply, natCast_comp] at hmap
  have hg_comp_mon : (g.comp (X ^ l)).Monic := monic_comp_X_pow hg_mon hl
  have hdeg_g : 0 < (g.map π).natDegree :=
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hg_irr)
  have hdeg_gc : 0 < ((g.comp (X ^ l)).map π).natDegree := by
    rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, natDegree_comp_X_pow]
    exact Nat.mul_pos hdeg_g hl
  have hne_unit : ¬ IsUnit ((g.comp (X ^ l)).map π) := by
    intro hu
    rw [natDegree_eq_zero_of_isUnit hu] at hdeg_gc
    exact lt_irrefl 0 hdeg_gc
  have hne_zero : (g.comp (X ^ l)).map π ≠ 0 := (hg_comp_mon.map π).ne_zero
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hne_unit hne_zero
  let h_bar := normalize q
  have hh_bar_irr : Irreducible h_bar := (associated_normalize q).irreducible_iff.mp hq_irr
  have hh_bar_mon : h_bar.Monic := monic_normalize hq_irr.ne_zero
  have hh_bar_dvd : h_bar ∣ (g.comp (X ^ l)).map π := (normalize_dvd_iff).mpr hq_dvd
  obtain ⟨h, hh_mon, hh_map⟩ := exists_monic_lift_zmod p hh_bar_mon
  have hle : Ideal.span {(p : ℤ[X]), g.comp (X ^ l)} ≤ Ideal.span {(p : ℤ[X]), h} := by
    rw [Ideal.span_le, Set.pair_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    rw [SetLike.mem_coe, Ideal.mem_span_int_prime_monic_iff_dvd hh_mon, hh_map]
    exact hh_bar_dvd
  refine (dvd_intIndex_iff_exists_mem_span_sq (monic_comp_X_pow hf hl) hirr hp).mpr
    ⟨h, hh_mon, hh_map.symm ▸ hh_bar_irr, Ideal.pow_right_mono hle 2 hf_comp_mem⟩

end IdealSquareAndIndexTransfer

/-! ### 2. Coprime-exponent prime-index characterization and Eisenstein lemma -/

section CoprimePrimeCharacterization

/-- If `f : ℤ[X]` is monic, `0 < l`, `f.comp (X ^ l)` is irreducible over `ℚ`, and `p` is a prime
dividing none of `l`, `f.eval 0`, or `intIndex f`, then `p` does not divide
`intIndex (f.comp (X ^ l))`. -/
theorem not_dvd_intIndex_comp_X_pow_of_not_dvd_of_not_dvd_eval_zero {f : ℤ[X]} (hf : f.Monic)
    {l : ℕ} (hl : 0 < l) (hirr : Irreducible ((f.comp (X ^ l)).map (algebraMap ℤ ℚ)))
    {p : ℕ} (hp : p.Prime) (hpl : ¬ p ∣ l) (hpf0 : ¬ (p : ℤ) ∣ f.eval 0)
    (hpidx : ¬ p ∣ intIndex hf (irreducible_map_rat_of_comp_X_pow hirr)) :
    ¬ p ∣ intIndex (monic_comp_X_pow hf hl) hirr := by
  have hirr_f : Irreducible (f.map (algebraMap ℤ ℚ)) := irreducible_map_rat_of_comp_X_pow hirr
  have : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨hirr_f⟩
  have : Fact (Irreducible ((f.comp (X ^ l)).map (algebraMap ℤ ℚ))) := ⟨hirr⟩
  let K := AdjoinRoot (f.map (algebraMap ℤ ℚ))
  let L := AdjoinRoot ((f.comp (X ^ l)).map (algebraMap ℤ ℚ))
  let φ : K →ₐ[ℚ] L := AdjoinRoot.liftAlgHom (f.map (algebraMap ℤ ℚ)) (Algebra.ofId ℚ L)
    ((AdjoinRoot.root ((f.comp (X ^ l)).map (algebraMap ℤ ℚ))) ^ l) (by
      have hroot : (AdjoinRoot.root ((f.comp (X ^ l)).map (algebraMap ℤ ℚ))) ^ l =
          aeval (AdjoinRoot.root ((f.comp (X ^ l)).map (algebraMap ℤ ℚ))) (X ^ l : ℚ[X]) := by
        simp
      rw [Algebra.toRingHom_ofId, ← aeval_def, hroot, ← aeval_comp,
        show ((f.map (algebraMap ℤ ℚ)).comp (X ^ l)) =
          (f.comp (X ^ l)).map (algebraMap ℤ ℚ) from by
            rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X],
        aeval_def, ← AdjoinRoot.eval₂_root ((f.comp (X ^ l)).map (algebraMap ℤ ℚ))]
      congr 1)
  let _ : Algebra K L := φ.toRingHom.toAlgebra
  have htower : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have hrankK : Module.finrank ℚ K = f.natDegree := by
    rw [(AdjoinRoot.powerBasis hirr_f.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      hf.natDegree_map]
  have hrankL : Module.finrank ℚ L = f.natDegree * l := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      (monic_comp_X_pow hf hl).natDegree_map, natDegree_comp_X_pow]
  have hfd_pos : 0 < f.natDegree := by
    rw [← hf.natDegree_map (algebraMap ℤ ℚ)]
    exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr_f)
  have hrankKL : Module.finrank K L = l := by
    rw [hrankK, hrankL] at htower
    exact Nat.eq_of_mul_eq_mul_left hfd_pos htower
  have hdvd_discr : (NumberField.discr K) ^ l ∣ NumberField.discr L := by
    simpa [hrankKL] using PaperLib.NumberField.discr_pow_finrank_dvd_discr K L
  obtain ⟨m, hm⟩ := hdvd_discr
  have hdiscr_f : f.discr = (intIndex hf hirr_f : ℤ) ^ 2 * NumberField.discr K :=
    discr_eq_intIndex_sq_mul_discr hf hirr_f
  have hdiscr_g : (f.comp (X ^ l)).discr =
      (intIndex (monic_comp_X_pow hf hl) hirr : ℤ) ^ 2 * NumberField.discr L :=
    discr_eq_intIndex_sq_mul_discr (monic_comp_X_pow hf hl) hirr
  obtain ⟨s, hs⟩ := discr_comp_X_pow_eq_pm hf hl
  have hcancel : (intIndex (monic_comp_X_pow hf hl) hirr : ℤ) ^ 2 * m =
      s * (intIndex hf hirr_f : ℤ) ^ (2 * l) * (l : ℤ) ^ (f.natDegree * l) *
        (f.eval 0) ^ (l - 1) := by
    have hKpow : (NumberField.discr K) ^ l ≠ 0 := pow_ne_zero l (NumberField.discr_ne_zero K)
    apply mul_right_cancel₀ hKpow
    calc (intIndex (monic_comp_X_pow hf hl) hirr : ℤ) ^ 2 * m *
            (NumberField.discr K) ^ l
        = (intIndex (monic_comp_X_pow hf hl) hirr : ℤ) ^ 2 *
            NumberField.discr L := by rw [hm]; ring
      _ = (f.comp (X ^ l)).discr := hdiscr_g.symm
      _ = s * f.discr ^ l * (l : ℤ) ^ (f.natDegree * l) * (f.eval 0) ^ (l - 1) := hs
      _ = s * ((intIndex hf hirr_f : ℤ) ^ 2 * NumberField.discr K) ^ l *
            (l : ℤ) ^ (f.natDegree * l) * (f.eval 0) ^ (l - 1) := by rw [hdiscr_f]
      _ = (s * (intIndex hf hirr_f : ℤ) ^ (2 * l) * (l : ℤ) ^ (f.natDegree * l) *
            (f.eval 0) ^ (l - 1)) * (NumberField.discr K) ^ l := by
          rw [mul_pow, ← pow_mul]
          ring
  intro hpdvd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_rhs : (p : ℤ) ∣ s * (intIndex hf hirr_f : ℤ) ^ (2 * l) *
      (l : ℤ) ^ (f.natDegree * l) * (f.eval 0) ^ (l - 1) := by
    rw [← hcancel]
    exact dvd_mul_of_dvd_left (dvd_pow (Int.natCast_dvd_natCast.mpr hpdvd) two_ne_zero) m
  rcases hpZ.dvd_or_dvd hp_rhs with h1 | h4
  · rcases hpZ.dvd_or_dvd h1 with h2 | h3
    · rcases hpZ.dvd_or_dvd h2 with hs_dvd | hidx_dvd
      · exact hpZ.not_dvd_one (hs_dvd.trans s.isUnit.dvd)
      · exact hpidx (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow hidx_dvd))
    · exact hpl (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow h3))
  · exact hpf0 (hpZ.dvd_of_dvd_pow h4)

private lemma squarefree_comp_X_pow_zmod_of_ne_X {p l : ℕ} [Fact p.Prime] (hl0 : 0 < l)
    (hpl : ¬ p ∣ l) {q : (ZMod p)[X]} (hq_irr : Irreducible q) (hq_mon : q.Monic)
    (hq_ne_X : q ≠ X) : Squarefree (q.comp (X ^ l)) := by
  have hq_sep : q.Separable := PerfectField.separable_of_irreducible hq_irr
  refine Separable.squarefree ?_
  rw [separable_def] at hq_sep ⊢
  rw [derivative_comp, derivative_X_pow]
  have hcop1 : IsCoprime (q.comp (X ^ l)) (q.derivative.comp (X ^ l)) := by
    obtain ⟨a, b, hab⟩ := hq_sep
    refine ⟨a.comp (X ^ l), b.comp (X ^ l), ?_⟩
    have := congrArg (fun r : (ZMod p)[X] ↦ r.comp (X ^ l)) hab
    simpa [add_comp, mul_comp, one_comp] using this
  have hcop2 : IsCoprime (q.comp (X ^ l)) (C (l : ZMod p)) := by
    have hlZ : (l : ZMod p) ≠ 0 := by
      intro h0
      rw [CharP.cast_eq_zero_iff (ZMod p) p] at h0
      exact hpl h0
    exact ⟨0, C (l : ZMod p)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hlZ, C_1]⟩
  have hcop3 : IsCoprime (q.comp (X ^ l)) (X ^ (l - 1)) := by
    have hnotX : ¬ X ∣ q := fun hdvd ↦ hq_ne_X
      (Polynomial.eq_of_monic_of_associated hq_mon monic_X
        (irreducible_X.associated_of_dvd hq_irr hdvd).symm)
    have hnotXc : ¬ X ∣ q.comp (X ^ l) := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_zero_comp_X_pow _ hl0,
        ← coeff_zero_eq_eval_zero, ← X_dvd_iff]
      exact hnotX
    exact (irreducible_X.coprime_iff_not_dvd.mpr hnotXc).symm.pow_right
  exact (hcop2.mul_right hcop3).mul_right hcop1

private lemma not_dvd_intIndex_comp_X_pow_of_not_dvd_of_dvd_eval_zero {f : ℤ[X]} (hf : f.Monic)
    {l : ℕ} (hl : 1 < l) (hirr : Irreducible ((f.comp (X ^ l)).map (algebraMap ℤ ℚ)))
    {p : ℕ} (hp : p.Prime) (hpl : ¬ p ∣ l) (hpf0sq : ¬ (p : ℤ) ^ 2 ∣ f.eval 0)
    (hpidx : ¬ p ∣ intIndex hf (irreducible_map_rat_of_comp_X_pow hirr)) :
    ¬ p ∣ intIndex (monic_comp_X_pow hf (lt_trans zero_lt_one hl)) hirr := by
  classical
  have hl0 : 0 < l := lt_trans zero_lt_one hl
  have hirr_f := irreducible_map_rat_of_comp_X_pow hirr
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  intro hpdvd
  obtain ⟨h, hh_mon, hh_irr, hf_comp_mem⟩ :=
    (dvd_intIndex_iff_exists_mem_span_sq (monic_comp_X_pow hf hl0) hirr hp).mp hpdvd
  by_cases hhX : h.map π = X
  · have hspan_eq : Ideal.span {(p : ℤ[X]), h} = Ideal.span {(p : ℤ[X]), X} := by
      apply le_antisymm
      · rw [Ideal.span_le, Set.pair_subset_iff]
        refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
        rw [SetLike.mem_coe, Ideal.mem_span_int_prime_monic_iff_dvd monic_X,
          Polynomial.map_X, show h.map (Int.castRingHom (ZMod p)) = X from hhX]
      · rw [Ideal.span_le, Set.pair_subset_iff]
        refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
        rw [SetLike.mem_coe, Ideal.mem_span_int_prime_monic_iff_dvd hh_mon,
          show h.map (Int.castRingHom (ZMod p)) = X from hhX, Polynomial.map_X]
    have hmodX : (f.comp (X ^ l)) %ₘ X = C (f.eval 0) := by
      conv_lhs => rhs; rw [show (X : ℤ[X]) = X - C 0 by simp]
      rw [modByMonic_X_sub_C_eq_C_eval, eval_zero_comp_X_pow f hl0]
    rw [hspan_eq, Ideal.mem_span_int_prime_monic_sq_iff monic_X, hmodX] at hf_comp_mem
    obtain ⟨k, hk⟩ := hf_comp_mem.1
    rw [← C_eq_natCast, ← C_pow] at hk
    have h0 := congrArg (fun r : ℤ[X] ↦ r.coeff 0) hk
    rw [coeff_C_zero, coeff_C_mul] at h0
    exact hpf0sq ⟨k.coeff 0, h0⟩
  · have hh_mon_bar : (h.map π).Monic := hh_mon.map π
    have hf_bar_ne : f.map π ≠ 0 := (hf.map π).ne_zero
    have hh2_dvd : (h.map π) ^ 2 ∣ (f.map π).comp (X ^ l) := by
      have h2 := (Ideal.mem_span_int_prime_monic_sq_iff hh_mon).mp hf_comp_mem |>.2
      rwa [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X] at h2
    set facs := UniqueFactorizationMonoid.normalizedFactors (f.map π)
    have hfac_prod : facs.prod = f.map π := by
      simpa [(hf.map π).leadingCoeff] using Polynomial.leadingCoeff_mul_prod_normalizedFactors
        (f.map π)
    have hcomp_prod : (f.map π).comp (X ^ l) =
        ∏ q ∈ facs.toFinset, (q.comp (X ^ l)) ^ facs.count q := by
      rw [← hfac_prod, Finset.prod_multiset_count, prod_comp]
      exact Finset.prod_congr rfl fun q _ ↦ by rw [pow_comp]
    rw [hcomp_prod] at hh2_dvd
    obtain ⟨q, hq_mem, hq_dvd_pow⟩ := hh_irr.prime.exists_mem_finset_dvd
      (dvd_trans (dvd_pow_self _ two_ne_zero) hh2_dvd)
    have hq_dvd : h.map π ∣ q.comp (X ^ l) := hh_irr.prime.dvd_of_dvd_pow hq_dvd_pow
    obtain ⟨hq_irr, hq_mon, -⟩ :=
      (Polynomial.mem_normalizedFactors_iff hf_bar_ne).mp (Multiset.mem_toFinset.mp hq_mem)
    have hq_ne_X : q ≠ X := by
      rintro rfl
      rw [X_comp] at hq_dvd
      exact hhX (Polynomial.eq_of_monic_of_associated hh_mon_bar monic_X
        (hh_irr.associated_of_dvd irreducible_X (hh_irr.prime.dvd_of_dvd_pow hq_dvd)))
    have hq_sqf_comp : Squarefree (q.comp (X ^ l)) :=
      squarefree_comp_X_pow_zmod_of_ne_X hl0 hpl hq_irr hq_mon hq_ne_X
    have hq_pow_ge : 2 ≤ facs.count q := by
      by_contra! hlt2
      have hcount1 : facs.count q = 1 := by
        have := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq_mem)
        omega
      rw [← Finset.mul_prod_erase facs.toFinset _ hq_mem, hcount1, pow_one] at hh2_dvd
      have hnot_other : ¬ h.map π ∣
          ∏ q' ∈ facs.toFinset.erase q, (q'.comp (X ^ l)) ^ facs.count q' := by
        intro hdvd_er
        obtain ⟨q', hq'_er, hq'_pow⟩ := hh_irr.prime.exists_mem_finset_dvd hdvd_er
        obtain ⟨hq'_irr, hq'_mon, -⟩ := (Polynomial.mem_normalizedFactors_iff hf_bar_ne).mp
          (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hq'_er))
        have hcop_qq' : IsCoprime q q' :=
          hq_irr.coprime_iff_not_dvd.mpr fun hdvd ↦ (Finset.mem_erase.mp hq'_er).1
            (Polynomial.eq_of_monic_of_associated hq'_mon hq_mon
              (hq_irr.associated_of_dvd hq'_irr hdvd).symm)
        have hcop_comp : IsCoprime (q.comp (X ^ l)) (q'.comp (X ^ l)) := by
          rw [← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow]
          exact (isCoprime_expand hl0.ne').mpr hcop_qq'
        exact hh_irr.not_isUnit
          (hcop_comp.isUnit_of_dvd' hq_dvd (hh_irr.prime.dvd_of_dvd_pow hq'_pow))
      have hh2_q : (h.map π) * (h.map π) ∣ q.comp (X ^ l) := by
        rw [pow_two] at hh2_dvd
        obtain ⟨k, hk⟩ := hq_dvd
        rw [hk, mul_assoc] at hh2_dvd
        rcases hh_irr.prime.dvd_or_dvd ((mul_dvd_mul_iff_left hh_irr.ne_zero).mp hh2_dvd) with
            hdk | hd_er
        · exact hk ▸ mul_dvd_mul_left (h.map π) hdk
        · exact absurd hd_er hnot_other
      exact hh_irr.not_isUnit (hq_sqf_comp (h.map π) hh2_q)
    obtain ⟨g, hg_mon, hg_map⟩ := exists_monic_lift_zmod p hq_mon
    have hg_irr : Irreducible (g.map π) := hg_map.symm ▸ hq_irr
    have hq2_dvd_f : q ^ 2 ∣ f.map π := by
      rw [← hfac_prod, Finset.prod_multiset_count]
      exact dvd_trans (pow_dvd_pow q hq_pow_ge) (Finset.dvd_prod_of_mem _ hq_mem)
    have hf_not_mem_p2 : f ∉ Ideal.span {(p : ℤ[X]) ^ 2, g} := fun hmem_p2 ↦
      hpidx ((dvd_intIndex_iff_exists_mem_span_sq hf hirr_f hp).mpr ⟨g, hg_mon, hg_irr, by
        rw [Ideal.span_int_prime_monic_sq_eq_inf p hg_mon, Submodule.mem_inf]
        exact ⟨hmem_p2, (Ideal.mem_span_int_prime_monic_pow_iff_dvd hg_mon).mpr
          (hg_map.symm ▸ hq2_dvd_f)⟩⟩)
    have hmod_dvd : (p : ℤ[X]) ∣ f %ₘ g := by
      rw [← Polynomial.map_intCastRingHom_zmod_eq_zero_iff (n := p),
        Polynomial.map_modByMonic _ hg_mon,
        Polynomial.modByMonic_eq_zero_iff_dvd (hg_mon.map π), hg_map]
      exact dvd_trans (dvd_pow_self q two_ne_zero) hq2_dvd_f
    obtain ⟨s, hs⟩ := hmod_dvd
    have hs_not_dvd : ¬ (p : ℤ[X]) ∣ s := fun hps ↦ hf_not_mem_p2
      ((Ideal.mem_span_int_prime_sq_monic_iff hg_mon).mpr
        (hs ▸ pow_two (p : ℤ[X]) ▸ mul_dvd_mul_left (p : ℤ[X]) hps))
    have hs_deg : s.degree < g.degree := by
      have hmod_lt : (f %ₘ g).degree < g.degree := Polynomial.degree_modByMonic_lt f hg_mon
      rwa [hs, ← C_eq_natCast, Polynomial.degree_C_mul
        (Int.natCast_ne_zero.mpr hp.ne_zero)] at hmod_lt
    have hs_map_ne : s.map π ≠ 0 := fun h0 ↦
      hs_not_dvd ((Polynomial.map_intCastRingHom_zmod_eq_zero_iff s).mp h0)
    have hq_not_dvd_s : ¬ q ∣ s.map π := fun hdvd ↦ by
      have hle := Polynomial.natDegree_le_of_dvd hdvd hs_map_ne
      have hlt : (s.map π).natDegree < g.natDegree := by
        rw [← Nat.cast_lt (α := WithBot ℕ), ← degree_eq_natDegree hs_map_ne,
          ← degree_eq_natDegree hg_mon.ne_zero]
        exact degree_map_le.trans_lt hs_deg
      rw [← hg_mon.natDegree_map π, show g.map π = q from hg_map] at hlt
      omega
    have hcop_qs_comp : IsCoprime (q.comp (X ^ l)) ((s.comp (X ^ l)).map π) := by
      rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
        ← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow]
      exact (isCoprime_expand hl0.ne').mpr (hq_irr.coprime_iff_not_dvd.mpr hq_not_dvd_s)
    have hh_not_dvd_s : ¬ h.map π ∣ (s.comp (X ^ l)).map π := fun hdvd ↦
      hh_irr.not_isUnit (hcop_qs_comp.isUnit_of_dvd' hq_dvd hdvd)
    have hc_dvd : q ∣ (f /ₘ g).map π := by
      have hdiv : f.map π = q * (f /ₘ g).map π := by
        have h1 := congrArg (Polynomial.map π) (modByMonic_add_div f g)
        have h2 : (f %ₘ g).map π = 0 :=
          (Polynomial.map_intCastRingHom_zmod_eq_zero_iff (f %ₘ g)).mpr ⟨s, hs⟩
        rw [Polynomial.map_add, h2, zero_add, Polynomial.map_mul, hg_map] at h1
        exact h1.symm
      rw [hdiv, pow_two] at hq2_dvd_f
      exact (mul_dvd_mul_iff_left hq_irr.ne_zero).mp hq2_dvd_f
    have hps_comp_mem : (p : ℤ[X]) * s.comp (X ^ l) ∈ Ideal.span {(p : ℤ[X]), h} ^ 2 := by
      have hgc_mem : g.comp (X ^ l) ∈ Ideal.span {(p : ℤ[X]), h} := by
        rw [Ideal.mem_span_int_prime_monic_iff_dvd hh_mon, Polynomial.map_comp,
          Polynomial.map_pow, Polynomial.map_X, hg_map]
        exact hq_dvd
      have hcc_mem : (f /ₘ g).comp (X ^ l) ∈ Ideal.span {(p : ℤ[X]), h} := by
        rw [Ideal.mem_span_int_prime_monic_iff_dvd hh_mon, Polynomial.map_comp,
          Polynomial.map_pow, Polynomial.map_X]
        obtain ⟨k, hk⟩ := hc_dvd
        exact dvd_trans hq_dvd ⟨k.comp (X ^ l), by rw [hk, mul_comp]⟩
      have hf_decomp : f.comp (X ^ l) =
          g.comp (X ^ l) * (f /ₘ g).comp (X ^ l) + (p : ℤ[X]) * s.comp (X ^ l) := by
        have h1 : f = g * (f /ₘ g) + (p : ℤ[X]) * s := by
          rw [← hs, add_comm, modByMonic_add_div f g]
        conv_lhs => rw [h1]
        simp only [add_comp, mul_comp, natCast_comp]
      rw [eq_sub_of_add_eq' hf_decomp.symm]
      refine (Ideal.span {(p : ℤ[X]), h} ^ 2).sub_mem hf_comp_mem ?_
      rw [pow_two]
      exact Ideal.mul_mem_mul hgc_mem hcc_mem
    exact hh_not_dvd_s ((natCast_mul_mem_span_sq_iff hp hh_mon).mp hps_comp_mem)

/-- Let `f : ℤ[X]` be monic, `1 < l`, `f(X ^ l)` irreducible over `ℚ`, and `p` a prime with
`p ∤ l`. Then `p` divides `intIndex (f(X ^ l))` if and only if either `p ∣ intIndex f` or
`p ^ 2 ∣ f.eval 0`. -/
theorem dvd_intIndex_comp_X_pow_iff_of_not_dvd {f : ℤ[X]} (hf : f.Monic) {l : ℕ}
    (hl : 1 < l) (hirr : Irreducible ((f.comp (X ^ l)).map (algebraMap ℤ ℚ))) {p : ℕ}
    (hp : p.Prime) (hpl : ¬ p ∣ l) :
    p ∣ intIndex (monic_comp_X_pow hf (lt_trans zero_lt_one hl)) hirr ↔
      p ∣ intIndex hf (irreducible_map_rat_of_comp_X_pow hirr) ∨ (p : ℤ) ^ 2 ∣ f.eval 0 := by
  have hl0 : 0 < l := lt_trans zero_lt_one hl
  constructor
  · intro hpdvd
    by_contra! hneither
    obtain ⟨hpidx, hpf0sq⟩ := hneither
    by_cases hpf0 : (p : ℤ) ∣ f.eval 0
    · exact not_dvd_intIndex_comp_X_pow_of_not_dvd_of_dvd_eval_zero hf hl hirr hp hpl hpf0sq hpidx
        hpdvd
    · exact not_dvd_intIndex_comp_X_pow_of_not_dvd_of_not_dvd_eval_zero hf hl0 hirr hp hpl hpf0
        hpidx hpdvd
  · rintro (hpdvd | hp2)
    · exact dvd_intIndex_comp_X_pow_of_dvd_intIndex hf hl0 hirr hp hpdvd
    · exact dvd_intIndex_comp_X_pow_of_sq_dvd_eval_zero hf hl hirr hp hp2

/-- If `α` is an algebraic integer generating a number field `K` over `ℚ` whose minimal polynomial
`f = minpoly ℤ α` is `p`-Eisenstein for a prime `p`, then `p` does not divide the index
`[𝓞 K : ℤ[α]]`. -/
theorem not_dvd_index_of_eisenstein_minpoly {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (hgen : Algebra.adjoin ℚ {(α : K)} = ⊤) {f : ℤ[X]}
    (hmin : minpoly ℤ α = f) {p : ℕ} (hp : p.Prime)
    (hcoeff : ∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i) (h0 : ¬ (p : ℤ) ^ 2 ∣ f.coeff 0) :
    ¬ p ∣ TauCeti.NumberField.IntegralPrimitiveElement.index ⟨α, hgen⟩ := by
  have : Fact p.Prime := ⟨hp⟩
  refine PaperLib.NumberField.IntegralPrimitiveElement.not_dvd_index_of_eisenstein ⟨α, hgen⟩ ?_ ?_
  · rwa [hmin]
  · rwa [hmin]

end CoprimePrimeCharacterization

end Papers.arxiv_2404_17351

end
