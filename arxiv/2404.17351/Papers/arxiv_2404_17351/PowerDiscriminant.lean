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

public import Papers.arxiv_2404_17351.Basic
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import Mathlib.FieldTheory.SplittingField.Construction
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Resultant Identities, Power-Composition Discriminants, and Tower Discriminants

This module formalizes the resultant identities, discriminant-resultant formula, power-composition
discriminant formula, and number-field tower discriminant divisibility in Section 2 of Sumandeep
Kaur, Surender Kumar, and László Remete, *On the index of power compositional polynomials*
(`arXiv:2404.17351`, DOI `10.1016/j.ffa.2025.102642`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_17351.resultant_eq_prod_eval_left`
* `Papers.arxiv_2404_17351.resultant_eq_prod_eval_right`
* `Papers.arxiv_2404_17351.resultant_eq_prod_sub_roots`
* `Papers.arxiv_2404_17351.resultant_mul_right_of_ne_zero`
* `Papers.arxiv_2404_17351.resultant_int_mul_right`
* `Papers.arxiv_2404_17351.resultant_int_mul_right_of_ne_zero`
* `Papers.arxiv_2404_17351.discr_eq_neg_one_pow_mul_resultant`
* `Papers.arxiv_2404_17351.discr_comp_X_pow_eq_pm`
* `Papers.arxiv_2404_17351.natAbs_discr_comp_X_pow`
* `Papers.arxiv_2404_17351.tower_discr_pow_finrank_dvd`

## Source correspondence

* `main.tex` (`arXiv:2404.17351`), Section 2:
  - Lemma `\label{lemma a}` (lines 561–568): `resultant_eq_prod_sub_roots`,
    `resultant_eq_prod_eval_left`, `resultant_eq_prod_eval_right`,
    `resultant_mul_right_of_ne_zero`, `resultant_int_mul_right`,
    `resultant_int_mul_right_of_ne_zero`;
  - Equation `\eqref{beta}` (lines 571–573): `discr_eq_neg_one_pow_mul_resultant`;
  - Lemma `\label{dfpow}` (lines 574–592): `discr_comp_X_pow_eq_pm`, `natAbs_discr_comp_X_pow`;
  - Lemma `\label{abcd}` (lines 595–597): `tower_discr_pow_finrank_dvd`.

## Formalization Notes

None in the results covered by this module.
-/

public section

namespace Papers.arxiv_2404_17351

open Polynomial
open scoped NumberField

section ResultantAndDiscriminant

/-- Resultant of two nonzero integer polynomials in terms of the evaluation of the right factor at
a degree-sized root enumeration of the left factor in a characteristic-zero field `L`. -/
theorem resultant_eq_prod_eval_left {f g : ℤ[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    {L : Type*} [Field L] [CharZero L] {lam : Fin f.natDegree → L}
    (hlam : IsRootEnumeration f lam) :
    algebraMap ℤ L (f.resultant g) =
      (f.leadingCoeff : L) ^ g.natDegree *
        ∏ i : Fin f.natDegree, (g.map (algebraMap ℤ L)).eval (lam i) := by
  let π : ℤ →+* L := algebraMap ℤ L
  have hinj : Function.Injective π := RingHom.injective_int π
  have hlc_f : π f.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff π hinj).mpr (leadingCoeff_ne_zero.mpr hf)
  have hlc_g : π g.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff π hinj).mpr (leadingCoeff_ne_zero.mpr hg)
  have hdeg_f : (f.map π).natDegree = f.natDegree := natDegree_map_of_leadingCoeff_ne_zero π hlc_f
  have hdeg_g : (g.map π).natDegree = g.natDegree := natDegree_map_of_leadingCoeff_ne_zero π hlc_g
  have hsplits : (f.map π).Splits :=
    hlam.splits (hdeg_f.trans_le (Fintype.card_fin f.natDegree).ge)
  have hres := resultant_eq_prod_eval (f.map π) (g.map π) g.natDegree hdeg_g.le hsplits
  rw [hdeg_f, resultant_map_map] at hres
  have hprod : ((f.map π).roots.map (g.map π).eval).prod =
      ∏ i : Fin f.natDegree, (g.map π).eval (lam i) := by
    rw [isRootEnumeration_iff.mp hlam, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    rfl
  rw [hres, hlam.leadingCoeff_map, hprod, eq_intCast]

/-- Resultant of two nonzero integer polynomials in terms of the evaluation of the left factor at
a degree-sized root enumeration of the right factor in a characteristic-zero field `L`. -/
theorem resultant_eq_prod_eval_right {f g : ℤ[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    {L : Type*} [Field L] [CharZero L] {mu : Fin g.natDegree → L}
    (hmu : IsRootEnumeration g mu) :
    algebraMap ℤ L (f.resultant g) =
      (-1) ^ (f.natDegree * g.natDegree) * (g.leadingCoeff : L) ^ f.natDegree *
        ∏ j : Fin g.natDegree, (f.map (algebraMap ℤ L)).eval (mu j) := by
  rw [resultant_comm f g f.natDegree g.natDegree, map_mul, map_pow, map_neg, map_one,
    resultant_eq_prod_eval_left hg hf hmu, mul_assoc]

/-- Root-difference product formula for the resultant of two nonzero integer polynomials over a
characteristic-zero field `L` in which both polynomials split with root enumerations `lam` and
`mu`. -/
theorem resultant_eq_prod_sub_roots {f g : ℤ[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    {L : Type*} [Field L] [CharZero L] {lam : Fin f.natDegree → L}
    {mu : Fin g.natDegree → L} (hlam : IsRootEnumeration f lam)
    (hmu : IsRootEnumeration g mu) :
    algebraMap ℤ L (f.resultant g) =
      (f.leadingCoeff : L) ^ g.natDegree * (g.leadingCoeff : L) ^ f.natDegree *
        ∏ i : Fin f.natDegree, ∏ j : Fin g.natDegree, (lam i - mu j) := by
  rw [resultant_eq_prod_eval_left hf hg hlam]
  have hfac : g.map (algebraMap ℤ L) =
      C (g.leadingCoeff : L) * ∏ j : Fin g.natDegree, (X - C (mu j)) := by
    simpa [eq_intCast] using hmu.map_eq_C_mul_prod_X_sub_C
  have heval : ∀ i : Fin f.natDegree,
      (g.map (algebraMap ℤ L)).eval (lam i) =
        (g.leadingCoeff : L) * ∏ j : Fin g.natDegree, (lam i - mu j) := fun i ↦ by
    rw [hfac, eval_mul, eval_C, eval_prod]
    refine congrArg ((g.leadingCoeff : L) * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
    simp
  simp_rw [heval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Multiplicativity of the resultant in the right argument for nonzero `g, h : ℤ[X]`. -/
theorem resultant_mul_right_of_ne_zero {f g h : ℤ[X]} (hg : g ≠ 0) (hh : h ≠ 0) :
    f.resultant (g * h) = f.resultant g * f.resultant h := by
  have hdeg : (g * h).natDegree = g.natDegree + h.natDegree := natDegree_mul hg hh
  change f.resultant (g * h) f.natDegree (g * h).natDegree = _
  rw [hdeg]
  exact resultant_mul_right f g h f.natDegree le_rfl

/-- Scalar scaling in the right argument of `Polynomial.resultant` at explicit degree bounds. -/
theorem resultant_int_mul_right (f g : ℤ[X]) (a : ℤ) :
    f.resultant (C a * g) f.natDegree g.natDegree = a ^ f.natDegree * f.resultant g :=
  resultant_C_mul_right f g f.natDegree g.natDegree a

/-- Scalar scaling in the right argument of `Polynomial.resultant` for nonzero `a : ℤ`. -/
theorem resultant_int_mul_right_of_ne_zero (f g : ℤ[X]) {a : ℤ} (ha : a ≠ 0) :
    f.resultant (C a * g) = a ^ f.natDegree * f.resultant g := by
  have hdeg : (C a * g).natDegree = g.natDegree := natDegree_C_mul ha
  change f.resultant (C a * g) f.natDegree (C a * g).natDegree = _
  rw [hdeg, resultant_C_mul_right]

/-- For a monic integer polynomial `f`, `f.discr` equals `(-1) ^ (f.natDegree *
(f.natDegree - 1) / 2) * f.resultant f.derivative f.natDegree (f.natDegree - 1)`. -/
theorem discr_eq_neg_one_pow_mul_resultant {f : ℤ[X]} (hf : f.Monic) :
    f.discr =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
        f.resultant f.derivative f.natDegree (f.natDegree - 1) := by
  have hsq : ((-1 : ℤ) ^ (f.natDegree * (f.natDegree - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc
    f.discr = ((-1 : ℤ) ^ (f.natDegree * (f.natDegree - 1) / 2)) ^ 2 * f.discr := by
      rw [hsq, one_mul]
    _ = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
          ((-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr) := by ring
    _ = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
          f.resultant f.derivative f.natDegree (f.natDegree - 1) := by rw [hf.resultant_deriv]

private theorem resultant_X_pow_sub_C_comp_X_pow {R : Type*} [CommRing R] (h : R[X]) (μ : R)
    {l : ℕ} (hl : 0 < l) :
    (X ^ l - C μ).resultant (h.comp (X ^ l)) l (h.comp (X ^ l)).natDegree = h.eval μ ^ l := by
  cases subsingleton_or_nontrivial R with
  | inl hsub =>
    have : Subsingleton R := hsub
    exact Subsingleton.elim _ _
  | inr hnontriv =>
    have : Nontrivial R := hnontriv
    let g₀ : R[X] := X ^ l - C μ
    have hg₀ : g₀.Monic := monic_X_pow_sub_C μ hl.ne'
    have hg₀_deg : g₀.natDegree = l := natDegree_X_pow_sub_C μ
    have hdvd : (X - C μ) ∣ (h - C (h.eval μ)) := dvd_iff_isRoot.mpr (by simp)
    obtain ⟨q, hq⟩ := hdvd
    have hh : h = C (h.eval μ) + (X - C μ) * q := eq_add_of_sub_eq' hq
    have hhcomp : h.comp (X ^ l) = C (h.eval μ) + g₀ * q.comp (X ^ l) := by
      conv_lhs => rw [hh]
      simp only [add_comp, C_comp, mul_comp, sub_comp, X_comp, g₀]
    rcases eq_or_ne (q.comp (X ^ l)) 0 with hq0 | hq0
    · rw [hhcomp, hq0, mul_zero, add_zero, natDegree_C, resultant_zero_right_deg, coeff_C_zero]
    · have hmul_deg : (g₀ * q.comp (X ^ l)).natDegree = l + (q.comp (X ^ l)).natDegree := by
        rw [hg₀.natDegree_mul' hq0, hg₀_deg]
      have hmul_ne : g₀ * q.comp (X ^ l) ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at hmul_deg
        omega
      have hlt : (C (h.eval μ)).degree < (g₀ * q.comp (X ^ l)).degree := by
        refine (degree_C_le).trans_lt ?_
        rw [degree_eq_natDegree hmul_ne, hmul_deg]
        exact WithBot.coe_pos.mpr (Nat.add_pos_left hl _)
      have hdeg_sum : (h.comp (X ^ l)).natDegree = (q.comp (X ^ l)).natDegree + l := by
        rw [hhcomp, natDegree_add_eq_right_of_degree_lt hlt, hmul_deg, add_comm]
      rw [hhcomp, resultant_add_mul_right g₀ (C (h.eval μ)) (q.comp (X ^ l)) l
          (C (h.eval μ) + g₀ * q.comp (X ^ l)).natDegree (by rw [← hhcomp, hdeg_sum]) hg₀_deg.le,
        resultant_C_right, ← hg₀_deg, hg₀.coeff_natDegree, one_pow, one_mul]

private theorem resultant_comp_X_pow_derivative_comp_X_pow {f : ℤ[X]} (hf : f.Monic)
    {l : ℕ} (hl : 0 < l) :
    (f.comp (X ^ l)).resultant (f.derivative.comp (X ^ l))
        (f.natDegree * l) ((f.natDegree - 1) * l) =
      (f.resultant f.derivative f.natDegree (f.natDegree - 1)) ^ l := by
  let L := (f.map (algebraMap ℤ ℚ)).SplittingField
  let φ : ℤ →+* L := algebraMap ℤ L
  apply RingHom.injective_int φ
  have hsplits : (f.map φ).Splits := by
    have hmap : f.map φ = (f.map (algebraMap ℤ ℚ)).map (algebraMap ℚ L) := by
      rw [Polynomial.map_map]
      rfl
    rw [hmap]
    exact SplittingField.splits _
  have hdegL : (f.map φ).natDegree = Fintype.card (Fin f.natDegree) := by
    rw [hf.natDegree_map, Fintype.card_fin]
  obtain ⟨r, hr⟩ := (exists_isRootEnumeration_iff_splits hdegL).mpr hsplits
  have hfac : f.map φ = ∏ i : Fin f.natDegree, (X - C (r i)) := by
    simpa [hf.leadingCoeff] using hr.map_eq_C_mul_prod_X_sub_C
  have hgfac : (f.comp (X ^ l)).map φ = ∏ i : Fin f.natDegree, (X ^ l - C (r i)) := by
    rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, hfac, prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  have hdeg_g : (f.comp (X ^ l)).natDegree = f.natDegree * l := natDegree_comp_X_pow f l
  have hlhs : φ ((f.comp (X ^ l)).resultant (f.derivative.comp (X ^ l))
      (f.natDegree * l) ((f.natDegree - 1) * l)) =
      (∏ i : Fin f.natDegree, (f.map φ).derivative.eval (r i)) ^ l := by
    rw [← resultant_map_map, hgfac, Polynomial.map_comp, ← derivative_map, Polynomial.map_pow,
      Polynomial.map_X]
    have hprod_deg : (∏ i : Fin f.natDegree, (X ^ l - C (r i))).natDegree = f.natDegree * l := by
      rw [← hgfac, (monic_comp_X_pow hf hl).natDegree_map, hdeg_g]
    have hlc : ∏ i : Fin f.natDegree, (X ^ l - C (r i)).leadingCoeff ≠ 0 := by
      simp [(monic_X_pow_sub_C _ hl.ne').leadingCoeff]
    have hdeg_dL : ((f.map φ).derivative.comp (X ^ l)).natDegree ≤ (f.natDegree - 1) * l := by
      rw [natDegree_comp_X_pow, ← hf.natDegree_map φ]
      exact Nat.mul_le_mul_right l (natDegree_derivative_le _)
    have hprod_l := resultant_prod_left Finset.univ (fun i : Fin f.natDegree ↦ X ^ l - C (r i))
      ((f.map φ).derivative.comp (X ^ l)) ((f.natDegree - 1) * l) hlc hdeg_dL
    rw [hprod_deg] at hprod_l
    rw [hprod_l, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmon_i : (X ^ l - C (r i)).Monic := monic_X_pow_sub_C (r i) hl.ne'
    have hdeg_i : (X ^ l - C (r i)).natDegree = l := natDegree_X_pow_sub_C (r i)
    rw [hmon_i.resultant_of_le hdeg_dL, hdeg_i, resultant_X_pow_sub_C_comp_X_pow _ _ hl]
  have hrhs : φ ((f.resultant f.derivative f.natDegree (f.natDegree - 1)) ^ l) =
      (∏ i : Fin f.natDegree, (f.map φ).derivative.eval (r i)) ^ l := by
    rw [map_pow, ← resultant_map_map, ← derivative_map]
    congr 1
    have hdeg_fL : (∏ i : Fin f.natDegree, (X - C (r i))).natDegree = f.natDegree := by
      rw [← hfac, hf.natDegree_map]
    have hlc : ∏ i : Fin f.natDegree, (X - C (r i)).leadingCoeff ≠ 0 := by
      simp [(monic_X_sub_C _).leadingCoeff]
    have hdeg_derL : (f.map φ).derivative.natDegree ≤ f.natDegree - 1 := by
      rw [← hf.natDegree_map φ]
      exact natDegree_derivative_le _
    have hprod_1 := resultant_prod_left Finset.univ (fun i : Fin f.natDegree ↦ X - C (r i))
      (f.map φ).derivative (f.natDegree - 1) hlc hdeg_derL
    rw [hdeg_fL] at hprod_1
    have hres_eq : (f.map φ).resultant (f.map φ).derivative f.natDegree (f.natDegree - 1) =
        (∏ i : Fin f.natDegree, (X - C (r i))).resultant
          (f.map φ).derivative f.natDegree (f.natDegree - 1) := by
      rw [← hfac]
    rw [hres_eq, hprod_1]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hdeg_derL]
  exact hlhs.trans hrhs.symm

/-- For a monic polynomial `f : ℤ[X]` of degree `d` and `0 < l`,
`(f.comp (X ^ l)).discr = ± f.discr ^ l * l ^ (d * l) * (f.eval 0) ^ (l - 1)`. -/
theorem discr_comp_X_pow_eq_pm {f : ℤ[X]} (hf : f.Monic) {l : ℕ} (hl : 0 < l) :
    ∃ s : ℤˣ, (f.comp (X ^ l)).discr =
      s * f.discr ^ l * (l : ℤ) ^ (f.natDegree * l) * (f.eval 0) ^ (l - 1) := by
  rcases Nat.eq_zero_or_pos f.natDegree with hd0 | hdpos
  · obtain rfl := eq_one_of_monic_natDegree_zero hf hd0
    refine ⟨1, ?_⟩
    have h1 : (1 : ℤ[X]).discr = 1 := by rw [← C_1, discr_C]
    simp [h1, hd0]
  set d := f.natDegree
  set g := f.comp (X ^ l)
  have hg : g.Monic := monic_comp_X_pow hf hl
  have hgdeg : g.natDegree = d * l := natDegree_comp_X_pow f l
  have hderiv : g.derivative = C (l : ℤ) * (X ^ (l - 1) * f.derivative.comp (X ^ l)) := by
    simp only [g, derivative_comp, derivative_X_pow, C_eq_natCast]
    ring
  have hder_f_deg : f.derivative.natDegree = d - 1 := by
    refine le_antisymm (natDegree_derivative_le f) (le_natDegree_of_ne_zero ?_)
    rw [coeff_derivative, Nat.sub_add_cancel hdpos, hf.coeff_natDegree, one_mul]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hdeg_split : (X ^ (l - 1) : ℤ[X]).natDegree + (f.derivative.comp (X ^ l)).natDegree =
      d * l - 1 := by
    rw [natDegree_X_pow, natDegree_comp_X_pow, hder_f_deg, Nat.sub_mul, one_mul]
    dsimp only [d]
    have hle : l ≤ f.natDegree * l := Nat.le_mul_of_pos_left l hdpos
    omega
  have hres_g := hg.resultant_deriv
  have hres_mul := resultant_mul_right g (X ^ (l - 1)) (f.derivative.comp (X ^ l)) (d * l) hgdeg.le
  rw [hdeg_split] at hres_mul
  rw [hgdeg, hderiv, resultant_C_mul_right, hres_mul] at hres_g
  have hres_x : g.resultant (X ^ (l - 1)) (d * l) (X ^ (l - 1) : ℤ[X]).natDegree =
      (-1) ^ (d * l * (l - 1)) * (f.eval 0) ^ (l - 1) := by
    rw [natDegree_X_pow, resultant_X_pow_right _ _ _ hgdeg.le, coeff_zero_eq_eval_zero,
      eval_zero_comp_X_pow f hl]
  have hres_der : g.resultant (f.derivative.comp (X ^ l)) (d * l)
      (f.derivative.comp (X ^ l)).natDegree =
      ((-1) ^ (d * (d - 1) / 2) * f.discr) ^ l := by
    rw [natDegree_comp_X_pow, hder_f_deg,
      resultant_comp_X_pow_derivative_comp_X_pow hf hl, hf.resultant_deriv]
  rw [hres_x, hres_der] at hres_g
  let s : ℤˣ := (-1 : ℤˣ) ^ (d * l * (d * l - 1) / 2) *
    (-1 : ℤˣ) ^ (d * l * (l - 1)) * ((-1 : ℤˣ) ^ (d * (d - 1) / 2)) ^ l
  refine ⟨s, ?_⟩
  have hsq : ((-1 : ℤ) ^ (d * l * (d * l - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc g.discr
      = ((-1 : ℤ) ^ (d * l * (d * l - 1) / 2)) ^ 2 * g.discr := by rw [hsq, one_mul]
    _ = (-1) ^ (d * l * (d * l - 1) / 2) *
          ((-1) ^ (d * l * (d * l - 1) / 2) * g.discr) := by ring
    _ = (-1) ^ (d * l * (d * l - 1) / 2) *
          ((l : ℤ) ^ (d * l) * ((-1) ^ (d * l * (l - 1)) * (f.eval 0) ^ (l - 1) *
            ((-1) ^ (d * (d - 1) / 2) * f.discr) ^ l)) := by rw [← hres_g]
    _ = s * f.discr ^ l * (l : ℤ) ^ (d * l) * (f.eval 0) ^ (l - 1) := by
        simp only [s, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        rw [mul_pow]
        ring

/-- Absolute value of the discriminant of a power composition `f.comp (X ^ l)` for monic
`f : ℤ[X]` and `0 < l`. -/
theorem natAbs_discr_comp_X_pow {f : ℤ[X]} (hf : f.Monic) {l : ℕ} (hl : 0 < l) :
    (f.comp (X ^ l)).discr.natAbs =
      f.discr.natAbs ^ l * l ^ (f.natDegree * l) * (f.eval 0).natAbs ^ (l - 1) := by
  obtain ⟨s, hs⟩ := discr_comp_X_pow_eq_pm hf hl
  have hs1 : (s : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp s.isUnit
  rw [hs, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, hs1, one_mul,
    Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]

/-- Tower discriminant divisibility for an extension `L / K` of number fields:
`NumberField.discr K ^ Module.finrank K L ∣ NumberField.discr L`. -/
theorem tower_discr_pow_finrank_dvd (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    (NumberField.discr K) ^ Module.finrank K L ∣ NumberField.discr L :=
  PaperLib.NumberField.discr_pow_finrank_dvd_discr K L

end ResultantAndDiscriminant

end Papers.arxiv_2404_17351

end
