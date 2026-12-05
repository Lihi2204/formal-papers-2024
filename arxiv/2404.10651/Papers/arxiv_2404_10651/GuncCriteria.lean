module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Omid Hasanzadeh, Arash
   Javan, Ahmad Moussavi, "Rings whose Non-Invertible Elements are Strongly Nil-Clean",
   arXiv:2404.10651, https://arxiv.org/abs/2404.10651. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Papers.arxiv_2404_10651.GuncCharacterization

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Further Criteria and Non-Examples for GUNC Rings

This module formalizes the remaining results of Section 2 (the `UNC → UC` diagram arrow,
Corollary 2.11, Corollary 2.14, and Proposition 2.15 through Proposition 2.20) of Peter Danchev,
Omid Hasanzadeh, Arash Javan, and Ahmad Moussavi, *Rings whose Non-Invertible Elements are Strongly
Nil-Clean* (`arXiv:2404.10651v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_10651.isUniquelyCleanRing_of_isUniquelyNilCleanRing`: every uniquely
  nil-clean ring is uniquely clean.
- `Papers.arxiv_2404_10651.IsGUNC.isGUC`,
  `Papers.arxiv_2404_10651.isGUNC_iff_isGUC_and_jacobson_nil`: equivalence between GUNC rings
  and GUC rings with nil Jacobson radical.
- `Papers.arxiv_2404_10651.IsGUNC.isStronglyCleanRing`: every GUNC ring is strongly clean.
- `Papers.arxiv_2404_10651.isGUNC_iff_quotient_jacobson`,
  `Papers.arxiv_2404_10651.isGUNC_iff_quotient_nil_ideal`: quotient criteria for GUNC rings
  modulo a nil two-sided ideal or the Jacobson radical.
- `Papers.arxiv_2404_10651.not_isGUNC_powerSeries`,
  `Papers.arxiv_2404_10651.not_isGUNC_polynomial`,
  `Papers.arxiv_2404_10651.not_isGUNC_matrix`,
  `Papers.arxiv_2404_10651.not_isGUNC_upperTriangular`: non-GUNC obstructions for power series,
  polynomial, full matrix, and upper-triangular matrix rings.
- `Papers.arxiv_2404_10651.isGUNC_of_divisionRing`,
  `Papers.arxiv_2404_10651.isStronglyCleanRing_matrix2_padicInt`,
  `Papers.arxiv_2404_10651.not_isGUNC_matrix2_padicInt`,
  `Papers.arxiv_2404_10651.isStronglyCleanRing_and_not_isGUNC_matrix2_padicInt`,
  `Papers.arxiv_2404_10651.isUniquelyCleanRing_powerSeries_zmod_two`,
  `Papers.arxiv_2404_10651.isGUC_powerSeries_zmod_two`,
  `Papers.arxiv_2404_10651.not_isGUNC_powerSeries_zmod_two`: separation examples for division
  rings, $\mathrm{M}_2(\hat{\mathbb{Z}}_p)$, and $\mathbb{Z}_2[[x]]$.
- `Papers.arxiv_2404_10651.isUniquelyNilCleanRing_iff_isGUNC_and_isUU`: a ring is uniquely
  nil-clean if and only if it is both GUNC and UU.
- `Papers.arxiv_2404_10651.IsGUNC.isReduced_of_jacobson_eq_bot`: semiprimitive GUNC rings are
  reduced.
- `Papers.arxiv_2404_10651.isGUNC_iff_nil_ideal_quotient_and_abelian`: characterization of GUNC
  rings via $\mathrm{Nil}(R)$, the quotient $R / \mathrm{Nil}(R)$, and central idempotents.

## Source correspondence

- Section 2, diagram after Definition 2.1:
  `isUniquelyCleanRing_of_isUniquelyNilCleanRing` (`UNC → UC`), `IsGUNC.isGUC` (`GUNC → GUC`).
- Section 2, Corollary 2.11:
  `IsGUNC.isGUC`, `isGUNC_iff_isGUC_and_jacobson_nil`.
- Section 2, Corollary 2.14: `IsGUNC.isStronglyCleanRing`.
- Section 2, Proposition 2.15:
  `isGUNC_iff_quotient_jacobson`, `isGUNC_iff_quotient_nil_ideal`.
- Section 2, Proposition 2.16:
  `not_isGUNC_powerSeries`, `not_isGUNC_polynomial`,
  `not_isGUNC_matrix`, `not_isGUNC_upperTriangular`.
- Section 2, Example 2.17:
  - (i) `isGUNC_of_divisionRing`.
  - (ii) `isStronglyCleanRing_matrix2_padicInt`, `not_isGUNC_matrix2_padicInt`,
    `isStronglyCleanRing_and_not_isGUNC_matrix2_padicInt`.
  - (iii) `isUniquelyCleanRing_powerSeries_zmod_two`, `isGUC_powerSeries_zmod_two`,
    `not_isGUNC_powerSeries_zmod_two`.
- Section 2, Proposition 2.18: `isUniquelyNilCleanRing_iff_isGUNC_and_isUU`.
- Section 2, Lemma 2.19: `IsGUNC.isReduced_of_jacobson_eq_bot`.
- Section 2, Proposition 2.20: `isGUNC_iff_nil_ideal_quotient_and_abelian`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_10651

open PaperLib

universe u

section SectionTwoPartThree

variable {R : Type u} [Ring R]

private def jacobsonTwoSided : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (Ring.jacobson R) (Ring.jacobson R).zero_mem (Ring.jacobson R).add_mem
    (Ring.jacobson R).neg_mem (fun {_ _} hy ↦ (Ring.jacobson R).mul_mem_left _ hy)
    (fun {_ _} hx ↦ (Ring.jacobson R).mul_mem_right _ hx)

/-- Every uniquely nil-clean ring is uniquely clean. -/
theorem isUniquelyCleanRing_of_isUniquelyNilCleanRing [Ring.IsUniquelyNilCleanRing R] :
    Ring.IsUniquelyCleanRing R :=
  inferInstance

/-- Every GUNC ring is GUC (generalized uniquely clean). -/
theorem IsGUNC.isGUC (hR : IsGUNC R) : IsGUC R := by
  rcases isGUNC_iff_local_or_uniquelyNilClean.mp hR with ⟨hloc, hJ⟩ | hunc
  · intro a ha
    have haJ : a ∈ Ring.jacobson R := by
      rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
      intro r
      by_cases h1 : IsUnit (1 + r * a)
      · exact h1
      · have hra : IsUnit (r * a) := by
          have hsum : IsUnit ((1 + r * a) + -(r * a)) := by simp
          rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with h1' | h2
          · exact False.elim (h1 h1')
          · obtain ⟨v, hv⟩ := h2
            exact ⟨-v, by simp [hv]⟩
        exfalso
        exact ha (isUnit_of_mul_isUnit_right hra)
    have hanil : IsNilpotent a := hJ a haJ
    have hu1a : IsUnit (a - 1) := by
      have h1 := isUnit_one_sub_of_isNilpotent hanil
      obtain ⟨u, hu⟩ := h1
      refine ⟨-u, ?_⟩
      change -(u : R) = a - 1
      rw [hu]; noncomm_ring
    refine ⟨1, ⟨IsIdempotentElem.one, by simpa using hu1a⟩, ?_⟩
    rintro f ⟨hf, hfu⟩
    rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hf with rfl | rfl
    · exfalso; apply ha; simpa using hfu
    · rfl
  · exact @isGUC_of_isUniquelyCleanRing R _
      (@Ring.IsUniquelyNilCleanRing.toIsUniquelyCleanRing R _ hunc)

private theorem isUniquelyCleanRing_corner_of_isGUC (hR : IsGUC R) {e : R}
    (he : IsIdempotentElem e) (he1 : e ≠ 1) : Ring.IsUniquelyCleanRing he.Corner := by
  have hab : Ring.IsIdempotentCentral R := hR.isIdempotentCentral
  have h1e0 : 1 - e ≠ 0 := sub_ne_zero.mpr he1.symm
  let φ : R ≃+* he.Corner × he.one_sub.Corner := peirceCornerProdEquiv he
  have hprod : IsGUC (he.Corner × he.one_sub.Corner) := by
    intro p hp
    have hnu : ¬ IsUnit (φ.symm p) := fun hu ↦ hp (by
      have := hu.map φ.toRingHom
      simpa using this)
    obtain ⟨f, ⟨hf, hunit⟩, huniq⟩ := hR (φ.symm p) hnu
    refine ⟨φ f, ⟨?_, ?_⟩, ?_⟩
    · rw [IsIdempotentElem, ← map_mul, hf.eq]
    · have hp_eq : p = φ (φ.symm p) := (φ.apply_symm_apply p).symm
      rw [hp_eq, ← map_sub]
      exact hunit.map φ.toRingHom
    · intro g ⟨hg, hgunit⟩
      have hfg : φ.symm g = f := huniq (φ.symm g) ⟨by
        rw [IsIdempotentElem, ← map_mul, hg.eq], by
        have hsub : φ.symm p - φ.symm g = φ.symm (p - g) := (map_sub φ.symm p g).symm
        rw [hsub]
        exact hgunit.map φ.symm.toRingHom⟩
      simpa using congrArg φ hfg
  refine ⟨fun a ↦ ?_⟩
  have hp_nu : ¬ IsUnit ((a, (0 : he.one_sub.Corner)) : he.Corner × he.one_sub.Corner) := by
    rintro ⟨u, hu⟩
    have h0' : (u : he.Corner × he.one_sub.Corner).2 = (0 : he.one_sub.Corner) :=
      congrArg Prod.snd hu
    have h1' : u.val.2 * u.inv.2 = (1 : he.one_sub.Corner) := congrArg Prod.snd u.val_inv
    have h0 : u.val.2.val = 0 := congrArg Subtype.val h0'
    have h1 : u.val.2.val * u.inv.2.val = 1 - e := congrArg Subtype.val h1'
    rw [h0, zero_mul] at h1
    exact h1e0 h1.symm
  obtain ⟨⟨e1, e2⟩, ⟨he12, hunit12⟩, huniq12⟩ := hprod (a, 0) hp_nu
  have he1 : IsIdempotentElem e1 := congrArg Prod.fst he12.eq
  have hu1 : IsUnit (a - e1) := hunit12.map (RingHom.fst _ _)
  refine ⟨e1, ⟨he1, hu1⟩, ?_⟩
  intro f ⟨hf, hfu⟩
  have he2 : e2 * e2 = e2 := congrArg Prod.snd he12.eq
  have hu2 : IsUnit ((0 : he.one_sub.Corner) - e2) := hunit12.map (RingHom.snd _ _)
  obtain ⟨u1, hu1'⟩ := hfu
  obtain ⟨u2, hu2'⟩ := hu2
  have hu12' :
      IsUnit (((a, (0 : he.one_sub.Corner)) : he.Corner × he.one_sub.Corner) - (f, e2)) :=
    ⟨⟨(u1.val, u2.val), (u1.inv, u2.inv), Prod.ext u1.val_inv u2.val_inv,
      Prod.ext u1.inv_val u2.inv_val⟩, Prod.ext hu1' hu2'⟩
  exact congrArg Prod.fst (huniq12 (f, e2) ⟨Prod.ext hf.eq he2, hu12'⟩)

/-- A ring $R$ is GUNC if and only if $R$ is GUC and $J(R)$ is nil. -/
theorem isGUNC_iff_isGUC_and_jacobson_nil :
    IsGUNC R ↔ IsGUC R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
  refine ⟨fun hR ↦ ⟨hR.isGUC, hR.jacobson_nil⟩, ?_⟩
  rintro ⟨hGUC, hJ⟩
  have hab : Ring.IsIdempotentCentral R := hGUC.isIdempotentCentral
  have : IsDedekindFiniteMonoid R := @Ring.IsIdempotentCentral.isDedekindFiniteMonoid R _ hab
  by_cases hnt : Nontrivial R
  · by_cases hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1
    · have hloc : IsLocalRing R := by
        refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun {a b} hab ↦ ?_
        by_cases ha : IsUnit a
        · exact Or.inl ha
        · right
          obtain ⟨u, hu⟩ := hab
          have h1 : (↑u⁻¹ : R) * a + (↑u⁻¹ : R) * b = 1 := by
            rw [← mul_add, ← hu, Units.inv_mul]
          have hnu_ua : ¬ IsUnit ((↑u⁻¹ : R) * a) := fun h ↦ ha (isUnit_of_mul_isUnit_right h)
          obtain ⟨e, ⟨he, hunit_e⟩, _⟩ := hGUC ((↑u⁻¹ : R) * a) hnu_ua
          rcases hidem e he with rfl | rfl
          · exfalso; apply hnu_ua; simpa using hunit_e
          · have hub : IsUnit ((↑u⁻¹ : R) * b) := by
              have heq : (↑u⁻¹ : R) * b = -((↑u⁻¹ : R) * a - 1) := by
                have h2 := eq_sub_of_add_eq' h1
                rw [h2]; noncomm_ring
              rw [heq]
              obtain ⟨v, hv⟩ := hunit_e
              exact ⟨-v, by simp [hv]⟩
            exact isUnit_of_mul_isUnit_right hub
      exact isGUNC_of_isLocalRing_of_jacobson_nil hloc hJ
    · push Not at hidem
      obtain ⟨e, he, he0, he1⟩ := hidem
      have huc1 : Ring.IsUniquelyCleanRing he.Corner :=
        isUniquelyCleanRing_corner_of_isGUC hGUC he he1
      have huc2 : Ring.IsUniquelyCleanRing he.one_sub.Corner :=
        isUniquelyCleanRing_corner_of_isGUC hGUC he.one_sub (fun h ↦ he0 (sub_eq_self.mp h))
      have huc : Ring.IsUniquelyCleanRing R :=
        (peirceCornerProdEquiv he).isUniquelyCleanRing_iff.mpr
          (@Ring.instIsUniquelyCleanRingProd _ _ _ _ huc1 huc2)
      have h2J : (2 : R) ∈ Ring.jacobson R := @Ring.two_mem_jacobson_of_isUniquelyCleanRing R _ huc
      intro a _
      obtain ⟨g, ⟨hg, hgu⟩, huniq_c⟩ := huc.isUniquelyCleanElem a
      obtain ⟨u, hu_eq⟩ := hgu
      have hu1J : (u : R) - 1 ∈ Ring.jacobson R :=
        @Ring.IsUniquelyCleanRing.sub_one_mem_jacobson_of_isUnit R _ huc (u : R) u.isUnit
      have h2gJ : 2 * g ∈ Ring.jacobson R := (Ring.jacobson R).mul_mem_right g h2J
      have hnil_term : IsNilpotent (2 * g + ((u : R) - 1)) :=
        hJ _ ((Ring.jacobson R).add_mem h2gJ hu1J)
      refine ⟨1 - g, ⟨hg.one_sub, ?_⟩, ?_⟩
      · have hsub : a - (1 - g) = 2 * g + ((u : R) - 1) := by rw [hu_eq]; noncomm_ring
        rw [hsub]
        exact hnil_term
      · rintro f ⟨hf, hq⟩
        have hcomm_f : ∀ z : R, (2 * f - 1) * z = z * (2 * f - 1) := by
          intro z
          have hc : f * z = z * f := (hab.commute_of_isIdempotentElem hf z).eq
          calc (2 * f - 1) * z = 2 * (f * z) - z := by noncomm_ring
            _ = 2 * (z * f) - z := by rw [hc]
            _ = z * (2 * f - 1) := by noncomm_ring
        have hu_base : IsUnit (2 * f - 1) := by
          refine ⟨⟨2 * f - 1, 2 * f - 1, ?_, ?_⟩, rfl⟩
          · calc (2 * f - 1) * (2 * f - 1) = 4 * (f * f) - 4 * f + 1 := by noncomm_ring
              _ = 1 := by rw [hf.eq]; noncomm_ring
          · calc (2 * f - 1) * (2 * f - 1) = 4 * (f * f) - 4 * f + 1 := by noncomm_ring
              _ = 1 := by rw [hf.eq]; noncomm_ring
        have hv : IsUnit ((2 * f - 1) + (a - f)) :=
          isUnit_add_of_isUnit_of_isNilpotent_of_commute hu_base hq (hcomm_f (a - f)).symm
        have h1fg : 1 - f = g := huniq_c (1 - f) ⟨hf.one_sub, by
          have hsub : a - (1 - f) = (2 * f - 1) + (a - f) := by noncomm_ring
          rw [hsub]
          exact hv⟩
        calc f = 1 - (1 - f) := (sub_sub_cancel 1 f).symm
          _ = 1 - g := by rw [h1fg]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro a ha
    exact False.elim (ha ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _⟩)

/-- Every GUNC ring is strongly clean (`Ring.IsStronglyCleanRing`). -/
theorem IsGUNC.isStronglyCleanRing (hR : IsGUNC R) : Ring.IsStronglyCleanRing R :=
  hR.isGUC.isStronglyCleanRing

/-- For a two-sided nil ideal $I$ of $R$, $R$ is GUNC if and only if $R / I$ is GUNC and $R$ has
central idempotents (`Ring.IsIdempotentCentral`). -/
theorem isGUNC_iff_quotient_nil_ideal (I : TwoSidedIdeal R) (hI : ∀ x ∈ I, IsNilpotent x) :
    IsGUNC R ↔ IsGUNC (R ⧸ I.asIdeal) ∧ Ring.IsIdempotentCentral R := by
  let π := Ideal.Quotient.mk I.asIdeal
  constructor
  · intro hR
    refine ⟨?_, hR.isIdempotentCentral⟩
    intro xbar hxbar
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    have ha : ¬ IsUnit a := fun hu ↦ hxbar (hu.map π)
    obtain ⟨e, ⟨he, hnil⟩, huniq⟩ := hR a ha
    refine ⟨π e, ⟨by rw [IsIdempotentElem, ← map_mul, he.eq], ?_⟩, ?_⟩
    · obtain ⟨k, hk⟩ := hnil
      exact ⟨k, by rw [← map_sub, ← map_pow, hk, map_zero]⟩
    · rintro fbar ⟨hfbar, hfnilbar⟩
      obtain ⟨f0, rfl⟩ := Ideal.Quotient.mk_surjective fbar
      have hf0_q : π (f0 - f0 ^ 2) = 0 := by
        rw [map_sub, map_pow, sq, hfbar.eq, sub_self]
      have hf0_mem : f0 - f0 ^ 2 ∈ I :=
        TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf0_q)
      obtain ⟨f, hf, hfk⟩ := exists_isIdempotentElem_sub_mem_of_nil_ideal I hI hf0_mem
      have hf_eq : π f = π f0 :=
        sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hfk)
      have hfnil : IsNilpotent (a - f) := by
        rw [isNilpotent_iff_isNilpotent_mk_of_nil_ideal I hI]
        have hmk : π (a - f) = π a - π f0 := by rw [map_sub, hf_eq]
        rw [hmk]
        exact hfnilbar
      have hfe : f = e :=
        (huniq f ⟨hf, hfnil⟩).trans (huniq e ⟨he, hnil⟩).symm
      rw [← hf_eq, hfe]
  · rintro ⟨hQ, hab⟩
    intro a ha
    have ha_bar : ¬ IsUnit (π a) :=
      fun hu ↦ ha (isUnit_of_isUnit_mk_of_nil_ideal I hI hu)
    obtain ⟨ebar, ⟨hebar, hnilbar⟩, huniq⟩ := hQ (π a) ha_bar
    obtain ⟨e0, rfl⟩ := Ideal.Quotient.mk_surjective ebar
    have he0_q : π (e0 - e0 ^ 2) = 0 := by
      rw [map_sub, map_pow, sq, hebar.eq, sub_self]
    have he0_mem : e0 - e0 ^ 2 ∈ I :=
      TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp he0_q)
    obtain ⟨e, he, hek⟩ := exists_isIdempotentElem_sub_mem_of_nil_ideal I hI he0_mem
    have he_eq : π e = π e0 :=
      sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hek)
    have hnil : IsNilpotent (a - e) := by
      rw [isNilpotent_iff_isNilpotent_mk_of_nil_ideal I hI]
      have hmk : π (a - e) = π a - π e0 := by rw [map_sub, he_eq]
      rw [hmk]
      exact hnilbar
    refine ⟨e, ⟨he, hnil⟩, ?_⟩
    rintro f ⟨hf, hfnil⟩
    have hfbar : π f = π e0 := huniq (π f) ⟨by rw [IsIdempotentElem, ← map_mul, hf.eq], by
      obtain ⟨k, hk⟩ := hfnil
      exact ⟨k, by rw [← map_sub, ← map_pow, hk, map_zero]⟩⟩
    have hdiff_q : π (f - e) = 0 := by rw [map_sub, hfbar, he_eq, sub_self]
    have hdiff_mem : f - e ∈ I :=
      TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hdiff_q)
    exact IsIdempotentElem.eq_of_sub_isNilpotent_of_commute hf he
      (hab.commute_of_isIdempotentElem hf e) (hI _ hdiff_mem)

private theorem isGUNC_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B)
    (hA : IsGUNC A) : IsGUNC B := by
  intro b hb
  have ha : ¬ IsUnit (e.symm b) := fun hu ↦ hb (by
    have := hu.map e.toRingHom
    simpa using this)
  obtain ⟨f, ⟨hf, hnil⟩, huniq⟩ := hA (e.symm b) ha
  refine ⟨e f, ⟨by rw [IsIdempotentElem, ← map_mul, hf.eq], ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := hnil
    refine ⟨k, ?_⟩
    have hb_eq : b = e (e.symm b) := (e.apply_symm_apply b).symm
    rw [hb_eq, ← map_sub, ← map_pow, hk, map_zero]
  · intro g ⟨hg, hgnil⟩
    have hfg : e.symm g = f := huniq (e.symm g) ⟨by
      rw [IsIdempotentElem, ← map_mul, hg.eq], by
      obtain ⟨k, hk⟩ := hgnil
      refine ⟨k, ?_⟩
      rw [← map_sub, ← map_pow, hk, map_zero]⟩
    simpa using congrArg e hfg

private def quotientRingEquivOfEq {I J : Ideal R} [I.IsTwoSided]
    [J.IsTwoSided] (h : I = J) : (R ⧸ I) ≃+* (R ⧸ J) where
  toFun := Ideal.Quotient.lift I (Ideal.Quotient.mk J) fun a ha ↦
    (Ideal.Quotient.eq_zero_iff_mem).mpr (h ▸ ha)
  invFun := Ideal.Quotient.lift J (Ideal.Quotient.mk I) fun a ha ↦
    (Ideal.Quotient.eq_zero_iff_mem).mpr (h.symm ▸ ha)
  left_inv := fun x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  right_inv := fun x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  map_mul' := fun x y ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  map_add' := fun x y ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl

/-- A ring $R$ is GUNC if and only if $R / J(R)$ is GUNC, $J(R)$ is nil, and $R$ has central
idempotents (`Ring.IsIdempotentCentral`). -/
theorem isGUNC_iff_quotient_jacobson :
    IsGUNC R ↔
      IsGUNC (R ⧸ Ring.jacobson R) ∧
        (∀ x ∈ Ring.jacobson R, IsNilpotent x) ∧ Ring.IsIdempotentCentral R := by
  let J : TwoSidedIdeal R := jacobsonTwoSided
  have hJas : J.asIdeal = Ring.jacobson R := by
    ext x
    simp [J, jacobsonTwoSided, TwoSidedIdeal.mem_asIdeal]
  let eQ : (R ⧸ J.asIdeal) ≃+* (R ⧸ Ring.jacobson R) := quotientRingEquivOfEq hJas
  constructor
  · intro hR
    have hJ : ∀ x ∈ J, IsNilpotent x :=
      fun x hx ↦ hR.jacobson_nil x (hJas ▸ TwoSidedIdeal.mem_asIdeal.mp hx)
    obtain ⟨hQ, hab⟩ := (isGUNC_iff_quotient_nil_ideal J hJ).mp hR
    exact ⟨isGUNC_of_ringEquiv eQ hQ, hR.jacobson_nil, hab⟩
  · rintro ⟨hQ, hJ, hab⟩
    have hJ' : ∀ x ∈ J, IsNilpotent x :=
      fun x hx ↦ hJ x (hJas ▸ TwoSidedIdeal.mem_asIdeal.mp hx)
    exact (isGUNC_iff_quotient_nil_ideal J hJ').mpr ⟨isGUNC_of_ringEquiv eQ.symm hQ, hab⟩

/-- For any nontrivial ring $R$, the power series ring $R[[x]]$ is not GUNC. -/
theorem not_isGUNC_powerSeries [Nontrivial R] : ¬ IsGUNC (PowerSeries R) := by
  intro hPS
  have hXJ : (PowerSeries.X : PowerSeries R) ∈ Ring.jacobson (PowerSeries R) := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro f
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp only [map_add, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero]
    exact isUnit_one
  obtain ⟨k, hk⟩ := hPS.jacobson_nil _ hXJ
  have hcoeff : ((PowerSeries.X : PowerSeries R) ^ k).coeff k = 1 := by
    simp [PowerSeries.coeff_X_pow]
  rw [hk, map_zero] at hcoeff
  exact zero_ne_one hcoeff

/-- For any nontrivial ring $R$, the polynomial ring $R[X]$ is not GUNC. -/
theorem not_isGUNC_polynomial [Nontrivial R] : ¬ IsGUNC (Polynomial R) := by
  classical
  intro hP
  have hX_nu : ¬ IsUnit (Polynomial.X : Polynomial R) := by
    rintro ⟨u, hu⟩
    have h1 : (Polynomial.X : Polynomial R) * u.inv = 1 := hu ▸ u.val_inv
    have hc := congrArg (fun p : Polynomial R ↦ p.coeff 0) h1
    simp at hc
  obtain ⟨e, ⟨he, k, hk⟩, _⟩ := hP Polynomial.X hX_nu
  have hk0 : (-e.coeff 0) ^ k = 0 := by
    have h0 := congrArg Polynomial.constantCoeff hk
    rw [map_pow, map_sub, map_zero] at h0
    simp only [Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero, zero_sub] at h0
    exact h0
  have hc0_nil : IsNilpotent (e.coeff 0) := by
    refine ⟨k, ?_⟩
    have hneg := congrArg (fun x : R ↦ (-1 : R) ^ k * x) hk0
    simp only [mul_zero] at hneg
    rw [← (Commute.neg_one_left (-e.coeff 0)).mul_pow, neg_one_mul, neg_neg] at hneg
    exact hneg
  have hc0_idem : IsIdempotentElem (e.coeff 0) := by
    have h := congrArg (fun p : Polynomial R ↦ p.coeff 0) he.eq
    simpa [IsIdempotentElem, Polynomial.mul_coeff_zero] using h
  have hc0 : e.coeff 0 = 0 := hc0_idem.eq_zero_of_isNilpotent hc0_nil
  have he0 : e = 0 := by
    by_contra hne
    have hex : ∃ n : ℕ, e.coeff n ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (by ext n; exact hall n)
    let m := Nat.find hex
    have hm_ne : e.coeff m ≠ 0 := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_ne
      exact hm_ne hc0
    have hmul_zero : (e * e).coeff m = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hpq_eq := Finset.mem_antidiagonal.mp hpq
      by_cases h1 : pq.1 < m
      · have hzero : e.coeff pq.1 = 0 := by
          by_contra hne1
          exact Nat.find_min hex h1 hne1
        rw [hzero, zero_mul]
      · have h2 : pq.2 < m := by omega
        have hzero : e.coeff pq.2 = 0 := by
          by_contra hne2
          exact Nat.find_min hex h2 hne2
        rw [hzero, mul_zero]
    rw [he.eq] at hmul_zero
    exact hm_ne hmul_zero
  rw [he0, sub_zero] at hk
  have hlead := congrArg (fun p : Polynomial R ↦ p.coeff k) hk
  simp only [Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_zero] at hlead
  exact one_ne_zero hlead

/-- For any nontrivial ring $R$ and $n \ge 2$, the matrix ring $\mathrm{M}_n(R)$ is not GUNC. -/
theorem not_isGUNC_matrix [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsGUNC (Matrix (Fin n) (Fin n) R) := by
  intro hM
  have hab : Ring.IsIdempotentCentral (Matrix (Fin n) (Fin n) R) := hM.isIdempotentCentral
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by simp [i0, i1]
  let e : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun a b ↦ if a = i0 ∧ b = i0 then 1 else 0
  let x : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun a b ↦ if a = i0 ∧ b = i1 then 1 else 0
  have he : IsIdempotentElem e := by
    ext a b
    simp only [e, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single i0]
    · by_cases ha : a = i0 <;> by_cases hb : b = i0 <;> simp [ha, hb]
    · intro k _ hk; simp [hk]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i0))
  have hcomm := (hab.commute_of_isIdempotentElem he x).eq
  have h01 := congrFun (congrFun hcomm i0) i1
  simp only [e, x, Matrix.mul_apply, Matrix.of_apply] at h01
  rw [Finset.sum_eq_single i0, Finset.sum_eq_single i0] at h01
  · simp [hi] at h01
  · intro k _ hk; simp [hk]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i0))
  · intro k _ hk; simp [hk]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i0))

/-- For any nontrivial ring $R$ and $n \ge 2$, the upper triangular matrix ring $\mathrm{T}_n(R)$ is
not GUNC. -/
theorem not_isGUNC_upperTriangular [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsGUNC (Matrix.upperTriangularSubring (Fin n) R) := by
  intro hT
  have hab : Ring.IsIdempotentCentral (Matrix.upperTriangularSubring (Fin n) R) :=
    hT.isIdempotentCentral
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by simp [i0, i1]
  let e : Matrix.upperTriangularSubring (Fin n) R :=
    ⟨Matrix.single i0 i0 1, Matrix.single_mem_upperTriangularSubring le_rfl 1⟩
  let x : Matrix.upperTriangularSubring (Fin n) R :=
    ⟨Matrix.single i0 i1 1, Matrix.single_mem_upperTriangularSubring (by
      have hle : i0.val ≤ i1.val := by simp [i0, i1]
      exact hle) 1⟩
  have he : IsIdempotentElem e := by
    apply Subtype.ext
    ext a b
    change ((e : Matrix (Fin n) (Fin n) R) * (e : Matrix (Fin n) (Fin n) R)) a b =
      (e : Matrix (Fin n) (Fin n) R) a b
    simp only [e, Matrix.mul_apply]
    rw [Finset.sum_eq_single i0]
    · by_cases ha : i0 = a <;> by_cases hb : i0 = b <;> simp [ha, hb, Matrix.single]
    · intro k _ hk
      have hne : ¬ (i0 = k ∧ i0 = b) := fun h ↦ hk h.1.symm
      simp [Matrix.single, hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i0))
  have hcomm := congrArg Subtype.val (hab.commute_of_isIdempotentElem he x).eq
  have h01 := congrFun (congrFun hcomm i0) i1
  change ((e : Matrix (Fin n) (Fin n) R) * (x : Matrix (Fin n) (Fin n) R)) i0 i1 =
    ((x : Matrix (Fin n) (Fin n) R) * (e : Matrix (Fin n) (Fin n) R)) i0 i1 at h01
  simp only [e, x, Matrix.mul_apply] at h01
  rw [Finset.sum_eq_single i0, Finset.sum_eq_single i0] at h01
  · simp [hi, Matrix.single] at h01
  · intro k _ hk
    have hne : ¬ (i0 = k ∧ i0 = i1) := fun h ↦ hk h.1.symm
    simp [Matrix.single, hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i0))
  · intro k _ hk
    simp [Matrix.single, hk.symm]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i0))

/-- Every division ring is GUNC. -/
theorem isGUNC_of_divisionRing {D : Type u} [DivisionRing D] : IsGUNC D := by
  intro a ha
  have ha0 : a = 0 := by
    by_contra h
    exact ha (Ne.isUnit h)
  subst ha0
  refine ⟨0, ⟨IsIdempotentElem.zero, by rw [sub_zero]; exact IsNilpotent.zero⟩, ?_⟩
  rintro f ⟨hf, hfnil⟩
  by_cases hf0 : f = 0
  · exact hf0
  · exfalso
    have hf1 : f = 1 := by
      calc f = f * (f * f⁻¹) := by rw [mul_inv_cancel₀ hf0, mul_one]
        _ = (f * f) * f⁻¹ := by simp only [mul_assoc]
        _ = f * f⁻¹ := by rw [hf.eq]
        _ = 1 := mul_inv_cancel₀ hf0
    rw [hf1] at hfnil
    obtain ⟨k, hk⟩ := hfnil
    simp at hk

private theorem matrix2_padicInt_cayley_hamilton {p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    A * A - (A 0 0 + A 1 1) • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

private theorem padicInt_isUnit_two_mul_add_sub {p : ℕ} [Fact p.Prime] {t lam : ℤ_[p]}
    (ht : IsUnit t) (hlam : ‖lam‖ < 1) : IsUnit (t - 2 * lam) := by
  rw [PadicInt.isUnit_iff] at ht ⊢
  have h2lam : ‖2 * lam‖ < 1 := by
    calc ‖(2 : ℤ_[p]) * lam‖ = ‖(2 : ℤ_[p])‖ * ‖lam‖ := by simp
      _ ≤ 1 * ‖lam‖ := by gcongr; exact PadicInt.norm_le_one _
      _ = ‖lam‖ := one_mul _
      _ < 1 := hlam
  have hne : ‖t‖ ≠ ‖-(2 * lam)‖ := by rw [norm_neg, ht]; exact ne_of_gt h2lam
  calc ‖t - 2 * lam‖ = ‖t + -(2 * lam)‖ := by rw [sub_eq_add_neg]
    _ = max ‖t‖ ‖-(2 * lam)‖ := PadicInt.norm_add_eq_max_of_ne hne
    _ = 1 := by rw [norm_neg, ht]; exact max_eq_left (le_of_lt h2lam)

/-- The $2 \times 2$ matrix ring $\mathrm{M}_2(\hat{\mathbb{Z}}_p)$ over the $p$-adic integers is
strongly clean (`Ring.IsStronglyCleanRing`). -/
theorem isStronglyCleanRing_matrix2_padicInt (p : ℕ) [Fact p.Prime] :
    Ring.IsStronglyCleanRing (Matrix (Fin 2) (Fin 2) ℤ_[p]) := by
  refine ⟨fun A ↦ ?_⟩
  let t : ℤ_[p] := A 0 0 + A 1 1
  let Δ : ℤ_[p] := A.det
  have hch : A * A - t • A + Δ • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) = 0 :=
    matrix2_padicInt_cayley_hamilton A
  by_cases hΔ : IsUnit Δ
  · exact Ring.isStronglyCleanElem_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr hΔ)
  · by_cases hΔ1 : IsUnit (1 - t + Δ)
    · have hdetA1 : (A - 1).det = 1 - t + Δ := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.sub_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero, t, Δ]
        rw [Matrix.det_fin_two]
        ring
      have hA1 : IsUnit (A - 1) :=
        (Matrix.isUnit_iff_isUnit_det (A - 1)).mpr (hdetA1 ▸ hΔ1)
      exact ⟨1, A - 1, IsIdempotentElem.one, hA1, Commute.one_left (A - 1),
        (add_sub_cancel 1 A).symm⟩
    · have hΔ_lt : ‖Δ‖ < 1 := PadicInt.not_isUnit_iff.mp hΔ
      have hΔ1_lt : ‖1 - t + Δ‖ < 1 := PadicInt.not_isUnit_iff.mp hΔ1
      have ht_unit : IsUnit t := by
        have h1_norm : ‖(1 : ℤ_[p])‖ = 1 := norm_one
        have hsum_lt : ‖Δ - (1 - t + Δ)‖ < 1 := by
          rw [sub_eq_add_neg]
          exact PadicInt.norm_lt_one_add hΔ_lt (by rw [norm_neg]; exact hΔ1_lt)
        have hteq : t = 1 + (Δ - (1 - t + Δ)) := by ring
        have hne : ‖(1 : ℤ_[p])‖ ≠ ‖Δ - (1 - t + Δ)‖ := by
          rw [h1_norm]; exact ne_of_gt hsum_lt
        rw [PadicInt.isUnit_iff, hteq, PadicInt.norm_add_eq_max_of_ne hne, h1_norm]
        exact max_eq_left (le_of_lt hsum_lt)
      let Fpoly : Polynomial ℤ_[p] :=
        Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C Δ
      have hF0 : Fpoly.aeval (0 : ℤ_[p]) = Δ := by simp [Fpoly]
      have hF'0 : Fpoly.derivative.aeval (0 : ℤ_[p]) = -t := by
        have hderiv : Fpoly.derivative = Polynomial.C (2 : ℤ_[p]) * Polynomial.X -
            Polynomial.C t := by
          simp only [Fpoly, Polynomial.derivative_add, Polynomial.derivative_sub,
            Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
            zero_mul, zero_add, Polynomial.derivative_X, mul_one, add_zero]
          simp [map_ofNat]
        rw [hderiv]
        simp
      have hhensel_norm : ‖Fpoly.aeval (0 : ℤ_[p])‖ < ‖Fpoly.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
        rw [hF0, hF'0, norm_neg, PadicInt.isUnit_iff.mp ht_unit, one_pow]
        exact hΔ_lt
      obtain ⟨lam, hlam_root, hlam_lt, _, _⟩ := hensels_lemma hhensel_norm
      have hlam_norm : ‖lam‖ < 1 := by
        rw [hF'0, norm_neg, PadicInt.isUnit_iff.mp ht_unit] at hlam_lt
        simpa using hlam_lt
      have hlam_quad : lam ^ 2 - t * lam + Δ = 0 := by
        simpa [Fpoly] using hlam_root
      let mu : ℤ_[p] := t - lam
      have hlam_mu_sum : lam + mu = t := by dsimp [mu]; ring
      have hlam_mu_prod : lam * mu = Δ := by
        dsimp [mu]
        linear_combination -hlam_quad
      have hmu_unit : IsUnit mu := by
        have hne : ‖t‖ ≠ ‖-lam‖ := by
          rw [norm_neg, PadicInt.isUnit_iff.mp ht_unit]
          exact ne_of_gt hlam_norm
        rw [PadicInt.isUnit_iff]
        dsimp [mu]
        rw [sub_eq_add_neg, PadicInt.norm_add_eq_max_of_ne hne, norm_neg,
          PadicInt.isUnit_iff.mp ht_unit]
        exact max_eq_left (le_of_lt hlam_norm)
      have hlam1_unit : IsUnit (lam - 1) := by
        have hneg1 : ‖(-1 : ℤ_[p])‖ = 1 := by rw [norm_neg, norm_one]
        have hne : ‖(-1 : ℤ_[p])‖ ≠ ‖lam‖ := by
          rw [hneg1]
          exact ne_of_gt hlam_norm
        rw [PadicInt.isUnit_iff]
        have hsub : lam - 1 = (-1 : ℤ_[p]) + lam := by ring
        rw [hsub, PadicInt.norm_add_eq_max_of_ne hne, hneg1]
        exact max_eq_left (le_of_lt hlam_norm)
      have hδ_unit : IsUnit (mu - lam) := by
        have heq : mu - lam = t - 2 * lam := by dsimp [mu]; ring
        rw [heq]
        exact padicInt_isUnit_two_mul_add_sub ht_unit hlam_norm
      obtain ⟨uδ, huδ⟩ := hδ_unit
      let dinv : ℤ_[p] := (↑uδ⁻¹ : ℤ_[p])
      have hdinv : (mu - lam) * dinv = 1 := by rw [← huδ, Units.mul_inv]
      have hdinv' : dinv * (mu - lam) = 1 := by rw [← huδ, Units.inv_mul]
      let E1 : Matrix (Fin 2) (Fin 2) ℤ_[p] := dinv • (A - lam • 1)
      let F : Matrix (Fin 2) (Fin 2) ℤ_[p] := dinv • (mu • 1 - A)
      have hfac : (A - lam • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) *
          (A - mu • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) = 0 := by
        have hexpand : (A - lam • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) *
            (A - mu • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) =
            A * A - (lam + mu) • A + (lam * mu) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          fin_cases i <;> fin_cases j <;> simp <;> ring
        rw [hexpand, hlam_mu_sum, hlam_mu_prod, hch]
      have hfac_rev : (A - mu • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) *
          (A - lam • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) = 0 := by
        have hexpand : (A - mu • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) *
            (A - lam • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) =
            A * A - (lam + mu) • A + (lam * mu) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          fin_cases i <;> fin_cases j <;> simp <;> ring
        rw [hexpand, hlam_mu_sum, hlam_mu_prod, hch]
      have hsum : F + E1 = 1 := by
        dsimp [F, E1]
        have hsub_add : (mu • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) - A) + (A - lam • 1) =
            (mu - lam) • 1 := by
          rw [sub_add_sub_cancel]
          exact (sub_smul mu lam _).symm
        rw [← smul_add, hsub_add, smul_smul, hdinv', one_smul]
      have hFE1 : F * E1 = 0 := by
        dsimp [F, E1]
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        have hneg : (mu • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) - A) * (A - lam • 1) =
            -((A - mu • 1) * (A - lam • 1)) := by
          rw [← neg_mul, neg_sub]
        rw [hneg, hfac_rev, neg_zero, smul_zero]
      have hE1F : E1 * F = 0 := by
        dsimp [F, E1]
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        have hneg : (A - lam • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) * (mu • 1 - A) =
            -((A - lam • 1) * (A - mu • 1)) := by
          rw [← mul_neg, neg_sub]
        rw [hneg, hfac, neg_zero, smul_zero]
      have hF_idem : IsIdempotentElem F := by
        rw [IsIdempotentElem]
        calc F * F = F * (1 - E1) := by rw [← hsum, add_sub_cancel_right]
          _ = F - F * E1 := by rw [mul_sub, mul_one]
          _ = F := by rw [hFE1, sub_zero]
      have hE1_idem : IsIdempotentElem E1 := by
        rw [IsIdempotentElem]
        calc E1 * E1 = (1 - F) * E1 := by rw [← hsum, add_sub_cancel_left]
          _ = E1 - F * E1 := by rw [sub_mul, one_mul]
          _ = E1 := by rw [hFE1, sub_zero]
      have hA_eq : A = lam • F + mu • E1 := by
        refine Matrix.ext fun i j ↦ ?_
        simp only [F, E1, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        calc A i j = (dinv * (mu - lam)) * A i j := by rw [hdinv', one_mul]
          _ = lam * (dinv * (mu * (if i = j then (1 : ℤ_[p]) else 0) - A i j)) +
                mu * (dinv * (A i j - lam * (if i = j then (1 : ℤ_[p]) else 0))) := by ring
      have hAF_comm : Commute F A := by
        rw [Commute, SemiconjBy]
        dsimp [F]
        simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one]
      have hAF_unit : IsUnit (A - F) := by
        obtain ⟨u1, hu1⟩ := hlam1_unit
        obtain ⟨u2, hu2⟩ := hmu_unit
        have hAF_decomp : A - F = (lam - 1) • F + mu • E1 := by
          have h1 : (lam - 1) • F = lam • F - (1 : ℤ_[p]) • F := sub_smul lam 1 F
          rw [one_smul] at h1
          rw [hA_eq, h1]
          abel
        let invU : Matrix (Fin 2) (Fin 2) ℤ_[p] := (↑u1⁻¹ : ℤ_[p]) • F + (↑u2⁻¹ : ℤ_[p]) • E1
        have hleft : (A - F) * invU = 1 := by
          rw [hAF_decomp]
          dsimp [invU]
          rw [add_mul, mul_add, mul_add]
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hF_idem.eq, hE1_idem.eq,
            hFE1, hE1F, smul_zero, add_zero, zero_add]
          have h1 : (↑u1⁻¹ : ℤ_[p]) * (lam - 1) = 1 := by rw [← hu1, Units.inv_mul]
          have h2 : (↑u2⁻¹ : ℤ_[p]) * mu = 1 := by rw [← hu2, Units.inv_mul]
          rw [h1, h2, one_smul, one_smul, hsum]
        have hright : invU * (A - F) = 1 := by
          rw [hAF_decomp]
          dsimp [invU]
          rw [add_mul, mul_add, mul_add]
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hF_idem.eq, hE1_idem.eq,
            hFE1, hE1F, smul_zero, add_zero, zero_add]
          have h1 : (lam - 1) * (↑u1⁻¹ : ℤ_[p]) = 1 := by rw [← hu1, Units.mul_inv]
          have h2 : mu * (↑u2⁻¹ : ℤ_[p]) = 1 := by rw [← hu2, Units.mul_inv]
          rw [h1, h2, one_smul, one_smul, hsum]
        exact ⟨⟨A - F, invU, hleft, hright⟩, rfl⟩
      exact ⟨F, A - F, hF_idem, hAF_unit, hAF_comm.sub_right (Commute.refl F),
        (add_sub_cancel F A).symm⟩

/-- $\mathrm{M}_2(\hat{\mathbb{Z}}_p)$ is not GUNC. -/
theorem not_isGUNC_matrix2_padicInt (p : ℕ) [Fact p.Prime] :
    ¬ IsGUNC (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
  not_isGUNC_matrix (le_refl 2)

/-- For every prime $p$, the matrix ring $\mathrm{M}_2(\hat{\mathbb{Z}}_p)$ is strongly clean
but not generalized uniquely nil-clean. -/
theorem isStronglyCleanRing_and_not_isGUNC_matrix2_padicInt (p : ℕ) [Fact p.Prime] :
    Ring.IsStronglyCleanRing (Matrix (Fin 2) (Fin 2) ℤ_[p]) ∧
      ¬ IsGUNC (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
  ⟨isStronglyCleanRing_matrix2_padicInt p, not_isGUNC_matrix2_padicInt p⟩

/-- The formal power series ring $\mathbb{Z}_2[[x]]$ is uniquely clean. -/
theorem isUniquelyCleanRing_powerSeries_zmod_two :
    Ring.IsUniquelyCleanRing (PowerSeries (ZMod 2)) := by
  have hdom : IsDomain (PowerSeries (ZMod 2)) := inferInstance
  have hidem : ∀ e : PowerSeries (ZMod 2), IsIdempotentElem e → e = 0 ∨ e = 1 := fun e he ↦ by
    have hmul : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hall : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  refine ⟨fun f ↦ ?_⟩
  rcases hall (PowerSeries.constantCoeff f) with hc | hc
  · refine ⟨1, ⟨IsIdempotentElem.one, ?_⟩, ?_⟩
    · rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hc]
      exact ⟨⟨1, 1, rfl, rfl⟩, by decide⟩
    · rintro e ⟨he, hu⟩
      rcases hidem e he with rfl | rfl
      · exfalso
        rw [PowerSeries.isUnit_iff_constantCoeff, sub_zero, hc] at hu
        exact not_isUnit_zero hu
      · rfl
  · refine ⟨0, ⟨IsIdempotentElem.zero, ?_⟩, ?_⟩
    · rw [PowerSeries.isUnit_iff_constantCoeff, sub_zero, hc]
      exact isUnit_one
    · rintro e ⟨he, hu⟩
      rcases hidem e he with rfl | rfl
      · rfl
      · exfalso
        rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hc, sub_self] at hu
        exact not_isUnit_zero hu

/-- The formal power series ring $\mathbb{Z}_2[[x]]$ is generalized uniquely clean (GUC). -/
theorem isGUC_powerSeries_zmod_two : IsGUC (PowerSeries (ZMod 2)) :=
  @isGUC_of_isUniquelyCleanRing _ _ isUniquelyCleanRing_powerSeries_zmod_two

/-- The formal power series ring $\mathbb{Z}_2[[x]]$ is not GUNC. -/
theorem not_isGUNC_powerSeries_zmod_two : ¬ IsGUNC (PowerSeries (ZMod 2)) :=
  not_isGUNC_powerSeries

/-- A ring $R$ is uniquely nil-clean if and only if $R$ is both GUNC and UU. -/
theorem isUniquelyNilCleanRing_iff_isGUNC_and_isUU :
    Ring.IsUniquelyNilCleanRing R ↔ IsGUNC R ∧ Ring.IsUURing R := by
  constructor
  · intro hUNC
    refine ⟨@isGUNC_of_isUniquelyNilCleanRing R _ hUNC, ⟨fun {x} hu ↦ ?_⟩⟩
    have hab : Ring.IsIdempotentCentral R :=
      @Ring.IsUniquelyNilCleanRing.toIsIdempotentCentral R _ hUNC
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨e, ⟨he, hnil⟩, _⟩ := hUNC.isUniquelyNilCleanElement (u : R)
    have hcomm : e * (u : R) = (u : R) * e :=
      (hab.commute_of_isIdempotentElem he (u : R)).eq
    have he_unit : IsUnit e := by
      have heq : e = (u : R) + -((u : R) - e) := by noncomm_ring
      rw [heq]
      refine isUnit_add_of_isUnit_of_isNilpotent_of_commute u.isUnit hnil.neg ?_
      rw [Commute, SemiconjBy]
      calc -((u : R) - e) * (u : R) = -((u : R) * (u : R)) + e * (u : R) := by noncomm_ring
        _ = -((u : R) * (u : R)) + (u : R) * e := by rw [hcomm]
        _ = (u : R) * -((u : R) - e) := by noncomm_ring
    have he1 : e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit he_unit).mp he
    rw [he1] at hnil
    exact hnil
  · rintro ⟨hGUNC, hUU⟩
    refine ⟨fun a ↦ ?_⟩
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      refine ⟨1, ⟨IsIdempotentElem.one, hUU.isNilpotent_sub_one_of_isUnit u.isUnit⟩, ?_⟩
      rintro f ⟨hf, hq⟩
      have hab : Ring.IsIdempotentCentral R := hGUNC.isIdempotentCentral
      have hf_unit : IsUnit f := by
        have heq : f = (u : R) + -((u : R) - f) := by noncomm_ring
        rw [heq]
        refine isUnit_add_of_isUnit_of_isNilpotent_of_commute u.isUnit hq.neg ?_
        have hcomm : f * (u : R) = (u : R) * f :=
          (hab.commute_of_isIdempotentElem hf (u : R)).eq
        rw [Commute, SemiconjBy]
        calc -((u : R) - f) * (u : R) = -((u : R) * (u : R)) + f * (u : R) := by noncomm_ring
          _ = -((u : R) * (u : R)) + (u : R) * f := by rw [hcomm]
          _ = (u : R) * -((u : R) - f) := by noncomm_ring
      exact (IsIdempotentElem.iff_eq_one_of_isUnit hf_unit).mp hf
    · exact hGUNC a ha

/-- If $R$ is GUNC and $J(R) = \{0\}$, then $R$ is reduced. -/
theorem IsGUNC.isReduced_of_jacobson_eq_bot (hR : IsGUNC R)
    (hJ : Ring.jacobson R = ⊥) : IsReduced R := by
  refine ⟨fun x hx ↦ ?_⟩
  have hxJ : x ∈ Ring.jacobson R := (hR.mem_jacobson_iff_isNilpotent x).mpr hx
  rw [hJ] at hxJ
  exact hxJ

@[instance_reducible]
private noncomputable def divisionRingQuotientJacobsonOfLocal
    (hloc : IsLocalRing R) : DivisionRing (R ⧸ Ring.jacobson R) := by
  classical
  have : IsLocalRing R := hloc
  have hunit_of_ne : ∀ xbar : R ⧸ Ring.jacobson R, xbar ≠ 0 → IsUnit xbar := by
    intro xbar hxbar
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    have hxJ : x ∉ Ring.jacobson R := fun hmem ↦
      hxbar ((Ideal.Quotient.eq_zero_iff_mem).mpr hmem)
    have hxu : IsUnit x := by
      by_contra hnu
      apply hxJ
      rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
      intro r
      by_cases h1 : IsUnit (1 + r * x)
      · exact h1
      · have hra : IsUnit (r * x) := by
          have hsum : IsUnit ((1 + r * x) + -(r * x)) := by simp
          rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with h1' | h2
          · exact False.elim (h1 h1')
          · obtain ⟨v, hv⟩ := h2
            exact ⟨-v, by simp [hv]⟩
        exact False.elim (hnu (isUnit_of_mul_isUnit_right hra))
    exact hxu.map (Ideal.Quotient.mk (Ring.jacobson R))
  have hnt : Nontrivial (R ⧸ Ring.jacobson R) := by
    refine ⟨⟨1, 0, fun h01 ↦ ?_⟩⟩
    have h1J : (1 : R) ∈ Ring.jacobson R :=
      (Ideal.Quotient.eq_zero_iff_mem).mp h01
    have h0u := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h1J) (-1)
    simp at h0u
  exact
    { inv := fun xbar ↦ if h : xbar = 0 then 0 else (hunit_of_ne xbar h).unit.inv
      mul_inv_cancel := fun xbar hxbar ↦ by
        simp only [hxbar, ↓reduceDIte]
        exact (hunit_of_ne xbar hxbar).unit.val_inv
      inv_zero := by simp
      nnqsmul := _
      nnqsmul_def := fun _ _ ↦ rfl
      qsmul := _
      qsmul_def := fun _ _ ↦ rfl }

/-- A ring $R$ is GUNC if and only if $\mathrm{Nil}(R)$ is a two-sided ideal of $R$,
$R / \mathrm{Nil}(R)$ is either a Boolean ring or a division ring, and $R$ has central idempotents
(`Ring.IsIdempotentCentral`). -/
theorem isGUNC_iff_nil_ideal_quotient_and_abelian :
    IsGUNC R ↔
      (∃ I : TwoSidedIdeal R,
        (∀ x ∈ I, IsNilpotent x) ∧
        (∀ x : R, IsNilpotent x → x ∈ I) ∧
        (Ring.IsBoolean (R ⧸ I.asIdeal) ∨
          (Nontrivial (R ⧸ I.asIdeal) ∧ ∀ x : R ⧸ I.asIdeal, x ≠ 0 → IsUnit x))) ∧
      Ring.IsIdempotentCentral R := by
  constructor
  · intro hR
    let J : TwoSidedIdeal R := jacobsonTwoSided
    have hJas : J.asIdeal = Ring.jacobson R := by
      ext x
      simp [J, jacobsonTwoSided, TwoSidedIdeal.mem_asIdeal]
    let eQ : (R ⧸ J.asIdeal) ≃+* (R ⧸ Ring.jacobson R) := quotientRingEquivOfEq hJas
    refine ⟨⟨J,
      fun x hx ↦ hR.jacobson_nil x (hJas ▸ TwoSidedIdeal.mem_asIdeal.mp hx),
      fun x hx ↦ TwoSidedIdeal.mem_asIdeal.mp
        (hJas ▸ (hR.mem_jacobson_iff_isNilpotent x).mpr hx), ?_⟩,
      hR.isIdempotentCentral⟩
    rcases isGUNC_iff_local_or_uniquelyNilClean.mp hR with ⟨hloc, _⟩ | hunc
    · right
      let : DivisionRing (R ⧸ Ring.jacobson R) :=
        divisionRingQuotientJacobsonOfLocal hloc
      refine ⟨⟨⟨eQ.symm 1, eQ.symm 0, fun h ↦ zero_ne_one (eQ.symm.injective h).symm⟩⟩, ?_⟩
      intro x hx
      have hx0 : eQ x ≠ 0 := fun h ↦ hx (eQ.injective (h.trans (map_zero eQ).symm))
      simpa using (Ne.isUnit hx0).map eQ.symm.toRingHom
    · left
      refine ⟨fun xbar ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective xbar
      obtain ⟨e, ⟨he, hnil⟩, _⟩ := hunc.isUniquelyNilCleanElement a
      have hae : a - e ∈ J :=
        TwoSidedIdeal.mem_asIdeal.mp
          (hJas ▸ (hR.mem_jacobson_iff_isNilpotent (a - e)).mpr hnil)
      have heq : Ideal.Quotient.mk J.asIdeal a = Ideal.Quotient.mk J.asIdeal e :=
        sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hae)
      rw [IsIdempotentElem, heq, ← map_mul, he.eq]
  · rintro ⟨⟨I, hInil, _, hQuot⟩, hab⟩
    rcases hQuot with hBool | ⟨_, hDiv⟩
    · have hQ_unc : Ring.IsUniquelyNilCleanRing (R ⧸ I.asIdeal) :=
        @Ring.IsBoolean.instIsUniquelyNilCleanRing _ _ hBool
      exact (isGUNC_iff_quotient_nil_ideal I hInil).mpr
        ⟨@isGUNC_of_isUniquelyNilCleanRing _ _ hQ_unc, hab⟩
    · have hQ_gunc : IsGUNC (R ⧸ I.asIdeal) := by
        intro xbar hxbar
        have hx0 : xbar = 0 := by
          by_contra hne
          exact hxbar (hDiv xbar hne)
        subst hx0
        refine ⟨0, ⟨IsIdempotentElem.zero, by rw [sub_zero]; exact IsNilpotent.zero⟩, ?_⟩
        rintro f ⟨hf, hfnil⟩
        by_cases hf0 : f = 0
        · exact hf0
        · exfalso
          obtain ⟨u, hu⟩ := hDiv f hf0
          have hf1 : f = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit ⟨u, hu⟩).mp hf
          rw [hf1] at hfnil
          obtain ⟨k, hk⟩ := hfnil
          rw [zero_sub] at hk
          have h1 : ((-1 : R ⧸ I.asIdeal) ^ k) * ((-1 : R ⧸ I.asIdeal) ^ k) = 0 := by
            rw [hk, mul_zero]
          rw [← (Commute.neg_one_left (-1 : R ⧸ I.asIdeal)).mul_pow, neg_one_mul, neg_neg,
            one_pow] at h1
          exact one_ne_zero h1
      exact (isGUNC_iff_quotient_nil_ideal I hInil).mpr ⟨hQ_gunc, hab⟩

end SectionTwoPartThree

end Papers.arxiv_2404_10651
