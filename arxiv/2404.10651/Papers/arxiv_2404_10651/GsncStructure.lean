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

public import Papers.arxiv_2404_10651.GuncCharacterization

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Structural Properties and Matrix Characterizations of GSNC Rings

This module formalizes Section 4 (Part 1: the implication diagram after Definition 4.1 together
with Lemma 4.2 through Example 4.14, labeled `\label{def3.1}` and `\label{lem3.2}` through
`\label{exa3.14}` in the TeX source) of Peter Danchev, Omid Hasanzadeh, Arash Javan, and Ahmad
Moussavi, *Rings whose Non-Invertible Elements are Strongly Nil-Clean* (`arXiv:2404.10651v1`),
under standard Lean axioms. The GUNC-to-GSNC diagram arrow `IsGUNC.isGSNC` (`(a) → (b)`) is
exported upstream from `Papers.arxiv_2404_10651.GuncRings`.

## Main declarations

- `Papers.arxiv_2404_10651.IsGSNC.isStronglyCleanRing`: every GSNC ring is strongly clean.
- `Papers.arxiv_2404_10651.IsGSNC.of_pi`,
  `Papers.arxiv_2404_10651.not_isGSNC_prod_zmod_three`: factor closure for direct products of
  GSNC rings and the $\mathbb{Z}_3 \times \mathbb{Z}_3$ counterexample to its converse.
- `Papers.arxiv_2404_10651.IsGSNC.jacobson_nil`: the Jacobson radical of any GSNC ring is nil.
- `Papers.arxiv_2404_10651.isGSNC_iff_sub_sq_isNilpotent`,
  `Papers.arxiv_2404_10651.isGSNC_iff_exists_commute_idempotent_like`: elementwise nilpotency
  and commuting idempotent-like characterizations of GSNC rings.
- `Papers.arxiv_2404_10651.IsGSNC.isStronglyPiRegular`,
  `Papers.arxiv_2404_10651.isStronglyCleanRing_of_isStronglyPiRegular`: GSNC rings are strongly
  $\pi$-regular, and strongly $\pi$-regular rings are strongly clean.
- `Papers.arxiv_2404_10651.isGSNC_iff_quotient_nil_ideal`,
  `Papers.arxiv_2404_10651.isGSNC_iff_quotient_jacobson`,
  `Papers.arxiv_2404_10651.isGSNC_pi_iff`,
  `Papers.arxiv_2404_10651.pro3_7_counterexample_unique`: quotient and finite direct product
  characterizations of GSNC rings, together with the single-factor counterexample.
- `Papers.arxiv_2404_10651.IsGSNC.isGSNC_corner`: Peirce corners of GSNC rings are GSNC.
- `Papers.arxiv_2404_10651.not_isGSNC_matrix_three`,
  `Papers.arxiv_2404_10651.not_isGSNC_matrix`: $\mathrm{M}_n(S)$ is never GSNC for $n \ge 3$
  over a nontrivial ring $S$.
- `Papers.arxiv_2404_10651.isGSNC_matrix2_zmod_two`,
  `Papers.arxiv_2404_10651.not_isStronglyNilCleanRing_matrix2`: $\mathrm{M}_2(\mathbb{Z}_2)$
  is GSNC, whereas $\mathrm{M}_2(S)$ is never strongly nil-clean for nontrivial $S$.
- `Papers.arxiv_2404_10651.isGSNC_matrix2_zmod_two_pow`: $\mathrm{M}_2(\mathbb{Z}_{2^k})$ is
  GSNC for every $k \in \mathbb{N}$.
- `Papers.arxiv_2404_10651.isGSNC_matrix2_of_twoPrimal_local_stronglyNilClean`,
  `Papers.arxiv_2404_10651.not_isGSNC_matrix2_prod_zmod_two`,
  `Papers.arxiv_2404_10651.not_isGSNC_matrix2_zmod_three`: $\mathrm{M}_2(R)$ is GSNC when $R$
  is $2$-primal, local, and strongly nil-clean, with counterexamples showing irreducibility.
- `Papers.arxiv_2404_10651.IsGSNC.of_matrix2`: if $\mathrm{M}_2(R)$ is GSNC then $R$ is
  strongly nil-clean.
- `Papers.arxiv_2404_10651.isGSNC_of_isLocalRing_of_jacobson_nil`: local rings with nil
  Jacobson radical are GSNC.

## Source correspondence

- Section 4, diagram after Definition 4.1 (`\label{def3.1}`, `main.tex:565-578`):
  - `(a) → (b)` (`GUNC → GSNC`): `IsGUNC.isGSNC` (in `Papers.arxiv_2404_10651.GuncRings`).
  - `(c) → (b)` (`Strongly nil-clean → GSNC`): `isGSNC_of_isStronglyNilCleanRing` (in `Basic`).
  - `(f) → (a)` (`UNC → GUNC`): `isGUNC_of_isUniquelyNilCleanRing` (in `Basic`).
  - `(f) → (c)` (`UNC → Strongly nil-clean`): `Ring.IsUniquelyNilCleanRing.toIsStronglyNilCleanRing`
    (from `PaperLib.RingTheory.UniquelyClean.Basic`).
  - `(b) → (g)` (`GSNC → Strongly π-regular`): `IsGSNC.isStronglyPiRegular`.
  - `(g) → (d)` (`Strongly π-regular → Strongly clean`):
    `isStronglyCleanRing_of_isStronglyPiRegular`.
- Section 4, Lemma 4.2: `IsGSNC.isStronglyCleanRing`.
- Section 4, Lemma 4.3 and remark (`main.tex:600`): `IsGSNC.of_pi`,
  `not_isGSNC_prod_zmod_three`.
- Section 4, Lemma 4.4: `IsGSNC.jacobson_nil`.
- Section 4, Proposition 4.5: `isGSNC_iff_sub_sq_isNilpotent`,
  `isGSNC_iff_exists_commute_idempotent_like`.
- Section 4, Corollary 4.6: `IsGSNC.isStronglyPiRegular`.
- Section 4, Proposition 4.7: `isGSNC_iff_quotient_nil_ideal`,
  `isGSNC_iff_quotient_jacobson`, `isGSNC_pi_iff` (repaired with `[Nontrivial ι]`),
  `pro3_7_counterexample_unique`.
- Section 4, Corollary 4.8: `IsGSNC.isGSNC_corner`.
- Section 4, Theorem 4.9: `not_isGSNC_matrix_three`, `not_isGSNC_matrix`.
- Section 4, Example 4.10: `isGSNC_matrix2_zmod_two`,
  `not_isStronglyNilCleanRing_matrix2`.
- Section 4, Corollary 4.11: `isGSNC_matrix2_zmod_two_pow`.
- Section 4, Theorem 4.12 and following remarks (`main.tex:704-706`):
  `isGSNC_matrix2_of_twoPrimal_local_stronglyNilClean`, `not_isGSNC_matrix2_prod_zmod_two`,
  `not_isGSNC_matrix2_zmod_three`.
- Section 4, Lemma 4.13: `IsGSNC.of_matrix2`.
- Section 4, Example 4.14: `isGSNC_of_isLocalRing_of_jacobson_nil`.

## Formalization notes

- Proposition 4.7(iii) (`\label{pro3.7}`, `main.tex:638`) requires at least two direct factors
  (`[Nontrivial ι]`); for a one-element index type (`[Unique ι]`), $\prod_{i \in \iota}
  \mathbb{Z}_3$ is GSNC while $\mathbb{Z}_3$ is not strongly nil-clean
  (`pro3_7_counterexample_unique`). See `Papers/arxiv_2404_10651/README.md`.
-/

public section

namespace Papers.arxiv_2404_10651

open PaperLib

universe u v

section SectionFourPartOne

variable {R : Type u} [Ring R]

private theorem isGSNC_of_ringEquiv {S : Type v} [Ring S] (e : R ≃+* S) (hR : IsGSNC R) :
    IsGSNC S := by
  intro y hy
  have hx : ¬ IsUnit (e.symm y) := fun hu ↦ hy (by simpa using hu.map e.toRingHom)
  obtain ⟨idR, q, hid, ⟨k, hk⟩, hcomm, heq⟩ := hR (e.symm y) hx
  refine ⟨e idR, e q, ?_, ⟨k, ?_⟩, ?_, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, hid.eq]
  · rw [← map_pow, hk, map_zero]
  · rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hcomm.eq]
  · rw [← map_add, ← heq, e.apply_symm_apply]

/-! ### Basic properties of GSNC rings -/

/-- Every generalized strongly nil-clean ring is strongly clean. -/
theorem IsGSNC.isStronglyCleanRing (hR : IsGSNC R) : Ring.IsStronglyCleanRing R := by
  refine ⟨fun a ↦ ?_⟩
  by_cases hu : IsUnit a
  · exact Ring.isStronglyCleanElem_of_isUnit hu
  · exact isStronglyCleanElem_of_isStronglyNilCleanElement (hR a hu)

/-- If a direct product $\prod_{i \in \iota} S_i$ is GSNC, then each factor $S_i$ is GSNC. -/
theorem IsGSNC.of_pi {ι : Type v} {S : ι → Type u} [∀ i, Ring (S i)]
    (hS : IsGSNC (∀ i, S i)) (i : ι) : IsGSNC (S i) := by
  classical
  intro a ha
  let f : ∀ j, S j := Function.update 1 i a
  have hf_nu : ¬ IsUnit f := by
    rintro ⟨u, hu⟩
    have hui : IsUnit (f i) :=
      ⟨⟨u.val i, u.inv i, congrFun u.val_inv i, congrFun u.inv_val i⟩, congrFun hu i⟩
    simp only [f, Function.update_self] at hui
    exact ha hui
  obtain ⟨e, q, he, ⟨k, hk⟩, hcomm, hfeq⟩ := hS f hf_nu
  refine ⟨e i, q i, congrFun he.eq i, ⟨k, congrFun hk i⟩, congrFun hcomm.eq i, ?_⟩
  have hi := congrFun hfeq i
  simpa [f] using hi

/-- The ring $\mathbb{Z}_3$ is GSNC, whereas the direct product $\mathbb{Z}_3 \times \mathbb{Z}_3$
is not GSNC (witnessed by $(2, 0)$). -/
theorem not_isGSNC_prod_zmod_three :
    IsGSNC (ZMod 3) ∧ ¬ IsGSNC (ZMod 3 × ZMod 3) := by
  refine ⟨?_, fun hprod ↦ ?_⟩
  · intro a ha
    obtain ⟨e, ⟨he, hnil⟩, _⟩ := isGUNC_zmod_three a ha
    exact ⟨e, a - e, he, hnil, Commute.all e (a - e), (add_sub_cancel e a).symm⟩
  · have hnu : ¬ IsUnit ((2, 0) : ZMod 3 × ZMod 3) := by
      rintro ⟨u, hu⟩
      have h0 : u.val.2 = 0 := congrArg Prod.snd hu
      have h10 : (1 : ZMod 3) = 0 := by
        calc (1 : ZMod 3) = u.val.2 * u.inv.2 := (congrArg Prod.snd u.val_inv).symm
          _ = 0 := by rw [h0, zero_mul]
      exact one_ne_zero h10
    obtain ⟨e, q, he, ⟨k, hk⟩, _, heq⟩ := hprod (2, 0) hnu
    have hq0 : q = (2, 0) - e := eq_sub_of_add_eq' heq.symm
    rw [hq0] at hk
    have hfst : ((2 : ZMod 3) - e.1) ^ k = 0 := congrArg Prod.fst hk
    have he1 : e.1 * e.1 = e.1 := congrArg Prod.fst he.eq
    have he1_cases : e.1 = 0 ∨ e.1 = 1 := by
      rcases e with ⟨e1, e2⟩
      fin_cases e1
      · exact Or.inl rfl
      · exact Or.inr rfl
      · dsimp only at he1; cases he1
    rcases he1_cases with h0 | h1
    · rw [h0, sub_zero] at hfst
      have hpow : ∀ m : ℕ, (2 : ZMod 3) ^ m = 1 ∨ (2 : ZMod 3) ^ m = 2 := by
        intro m
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rcases ih with h21 | h22
          · right; rw [pow_succ, h21]; decide
          · left; rw [pow_succ, h22]; decide
      rcases hpow k with h21 | h22
      · rw [h21] at hfst; exact one_ne_zero hfst
      · rw [h22] at hfst; revert hfst; decide
    · rw [h1] at hfst
      norm_num at hfst

/-- If $R$ is a GSNC ring, then its Jacobson radical $J(R)$ is nil. -/
theorem IsGSNC.jacobson_nil (hR : IsGSNC R) : ∀ a ∈ Ring.jacobson R, IsNilpotent a := by
  intro a haJ
  by_cases hnt : Nontrivial R
  · have ha_nu : ¬ IsUnit a := by
      intro hu
      obtain ⟨M, hM⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
      have haM : a ∈ M := Ideal.mem_sInf.mp haJ (Ideal.isMaximal_def.mp hM.1)
      exact hM.1.ne_top (Ideal.eq_top_of_isUnit_mem M haM hu)
    obtain ⟨e, q, he, hq, _, rfl⟩ := hR a ha_nu
    obtain ⟨u, hu⟩ := isUnit_one_add_of_isNilpotent hq
    have h1eJ : (1 - e) - ↑u ∈ Ring.jacobson R := by
      have hdiff : (1 - e) - (1 + q) = -(e + q) := by noncomm_ring
      rw [hu, hdiff]
      exact (Ring.jacobson R).neg_mem haJ
    have h1e_unit : IsUnit (1 - e) := by
      have h1 : (1 - e) = ↑u * (1 + ↑u⁻¹ * ((1 - e) - ↑u)) := by
        calc (1 - e) = ↑u + ((1 - e) - ↑u) := by noncomm_ring
          _ = ↑u * 1 + ↑u * (↑u⁻¹ * ((1 - e) - ↑u)) := by
                rw [mul_one, ← mul_assoc, Units.mul_inv, one_mul]
          _ = ↑u * (1 + ↑u⁻¹ * ((1 - e) - ↑u)) := by rw [mul_add]
      rw [h1]
      refine u.isUnit.mul ?_
      exact (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h1eJ) ↑u⁻¹
    have he0 : e = 0 := by
      have h1e1 : 1 - e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit h1e_unit).mp he.one_sub
      calc e = 1 - (1 - e) := by noncomm_ring
        _ = 1 - 1 := by rw [h1e1]
        _ = 0 := sub_self 1
    rw [he0, zero_add]
    exact hq
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim a 0]
    exact IsNilpotent.zero

/-- A ring $R$ is GSNC if and only if $a - a^2 \in \mathrm{Nil}(R)$ for every non-unit
$a \in R$. -/
theorem isGSNC_iff_sub_sq_isNilpotent :
    IsGSNC R ↔ ∀ a : R, ¬ IsUnit a → IsNilpotent (a - a ^ 2) := by
  simp only [isGSNC_def, isStronglyNilCleanElem_iff_sub_sq_isNilpotent]

/-- A ring $R$ is GSNC if and only if for every non-unit $a \in R$ there exists $x \in R$ with
$a - ax \in \mathrm{Nil}(R)$, $ax = xa$, and $x = x^2 a$. -/
theorem isGSNC_iff_exists_commute_idempotent_like :
    IsGSNC R ↔
      ∀ a : R, ¬ IsUnit a → ∃ x : R, IsNilpotent (a - a * x) ∧ Commute a x ∧ x = x ^ 2 * a := by
  constructor
  · intro hR a ha
    obtain ⟨e, q, he, hq, hcomm, rfl⟩ := hR a ha
    obtain ⟨u, hu⟩ := isUnit_one_add_of_isNilpotent hq
    have heu : Commute e (↑u : R) := by
      rw [hu]
      exact (Commute.one_right e).add_right hcomm
    have heu_inv : Commute e (↑u⁻¹ : R) := heu.units_inv_right
    have hqu_inv : Commute q (↑u⁻¹ : R) := by
      have hqu : Commute q (↑u : R) := by
        rw [hu]
        exact (Commute.one_right q).add_right (Commute.refl q)
      exact hqu.units_inv_right
    refine ⟨e * ↑u⁻¹, ?_, ?_, ?_⟩
    · have hsub : (e + q) - (e + q) * (e * ↑u⁻¹) = q := by
        have he1 : (e + q) * e = e * ↑u := by
          rw [hu]
          calc (e + q) * e = e * e + q * e := by noncomm_ring
            _ = e + e * q := by rw [he.eq, hcomm.eq]
            _ = e * (1 + q) := by noncomm_ring
        calc (e + q) - (e + q) * (e * ↑u⁻¹)
            = (e + q) - ((e + q) * e) * ↑u⁻¹ := by simp only [mul_assoc]
          _ = (e + q) - (e * ↑u) * ↑u⁻¹ := by rw [he1]
          _ = (e + q) - e * (↑u * ↑u⁻¹) := by simp only [mul_assoc]
          _ = (e + q) - e := by rw [Units.mul_inv, mul_one]
          _ = q := by noncomm_ring
      rw [hsub]
      exact hq
    · exact (Commute.refl e).mul_right heu_inv |>.add_left (hcomm.symm.mul_right hqu_inv)
    · have he1 : (e + q) * e = e * ↑u := by
        rw [hu]
        calc (e + q) * e = e * e + q * e := by noncomm_ring
          _ = e + e * q := by rw [he.eq, hcomm.eq]
          _ = e * (1 + q) := by noncomm_ring
      symm
      rw [sq]
      calc ((e * ↑u⁻¹) * (e * ↑u⁻¹)) * (e + q)
          = (e * ↑u⁻¹) * ((e * ↑u⁻¹) * (e + q)) := by simp only [mul_assoc]
        _ = (e * ↑u⁻¹) * (↑u⁻¹ * (e * (e + q))) := by rw [heu_inv.eq]; simp only [mul_assoc]
        _ = (e * ↑u⁻¹) * (↑u⁻¹ * ((e + q) * e)) := by
              rw [((Commute.refl e).add_right hcomm).eq]
        _ = (e * ↑u⁻¹) * (↑u⁻¹ * (e * ↑u)) := by rw [he1]
        _ = (e * ↑u⁻¹) * ((↑u⁻¹ * e) * ↑u) := by simp only [mul_assoc]
        _ = (e * ↑u⁻¹) * ((e * ↑u⁻¹) * ↑u) := by rw [heu_inv.eq]
        _ = (e * ↑u⁻¹) * (e * (↑u⁻¹ * ↑u)) := by simp only [mul_assoc]
        _ = (e * ↑u⁻¹) * (e * 1) := by rw [Units.inv_mul]
        _ = (e * e) * ↑u⁻¹ := by
              rw [mul_one, mul_assoc e ↑u⁻¹ e, heu_inv.symm.eq, ← mul_assoc, he.eq]
        _ = e * ↑u⁻¹ := by rw [he.eq]
  · intro h a ha
    obtain ⟨x, ⟨k, hk⟩, hcomm, hx⟩ := h a ha
    rw [isStronglyNilCleanElem_iff_sub_sq_isNilpotent]
    have hfac : a - a ^ 2 = (a - a * x) * (1 - a - a * x) := by
      have hax : a * x = x * a := hcomm.eq
      have hx2 : x * (x * a) = x := by
        have hx2' : x ^ 2 * a = x := hx.symm
        rw [sq, mul_assoc] at hx2'
        exact hx2'
      calc a - a ^ 2 = a - a * a := by rw [sq]
        _ = a - a * a - a * (a * x) + (a * x) * a - a * x + a * (x * (x * a)) := by
              rw [hx2]
              have hmid : a * (a * x) = (a * x) * a := by
                calc a * (a * x) = a * (x * a) := by rw [hax]
                  _ = (a * x) * a := by simp only [mul_assoc]
              rw [hmid]
              noncomm_ring
        _ = a - a * a - a * (a * x) - a * x + (a * x) * a + (a * x) * (a * x) := by
              have hquad : (a * x) * (a * x) = a * (x * (x * a)) := by
                calc (a * x) * (a * x) = a * (x * (a * x)) := by simp only [mul_assoc]
                  _ = a * (x * (x * a)) := by rw [hax]
              rw [hquad]
              noncomm_ring
        _ = (a - a * x) * (1 - a - a * x) := by noncomm_ring
    have hcomm_factor : Commute (a - a * x) (1 - a - a * x) := by
      have hcomm1 : Commute a (a * x) := (Commute.refl a).mul_right hcomm
      have h1 : Commute (a - a * x) 1 := Commute.one_right _
      have h2 : Commute (a - a * x) a := (Commute.refl a).sub_left hcomm1.symm
      have h3 : Commute (a - a * x) (a * x) := hcomm1.sub_left (Commute.refl _)
      exact (h1.sub_right h2).sub_right h3
    exact ⟨k, by rw [hfac, hcomm_factor.mul_pow, hk, zero_mul]⟩

/-- Every GSNC ring is strongly $\pi$-regular. -/
theorem IsGSNC.isStronglyPiRegular (hR : IsGSNC R) : IsStronglyPiRegular R := by
  rw [isStronglyPiRegular_iff_exists_commute_pow_eq_pow_succ_mul]
  intro a
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    refine ⟨1, le_rfl, ↑u⁻¹, Commute.units_inv_right (Commute.refl _), ?_⟩
    rw [pow_one, pow_two, mul_assoc, Units.mul_inv, mul_one]
  · obtain ⟨k, hk⟩ := isGSNC_iff_sub_sq_isNilpotent.mp hR a hu
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [pow_zero] at hk
      have hsub : Subsingleton R := subsingleton_of_zero_eq_one hk.symm
      exact ⟨1, le_rfl, 0, Commute.zero_right a, Subsingleton.elim _ _⟩
    · have hfac : a - a ^ 2 = a * (1 - a) := by noncomm_ring
      have hcomm_a_1a : Commute a (1 - a) := (Commute.one_right a).sub_right (Commute.refl a)
      have hnil_eq : a ^ k * (1 - a) ^ k = 0 := by
        rw [hfac, hcomm_a_1a.mul_pow] at hk
        exact hk
      let q : R :=
        ∑ j ∈ Finset.Ico 1 (k + 1), (Nat.choose k j : R) * (-1 : R) ^ j * a ^ (j - 1)
      have h1a_pow : (1 - a) ^ k = 1 + a * q := by
        have hcomm_1 : Commute (-a) (1 : R) := Commute.one_right (-a)
        rw [sub_eq_add_neg, add_comm (1 : R) (-a), hcomm_1.add_pow, Finset.sum_range_succ']
        simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
        rw [add_comm]
        congr 1
        have hIco : Finset.Ico 1 (k + 1) = (Finset.range k).image (· + 1) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩
            exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨b, hb, rfl⟩
            omega
        have hq_eq : q = ∑ j ∈ Finset.range k,
            (Nat.choose k (j + 1) : R) * (-1 : R) ^ (j + 1) * a ^ j := by
          dsimp only [q]
          rw [hIco, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        rw [hq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hneg : (-a) ^ (j + 1) = (-1 : R) ^ (j + 1) * (a * a ^ j) := by
          rw [← neg_one_mul a, (Commute.neg_one_left a).mul_pow]
          exact congrArg ((-1 : R) ^ (j + 1) * ·) (pow_succ' a j)
        have hc : Commute a ((Nat.choose k (j + 1) : R) * (-1 : R) ^ (j + 1)) :=
          (Nat.commute_cast a _).mul_right ((Commute.neg_one_right a).pow_right (j + 1))
        have hcast : ((-1 : R) ^ (j + 1) * (a * a ^ j)) * (Nat.choose k (j + 1) : R) =
            (Nat.choose k (j + 1) : R) * ((-1 : R) ^ (j + 1) * (a * a ^ j)) :=
          (Nat.commute_cast ((-1 : R) ^ (j + 1) * (a * a ^ j)) (k.choose (j + 1))).eq
        rw [hneg, hcast, ← mul_assoc, ← mul_assoc, hc.symm.eq, mul_assoc]
      refine ⟨k, hk_pos, -q, ?_, ?_⟩
      · refine Commute.neg_right (Commute.sum_right _ _ _ fun j _ ↦ ?_)
        have h1 : Commute a (Nat.choose k j : R) := Nat.commute_cast a _
        have h2 : Commute a ((-1 : R) ^ j) := (Commute.neg_one_right a).pow_right j
        have h3 : Commute a (a ^ (j - 1)) := (Commute.refl a).pow_right (j - 1)
        exact (h1.mul_right h2).mul_right h3
      · have h0 : a ^ k * (1 + a * q) = 0 := by rwa [← h1a_pow]
        have h1 : a ^ k + a ^ (k + 1) * q = 0 := by
          calc a ^ k + a ^ (k + 1) * q = a ^ k * 1 + (a ^ k * a) * q := by rw [mul_one, pow_succ]
            _ = a ^ k * (1 + a * q) := by noncomm_ring
            _ = 0 := h0
        calc a ^ k = a ^ k + a ^ (k + 1) * q - a ^ (k + 1) * q := by noncomm_ring
          _ = 0 - a ^ (k + 1) * q := by rw [h1]
          _ = a ^ (k + 1) * (-q) := by noncomm_ring

/-- Every strongly $\pi$-regular ring is strongly clean (Burgess–Menal). -/
theorem isStronglyCleanRing_of_isStronglyPiRegular [IsStronglyPiRegular R] :
    Ring.IsStronglyCleanRing R := by
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨n, hn1, c, hc, hpow⟩ := IsStronglyPiRegular.exists_commute_pow_eq_pow_succ_mul a
  have hpow2 : a ^ n = a ^ (n + n) * c ^ n := pow_eq_pow_add_mul_pow hpow n
  let f : R := a ^ n * c ^ n
  let e : R := 1 - f
  let s : R := ∑ i ∈ Finset.range n, a ^ i
  let v : R := a ^ (n - 1) * c ^ n * f - s * e
  have hc_an_cn : Commute (a ^ n) (c ^ n) := (hc.pow_left n).pow_right n
  have hf_idem : IsIdempotentElem f := by
    change (a ^ n * c ^ n) * (a ^ n * c ^ n) = a ^ n * c ^ n
    calc (a ^ n * c ^ n) * (a ^ n * c ^ n)
        = a ^ n * (c ^ n * a ^ n) * c ^ n := by simp only [mul_assoc]
      _ = a ^ n * (a ^ n * c ^ n) * c ^ n := by rw [hc_an_cn.symm.eq]
      _ = ((a ^ n * a ^ n) * c ^ n) * c ^ n := by simp only [mul_assoc]
      _ = (a ^ (n + n) * c ^ n) * c ^ n := by rw [← pow_add]
      _ = a ^ n * c ^ n := by rw [← hpow2]
  have he_idem : IsIdempotentElem e := hf_idem.one_sub
  have hc_af : Commute a f := ((Commute.refl a).pow_right n).mul_right (hc.pow_right n)
  have hc_ae : Commute a e := (Commute.one_right a).sub_right hc_af
  have hc_cf : Commute (c ^ n) f := hc_an_cn.symm.mul_right (Commute.refl _)
  have hc_ce : Commute (c ^ n) e := (Commute.one_right _).sub_right hc_cf
  have hc_se : Commute s e := Commute.sum_left _ _ _ fun i _ ↦ hc_ae.pow_left i
  have han_f : a ^ n * f = a ^ n := by
    calc a ^ n * (a ^ n * c ^ n) = (a ^ n * a ^ n) * c ^ n := by simp only [mul_assoc]
      _ = a ^ (n + n) * c ^ n := by rw [← pow_add]
      _ = a ^ n := hpow2.symm
  have han_e : a ^ n * e = 0 := by
    calc a ^ n * (1 - f) = a ^ n - a ^ n * f := by noncomm_ring
      _ = 0 := by rw [han_f, sub_self]
  have hs1_gen : ∀ m : ℕ, (1 - a) * ∑ i ∈ Finset.range m, a ^ i = 1 - a ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; noncomm_ring
  have hs2_gen : ∀ m : ℕ, (∑ i ∈ Finset.range m, a ^ i) * (1 - a) = 1 - a ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; noncomm_ring
  have hs1 : (1 - a) * s = 1 - a ^ n := hs1_gen n
  have hs2 : s * (1 - a) = 1 - a ^ n := hs2_gen n
  have ha_sub_mul : (a - 1) * s = a ^ n - 1 := by
    calc (a - 1) * s = -((1 - a) * s) := by noncomm_ring
      _ = -(1 - a ^ n) := by rw [hs1]
      _ = a ^ n - 1 := by noncomm_ring
  have hmul_sub : s * (a - 1) = a ^ n - 1 := by
    calc s * (a - 1) = -(s * (1 - a)) := by noncomm_ring
      _ = -(1 - a ^ n) := by rw [hs2]
      _ = a ^ n - 1 := by noncomm_ring
  have ha_pred : a * a ^ (n - 1) = a ^ n := by
    have hn_eq : n - 1 + 1 = n := by omega
    rw [← pow_succ', hn_eq]
  have hpred_a : a ^ (n - 1) * a = a ^ n := by
    have hn_eq : n - 1 + 1 = n := by omega
    rw [← pow_succ, hn_eq]
  have hc_e_ac : Commute e (a ^ (n - 1) * c ^ n) :=
    (hc_ae.symm.pow_right (n - 1)).mul_right hc_ce.symm
  have hv_left : (a - e) * v = 1 := by
    have h1 : a * (a ^ (n - 1) * c ^ n * f) = f := by
      calc a * (a ^ (n - 1) * c ^ n * f)
          = (a * a ^ (n - 1)) * c ^ n * f := by simp only [mul_assoc]
        _ = (a ^ n * c ^ n) * f := by rw [ha_pred]
        _ = f * f := rfl
        _ = f := hf_idem.eq
    have h2 : e * (a ^ (n - 1) * c ^ n * f) = 0 := by
      calc e * (a ^ (n - 1) * c ^ n * f)
          = (e * (a ^ (n - 1) * c ^ n)) * f := by simp only [mul_assoc]
        _ = (a ^ (n - 1) * c ^ n) * (e * f) := by rw [hc_e_ac.eq, mul_assoc]
        _ = 0 := by rw [hf_idem.one_sub_mul_self, mul_zero]
    have h3 : (a - e) * (s * e) = -e := by
      calc (a - e) * (s * e) = a * (s * e) - (e * s) * e := by noncomm_ring
        _ = a * (s * e) - (s * e) * e := by rw [hc_se.symm.eq]
        _ = a * (s * e) - s * (e * e) := by simp only [mul_assoc]
        _ = ((a - 1) * s) * e := by rw [he_idem.eq]; noncomm_ring
        _ = (a ^ n - 1) * e := by rw [ha_sub_mul]
        _ = a ^ n * e - e := by noncomm_ring
        _ = -e := by rw [han_e, zero_sub]
    calc (a - e) * v = a * (a ^ (n - 1) * c ^ n * f) - e * (a ^ (n - 1) * c ^ n * f) -
            (a - e) * (s * e) := by dsimp only [v]; noncomm_ring
      _ = f - 0 - (-e) := by rw [h1, h2, h3]
      _ = 1 := by dsimp only [e]; noncomm_ring
  have hv_right : v * (a - e) = 1 := by
    have h1 : (a ^ (n - 1) * c ^ n * f) * a = f := by
      calc (a ^ (n - 1) * c ^ n * f) * a
          = a ^ (n - 1) * c ^ n * (f * a) := by simp only [mul_assoc]
        _ = a ^ (n - 1) * c ^ n * (a * f) := by rw [hc_af.symm.eq]
        _ = a ^ (n - 1) * (c ^ n * a) * f := by simp only [mul_assoc]
        _ = (a ^ (n - 1) * a) * c ^ n * f := by
              rw [(hc.symm.pow_left n).eq]; simp only [mul_assoc]
        _ = f * f := by rw [hpred_a]
        _ = f := hf_idem.eq
    have h2 : (a ^ (n - 1) * c ^ n * f) * e = 0 := by
      rw [mul_assoc, hf_idem.mul_one_sub_self, mul_zero]
    have h3 : (s * e) * (a - e) = -e := by
      calc (s * e) * (a - e) = s * (e * a) - s * (e * e) := by noncomm_ring
        _ = s * (a * e) - s * e := by rw [hc_ae.symm.eq, he_idem.eq]
        _ = (s * (a - 1)) * e := by noncomm_ring
        _ = (a ^ n - 1) * e := by rw [hmul_sub]
        _ = a ^ n * e - e := by noncomm_ring
        _ = -e := by rw [han_e, zero_sub]
    calc v * (a - e) = (a ^ (n - 1) * c ^ n * f) * a - (a ^ (n - 1) * c ^ n * f) * e -
            (s * e) * (a - e) := by dsimp only [v]; noncomm_ring
      _ = f - 0 - (-e) := by rw [h1, h2, h3]
      _ = 1 := by dsimp only [e]; noncomm_ring
  exact ⟨e, a - e, he_idem, ⟨⟨a - e, v, hv_left, hv_right⟩, rfl⟩,
    hc_ae.symm.sub_right (Commute.refl e), (add_sub_cancel e a).symm⟩

/-! ### Quotients and finite direct products -/

/-- For any nil two-sided ideal $I \subseteq R$, $R$ is GSNC if and only if $R / I$ is GSNC. -/
theorem isGSNC_iff_quotient_nil_ideal (I : TwoSidedIdeal R) (hI : ∀ x ∈ I, IsNilpotent x) :
    IsGSNC R ↔ IsGSNC (R ⧸ I.asIdeal) := by
  simp only [isGSNC_iff_sub_sq_isNilpotent]
  constructor
  · intro hR xbar hxbar
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    have ha : ¬ IsUnit a := fun hu ↦ hxbar (hu.map (Ideal.Quotient.mk I.asIdeal))
    rw [← map_pow, ← map_sub]
    exact (isNilpotent_iff_isNilpotent_mk_of_nil_ideal I hI (a - a ^ 2)).mp (hR a ha)
  · intro hQ a ha
    have hq_nu : ¬ IsUnit (Ideal.Quotient.mk I.asIdeal a) := fun hu ↦
      ha (isUnit_of_isUnit_mk_of_nil_ideal I hI hu)
    rw [isNilpotent_iff_isNilpotent_mk_of_nil_ideal I hI (a - a ^ 2), map_sub, map_pow]
    exact hQ (Ideal.Quotient.mk I.asIdeal a) hq_nu

/-- A ring $R$ is GSNC if and only if $J(R)$ is nil and $R / J(R)$ is GSNC. -/
theorem isGSNC_iff_quotient_jacobson :
    IsGSNC R ↔ (∀ x ∈ Ring.jacobson R, IsNilpotent x) ∧ IsGSNC (R ⧸ Ring.jacobson R) := by
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' (Ring.jacobson R) (Ring.jacobson R).zero_mem
    (Ring.jacobson R).add_mem (Ring.jacobson R).neg_mem
    (fun {_ _} hy ↦ (Ring.jacobson R).mul_mem_left _ hy)
    (fun {_ _} hx ↦ (Ring.jacobson R).mul_mem_right _ hx)
  have hJas : J.asIdeal = Ring.jacobson R := by
    ext x
    simp [J, TwoSidedIdeal.mem_asIdeal]
  constructor
  · intro hR
    have hJ : ∀ x ∈ J, IsNilpotent x :=
      fun x hx ↦ hR.jacobson_nil x (hJas ▸ TwoSidedIdeal.mem_asIdeal.mp hx)
    refine ⟨hR.jacobson_nil, ?_⟩
    have hQJ := (isGSNC_iff_quotient_nil_ideal J hJ).mp hR
    intro xbar hxbar
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    have ha_nu : ¬ IsUnit a := fun hu ↦ hxbar (hu.map (Ideal.Quotient.mk (Ring.jacobson R)))
    have hq_nu : ¬ IsUnit (Ideal.Quotient.mk J.asIdeal a) := fun hu ↦
      ha_nu (isUnit_of_isUnit_mk_of_nil_ideal J hJ hu)
    obtain ⟨e, q, he, ⟨k, hk⟩, hcomm, heq⟩ := hQJ (Ideal.Quotient.mk J.asIdeal a) hq_nu
    obtain ⟨e0, he0⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨q0, hq0⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨Ideal.Quotient.mk _ e0, Ideal.Quotient.mk _ q0, ?_, ⟨k, ?_⟩, ?_, ?_⟩
    · rw [IsIdempotentElem, ← map_mul]
      have hrel : e0 * e0 - e0 ∈ Ring.jacobson R := by
        rw [← hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          map_mul, he0, he.eq, sub_self]
      exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hrel)
    · rw [← map_pow]
      have hrel : q0 ^ k ∈ Ring.jacobson R := by
        rw [← hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_pow, hq0, hk]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hrel
    · rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
      have hrel : e0 * q0 - q0 * e0 ∈ Ring.jacobson R := by
        rw [← hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          map_mul, map_mul, he0, hq0, hcomm.eq, sub_self]
      exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hrel)
    · rw [← map_add]
      have hrel : a - (e0 + q0) ∈ Ring.jacobson R := by
        rw [← hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          map_add, he0, hq0, heq, sub_self]
      exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hrel)
  · rintro ⟨hJ, hQ⟩
    have hJ' : ∀ x ∈ J, IsNilpotent x :=
      fun x hx ↦ hJ x (hJas ▸ TwoSidedIdeal.mem_asIdeal.mp hx)
    refine (isGSNC_iff_quotient_nil_ideal J hJ').mpr ?_
    intro xbar hxbar
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    have ha_nu : ¬ IsUnit a := fun hu ↦ hxbar (hu.map (Ideal.Quotient.mk J.asIdeal))
    have hq_nu : ¬ IsUnit (Ideal.Quotient.mk (Ring.jacobson R) a) := by
      rintro ⟨v, hv⟩
      obtain ⟨v0, hv0⟩ := Ideal.Quotient.mk_surjective v.inv
      apply ha_nu
      refine isUnit_of_isUnit_mk_of_nil_ideal J hJ' ⟨⟨Ideal.Quotient.mk J.asIdeal a,
        Ideal.Quotient.mk J.asIdeal v0, ?_, ?_⟩, rfl⟩
      · rw [← map_mul]
        have hrel : a * v0 - 1 ∈ J.asIdeal := by
          rw [hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hv, hv0,
            v.val_inv, sub_self]
        exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hrel)
      · rw [← map_mul]
        have hrel : v0 * a - 1 ∈ J.asIdeal := by
          rw [hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hv, hv0,
            v.inv_val, sub_self]
        exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hrel)
    obtain ⟨e, q, he, ⟨k, hk⟩, hcomm, heq⟩ := hQ (Ideal.Quotient.mk (Ring.jacobson R) a) hq_nu
    obtain ⟨e0, he0⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨q0, hq0⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨Ideal.Quotient.mk _ e0, Ideal.Quotient.mk _ q0, ?_, ⟨k, ?_⟩, ?_, ?_⟩
    · rw [IsIdempotentElem, ← map_mul]
      have hrel : e0 * e0 - e0 ∈ J.asIdeal := by
        rw [hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, he0, he.eq, sub_self]
      exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hrel)
    · rw [← map_pow]
      have hrel : q0 ^ k ∈ J.asIdeal := by
        rw [hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_pow, hq0, hk]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hrel
    · rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
      have hrel : e0 * q0 - q0 * e0 ∈ J.asIdeal := by
        rw [hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, he0, hq0,
          hcomm.eq, sub_self]
      exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hrel)
    · rw [← map_add]
      have hrel : a - (e0 + q0) ∈ J.asIdeal := by
        rw [hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, he0, hq0, heq, sub_self]
      exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hrel)

/-- For a finite product of nontrivial rings over a nontrivial index type (`[Finite ι]` and
`[Nontrivial ι]`), $\prod_{i \in \iota} S_i$ is GSNC if and only if each $S_i$ is strongly
nil-clean. -/
theorem isGSNC_pi_iff {ι : Type v} [Finite ι] [Nontrivial ι] {S : ι → Type u}
    [∀ i, Ring (S i)] [∀ i, Nontrivial (S i)] :
    IsGSNC (∀ i, S i) ↔ ∀ i, Ring.IsStronglyNilCleanRing (S i) := by
  classical
  constructor
  · intro hS j
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨i, hij⟩ := exists_ne j
    let f : ∀ k, S k := Function.update 0 j a
    have hf_nu : ¬ IsUnit f := by
      rintro ⟨u, hu⟩
      have hui := congrFun u.val_inv i
      have hfi : f i = 0 := by simp [f, hij]
      have h1 : (1 : S i) = 0 := by
        calc (1 : S i) = u.val i * u.inv i := hui.symm
          _ = f i * u.inv i := by rw [congrFun hu i]
          _ = 0 := by rw [hfi, zero_mul]
      exact one_ne_zero h1
    obtain ⟨e, q, he, ⟨k, hk⟩, hcomm, hfeq⟩ := hS f hf_nu
    refine ⟨e j, q j, congrFun he.eq j, ⟨k, congrFun hk j⟩, congrFun hcomm.eq j, ?_⟩
    have hj := congrFun hfeq j
    simpa [f] using hj
  · intro hS f _
    choose e q he hq hcomm heq using fun i ↦ (hS i).isStronglyNilCleanElement (f i)
    have hfin : ∃ m : ℕ, ∀ i, q i ^ m = 0 := by
      cases nonempty_fintype ι
      choose k hk using hq
      refine ⟨Finset.univ.sup k, fun i ↦ ?_⟩
      exact pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ i)) (hk i)
    obtain ⟨m, hm⟩ := hfin
    exact ⟨e, q, funext fun i ↦ (he i).eq, ⟨m, funext hm⟩, funext fun i ↦ (hcomm i).eq,
      funext heq⟩

/-- For any one-element index type (`[Unique ι]`), the direct product
$\prod_{i \in \iota} \mathbb{Z}_3$ is GSNC while $\mathbb{Z}_3$ is not strongly nil-clean,
showing that `[Nontrivial ι]` cannot be omitted in `isGSNC_pi_iff`. -/
theorem pro3_7_counterexample_unique {ι : Type v} [Unique ι] :
    IsGSNC (∀ _ : ι, ZMod 3) ∧ ¬ ∀ _ : ι, Ring.IsStronglyNilCleanRing (ZMod 3) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · intro x hx
    have hx0 : ¬ IsUnit (x default) := by
      intro hu
      apply hx
      obtain ⟨u, hu'⟩ := hu
      exact ⟨⟨fun _ ↦ u.val, fun _ ↦ u.inv, funext fun _ ↦ u.val_inv,
        funext fun _ ↦ u.inv_val⟩, funext fun i ↦ by rw [Unique.eq_default i, ← hu']⟩
    obtain ⟨e0, ⟨he0, hn0⟩, _⟩ := isGUNC_zmod_three (x default) hx0
    refine ⟨fun _ ↦ e0, fun _ ↦ x default - e0, funext fun _ ↦ he0.eq, ?_,
      funext fun _ ↦ (Commute.all e0 (x default - e0)).eq, ?_⟩
    · obtain ⟨k, hk⟩ := hn0
      exact ⟨k, funext fun _ ↦ hk⟩
    · ext i
      rw [Unique.eq_default i]
      exact (add_sub_cancel e0 (x default)).symm
  · have h2 :=
      isStronglyNilCleanElem_iff_sub_sq_isNilpotent.mp ((h default).isStronglyNilCleanElement 2)
    obtain ⟨k, hk⟩ := h2
    have hsub : (2 : ZMod 3) - 2 ^ 2 = 1 := by decide
    rw [hsub, one_pow] at hk
    exact one_ne_zero hk

/-- If $R$ is GSNC and $e \in R$ is idempotent, then the corner ring $eRe$ is GSNC. -/
theorem IsGSNC.isGSNC_corner (hR : IsGSNC R) {e : R} (he : IsIdempotentElem e) :
    IsGSNC he.Corner := by
  rw [isGSNC_iff_sub_sq_isNilpotent] at hR ⊢
  intro a ha_nu
  have haR_nu : ¬ IsUnit a.1 := by
    rintro ⟨u, hu⟩
    apply ha_nu
    have hsub : e * u.inv * e ∈ Set.range (fun r : R ↦ e * r * e) := ⟨u.inv, rfl⟩
    refine ⟨⟨a, ⟨e * u.inv * e, hsub⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      have ha_eq : a.1 = u.val := hu.symm
      have he_right : a.1 * e = a.1 := by
        rcases a with ⟨_, r, rfl⟩
        calc (e * r * e) * e = e * r * (e * e) := by simp only [mul_assoc]
          _ = e * r * e := by rw [he.eq]
      calc a.1 * (e * u.inv * e) = (a.1 * e) * u.inv * e := by simp only [mul_assoc]
        _ = a.1 * u.inv * e := by rw [he_right]
        _ = u.val * u.inv * e := by rw [ha_eq]
        _ = 1 * e := by rw [u.val_inv]
        _ = e := one_mul e
    · apply Subtype.ext
      have ha_eq : a.1 = u.val := hu.symm
      have he_left : e * a.1 = a.1 := by
        rcases a with ⟨_, r, rfl⟩
        calc e * (e * r * e) = (e * e) * r * e := by simp only [mul_assoc]
          _ = e * r * e := by rw [he.eq]
      calc (e * u.inv * e) * a.1 = e * u.inv * (e * a.1) := by simp only [mul_assoc]
        _ = e * u.inv * a.1 := by rw [he_left]
        _ = e * (u.inv * u.val) := by rw [ha_eq, mul_assoc]
        _ = e * 1 := by rw [u.inv_val]
        _ = e := mul_one e
  obtain ⟨k, hk⟩ := hR a.1 haR_nu
  have hpow_succ : ∀ (y : he.Corner) (m : ℕ), (y ^ (m + 1)).1 = y.1 ^ (m + 1) := by
    intro y m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (y.1) (m + 1)]
      exact congrArg (· * y.1) ih
  have hsq_val : (a ^ 2).1 = a.1 ^ 2 := by
    rw [sq, sq]
    rfl
  refine ⟨k + 1, ?_⟩
  apply Subtype.ext
  rw [hpow_succ]
  have hsub_val : (a - a ^ 2).1 = a.1 - a.1 ^ 2 := by
    change a.1 - (a ^ 2).1 = a.1 - a.1 ^ 2
    rw [hsq_val]
  rw [hsub_val, pow_succ, hk, zero_mul]
  rfl

/-! ### Matrix rings over GSNC rings -/

/-- For any nontrivial ring $S$, $\mathrm{M}_3(S)$ is not GSNC. -/
theorem not_isGSNC_matrix_three {S : Type u} [Ring S] [Nontrivial S] :
    ¬ IsGSNC (Matrix (Fin 3) (Fin 3) S) := by
  intro hM
  let A : Matrix (Fin 3) (Fin 3) S :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
  have hA_nu : ¬ IsUnit A := by
    rintro ⟨u, hu⟩
    have h22 := congrFun (congrFun u.val_inv 2) 2
    rw [hu, Matrix.mul_apply, Fin.sum_univ_three] at h22
    simp [A] at h22
  obtain ⟨k, hk⟩ := isGSNC_iff_sub_sq_isNilpotent.mp hM A hA_nu
  have hB : A - A ^ 2 =
      (Matrix.of fun | 0, 0 => (-1 : S) | 1, 1 => -1 | _, _ => 0 : Matrix (Fin 3) (Fin 3) S) := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hBk : ∀ m : ℕ, ((A - A ^ 2) ^ m) 0 0 = (-1 : S) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, ih]
      have h00 : (A - A ^ 2) 0 0 = -1 := by rw [hB]; simp
      have h10 : (A - A ^ 2) 1 0 = 0 := by rw [hB]; simp
      have h20 : (A - A ^ 2) 2 0 = 0 := by rw [hB]; simp
      rw [h00, h10, h20, mul_zero, mul_zero, add_zero, add_zero, pow_succ]
  have h00 := congrFun (congrFun hk 0) 0
  rw [hBk k, Matrix.zero_apply] at h00
  have h1 : ((-1 : S) ^ k) * ((-1 : S) ^ k) = 0 := by rw [h00, mul_zero]
  rw [← (Commute.neg_one_left (-1 : S)).mul_pow, neg_one_mul, neg_neg, one_pow] at h1
  exact one_ne_zero h1

/-- For any nontrivial ring $S$ and any integer $n \ge 3$, the matrix ring $\mathrm{M}_n(S)$ is not
GSNC. -/
theorem not_isGSNC_matrix {S : Type u} [Ring S] [Nontrivial S] {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsGSNC (Matrix (Fin n) (Fin n) S) := by
  intro hM
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have h02 : i0 ≠ i2 := by simp [Fin.ext_iff, i0, i2]
  have h12 : i1 ≠ i2 := by simp [Fin.ext_iff, i1, i2]
  let A : Matrix (Fin n) (Fin n) S :=
    Matrix.of fun i j ↦ if (i = i0 ∧ j = i0) ∨ (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) then 1 else 0
  have hA_nu : ¬ IsUnit A := by
    rintro ⟨u, hu⟩
    have h22 := congrFun (congrFun u.val_inv i2) i2
    rw [hu, Matrix.mul_apply] at h22
    have hrow : ∀ k : Fin n, A i2 k = 0 := fun k ↦ by
      simp [A, h02.symm, h12.symm]
    simp [hrow] at h22
  obtain ⟨k, hk⟩ := isGSNC_iff_sub_sq_isNilpotent.mp hM A hA_nu
  have hB : A - A ^ 2 =
      Matrix.of fun i j ↦ if (i = i0 ∧ j = i0) ∨ (i = i1 ∧ j = i1) then -1 else 0 := by
    rw [sq]
    ext a b
    simp only [A, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
    have hsum : ∑ x : Fin n,
        (if (a = i0 ∧ x = i0) ∨ (a = i0 ∧ x = i1) ∨ (a = i1 ∧ x = i0) then (1 : S) else 0) *
        (if (x = i0 ∧ b = i0) ∨ (x = i0 ∧ b = i1) ∨ (x = i1 ∧ b = i0) then (1 : S) else 0) =
        (if (a = i0 ∧ i0 = i0) ∨ (a = i0 ∧ i0 = i1) ∨ (a = i1 ∧ i0 = i0) then (1 : S) else 0) *
        (if (i0 = i0 ∧ b = i0) ∨ (i0 = i0 ∧ b = i1) ∨ (i0 = i1 ∧ b = i0) then (1 : S) else 0) +
        (if (a = i0 ∧ i1 = i0) ∨ (a = i0 ∧ i1 = i1) ∨ (a = i1 ∧ i1 = i0) then (1 : S) else 0) *
        (if (i1 = i0 ∧ b = i0) ∨ (i1 = i0 ∧ b = i1) ∨ (i1 = i1 ∧ b = i0) then (1 : S) else 0) :=
      Finset.sum_eq_add i0 i1 h01
        (fun x _ hne ↦ by simp [hne.1, hne.2])
        (fun hi0 ↦ False.elim (hi0 (Finset.mem_univ i0)))
        (fun hi1 ↦ False.elim (hi1 (Finset.mem_univ i1)))
    rw [hsum]
    by_cases ha0 : a = i0 <;> by_cases ha1 : a = i1 <;>
      by_cases hb0 : b = i0 <;> by_cases hb1 : b = i1 <;>
      simp [ha0, ha1, hb0, hb1, h01, h01.symm]
  have hBk : ∀ m : ℕ, ((A - A ^ 2) ^ m) i0 i0 = (-1 : S) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i0]
      · have h00 : (A - A ^ 2) i0 i0 = -1 := by rw [hB]; simp
        rw [ih, h00, pow_succ]
      · intro b _ hb0
        have hb0_entry : (A - A ^ 2) b i0 = 0 := by
          rw [hB]
          simp [hb0, h01]
        rw [hb0_entry, mul_zero]
      · simp
  have h00 := congrFun (congrFun hk i0) i0
  rw [hBk k, Matrix.zero_apply] at h00
  have h1 : ((-1 : S) ^ k) * ((-1 : S) ^ k) = 0 := by rw [h00, mul_zero]
  rw [← (Commute.neg_one_left (-1 : S)).mul_pow, neg_one_mul, neg_neg, one_pow] at h1
  exact one_ne_zero h1

/-- The $2 \times 2$ matrix ring $\mathrm{M}_2(\mathbb{Z}_2)$ is a GSNC ring. -/
theorem isGSNC_matrix2_zmod_two : IsGSNC (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  rw [isGSNC_iff_sub_sq_isNilpotent]
  intro A hA_nu
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
    by_contra hne
    apply hA_nu
    let B : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.of fun | 0, 0 => A 1 1 | 0, 1 => A 0 1 | 1, 0 => A 1 0 | 1, 1 => A 0 0
    have hAB : A * B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
          Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
        (revert hne; generalize A 0 0 = x00, A 0 1 = x01, A 1 0 = x10, A 1 1 = x11;
         fin_cases x00 <;> fin_cases x01 <;> fin_cases x10 <;> fin_cases x11 <;> decide)
    have hBA : B * A = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
          Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
        (revert hne; generalize A 0 0 = x00, A 0 1 = x01, A 1 0 = x10, A 1 1 = x11;
         fin_cases x00 <;> fin_cases x01 <;> fin_cases x10 <;> fin_cases x11 <;> decide)
    exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  refine ⟨2, ?_⟩
  rw [sq, sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply,
      Fin.zero_eta, Fin.isValue, Fin.mk_one] <;>
    (revert hdet; generalize A 0 0 = x00, A 0 1 = x01, A 1 0 = x10, A 1 1 = x11;
     fin_cases x00 <;> fin_cases x01 <;> fin_cases x10 <;> fin_cases x11 <;> decide)

/-- For any nontrivial ring $S$, the $2 \times 2$ matrix ring $\mathrm{M}_2(S)$ is never strongly
nil-clean. -/
theorem not_isStronglyNilCleanRing_matrix2 {S : Type u} [Ring S] [Nontrivial S] :
    ¬ Ring.IsStronglyNilCleanRing (Matrix (Fin 2) (Fin 2) S) := by
  intro hM
  let A : Matrix (Fin 2) (Fin 2) S :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  obtain ⟨k, hk⟩ :=
    isStronglyNilCleanElem_iff_sub_sq_isNilpotent.mp (hM.isStronglyNilCleanElement A)
  have hB : A - A ^ 2 = -1 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hB] at hk
  have h1 : ((-1 : Matrix (Fin 2) (Fin 2) S) ^ k) * ((-1 : Matrix (Fin 2) (Fin 2) S) ^ k) = 0 := by
    rw [hk, mul_zero]
  rw [← (Commute.neg_one_left (-1 : Matrix (Fin 2) (Fin 2) S)).mul_pow, neg_one_mul, neg_neg,
    one_pow] at h1
  exact one_ne_zero h1

private theorem matrix2_nilpotent_entries_of_twoPrimal {S : Type u} [Ring S]
    [Ring.IsTwoPrimal S] (M : Matrix (Fin 2) (Fin 2) S)
    (hM : ∀ i j : Fin 2, IsNilpotent (M i j)) : IsNilpotent M := by
  have hmem_rad : ∀ i j : Fin 2, M i j ∈ (⊥ : TwoSidedIdeal S).primeRadical := by
    intro i j
    have hrad : M i j ∈ Ring.primeRadical S :=
      Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent (hM i j)
    rw [TwoSidedIdeal.mem_primeRadical_iff]
    intro P hP _
    have hP' : P.asIdeal.IsTwoSidedPrime := by
      rw [Ideal.isTwoSidedPrime_iff_forall_mul_mem]
      obtain ⟨hPne, hPm⟩ := TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hP
      refine ⟨inferInstance, ?_, fun a b hab ↦ ?_⟩
      · rw [← TwoSidedIdeal.top_asIdeal]
        exact TwoSidedIdeal.asIdeal_injective.ne_iff.mpr hPne
      · simpa only [TwoSidedIdeal.mem_asIdeal] using
          hPm a b fun r ↦ TwoSidedIdeal.mem_asIdeal.mp (hab r)
    exact TwoSidedIdeal.mem_asIdeal.mp (Ring.mem_primeRadical_iff.mp hrad P.asIdeal hP')
  have hM_rad : M ∈ (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) S)).primeRadical := by
    rw [← TwoSidedIdeal.matrix_bot (R := S) (Fin 2), TwoSidedIdeal.primeRadical_matrix]
    exact (TwoSidedIdeal.mem_matrix (Fin 2) _ M).mpr hmem_rad
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (TwoSidedIdeal.mem_primeRadical_iff_forall_isMSystem.mp hM_rad)
      (Set.range fun n : ℕ ↦ M ^ (2 ^ n))
      (Ring.isMSequence_pow_two_pow M).isMSystem_range
      ⟨0, by simp⟩
  exact ⟨2 ^ n, (TwoSidedIdeal.mem_bot _).mp hn⟩

private theorem zmod2_cases (n : ZMod 2) : n = 0 ∨ n = 1 := by
  fin_cases n
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- If $R$ is a $2$-primal, local, and strongly nil-clean ring, then $\mathrm{M}_2(R)$ is a GSNC
ring. -/
theorem isGSNC_matrix2_of_twoPrimal_local_stronglyNilClean
    [Ring.IsTwoPrimal R] [IsLocalRing R] [Ring.IsStronglyNilCleanRing R] :
    IsGSNC (Matrix (Fin 2) (Fin 2) R) := by
  classical
  have hmemJ_of_nu : ∀ a : R, ¬ IsUnit a → a ∈ Ring.jacobson R := by
    intro a ha_nu
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro r
    exact TauCeti.isUnit_add_of_isUnit_of_not_isUnit isUnit_one
      (fun hu ↦ ha_nu (isUnit_of_mul_isUnit_right hu))
  have hJ_nil : ∀ x ∈ Ring.jacobson R, IsNilpotent x :=
    (isGSNC_of_isStronglyNilCleanRing (R := R)).jacobson_nil
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' (Ring.jacobson R) (Ring.jacobson R).zero_mem
    (Ring.jacobson R).add_mem (Ring.jacobson R).neg_mem
    (fun {_ _} hy ↦ (Ring.jacobson R).mul_mem_left _ hy)
    (fun {_ _} hx ↦ (Ring.jacobson R).mul_mem_right _ hx)
  have hJas : J.asIdeal = Ring.jacobson R := by
    ext x; simp [J, TwoSidedIdeal.mem_asIdeal]
  have hJ'_nil : ∀ x ∈ J, IsNilpotent x :=
    fun x hx ↦ hJ_nil x (hJas ▸ TwoSidedIdeal.mem_asIdeal.mp hx)
  have hQ_snc : Ring.IsStronglyNilCleanRing (R ⧸ J.asIdeal) :=
    (isStronglyNilCleanRing_iff_quotient_of_nil_ideal J hJ'_nil).mp inferInstance
  have hQ_nontriv : Nontrivial (R ⧸ J.asIdeal) := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have h1J : (1 : R) ∈ Ring.jacobson R := by
      rw [← hJas]
      exact (Ideal.Quotient.eq_zero_iff_mem).mp h10
    have hu0 := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h1J) (-1)
    simp at hu0
  have hQ_cases : ∀ x : R ⧸ J.asIdeal, x = 0 ∨ x = 1 := by
    intro x
    obtain ⟨e, q, he, ⟨k, hk⟩, _, rfl⟩ := hQ_snc.isStronglyNilCleanElement x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective q
    have hq0 : q = 0 := by
      by_contra hq_ne
      have ha_nu : ¬ IsUnit a := by
        intro hu
        have huq : IsUnit q := ha ▸ hu.map (Ideal.Quotient.mk J.asIdeal)
        obtain ⟨u, rfl⟩ := huq
        have huk : IsUnit ((u ^ k : (R ⧸ J.asIdeal)ˣ) : R ⧸ J.asIdeal) := (u ^ k).isUnit
        rw [Units.val_pow_eq_pow_val, hk] at huk
        exact not_isUnit_zero huk
      apply hq_ne
      rw [← ha, Ideal.Quotient.eq_zero_iff_mem, hJas]
      exact hmemJ_of_nu a ha_nu
    rw [hq0, add_zero]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective e
    by_cases hb_unit : IsUnit b
    · right
      have he_unit : IsUnit e := hb ▸ hb_unit.map (Ideal.Quotient.mk J.asIdeal)
      exact (IsIdempotentElem.iff_eq_one_of_isUnit he_unit).mp he
    · left
      rw [← hb, Ideal.Quotient.eq_zero_iff_mem, hJas]
      exact hmemJ_of_nu b hb_unit
  have h2_zero : (2 : R ⧸ J.asIdeal) = 0 := by
    rcases hQ_cases 2 with h0 | h1
    · exact h0
    · exfalso
      have h21 : (1 : R ⧸ J.asIdeal) + 1 = 1 := by rw [one_add_one_eq_two]; exact h1
      have h10 : (1 : R ⧸ J.asIdeal) = 0 := by
        have hsub := congrArg (fun x : R ⧸ J.asIdeal ↦ x - 1) h21
        simp at hsub
      exact one_ne_zero h10
  let φ : ZMod 2 ≃+* (R ⧸ J.asIdeal) :=
    { toFun := fun n ↦ if n = 0 then 0 else 1
      invFun := fun x ↦ if x = 0 then 0 else 1
      left_inv := fun n ↦ by rcases zmod2_cases n with rfl | rfl <;> simp
      right_inv := fun x ↦ by rcases hQ_cases x with rfl | rfl <;> simp
      map_mul' := fun a b ↦ by
        rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp
      map_add' := fun a b ↦ by
        rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
        · simp
        · simp
        · simp
        · have h11_zmod : (1 : ZMod 2) + 1 = 0 := by decide
          rw [h11_zmod]
          simp only [↓reduceIte, one_ne_zero]
          calc (0 : R ⧸ J.asIdeal) = 2 := h2_zero.symm
            _ = 1 + 1 := one_add_one_eq_two.symm }
  have hM2Q : IsGSNC (Matrix (Fin 2) (Fin 2) (R ⧸ J.asIdeal)) :=
    isGSNC_of_ringEquiv (RingEquiv.mapMatrix φ) isGSNC_matrix2_zmod_two
  let π : Matrix (Fin 2) (Fin 2) R →+* Matrix (Fin 2) (Fin 2) (R ⧸ J.asIdeal) :=
    RingHom.mapMatrix (Ideal.Quotient.mk J.asIdeal)
  let I_mat : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) R) :=
    TwoSidedIdeal.mk' { M | π M = 0 } (map_zero π)
      (fun {A B} hA hB ↦ by
        change π (A + B) = 0; change π A = 0 at hA; change π B = 0 at hB
        rw [map_add, hA, hB, add_zero])
      (fun {A} hA ↦ by
        change π (-A) = 0; change π A = 0 at hA
        rw [map_neg, hA, neg_zero])
      (fun {A B} hB ↦ by
        change π (A * B) = 0; change π B = 0 at hB
        rw [map_mul, hB, mul_zero])
      (fun {A B} hA ↦ by
        change π (A * B) = 0; change π A = 0 at hA
        rw [map_mul, hA, zero_mul])
  have hmemI : ∀ M, M ∈ I_mat ↔ π M = 0 := fun M ↦ by
    change M - 0 ∈ { M | π M = 0 } ↔ _; simp
  have hI_nil : ∀ M ∈ I_mat, IsNilpotent M := by
    intro M hM
    have hM0 : π M = 0 := (hmemI M).mp hM
    refine matrix2_nilpotent_entries_of_twoPrimal M fun i j ↦ hJ'_nil (M i j) ?_
    have h0 : π M i j = 0 := congrFun (congrFun hM0 i) j
    exact TwoSidedIdeal.mem_asIdeal.mp ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hπ_surj : Function.Surjective π := by
    intro B
    choose a ha using fun i j ↦ Ideal.Quotient.mk_surjective (B i j)
    exact ⟨Matrix.of a, by ext i j; exact ha i j⟩
  let eQ : (Matrix (Fin 2) (Fin 2) R ⧸ I_mat.asIdeal) ≃+*
      Matrix (Fin 2) (Fin 2) (R ⧸ J.asIdeal) :=
    RingEquiv.ofBijective
      (Ideal.Quotient.lift I_mat.asIdeal π fun M hM ↦
        (hmemI M).mp (TwoSidedIdeal.mem_asIdeal.mp hM))
      ⟨fun x y hxy ↦ by
        obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hsub : π (A - B) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr hxy
        exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr
          (TwoSidedIdeal.mem_asIdeal.mpr ((hmemI (A - B)).mpr hsub))),
      fun B ↦ by
        obtain ⟨A, rfl⟩ := hπ_surj B
        exact ⟨Ideal.Quotient.mk I_mat.asIdeal A, rfl⟩⟩
  exact (isGSNC_iff_quotient_nil_ideal I_mat hI_nil).mpr
    (isGSNC_of_ringEquiv eQ.symm hM2Q)

/-- The matrix ring $\mathrm{M}_2(\mathbb{Z}_{2^k})$ is GSNC for every $k \in \mathbb{N}$. -/
theorem isGSNC_matrix2_zmod_two_pow (k : ℕ) :
    IsGSNC (Matrix (Fin 2) (Fin 2) (ZMod (2 ^ k))) := by
  cases k with
  | zero =>
    intro A hA
    exfalso
    apply hA
    have hsub1 : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
    have h10 : A = 1 := by
      ext i j
      exact Subsingleton.elim (A i j) ((1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 0))) i j)
    rw [h10]
    exact isUnit_one
  | succ m =>
    have : NeZero (2 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
    let red : ZMod (2 ^ (m + 1)) →+* ZMod 2 :=
      ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero m)) (ZMod 2)
    let π : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (m + 1))) →+*
        Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      RingHom.mapMatrix red
    let I_mat : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (m + 1)))) :=
      TwoSidedIdeal.mk' { M | π M = 0 } (map_zero π)
        (fun {A B} hA hB ↦ by
          change π (A + B) = 0; change π A = 0 at hA; change π B = 0 at hB
          rw [map_add, hA, hB, add_zero])
        (fun {A} hA ↦ by
          change π (-A) = 0; change π A = 0 at hA
          rw [map_neg, hA, neg_zero])
        (fun {A B} hB ↦ by
          change π (A * B) = 0; change π B = 0 at hB
          rw [map_mul, hB, mul_zero])
        (fun {A B} hA ↦ by
          change π (A * B) = 0; change π A = 0 at hA
          rw [map_mul, hA, zero_mul])
    have hmemI : ∀ M, M ∈ I_mat ↔ π M = 0 := fun M ↦ by
      change M - 0 ∈ { M | π M = 0 } ↔ _; simp
    have hred_zero : ∀ x : ZMod (2 ^ (m + 1)), red x = 0 → ∃ y : ZMod (2 ^ (m + 1)), x = 2 * y := by
      intro x hx
      have hcast : ((x.val : ZMod 2)) = 0 := by simpa [red] using hx
      have hdvd2 : 2 ∣ x.val := (ZMod.natCast_eq_zero_iff x.val 2).mp hcast
      obtain ⟨q, hq⟩ := hdvd2
      refine ⟨(q : ZMod (2 ^ (m + 1))), ?_⟩
      have hx_nat : ((x.val : ZMod (2 ^ (m + 1)))) = x := ZMod.natCast_zmod_val x
      rw [← hx_nat, hq, Nat.cast_mul, Nat.cast_ofNat]
    have hI_nil : ∀ M ∈ I_mat, IsNilpotent M := by
      intro M hM
      have hM0 : π M = 0 := (hmemI M).mp hM
      have hex : ∀ i j : Fin 2, ∃ y : ZMod (2 ^ (m + 1)), M i j = 2 * y := fun i j ↦
        hred_zero (M i j) (congrFun (congrFun hM0 i) j)
      choose Y hY using hex
      have hM_eq : M = (2 : ZMod (2 ^ (m + 1))) • Matrix.of Y := by
        ext i j
        simp [hY i j, smul_eq_mul]
      refine ⟨m + 1, ?_⟩
      rw [hM_eq, smul_pow]
      have h2p0 : (2 : ZMod (2 ^ (m + 1))) ^ (m + 1) = 0 := by
        norm_cast
        exact ZMod.natCast_self (2 ^ (m + 1))
      rw [h2p0, zero_smul]
    have hπ_surj : Function.Surjective π := by
      intro B
      refine ⟨Matrix.of fun i j ↦ ((B i j).val : ZMod (2 ^ (m + 1))), ?_⟩
      ext i j
      rcases zmod2_cases (B i j) with h0 | h1
      · simp [π, red, h0]
      · simp [π, red, h1]
    let eQ : (Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (m + 1))) ⧸ I_mat.asIdeal) ≃+*
        Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      RingEquiv.ofBijective
        (Ideal.Quotient.lift I_mat.asIdeal π fun M hM ↦
          (hmemI M).mp (TwoSidedIdeal.mem_asIdeal.mp hM))
        ⟨fun x y hxy ↦ by
          obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hsub : π (A - B) = 0 := by
            rw [map_sub]
            exact sub_eq_zero.mpr hxy
          exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr
            (TwoSidedIdeal.mem_asIdeal.mpr ((hmemI (A - B)).mpr hsub))),
        fun B ↦ by
          obtain ⟨A, rfl⟩ := hπ_surj B
          exact ⟨Ideal.Quotient.mk I_mat.asIdeal A, rfl⟩⟩
    exact (isGSNC_iff_quotient_nil_ideal I_mat hI_nil).mpr
      (isGSNC_of_ringEquiv eQ.symm isGSNC_matrix2_zmod_two)

/-- Counterexample showing the local hypothesis is not redundant for $2 \times 2$ GSNC matrix
rings: $\mathbb{Z}_2 \times \mathbb{Z}_2$ is $2$-primal and strongly nil-clean, yet
$\mathrm{M}_2(\mathbb{Z}_2 \times \mathbb{Z}_2)$ is not GSNC. -/
theorem not_isGSNC_matrix2_prod_zmod_two :
    Ring.IsTwoPrimal (ZMod 2 × ZMod 2) ∧
      Ring.IsStronglyNilCleanRing (ZMod 2 × ZMod 2) ∧
      ¬ IsGSNC (Matrix (Fin 2) (Fin 2) (ZMod 2 × ZMod 2)) := by
  refine ⟨inferInstance, inferInstance, fun hM ↦ ?_⟩
  let toM (M : Matrix (Fin 2) (Fin 2) (ZMod 2 × ZMod 2)) (k : Fin 2) :
      Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if k = 0 then (M i j).1 else (M i j).2
  let e : Matrix (Fin 2) (Fin 2) (ZMod 2 × ZMod 2) ≃+*
      (∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    { toFun := toM
      invFun := fun f ↦ Matrix.of fun i j ↦ (f 0 i j, f 1 i j)
      left_inv := fun M ↦ by ext i j <;> simp [toM]
      right_inv := fun f ↦ by ext k i j; fin_cases k <;> simp [toM]
      map_mul' := fun A B ↦ by
        ext k i j
        fin_cases k <;> simp [toM, Matrix.mul_apply, Fin.sum_univ_two]
      map_add' := fun A B ↦ by
        ext k i j
        fin_cases k <;> simp [toM] }
  have hpi : IsGSNC (∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    isGSNC_of_ringEquiv e hM
  exact not_isStronglyNilCleanRing_matrix2 ((isGSNC_pi_iff.mp hpi) 0)

private theorem zmod3_cases (n : ZMod 3) : n = 0 ∨ n = 1 ∨ n = 2 := by
  fin_cases n
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Counterexample showing strong nil-cleanness cannot be weakened to GSNC for $2 \times 2$ GSNC
matrix rings: $\mathbb{Z}_3$ is $2$-primal, GSNC, and local, yet $\mathrm{M}_2(\mathbb{Z}_3)$ is
not GSNC. -/
theorem not_isGSNC_matrix2_zmod_three :
    Ring.IsTwoPrimal (ZMod 3) ∧ IsGSNC (ZMod 3) ∧ IsLocalRing (ZMod 3) ∧
      ¬ IsGSNC (Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  have hloc3 : IsLocalRing (ZMod 3) :=
    { isUnit_or_isUnit_of_add_one := fun {a b} hab ↦ by
        rcases zmod3_cases a with rfl | rfl | rfl <;>
          rcases zmod3_cases b with rfl | rfl | rfl <;>
          revert hab <;> decide }
  refine ⟨inferInstance, ?_, hloc3, fun hM ↦ ?_⟩
  · intro a ha
    obtain ⟨e, ⟨he, hnil⟩, _⟩ := isGUNC_zmod_three a ha
    exact ⟨e, a - e, he, hnil, Commute.all e (a - e), (add_sub_cancel e a).symm⟩
  · let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of fun | 0, 0 => 2 | _, _ => 0
    have hA_nu : ¬ IsUnit A := by
      rintro ⟨u, hu⟩
      have h11 := congrFun (congrFun u.val_inv 1) 1
      rw [hu, Matrix.mul_apply, Fin.sum_univ_two] at h11
      simp [A] at h11
    obtain ⟨k, hk⟩ := isGSNC_iff_sub_sq_isNilpotent.mp hM A hA_nu
    have hB : A - A ^ 2 =
        (Matrix.of fun | 0, 0 => (1 : ZMod 3) | _, _ => 0 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
      rw [sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [A, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two];
         decide)
    have hBk : ∀ m : ℕ, ((A - A ^ 2) ^ m) 0 0 = 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]
        have h00 : (A - A ^ 2) 0 0 = 1 := by rw [hB]; simp
        have h10 : (A - A ^ 2) 1 0 = 0 := by rw [hB]; simp
        rw [h00, h10, mul_zero, add_zero, mul_one]
    have h00 := congrFun (congrFun hk 0) 0
    rw [hBk k, Matrix.zero_apply] at h00
    exact one_ne_zero h00

/-- If $\mathrm{M}_2(R)$ is a GSNC ring, then $R$ is strongly nil-clean. -/
theorem IsGSNC.of_matrix2 (hM : IsGSNC (Matrix (Fin 2) (Fin 2) R)) :
    Ring.IsStronglyNilCleanRing R := by
  by_cases hnt : Nontrivial R
  · refine ⟨fun a ↦ ?_⟩
    rw [isStronglyNilCleanElem_iff_sub_sq_isNilpotent]
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun | 0, 0 => a | _, _ => 0
    have hA_nu : ¬ IsUnit A := by
      rintro ⟨u, hu⟩
      have h11 := congrFun (congrFun u.val_inv 1) 1
      rw [hu, Matrix.mul_apply, Fin.sum_univ_two] at h11
      simp [A] at h11
    obtain ⟨k, hk⟩ := isGSNC_iff_sub_sq_isNilpotent.mp hM A hA_nu
    have hB : A - A ^ 2 =
        (Matrix.of fun | 0, 0 => a - a ^ 2 | _, _ => 0 : Matrix (Fin 2) (Fin 2) R) := by
      rw [sq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two, sq]
    have hBk : ∀ m : ℕ, ((A - A ^ 2) ^ m) 0 0 = (a - a ^ 2) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]
        have h00 : (A - A ^ 2) 0 0 = a - a ^ 2 := by rw [hB]; simp
        have h10 : (A - A ^ 2) 1 0 = 0 := by rw [hB]; simp
        rw [h00, h10, mul_zero, add_zero, ← pow_succ]
    refine ⟨k, ?_⟩
    have h00 := congrFun (congrFun hk 0) 0
    rw [hBk k, Matrix.zero_apply] at h00
    exact h00
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact inferInstance

/-- If $R$ is a local ring with nil Jacobson radical $J(R)$, then $R$ is GSNC. -/
theorem isGSNC_of_isLocalRing_of_jacobson_nil (hloc : IsLocalRing R)
    (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x) : IsGSNC R := by
  have : IsLocalRing R := hloc
  intro a ha
  obtain ⟨e, ⟨he, hnil⟩, _⟩ := isGUNC_of_isLocalRing_of_jacobson_nil hloc hJ a ha
  rcases he.eq_zero_or_eq_one_of_isLocalRing with rfl | rfl
  · exact ⟨0, a, IsIdempotentElem.zero, by simpa using hnil, Commute.zero_left a,
      (zero_add a).symm⟩
  · exact ⟨1, a - 1, IsIdempotentElem.one, hnil, Commute.one_left (a - 1),
      (add_sub_cancel 1 a).symm⟩

end SectionFourPartOne

end Papers.arxiv_2404_10651
