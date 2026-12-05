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

public import Papers.arxiv_2404_10651.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Generalized Uniquely Nil-Clean (GUNC) Rings: Basic Properties and Examples

This module formalizes the implication arrows and foundational properties in the first part of
Section 2 (through Corollary 2.7), together with the GUNC-to-GSNC implication from Section 4, of
Peter Danchev, Omid Hasanzadeh, Arash Javan, and Ahmad Moussavi, *Rings whose Non-Invertible
Elements are Strongly Nil-Clean* (`arXiv:2404.10651v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_10651.IsGUC.isIdempotentCentral`,
  `Papers.arxiv_2404_10651.IsGUC.isStronglyCleanRing`: generalized uniquely clean rings have
  central idempotents and are strongly clean.
- `Papers.arxiv_2404_10651.isGUNC_zmod_three`,
  `Papers.arxiv_2404_10651.not_isUniquelyNilCleanRing_zmod_three`,
  `Papers.arxiv_2404_10651.isUniquelyCleanRing_powerSeries_zmod_four`,
  `Papers.arxiv_2404_10651.not_isUniquelyNilCleanRing_powerSeries_zmod_four`,
  `Papers.arxiv_2404_10651.isGUC_zmod_five`,
  `Papers.arxiv_2404_10651.not_isUniquelyCleanRing_zmod_five`,
  `Papers.arxiv_2404_10651.not_isGUC_matrix_two`,
  `Papers.arxiv_2404_10651.isStronglyCleanRing_and_not_isGUC_matrix2_trivSqZeroExt_zmod2`,
  `Papers.arxiv_2404_10651.exa2_2_iv_counterexample_localization_at_two`: separation witnesses
  between UNC, GUNC, UC, GUC, and strongly clean rings.
- `Papers.arxiv_2404_10651.isUniquelyNilCleanElem_iff_one_sub`: invariance of uniquely
  nil-clean elements under $a \mapsto 1 - a$.
- `Papers.arxiv_2404_10651.IsGUNC.isIdempotentCentral`,
  `Papers.arxiv_2404_10651.IsGUNC.isGSNC`: every GUNC ring has central idempotents and is GSNC.
- `Papers.arxiv_2404_10651.isGUNC_of_pi`,
  `Papers.arxiv_2404_10651.not_isGUNC_prod_zmod_three`,
  `Papers.arxiv_2404_10651.isGUNC_pi_iff`,
  `Papers.arxiv_2404_10651.pro2_6_counterexample_unique`: behavior of GUNC under direct
  products.
- `Papers.arxiv_2404_10651.peirceCornerProdEquiv`,
  `Papers.arxiv_2404_10651.IsGUNC.isGUNC_corner`: Peirce corner decomposition $R \cong eRe
  \times (1 - e)R(1 - e)$ in abelian rings and hereditariness of GUNC to corners.

## Source correspondence

- Section 2, diagram after Definition 2.1: `IsGUC.isIdempotentCentral`,
  `IsGUC.isStronglyCleanRing` (`GUC → Strongly clean`).
- Section 2, Example 2.2:
  - (i) `isGUNC_zmod_three`, `not_isUniquelyNilCleanRing_zmod_three`.
  - (ii) `isUniquelyCleanRing_powerSeries_zmod_four`,
    `not_isUniquelyNilCleanRing_powerSeries_zmod_four`.
  - (iii) `isGUC_zmod_five`, `not_isUniquelyCleanRing_zmod_five`.
  - (iv) `isStronglyCleanRing_and_not_isGUC_matrix2_trivSqZeroExt_zmod2`,
    `exa2_2_iv_counterexample_localization_at_two`, `not_isGUC_matrix_two`.
- Section 2, Lemma 2.3: `isUniquelyNilCleanElem_iff_one_sub`.
- Section 2, Lemma 2.4: `IsGUNC.isIdempotentCentral`.
- Section 2, Lemma 2.5 and remark (`main.tex:319`): `isGUNC_of_pi`,
  `not_isGUNC_prod_zmod_three`.
- Section 2, Proposition 2.6: `isGUNC_pi_iff`,
  `pro2_6_counterexample_unique`.
- Section 2, Corollary 2.7 (`\label{cor2.7}`, first part): `IsGUNC.isGUNC_corner`.
- Section 4, diagram after Definition 4.1: `IsGUNC.isGSNC` (`GUNC → GSNC`).

## Formalization notes

- Example 2.2(iv) (`\label{exa2.2}`, `main.tex:280–284`) writes $a \in \mathbb{Z}_2$,
  $b \in \mathbb{Z}_{(2)}[x]$ inside the $2 \times 2$ upper-triangular trivial-extension display;
  $\mathbb{Z}_{(2)}[x]$ is not a $\mathbb{Z}_2$-module, and for the localization trivial extension
  $R' = \mathbb{Z}_{(2)} \ltimes \mathbb{Z}_{(2)}[x]$, $\mathrm{M}_2(R')$ is not strongly clean
  (`exa2_2_iv_counterexample_localization_at_two`). Over $\mathbb{Z}_2 \ltimes \mathbb{Z}_2[x]$,
  $\mathrm{M}_2(\mathbb{Z}_2 \ltimes \mathbb{Z}_2[x])$ is strongly clean and not GUC
  (`isStronglyCleanRing_and_not_isGUC_matrix2_trivSqZeroExt_zmod2`).
- Proposition 2.6 (`\label{pro2.6}`, `main.tex:323–325`) requires at least two factors
  (`[Nontrivial ι]`); for a single factor (`n = 1`), $\mathbb{Z}_3$ is GUNC without being UNC
  (`pro2_6_counterexample_unique`). See `Papers/arxiv_2404_10651/README.md`.
-/

public section

namespace Papers.arxiv_2404_10651

open PaperLib

universe u v

/-! ### Helper for units in dependent products -/

section PiUnits

private theorem pi_isUnit_iff {ι : Type v} {R : ι → Type u} [∀ i, Monoid (R i)]
    (f : ∀ i, R i) : IsUnit f ↔ ∀ i, IsUnit (f i) := by
  constructor
  · rintro ⟨u, rfl⟩ i
    exact ⟨⟨u.val i, u.inv i, congrFun u.val_inv i, congrFun u.inv_val i⟩, rfl⟩
  · intro h
    choose u hu using h
    refine ⟨⟨fun i ↦ u i, fun i ↦ (u i).inv, funext fun i ↦ (u i).val_inv,
      funext fun i ↦ (u i).inv_val⟩, funext hu⟩

end PiUnits

/-! ### Diagram implications and separation examples -/

section DiagramAndExamples

/-- Every generalized uniquely clean ring is abelian (`Ring.IsIdempotentCentral`). -/
theorem IsGUC.isIdempotentCentral {R : Type u} [Ring R] (hR : IsGUC R) :
    Ring.IsIdempotentCentral R := by
  refine isIdempotentCentral_of_forall_mem_subring_center fun e he ↦ ?_
  by_cases he1 : e = 1
  · rw [he1]
    exact Subring.one_mem _
  · have hnu : ¬ IsUnit e := by
      intro hu
      have h1e : 1 - e = 0 := hu.mul_right_eq_zero.mp he.mul_one_sub_self
      exact he1 (sub_eq_zero.mp h1e).symm
    obtain ⟨w, _, huniq⟩ := hR e hnu
    have hu_base : IsUnit (e - (1 - e)) := by
      refine ⟨⟨e - (1 - e), e - (1 - e), ?_, ?_⟩, rfl⟩ <;>
      · calc (e - (1 - e)) * (e - (1 - e)) = 4 * (e * e) - 4 * e + 1 := by noncomm_ring
          _ = 1 := by rw [he.eq]; noncomm_ring
    have hf_base : 1 - e = w := huniq (1 - e) ⟨he.one_sub, hu_base⟩
    rw [Subring.mem_center_iff]
    intro x
    let z1 := e * x * (1 - e)
    have hz1_sq : z1 * z1 = 0 := by
      calc z1 * z1 = e * x * ((1 - e) * e) * x * (1 - e) := by dsimp [z1]; noncomm_ring
        _ = 0 := by rw [he.one_sub_mul_self]; noncomm_ring
    have h1 : IsIdempotentElem (1 - e - z1) := by
      rw [IsIdempotentElem]
      have h1ez1 : (1 - e) * z1 = 0 := by
        calc (1 - e) * z1 = ((1 - e) * e) * x * (1 - e) := by dsimp [z1]; noncomm_ring
          _ = 0 := by rw [he.one_sub_mul_self]; noncomm_ring
      have hz11e : z1 * (1 - e) = z1 := by
        calc z1 * (1 - e) = e * x * ((1 - e) * (1 - e)) := by dsimp [z1]; noncomm_ring
          _ = z1 := by rw [he.one_sub.eq]
      calc (1 - e - z1) * (1 - e - z1)
          = (1 - e) * (1 - e) - (1 - e) * z1 - z1 * (1 - e) + z1 * z1 := by noncomm_ring
        _ = 1 - e - z1 := by rw [he.one_sub.eq, h1ez1, hz11e, hz1_sq]; noncomm_ring
    have hu1 : IsUnit (e - (1 - e - z1)) := by
      have heq_diff : e - (1 - e - z1) = (2 * e - 1) + z1 := by noncomm_ring
      rw [heq_diff]
      have hsq2 : (2 * e - 1) * (2 * e - 1) = 1 := by
        calc (2 * e - 1) * (2 * e - 1) = 4 * (e * e) - 4 * e + 1 := by noncomm_ring
          _ = 1 := by rw [he.eq]; noncomm_ring
      have h2z : (2 * e - 1) * z1 = z1 := by
        calc (2 * e - 1) * z1
            = (e * e) * x * (1 - e) + (e * e) * x * (1 - e) - z1 := by dsimp [z1]; noncomm_ring
          _ = z1 := by rw [he.eq]; dsimp [z1]; noncomm_ring
      have hz2 : z1 * (2 * e - 1) = -z1 := by
        calc z1 * (2 * e - 1)
            = e * x * ((1 - e) * e) + e * x * ((1 - e) * e) - z1 := by dsimp [z1]; noncomm_ring
          _ = -z1 := by rw [he.one_sub_mul_self]; noncomm_ring
      refine ⟨⟨(2 * e - 1) + z1, (2 * e - 1) + z1, ?_, ?_⟩, rfl⟩ <;>
      · calc ((2 * e - 1) + z1) * ((2 * e - 1) + z1)
            = (2 * e - 1) * (2 * e - 1) + (2 * e - 1) * z1 +
              z1 * (2 * e - 1) + z1 * z1 := by noncomm_ring
          _ = 1 + z1 + -z1 + 0 := by rw [hsq2, h2z, hz2, hz1_sq]
          _ = 1 := by abel
    have heq1 : 1 - e - z1 = 1 - e := (huniq _ ⟨h1, hu1⟩).trans hf_base.symm
    have hright : z1 = 0 := by
      have hsub := congrArg (fun u ↦ (1 - e) - u) heq1
      simpa using hsub
    let z2 := (1 - e) * x * e
    have hz2_sq : z2 * z2 = 0 := by
      calc z2 * z2 = (1 - e) * x * (e * (1 - e)) * x * e := by dsimp [z2]; noncomm_ring
        _ = 0 := by rw [he.mul_one_sub_self]; noncomm_ring
    have h2 : IsIdempotentElem (1 - e - z2) := by
      rw [IsIdempotentElem]
      have hz21e : z2 * (1 - e) = 0 := by
        calc z2 * (1 - e) = (1 - e) * x * (e * (1 - e)) := by dsimp [z2]; noncomm_ring
          _ = 0 := by rw [he.mul_one_sub_self]; noncomm_ring
      have h1ez2 : (1 - e) * z2 = z2 := by
        calc (1 - e) * z2 = ((1 - e) * (1 - e)) * x * e := by dsimp [z2]; noncomm_ring
          _ = z2 := by rw [he.one_sub.eq]
      calc (1 - e - z2) * (1 - e - z2)
          = (1 - e) * (1 - e) - (1 - e) * z2 - z2 * (1 - e) + z2 * z2 := by noncomm_ring
        _ = 1 - e - z2 := by rw [he.one_sub.eq, h1ez2, hz21e, hz2_sq]; noncomm_ring
    have hu2 : IsUnit (e - (1 - e - z2)) := by
      have heq_diff : e - (1 - e - z2) = (2 * e - 1) + z2 := by noncomm_ring
      rw [heq_diff]
      have hsq2 : (2 * e - 1) * (2 * e - 1) = 1 := by
        calc (2 * e - 1) * (2 * e - 1) = 4 * (e * e) - 4 * e + 1 := by noncomm_ring
          _ = 1 := by rw [he.eq]; noncomm_ring
      have h2z : (2 * e - 1) * z2 = -z2 := by
        calc (2 * e - 1) * z2
            = (e * (1 - e)) * x * e + (e * (1 - e)) * x * e - z2 := by dsimp [z2]; noncomm_ring
          _ = -z2 := by rw [he.mul_one_sub_self]; noncomm_ring
      have hz2 : z2 * (2 * e - 1) = z2 := by
        calc z2 * (2 * e - 1)
            = (1 - e) * x * (e * e) + (1 - e) * x * (e * e) - z2 := by dsimp [z2]; noncomm_ring
          _ = z2 := by rw [he.eq]; dsimp [z2]; noncomm_ring
      refine ⟨⟨(2 * e - 1) + z2, (2 * e - 1) + z2, ?_, ?_⟩, rfl⟩ <;>
      · calc ((2 * e - 1) + z2) * ((2 * e - 1) + z2)
            = (2 * e - 1) * (2 * e - 1) + (2 * e - 1) * z2 +
              z2 * (2 * e - 1) + z2 * z2 := by noncomm_ring
          _ = 1 + -z2 + z2 + 0 := by rw [hsq2, h2z, hz2, hz2_sq]
          _ = 1 := by abel
    have heq2 : 1 - e - z2 = 1 - e := (huniq _ ⟨h2, hu2⟩).trans hf_base.symm
    have hleft : z2 = 0 := by
      have hsub := congrArg (fun u ↦ (1 - e) - u) heq2
      simpa using hsub
    calc x * e = e * x * e + z2 := by dsimp [z2]; noncomm_ring
      _ = e * x * e := by rw [hleft, add_zero]
      _ = e * x - z1 := by dsimp [z1]; noncomm_ring
      _ = e * x := by rw [hright, sub_zero]

/-- Every generalized uniquely clean ring is strongly clean (`Ring.IsStronglyCleanRing`). -/
theorem IsGUC.isStronglyCleanRing {R : Type u} [Ring R] (hR : IsGUC R) :
    Ring.IsStronglyCleanRing R := by
  have hab : Ring.IsIdempotentCentral R := hR.isIdempotentCentral
  refine ⟨fun a ↦ ?_⟩
  by_cases ha : IsUnit a
  · exact Ring.isStronglyCleanElem_of_isUnit ha
  · obtain ⟨e, ⟨he, hu⟩, _⟩ := hR a ha
    have hcomm_e : Commute e a := hab.commute_of_isIdempotentElem he a
    have hcomm_u : Commute e (a - e) := hcomm_e.sub_right (Commute.refl e)
    exact ⟨e, a - e, he, hu, hcomm_u, (add_sub_cancel e a).symm⟩

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private theorem zmod3_idem_cases (x : ZMod 3) (hx : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
  rw [IsIdempotentElem] at hx
  revert x hx
  decide

private theorem zmod5_idem_cases (x : ZMod 5) (hx : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
  rw [IsIdempotentElem] at hx
  revert x hx
  decide

private theorem zmod4_idem_cases (x : ZMod 4) (hx : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
  rw [IsIdempotentElem] at hx
  revert x hx
  decide

private theorem zmod4_all_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x
  decide

private theorem zmod4_unit_one_sub_two (c : ZMod 4) (hc : IsIdempotentElem c) :
    IsUnit (1 - 2 * c) := by
  rcases zmod4_idem_cases c hc with rfl | rfl
  · norm_num
  · exact ⟨⟨3, 3, rfl, rfl⟩, by decide⟩

/-- The ring $\mathbb{Z}_3$ is generalized uniquely nil-clean. -/
theorem isGUNC_zmod_three : IsGUNC (ZMod 3) := by
  have hall : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  intro a ha
  rcases hall a with rfl | rfl | rfl
  · refine ⟨0, ⟨IsIdempotentElem.zero, ⟨1, by simp⟩⟩, ?_⟩
    rintro f ⟨hf, hfnil⟩
    rcases zmod3_idem_cases f hf with rfl | rfl
    · rfl
    · exfalso
      obtain ⟨k, hk⟩ := hfnil
      have hu : IsUnit ((0 : ZMod 3) - 1) := ⟨⟨2, 2, rfl, rfl⟩, rfl⟩
      exact not_isUnit_zero (hk ▸ hu.pow k)
  · exfalso; exact ha isUnit_one
  · exfalso; exact ha ⟨⟨2, 2, rfl, rfl⟩, rfl⟩

/-- The ring $\mathbb{Z}_3$ is not uniquely nil-clean. -/
theorem not_isUniquelyNilCleanRing_zmod_three : ¬ Ring.IsUniquelyNilCleanRing (ZMod 3) := by
  intro h
  obtain ⟨e, ⟨he, hnil⟩, _⟩ := h.isUniquelyNilCleanElement 2
  rcases zmod3_idem_cases e he with rfl | rfl
  · obtain ⟨k, hk⟩ := hnil
    have hu : IsUnit ((2 : ZMod 3) - 0) := ⟨⟨2, 2, rfl, rfl⟩, rfl⟩
    exact not_isUnit_zero (hk ▸ hu.pow k)
  · obtain ⟨k, hk⟩ := hnil
    have hu : IsUnit ((2 : ZMod 3) - 1) := isUnit_one
    exact not_isUnit_zero (hk ▸ hu.pow k)

/-- The ring $\mathbb{Z}_5$ is generalized uniquely clean. -/
theorem isGUC_zmod_five : IsGUC (ZMod 5) := by
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  have hall : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  intro a ha
  rcases hall a with rfl | rfl | rfl | rfl | rfl
  · refine ⟨1, ⟨IsIdempotentElem.one, ⟨⟨-1, -1, rfl, rfl⟩, rfl⟩⟩, ?_⟩
    rintro f ⟨hf, hfu⟩
    rcases zmod5_idem_cases f hf with rfl | rfl
    · exfalso
      rw [sub_zero] at hfu
      exact not_isUnit_zero hfu
    · rfl
  · exfalso; exact ha isUnit_one
  · exfalso; exact ha ⟨⟨2, 3, rfl, rfl⟩, rfl⟩
  · exfalso; exact ha ⟨⟨3, 2, rfl, rfl⟩, rfl⟩
  · exfalso; exact ha ⟨⟨4, 4, rfl, rfl⟩, rfl⟩

/-- The ring $\mathbb{Z}_5$ is not uniquely clean. -/
theorem not_isUniquelyCleanRing_zmod_five : ¬ Ring.IsUniquelyCleanRing (ZMod 5) := by
  intro h
  obtain ⟨_, _, huniq⟩ := h.isUniquelyCleanElem 2
  have h0 : IsIdempotentElem (0 : ZMod 5) ∧ IsUnit ((2 : ZMod 5) - 0) :=
    ⟨IsIdempotentElem.zero, ⟨⟨2, 3, rfl, rfl⟩, rfl⟩⟩
  have h1 : IsIdempotentElem (1 : ZMod 5) ∧ IsUnit ((2 : ZMod 5) - 1) :=
    ⟨IsIdempotentElem.one, by norm_num⟩
  have heq : (0 : ZMod 5) = 1 := (huniq 0 h0).trans (huniq 1 h1).symm
  revert heq; decide

private theorem powerSeries_idempotent_eq_zero_or_one {S : Type*} [CommRing S]
    (hS : ∀ c : S, IsIdempotentElem c → c = 0 ∨ c = 1)
    (hunit : ∀ c : S, IsIdempotentElem c → IsUnit (1 - 2 * c))
    (e : PowerSeries S) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  classical
  have hc0 : IsIdempotentElem (PowerSeries.constantCoeff e) := by
    rw [IsIdempotentElem, ← map_mul, he.eq]
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n e =
      PowerSeries.coeff n (if PowerSeries.constantCoeff e = 0 then 0 else 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | n
      · rw [PowerSeries.coeff_zero_eq_constantCoeff]
        rcases hS _ hc0 with h0 | h1
        · simp [h0]
        · simp [h1]
      · have heq := congrArg (PowerSeries.coeff (n + 1)) he.eq
        rw [PowerSeries.coeff_mul] at heq
        have hsplit : ∑ p ∈ Finset.antidiagonal (n + 1),
            PowerSeries.coeff p.1 e * PowerSeries.coeff p.2 e =
            PowerSeries.coeff 0 e * PowerSeries.coeff (n + 1) e +
            PowerSeries.coeff (n + 1) e * PowerSeries.coeff 0 e := by
          rcases n with _ | n
          · simp [Finset.Nat.sum_antidiagonal_succ]
          · rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
            dsimp only
            have hmid : ∑ p ∈ Finset.antidiagonal n,
                PowerSeries.coeff (p.1 + 1) e * PowerSeries.coeff (p.2 + 1) e = 0 := by
              refine Finset.sum_eq_zero fun p hp ↦ ?_
              have hp_eq := Finset.mem_antidiagonal.mp hp
              rw [ih (p.1 + 1) (by omega), ih (p.2 + 1) (by omega)]
              split_ifs <;> simp
            rw [hmid]
            ring
        rw [hsplit, PowerSeries.coeff_zero_eq_constantCoeff] at heq
        have hc_eq : PowerSeries.coeff (n + 1) e *
            (1 - 2 * PowerSeries.constantCoeff e) = 0 := by
          linear_combination -heq
        have hzero : PowerSeries.coeff (n + 1) e = 0 :=
          (hunit _ hc0).mul_left_eq_zero.mp hc_eq
        rw [hzero]
        split_ifs <;> simp
  by_cases hc : PowerSeries.constantCoeff e = 0
  · left; ext n; simpa [hc] using hcoeff n
  · right; ext n; simpa [hc] using hcoeff n

/-- The formal power series ring $\mathbb{Z}_4[[X]]$ is uniquely clean. -/
theorem isUniquelyCleanRing_powerSeries_zmod_four :
    Ring.IsUniquelyCleanRing (PowerSeries (ZMod 4)) := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have hidem : ∀ e : PowerSeries (ZMod 4), IsIdempotentElem e → e = 0 ∨ e = 1 :=
    powerSeries_idempotent_eq_zero_or_one zmod4_idem_cases zmod4_unit_one_sub_two
  refine ⟨fun f ↦ ?_⟩
  rcases zmod4_all_cases (PowerSeries.constantCoeff f) with hc | hc | hc | hc
  · refine ⟨1, ⟨IsIdempotentElem.one, ?_⟩, ?_⟩
    · rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hc]
      exact ⟨⟨3, 3, rfl, rfl⟩, by decide⟩
    · rintro e ⟨he, hu⟩
      rcases hidem e he with rfl | rfl
      · exfalso; rw [PowerSeries.isUnit_iff_constantCoeff, sub_zero, hc] at hu; revert hu; decide
      · rfl
  · refine ⟨0, ⟨IsIdempotentElem.zero, ?_⟩, ?_⟩
    · rw [PowerSeries.isUnit_iff_constantCoeff, sub_zero, hc]; exact isUnit_one
    · rintro e ⟨he, hu⟩
      rcases hidem e he with rfl | rfl
      · rfl
      · exfalso
        rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hc, sub_self] at hu
        exact not_isUnit_zero hu
  · refine ⟨1, ⟨IsIdempotentElem.one, ?_⟩, ?_⟩
    · rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hc]; exact isUnit_one
    · rintro e ⟨he, hu⟩
      rcases hidem e he with rfl | rfl
      · exfalso; rw [PowerSeries.isUnit_iff_constantCoeff, sub_zero, hc] at hu; revert hu; decide
      · rfl
  · refine ⟨0, ⟨IsIdempotentElem.zero, ?_⟩, ?_⟩
    · rw [PowerSeries.isUnit_iff_constantCoeff, sub_zero, hc]
      exact ⟨⟨3, 3, rfl, rfl⟩, by decide⟩
    · rintro e ⟨he, hu⟩
      rcases hidem e he with rfl | rfl
      · rfl
      · exfalso
        rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hc] at hu
        revert hu; decide

/-- The formal power series ring $\mathbb{Z}_4[[X]]$ is not uniquely nil-clean. -/
theorem not_isUniquelyNilCleanRing_powerSeries_zmod_four :
    ¬ Ring.IsUniquelyNilCleanRing (PowerSeries (ZMod 4)) := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have hidem : ∀ e : PowerSeries (ZMod 4), IsIdempotentElem e → e = 0 ∨ e = 1 :=
    powerSeries_idempotent_eq_zero_or_one zmod4_idem_cases zmod4_unit_one_sub_two
  intro h
  obtain ⟨e, ⟨he, hnil⟩, _⟩ := h.isUniquelyNilCleanElement (2 + PowerSeries.X)
  rcases hidem e he with rfl | rfl
  · rw [sub_zero] at hnil
    obtain ⟨k, hk⟩ := hnil
    have hcoeff := congrArg (PowerSeries.coeff k) hk
    rw [map_zero] at hcoeff
    have hbinom : PowerSeries.coeff k ((2 + PowerSeries.X : PowerSeries (ZMod 4)) ^ k) = 1 := by
      rw [add_pow, map_sum, Finset.sum_eq_single 0]
      · simp
      · intro b hb hb0
        rw [Finset.mem_range] at hb
        have hterm : (2 : PowerSeries (ZMod 4)) ^ b * PowerSeries.X ^ (k - b) *
            (Nat.choose k b : PowerSeries (ZMod 4)) =
            PowerSeries.C ((2 : ZMod 4) ^ b * (Nat.choose k b : ZMod 4)) *
              PowerSeries.X ^ (k - b) := by
          have h2c : (2 : PowerSeries (ZMod 4)) ^ b = PowerSeries.C ((2 : ZMod 4) ^ b) := by
            rw [map_pow]; rfl
          have hnc : (Nat.choose k b : PowerSeries (ZMod 4)) =
              PowerSeries.C (Nat.choose k b : ZMod 4) := by
            rw [map_natCast]
          rw [h2c, hnc, map_mul]
          ring
        rw [hterm, PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr]
        intro hcontra; omega
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    rw [hbinom] at hcoeff
    revert hcoeff; decide
  · have hu : IsUnit ((2 + PowerSeries.X : PowerSeries (ZMod 4)) - 1) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp only [map_sub, map_add, PowerSeries.constantCoeff_X, add_zero, map_ofNat, map_one]
      norm_num
    obtain ⟨k, hk⟩ := hnil
    exact not_isUnit_zero (hk ▸ hu.pow k)

/-- Any $2 \times 2$ matrix ring over a nontrivial ring is not generalized uniquely clean. -/
theorem not_isGUC_matrix_two {S : Type u} [Ring S] [Nontrivial S] :
    ¬ IsGUC (Matrix (Fin 2) (Fin 2) S) := by
  intro h
  have hab : Ring.IsIdempotentCentral (Matrix (Fin 2) (Fin 2) S) := h.isIdempotentCentral
  let e : Matrix (Fin 2) (Fin 2) S := Matrix.single 0 0 1
  have he : IsIdempotentElem e := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply]
  have hcomm := (hab.commute_of_isIdempotentElem he (Matrix.single 0 1 1)).symm.eq
  have h01 := congrFun (congrFun hcomm 0) 1
  simp [e, Matrix.mul_apply] at h01

private theorem mul_eq_zero_of_fstHom_mapMatrix_eq_zero {R₀ M₀ : Type*} [CommRing R₀]
    [AddCommGroup M₀] [Module R₀ M₀] [Module R₀ᵐᵒᵖ M₀] [IsCentralScalar R₀ M₀]
    {X Y : Matrix (Fin 2) (Fin 2) (TrivSqZeroExt R₀ M₀)}
    (hX : (TrivSqZeroExt.fstHom R₀ R₀ M₀).toRingHom.mapMatrix X = 0)
    (hY : (TrivSqZeroExt.fstHom R₀ R₀ M₀).toRingHom.mapMatrix Y = 0) :
    X * Y = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hx_inr : X i k = TrivSqZeroExt.inr (X i k).snd :=
    TrivSqZeroExt.ext (by simpa using congrFun (congrFun hX i) k) rfl
  have hy_inr : Y k j = TrivSqZeroExt.inr (Y k j).snd :=
    TrivSqZeroExt.ext (by simpa using congrFun (congrFun hY k) j) rfl
  rw [hx_inr, hy_inr, TrivSqZeroExt.inr_mul_inr]

private theorem matrix2_cayley_hamilton_eq {S : Type*} [CommRing S]
    (B : Matrix (Fin 2) (Fin 2) S) :
    B ^ 2 = (B 0 0 + B 1 1) • B - B.det • (1 : Matrix (Fin 2) (Fin 2) S) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- For the trivial square-zero extension $R = \mathbb{Z}_2 \ltimes \mathbb{Z}_2[X]$, the $2 \times
2$ matrix ring $\mathrm{M}_2(R)$ is strongly clean yet not generalized uniquely clean. -/
theorem isStronglyCleanRing_and_not_isGUC_matrix2_trivSqZeroExt_zmod2 :
    Ring.IsStronglyCleanRing
      (Matrix (Fin 2) (Fin 2) (TrivSqZeroExt (ZMod 2) (Polynomial (ZMod 2)))) ∧
    ¬ IsGUC (Matrix (Fin 2) (Fin 2) (TrivSqZeroExt (ZMod 2) (Polynomial (ZMod 2)))) := by
  let T := TrivSqZeroExt (ZMod 2) (Polynomial (ZMod 2))
  have hnt_zmod2 : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  have hnt_T : Nontrivial T :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg TrivSqZeroExt.fst h)⟩⟩
  refine ⟨⟨fun (A : Matrix (Fin 2) (Fin 2) T) ↦ ?_⟩, not_isGUC_matrix_two⟩
  let π : Matrix (Fin 2) (Fin 2) T →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (Polynomial (ZMod 2))).toRingHom.mapMatrix
  let ι : Matrix (Fin 2) (Fin 2) (ZMod 2) →+* Matrix (Fin 2) (Fin 2) T :=
    (TrivSqZeroExt.inlHom (ZMod 2) (Polynomial (ZMod 2))).mapMatrix
  have hπι : ∀ Z : Matrix (Fin 2) (Fin 2) (ZMod 2), π (ι Z) = Z := fun _ ↦ by ext i j; rfl
  rcases zmod2_cases (π A).det with hdet0 | hdet1
  · rcases zmod2_cases ((π A) 0 0 + (π A) 1 1) with htr0 | htr1
    · have hB2 : (π A) ^ 2 = 0 := by
        rw [matrix2_cayley_hamilton_eq (π A), htr0, hdet0, zero_smul, zero_smul, sub_zero]
      have hπA2 : π (A ^ 2) = 0 := by rw [map_pow, hB2]
      have hA4 : A ^ 4 = 0 := by
        calc A ^ 4 = A ^ 2 * A ^ 2 := by noncomm_ring
          _ = 0 := mul_eq_zero_of_fstHom_mapMatrix_eq_zero hπA2 hπA2
      exact IsNilpotent.isStronglyCleanElem ⟨4, hA4⟩
    · have hB_idem : π A - (π A) ^ 2 = 0 := by
        rw [matrix2_cayley_hamilton_eq (π A), htr1, hdet0, one_smul, zero_smul, sub_zero, sub_self]
      have hπA_sub : π (A - A ^ 2) = 0 := by rw [map_sub, map_pow, hB_idem]
      have hnil_sub : IsNilpotent (A - A ^ 2) :=
        ⟨2, sq (A - A ^ 2) ▸ mul_eq_zero_of_fstHom_mapMatrix_eq_zero hπA_sub hπA_sub⟩
      exact isStronglyCleanElem_of_isStronglyNilCleanElement
        (isStronglyNilCleanElem_iff_sub_sq_isNilpotent.mpr hnil_sub)
  · obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (π A)).mpr (hdet1 ▸ isUnit_one)
    let C₀ : Matrix (Fin 2) (Fin 2) T := ι (↑u⁻¹)
    have hπ1 : π (A * C₀ - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hπι, ← hu, Units.mul_inv, sub_self]
    have hπ2 : π (C₀ * A - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hπι, ← hu, Units.inv_mul, sub_self]
    have hu_right : IsUnit (A * C₀) := by
      have hnil1 : IsNilpotent (A * C₀ - 1) :=
        ⟨2, sq (A * C₀ - 1) ▸ mul_eq_zero_of_fstHom_mapMatrix_eq_zero hπ1 hπ1⟩
      exact (add_sub_cancel 1 (A * C₀)) ▸ isUnit_one_add_of_isNilpotent hnil1
    have hu_left : IsUnit (C₀ * A) := by
      have hnil2 : IsNilpotent (C₀ * A - 1) :=
        ⟨2, sq (C₀ * A - 1) ▸ mul_eq_zero_of_fstHom_mapMatrix_eq_zero hπ2 hπ2⟩
      exact (add_sub_cancel 1 (C₀ * A)) ▸ isUnit_one_add_of_isNilpotent hnil2
    obtain ⟨vR, hvR⟩ := hu_right
    obtain ⟨vL, hvL⟩ := hu_left
    let rInv : Matrix (Fin 2) (Fin 2) T := C₀ * (↑vR⁻¹ : Matrix (Fin 2) (Fin 2) T)
    let lInv : Matrix (Fin 2) (Fin 2) T := (↑vL⁻¹ : Matrix (Fin 2) (Fin 2) T) * C₀
    have hAR : A * rInv = 1 := by rw [← mul_assoc, ← hvR, Units.mul_inv]
    have hLA : lInv * A = 1 := by rw [mul_assoc, ← hvL, Units.inv_mul]
    have hinv_eq : lInv = rInv := by
      calc lInv = lInv * (A * rInv) := by rw [hAR, mul_one]
        _ = (lInv * A) * rInv := by simp only [mul_assoc]
        _ = rInv := by rw [hLA, one_mul]
    exact Ring.isStronglyCleanElem_of_isUnit ⟨⟨A, rInv, hAR, hinv_eq ▸ hLA⟩, rfl⟩

/-- The prime ideal $(2) \subset \mathbb{Z}$. -/
def exa2_2PrimeIdeal : Ideal ℤ := Ideal.span {(2 : ℤ)}

theorem exa2_2PrimeIdeal_def : exa2_2PrimeIdeal = Ideal.span {(2 : ℤ)} := by rfl

/-- Primality of the ideal $(2) \subset \mathbb{Z}$. -/
instance instIsPrimeExa2_2PrimeIdeal : exa2_2PrimeIdeal.IsPrime :=
  (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two

private theorem not_isStronglyCleanRing_matrix2_loc_at_two :
    ¬ Ring.IsStronglyCleanRing
      (Matrix (Fin 2) (Fin 2) (Localization.AtPrime exa2_2PrimeIdeal)) := by
  let L := Localization.AtPrime exa2_2PrimeIdeal
  have hinj : Function.Injective (algebraMap ℤ L) :=
    IsLocalization.injective L exa2_2PrimeIdeal.primeCompl_le_nonZeroDivisors
  have : IsDomain L :=
    IsLocalization.isDomain_of_le_nonZeroDivisors L exa2_2PrimeIdeal.primeCompl_le_nonZeroDivisors
  intro hSC
  let M : Matrix (Fin 2) (Fin 2) L :=
    Matrix.of fun | 0, 0 => 0 | 0, 1 => -2 | 1, 0 => 1 | 1, 1 => 1
  obtain ⟨E, U, hE, hU, hcomm, hsum⟩ := hSC.isStronglyCleanElem M
  have hEM : E * M = M * E := by
    rw [hsum, mul_add, add_mul, hE.eq, hcomm.eq]
  let a : L := E 0 0
  let b : L := E 0 1
  let c : L := E 1 0
  let d : L := E 1 1
  have hb : b = -2 * c := by
    have h := congrFun (congrFun hEM 0) 0
    simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at h
    linear_combination h
  have hd : d = a + c := by
    have h := congrFun (congrFun hEM 1) 0
    simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at h
    linear_combination h
  have hE10 : c * (2 * a + c - 1) = 0 := by
    have h := congrFun (congrFun hE.eq 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    change c * a + d * c = c at h
    rw [hd] at h
    linear_combination h
  have hE00 : a ^ 2 - 2 * c ^ 2 - a = 0 := by
    have h := congrFun (congrFun hE.eq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    change a * a + b * c = a at h
    rw [hb] at h
    linear_combination h
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hE10 with hc | hlin
    · exact hc
    · exfalso
      have hc_eq : c = 1 - 2 * a := by linear_combination hlin
      rw [hc_eq] at hE00
      have hquad : (14 * a - 7) ^ 2 + 7 = 0 := by
        linear_combination -28 * hE00
      obtain ⟨⟨n, s⟩, hns⟩ := IsLocalization.surj exa2_2PrimeIdeal.primeCompl a
      have hquad_mul :
          ((14 * a - 7) ^ 2 + 7) * (algebraMap ℤ L (s : ℤ)) ^ 2 = 0 := by
        rw [hquad, zero_mul]
      have hmap_eq :
          algebraMap ℤ L ((14 * n - 7 * (s : ℤ)) ^ 2 + 7 * (s : ℤ) ^ 2) = 0 := by
        simp only [map_add, map_pow, map_sub, map_mul, map_ofNat]
        calc (14 * algebraMap ℤ L n - 7 * algebraMap ℤ L (s : ℤ)) ^ 2 +
              7 * algebraMap ℤ L (s : ℤ) ^ 2
            = (14 * (a * algebraMap ℤ L (s : ℤ)) - 7 * algebraMap ℤ L (s : ℤ)) ^ 2 +
                7 * algebraMap ℤ L (s : ℤ) ^ 2 := by rw [hns]
          _ = ((14 * a - 7) ^ 2 + 7) * (algebraMap ℤ L (s : ℤ)) ^ 2 := by ring
          _ = 0 := hquad_mul
      have hint_eq : (14 * n - 7 * (s : ℤ)) ^ 2 + 7 * (s : ℤ) ^ 2 = 0 :=
        hinj (hmap_eq.trans (map_zero _).symm)
      have hs0 : (s : ℤ) ≠ 0 := by
        intro hs_zero
        exact s.2 (hs_zero ▸ exa2_2PrimeIdeal.zero_mem)
      have hpos : 0 < (14 * n - 7 * (s : ℤ)) ^ 2 + 7 * (s : ℤ) ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos (by decide : (0 : ℤ) < 7) (sq_pos_of_ne_zero hs0))
      exact ne_of_gt hpos hint_eq
  have hb0 : b = 0 := by rw [hb, hc0, mul_zero]
  have hd_a : d = a := by rw [hd, hc0, add_zero]
  have ha_idem : a ^ 2 - a = 0 := by
    rw [hc0] at hE00
    linear_combination hE00
  have hU_eq : U = M - E := eq_sub_of_add_eq' hsum.symm
  have hdetU : U.det = algebraMap ℤ L 2 := by
    rw [hU_eq, Matrix.det_fin_two]
    simp only [M, Matrix.sub_apply, Matrix.of_apply]
    change (0 - a) * (1 - d) - (-2 - b) * (1 - c) = algebraMap ℤ L 2
    rw [hb0, hc0, hd_a, map_ofNat]
    linear_combination ha_idem
  have hu2 : IsUnit (algebraMap ℤ L 2) :=
    hdetU ▸ (Matrix.isUnit_iff_isUnit_det U).mp hU
  have h2_mem : (2 : ℤ) ∈ exa2_2PrimeIdeal.primeCompl :=
    (IsLocalization.AtPrime.isUnit_to_map_iff L exa2_2PrimeIdeal (2 : ℤ)).mp hu2
  exact h2_mem (Ideal.mem_span_singleton_self (2 : ℤ))

/-- For the localization $\mathbb{Z}_{(2)}$ at $(2) \subset \mathbb{Z}$ and the trivial square-zero
extension $R' = \mathbb{Z}_{(2)} \ltimes \mathbb{Z}_{(2)}[X]$, the $2 \times 2$ matrix ring
$\mathrm{M}_2(R')$ is neither strongly clean nor generalized uniquely clean. -/
theorem exa2_2_iv_counterexample_localization_at_two :
    ¬ Ring.IsStronglyCleanRing
      (Matrix (Fin 2) (Fin 2)
        (TrivSqZeroExt (Localization.AtPrime exa2_2PrimeIdeal)
          (Polynomial (Localization.AtPrime exa2_2PrimeIdeal)))) ∧
    ¬ IsGUC
      (Matrix (Fin 2) (Fin 2)
        (TrivSqZeroExt (Localization.AtPrime exa2_2PrimeIdeal)
          (Polynomial (Localization.AtPrime exa2_2PrimeIdeal)))) := by
  let L := Localization.AtPrime exa2_2PrimeIdeal
  let R' := TrivSqZeroExt L (Polynomial L)
  refine ⟨fun hSC ↦ ?_, not_isGUC_matrix_two⟩
  let φ : Matrix (Fin 2) (Fin 2) R' →+* Matrix (Fin 2) (Fin 2) L :=
    (TrivSqZeroExt.fstHom L L (Polynomial L)).toRingHom.mapMatrix
  have hφ_surj : Function.Surjective φ := fun Y ↦
    ⟨(TrivSqZeroExt.inlHom L (Polynomial L)).mapMatrix Y, by ext i j; rfl⟩
  exact not_isStronglyCleanRing_matrix2_loc_at_two
    (@Ring.IsStronglyCleanRing.of_surjective _ _ _ _ hSC φ hφ_surj)

end DiagramAndExamples

/-! ### Core structural properties of GUNC rings -/

section CoreSectionTwo

variable {R : Type u} [Ring R]

/-- An element $a \in R$ is uniquely nil-clean if and only if $1 - a$ is uniquely nil-clean. -/
theorem isUniquelyNilCleanElem_iff_one_sub (a : R) :
    Ring.IsUniquelyNilCleanElement a ↔ Ring.IsUniquelyNilCleanElement (1 - a) := by
  have hstep :
      ∀ x : R, Ring.IsUniquelyNilCleanElement x → Ring.IsUniquelyNilCleanElement (1 - x) := by
    rintro x ⟨e, ⟨he, hnil⟩, huniq⟩
    refine ⟨1 - e, ⟨he.one_sub, ?_⟩, ?_⟩
    · have heq : 1 - x - (1 - e) = -(x - e) := by noncomm_ring
      rw [heq]
      obtain ⟨k, hk⟩ := hnil
      exact ⟨k, by rw [neg_pow, hk, mul_zero]⟩
    · rintro f ⟨hf, hfnil⟩
      have heq : x - (1 - f) = -(1 - x - f) := by noncomm_ring
      have hfnil' : IsNilpotent (x - (1 - f)) := by
        rw [heq]
        obtain ⟨k, hk⟩ := hfnil
        exact ⟨k, by rw [neg_pow, hk, mul_zero]⟩
      have h1f : 1 - f = e := huniq (1 - f) ⟨hf.one_sub, hfnil'⟩
      calc f = 1 - (1 - f) := (sub_sub_cancel 1 f).symm
        _ = 1 - e := by rw [h1f]
  exact ⟨hstep a, fun h ↦ sub_sub_cancel 1 a ▸ hstep (1 - a) h⟩

/-- Every generalized uniquely nil-clean ring is abelian (`Ring.IsIdempotentCentral`). -/
theorem IsGUNC.isIdempotentCentral (hR : IsGUNC R) : Ring.IsIdempotentCentral R := by
  refine isIdempotentCentral_of_forall_mem_subring_center fun e he ↦ ?_
  by_cases he1 : e = 1
  · rw [he1]
    exact Subring.one_mem _
  · have hnu : ¬ IsUnit e := by
      intro hu
      have h1e : 1 - e = 0 := hu.mul_right_eq_zero.mp he.mul_one_sub_self
      exact he1 (sub_eq_zero.mp h1e).symm
    exact he.isUniquelyNilCleanElement_iff_mem_center.mp (hR e hnu)

/-- Every generalized uniquely nil-clean ring is generalized strongly nil-clean. -/
theorem IsGUNC.isGSNC (hR : IsGUNC R) : IsGSNC R := by
  have hab : Ring.IsIdempotentCentral R := hR.isIdempotentCentral
  intro a ha
  obtain ⟨e, ⟨he, hnil⟩, _⟩ := hR a ha
  exact ⟨e, a - e, he, hnil, hab.commute_of_isIdempotentElem he (a - e), (add_sub_cancel e a).symm⟩

/-- If an indexed direct product $\prod_{i \in \iota} R_i$ is GUNC, then every factor $R_i$ is
GUNC. -/
theorem isGUNC_of_pi {ι : Type v} {R : ι → Type u} [∀ i, Ring (R i)]
    (h : IsGUNC (∀ i, R i)) (i : ι) : IsGUNC (R i) := by
  classical
  intro a ha
  let x : ∀ j, R j := Function.update 1 i a
  have hx_nu : ¬ IsUnit x := by
    intro hu
    have hxi : IsUnit (x i) := (pi_isUnit_iff x).mp hu i
    have hxi' : IsUnit a := by simpa [x] using hxi
    exact ha hxi'
  obtain ⟨e, ⟨he, hnil⟩, huniq⟩ := h x hx_nu
  have hei : IsIdempotentElem (e i) := congrFun he.eq i
  have hnili : IsNilpotent (a - e i) := by
    obtain ⟨k, hk⟩ := hnil
    refine ⟨k, ?_⟩
    have hki := congrFun hk i
    simpa [x] using hki
  refine ⟨e i, ⟨hei, hnili⟩, ?_⟩
  intro f ⟨hf, hfnil⟩
  let ef : ∀ j, R j := Function.update e i f
  have hef : IsIdempotentElem ef := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [ef, hf.eq]
    · have hej : e j * e j = e j := congrFun he.eq j
      simp [ef, hj, hej]
  have hefnil : IsNilpotent (x - ef) := by
    obtain ⟨k1, hk1⟩ := hnil
    obtain ⟨k2, hk2⟩ := hfnil
    refine ⟨max k1 k2, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.pow_apply, Pi.sub_apply, Pi.zero_apply, x, ef, Function.update_self]
      rw [← Nat.add_sub_of_le (le_max_right k1 k2), pow_add, hk2, zero_mul]
    · have hk1j := congrFun hk1 j
      simp only [Pi.pow_apply, Pi.sub_apply, Pi.zero_apply, x, ef,
        Function.update_of_ne hj] at hk1j ⊢
      rw [← Nat.add_sub_of_le (le_max_left k1 k2), pow_add, hk1j, zero_mul]
  have heq := huniq ef ⟨hef, hefnil⟩
  have heqi := congrFun heq i
  simpa [ef] using heqi

/-- Although $\mathbb{Z}_3$ is GUNC, the direct product $\mathbb{Z}_3 \times \mathbb{Z}_3$ is not
GUNC. -/
theorem not_isGUNC_prod_zmod_three : ¬ IsGUNC (ZMod 3 × ZMod 3) := by
  intro h
  have hnu : ¬ IsUnit ((2, 0) : ZMod 3 × ZMod 3) := by
    rintro ⟨u, hu⟩
    have h0 : (↑u : ZMod 3 × ZMod 3).2 = 0 := congrArg Prod.snd hu
    have h1 : ((↑u : ZMod 3 × ZMod 3) * (↑u⁻¹ : ZMod 3 × ZMod 3)).2 = 1 :=
      congrArg Prod.snd u.val_inv
    rw [Prod.snd_mul, h0, zero_mul] at h1
    revert h1; decide
  obtain ⟨e, ⟨he, hnil⟩, _⟩ := h (2, 0) hnu
  rcases e with ⟨e1, e2⟩
  have he1 : IsIdempotentElem e1 := congrArg Prod.fst he.eq
  rcases zmod3_idem_cases e1 he1 with rfl | rfl
  · obtain ⟨k, hk⟩ := hnil
    have hk1 : ((2 : ZMod 3) - 0) ^ k = 0 := congrArg Prod.fst hk
    have hu : IsUnit ((2 : ZMod 3) - 0) := ⟨⟨2, 2, rfl, rfl⟩, rfl⟩
    exact not_isUnit_zero (hk1 ▸ hu.pow k)
  · obtain ⟨k, hk⟩ := hnil
    have hk1 : ((2 : ZMod 3) - 1) ^ k = 0 := congrArg Prod.fst hk
    have hu : IsUnit ((2 : ZMod 3) - 1) := isUnit_one
    exact not_isUnit_zero (hk1 ▸ hu.pow k)

/-- Over a finite index type with at least two elements (`[Finite ι] [Nontrivial ι]`) and nonzero
rings (`[∀ i, Nontrivial (R i)]`), the direct product $\prod_{i \in \iota} R_i$ is GUNC if and only
if every factor $R_i$ is uniquely nil-clean. -/
theorem isGUNC_pi_iff {ι : Type v} [Finite ι] [Nontrivial ι] {R : ι → Type u}
    [∀ i, Ring (R i)] [∀ i, Nontrivial (R i)] :
    IsGUNC (∀ i, R i) ↔ ∀ i, Ring.IsUniquelyNilCleanRing (R i) := by
  classical
  cases nonempty_fintype ι
  constructor
  · intro h i
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨j, hji⟩ := exists_ne i
    let x : ∀ k, R k := Function.update 0 i a
    have hx_nu : ¬ IsUnit x := by
      intro hu
      have hxj : IsUnit (x j) := (pi_isUnit_iff x).mp hu j
      simp only [x, Function.update_of_ne hji, Pi.zero_apply] at hxj
      exact not_isUnit_zero hxj
    obtain ⟨e, ⟨he, hnil⟩, huniq⟩ := h x hx_nu
    have hei : IsIdempotentElem (e i) := congrFun he.eq i
    have hnili : IsNilpotent (a - e i) := by
      obtain ⟨k, hk⟩ := hnil
      refine ⟨k, ?_⟩
      have hki := congrFun hk i
      simpa [x] using hki
    refine ⟨e i, ⟨hei, hnili⟩, ?_⟩
    intro f ⟨hf, hfnil⟩
    let ef : ∀ k, R k := Function.update e i f
    have hef : IsIdempotentElem ef := by
      ext k
      by_cases hk : k = i
      · subst hk; simp [ef, hf.eq]
      · have hek : e k * e k = e k := congrFun he.eq k
        simp [ef, hk, hek]
    have hefnil : IsNilpotent (x - ef) := by
      obtain ⟨k1, hk1⟩ := hnil
      obtain ⟨k2, hk2⟩ := hfnil
      refine ⟨max k1 k2, ?_⟩
      ext k
      by_cases hk : k = i
      · subst hk
        simp only [Pi.pow_apply, Pi.sub_apply, Pi.zero_apply, x, ef, Function.update_self]
        rw [← Nat.add_sub_of_le (le_max_right k1 k2), pow_add, hk2, zero_mul]
      · have hk1k := congrFun hk1 k
        simp only [Pi.pow_apply, Pi.sub_apply, Pi.zero_apply, x, ef,
          Function.update_of_ne hk] at hk1k ⊢
        rw [← Nat.add_sub_of_le (le_max_left k1 k2), pow_add, hk1k, zero_mul]
    have heqi := congrFun (huniq ef ⟨hef, hefnil⟩) i
    simpa [ef] using heqi
  · intro h x _
    choose e he huniq using fun i ↦ (h i).isUniquelyNilCleanElement (x i)
    choose k hk using fun i ↦ (he i).2
    refine ⟨e, ⟨?_, ⟨Finset.univ.sup k, ?_⟩⟩, ?_⟩
    · ext i; exact (he i).1.eq
    · ext i
      simp only [Pi.pow_apply, Pi.sub_apply, Pi.zero_apply]
      have hle : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
      rw [← Nat.add_sub_of_le hle, pow_add, hk i, zero_mul]
    · intro f ⟨hf, hfnil⟩
      ext i
      obtain ⟨m, hm⟩ := hfnil
      exact huniq i (f i) ⟨congrFun hf.eq i, ⟨m, congrFun hm i⟩⟩

/-- Over a one-element index type (`[Unique ι]`), the indexed product $\prod_{i \in \iota}
\mathbb{Z}_3$ is GUNC even though $\mathbb{Z}_3$ is not uniquely nil-clean. -/
theorem pro2_6_counterexample_unique {ι : Type v} [Unique ι] :
    IsGUNC (∀ _ : ι, ZMod 3) ∧ ¬ ∀ _ : ι, Ring.IsUniquelyNilCleanRing (ZMod 3) := by
  refine ⟨?_, fun h ↦ not_isUniquelyNilCleanRing_zmod_three (h default)⟩
  intro x hx
  have hx0 : ¬ IsUnit (x default) := by
    intro hu
    apply hx
    rw [pi_isUnit_iff]
    intro i
    rw [Unique.eq_default i]
    exact hu
  obtain ⟨e0, ⟨he0, hn0⟩, hun0⟩ := isGUNC_zmod_three (x default) hx0
  refine ⟨fun _ ↦ e0, ⟨?_, ?_⟩, ?_⟩
  · ext i; exact he0.eq
  · obtain ⟨k, hk⟩ := hn0
    refine ⟨k, ?_⟩
    ext i
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.zero_apply]
    rw [Unique.eq_default i]
    exact hk
  · intro f ⟨hf, hfn⟩
    ext i
    rw [Unique.eq_default i]
    obtain ⟨k, hk⟩ := hfn
    exact hun0 (f default) ⟨congrFun hf.eq default, ⟨k, congrFun hk default⟩⟩

/-- Peirce corner decomposition $R \simeq_{+\ast} eRe \times (1 - e)R(1 - e)$ induced by an
idempotent $e \in R$ in an abelian (`Ring.IsIdempotentCentral`) ring. -/
def peirceCornerProdEquiv [Ring.IsIdempotentCentral R] {e : R} (he : IsIdempotentElem e) :
    R ≃+* he.Corner × he.one_sub.Corner where
  toFun r := (he.compress r, he.one_sub.compress r)
  invFun p := p.1.val + p.2.val
  left_inv r := by
    have hcomm : e * r = r * e :=
      (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he r).eq
    dsimp only
    rw [he.val_compress, he.one_sub.val_compress]
    calc e * r * e + (1 - e) * r * (1 - e)
        = (e * r) * e + r - r * e - e * r + (e * r) * e := by noncomm_ring
      _ = r * (e * e) + r - r * e - r * e + r * (e * e) := by rw [hcomm]; simp only [mul_assoc]
      _ = r := by rw [he.eq]; noncomm_ring
  right_inv p := by
    rcases p with ⟨x, y⟩
    have hy0 : he.compress y.1 = 0 := Subtype.ext <| by
      rw [he.val_compress, IsIdempotentElem.Corner.val_zero, ← he.one_sub.mul_corner_val y,
        ← mul_assoc, he.mul_one_sub_self, zero_mul, zero_mul]
    have hx0 : he.one_sub.compress x.1 = 0 := Subtype.ext <| by
      rw [he.one_sub.val_compress, IsIdempotentElem.Corner.val_zero, ← he.mul_corner_val x,
        ← mul_assoc, he.one_sub_mul_self, zero_mul, zero_mul]
    exact Prod.ext
      (by dsimp only; rw [he.compress_add, he.compress_val, hy0, add_zero])
      (by dsimp only; rw [he.one_sub.compress_add, hx0, he.one_sub.compress_val, zero_add])
  map_mul' a b := by
    have hmul : ∀ {f : R} (hf : IsIdempotentElem f),
        hf.compress (a * b) = hf.compress a * hf.compress b := fun {f} hf ↦ Subtype.ext <| by
      have hc : f * a = a * f := (Ring.IsIdempotentCentral.commute_of_isIdempotentElem hf a).eq
      rw [hf.val_compress, IsIdempotentElem.Corner.val_mul, hf.val_compress, hf.val_compress]
      calc f * (a * b) * f = (f * a) * b * f := by simp only [mul_assoc]
        _ = (a * f) * b * f := by rw [hc]
        _ = a * (f * f * f) * b * f := by rw [hf.eq, hf.eq]
        _ = (a * f) * f * (f * b * f) := by simp only [mul_assoc]
        _ = (f * a) * f * (f * b * f) := by rw [← hc]
        _ = (f * a * f) * (f * b * f) := by simp only [mul_assoc]
    exact Prod.ext (hmul he) (hmul he.one_sub)
  map_add' a b := Prod.ext (he.compress_add a b) (he.one_sub.compress_add a b)

@[simp]
theorem peirceCornerProdEquiv_apply [Ring.IsIdempotentCentral R] {e : R} (he : IsIdempotentElem e)
    (r : R) :
    peirceCornerProdEquiv he r = (he.compress r, he.one_sub.compress r) := by
  rfl

@[simp]
theorem peirceCornerProdEquiv_symm_apply [Ring.IsIdempotentCentral R] {e : R}
    (he : IsIdempotentElem e) (p : he.Corner × he.one_sub.Corner) :
    (peirceCornerProdEquiv he).symm p = p.1.val + p.2.val := by
  rfl

/-- If $R$ is GUNC and $e^2 = e \in R$, then the corner ring $eRe$ is GUNC. -/
theorem IsGUNC.isGUNC_corner (hR : IsGUNC R) {e : R} (he : IsIdempotentElem e) :
    IsGUNC he.Corner := by
  have hab : Ring.IsIdempotentCentral R := hR.isIdempotentCentral
  let φ : R ≃+* he.Corner × he.one_sub.Corner := peirceCornerProdEquiv he
  have hprod : IsGUNC (he.Corner × he.one_sub.Corner) := by
    intro p hp
    have hnu : ¬ IsUnit (φ.symm p) := fun hu ↦ hp (by
      have := hu.map φ.toRingHom
      simpa using this)
    obtain ⟨f, ⟨hf, hnil⟩, huniq⟩ := hR (φ.symm p) hnu
    refine ⟨φ f, ⟨?_, ?_⟩, ?_⟩
    · rw [IsIdempotentElem, ← map_mul, hf.eq]
    · obtain ⟨k, hk⟩ := hnil
      refine ⟨k, ?_⟩
      have hp_eq : p = φ (φ.symm p) := (φ.apply_symm_apply p).symm
      rw [hp_eq, ← map_sub, ← map_pow, hk, map_zero]
    · intro g ⟨hg, hgnil⟩
      have hfg : φ.symm g = f := huniq (φ.symm g) ⟨by
        rw [IsIdempotentElem, ← map_mul, hg.eq], by
        obtain ⟨k, hk⟩ := hgnil
        refine ⟨k, ?_⟩
        rw [← map_sub, ← map_pow, hk, map_zero]⟩
      simpa using congrArg φ hfg
  intro a ha
  have hp_nu : ¬ IsUnit ((a, (1 : he.one_sub.Corner)) : he.Corner × he.one_sub.Corner) := by
    rintro ⟨u, hu⟩
    refine ha ⟨⟨u.val.1, u.inv.1, congrArg Prod.fst u.val_inv, congrArg Prod.fst u.inv_val⟩, ?_⟩
    exact congrArg Prod.fst hu
  obtain ⟨⟨e1, e2⟩, ⟨he12, hnil12⟩, huniq12⟩ := hprod (a, 1) hp_nu
  have he1 : IsIdempotentElem e1 := congrArg Prod.fst he12.eq
  have hn1 : IsNilpotent (a - e1) := by
    obtain ⟨k, hk⟩ := hnil12
    exact ⟨k, congrArg Prod.fst hk⟩
  refine ⟨e1, ⟨he1, hn1⟩, ?_⟩
  intro f ⟨hf, hfn⟩
  have he2 : e2 * e2 = e2 := congrArg Prod.snd he12.eq
  have hfeq := huniq12 (f, e2) ⟨Prod.ext hf.eq he2, by
    obtain ⟨k1, hk1⟩ := hfn
    obtain ⟨k2, hk2⟩ := hnil12
    have hk2' : ((1 : he.one_sub.Corner) - e2) ^ k2 = 0 := congrArg Prod.snd hk2
    refine ⟨max k1 k2, Prod.ext ?_ ?_⟩
    · change (a - f) ^ max k1 k2 = 0
      rw [← Nat.add_sub_of_le (le_max_left k1 k2), pow_add, hk1, zero_mul]
    · change ((1 : he.one_sub.Corner) - e2) ^ max k1 k2 = 0
      rw [← Nat.add_sub_of_le (le_max_right k1 k2), pow_add, hk2', zero_mul]⟩
  exact congrArg Prod.fst hfeq

end CoreSectionTwo

end Papers.arxiv_2404_10651
