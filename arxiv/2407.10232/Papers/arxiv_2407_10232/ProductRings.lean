module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings Whose Non-Invertible Elements are Weakly Nil-Clean",
   arXiv:2407.10232 (v1), https://arxiv.org/abs/2407.10232v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Artinian.StronglyPiRegular
public import PaperLib.RingTheory.LocalRing.Semilocal.Semipotent
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2407_10232.Defs

import PaperLib.RingTheory.Jacobson.Quotient
import PaperLib.RingTheory.Nilpotent.UpperTriangular
import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Idempotents.Corner.Jacobson
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Direct Products, Triangular Matrix Rings, and UU/WUU Characterizations of GWNC Rings

Formalization under standard Lean axioms of the direct-product, upper-triangular matrix, and
unit-structure characterizations of generalized weakly nil-clean (`IsGWNCRing`) rings:

1. **Direct products and concrete examples**: product criterion for weakly nil-clean rings
   (`isWeaklyNilCleanRing_prod_iff` and its unconditional `[Nontrivial]`-free sufficient forms
   `isWeaklyNilCleanRing_prod_of_isNilCleanRing_left` / `_right`), GWNC binary and arbitrary
   products (`isWeaklyNilCleanRing_of_isGWNCRing_prod`, `isGWNCRing_of_isGWNCRing_pi`,
   `isGWNCRing_pi_iff`), separation witnesses (`ZMod 3 × ZMod 3`, `ZMod 6`, `ZMod 6 × ZMod 6`),
   and the finite-index vs infinite-index behavior of products of isomorphic rings
   (`isGWNCRing_pi_iso_tfae`, `isNilCleanRing_of_isGWNCRing_pi_iso`, `isGWNCRing_fin_pi_tfae`, and
   the infinite-index counterexample `UnboundedNilCleanRing`).
2. **Upper triangular matrix rings**: quotient-by-nil reduction of `Matrix.upperTriangularSubring`
   to its diagonal product (`isWeaklyNilCleanRing_upperTriangular_iff`,
   `isGWNCRing_upperTriangular_iff`), the nil-clean equivalence
   (`isNilCleanRing_upperTriangular_tfae`), and `2 × 2` separation witnesses over `ZMod 3` and
   `ZMod 6`.
3. **UU, WUU, semipotent, and strongly $\pi$-regular rings**: strongly nil-clean collapse of
   semipotent UU rings (`isStronglyNilCleanRing_of_isUURing_of_isSemipotentRing`), equivalence of
   `Ring.IsStronglyNilCleanRing` with `IsGWNCRing ∧ IsUURing`
   (`isStronglyNilCleanRing_iff_isGWNCRing_and_isUURing`), the 9-way `List.TFAE` over UU rings
   (`isUURing_equivalences_tfae`), and the equivalence of `IsStronglyWeaklyNilCleanRing` with
   `IsWUURing ∧ IsGWNCRing` (`isStronglyWeaklyNilCleanRing_iff_isWUURing_and_isGWNCRing`).

## Main declarations

* `isWeaklyNilCleanRing_prod_of_isNilCleanRing_left`,
  `isWeaklyNilCleanRing_prod_of_isNilCleanRing_right`, `isWeaklyNilCleanRing_prod_iff`
* `isWeaklyNilCleanRing_of_isGWNCRing_prod`, `isGWNCRing_of_isGWNCRing_pi`,
  `isGWNCRing_pi_iff`, `isGWNCRing_pi_fin_iff`
* `isGWNCRing_zmod_three_prod`, `isWeaklyNilCleanRing_zmod_six`, `not_isGWNCRing_zmod_six_prod`
* `isNilCleanRing_of_isGWNCRing_pi_iso`, `isGWNCRing_pi_iso_tfae`, `UnboundedNilCleanRing`,
  `nontrivial_unboundedNilCleanRing`, `isNilCleanRing_unboundedNilCleanRing`,
  `not_isGWNCRing_nat_pi_unboundedNilCleanRing`, `exists_nilCleanRing_not_isGWNCRing_infinite_pi`,
  `isGWNCRing_fin_pi_tfae`
* `isNilCleanRing_upperTriangular_tfae`, `isGWNCRing_upperTriangular_two_zmod_three`,
  `not_isGWNCRing_upperTriangular_two_zmod_six`
* `isNilpotent_of_mem_jacobson_of_isUURing`, `two_mem_jacobson_of_isUURing`,
  `isStronglyNilCleanRing_of_isUURing_of_isSemipotentRing`,
  `isStronglyNilCleanRing_iff_isGWNCRing_and_isUURing`, `isUURing_equivalences_tfae`,
  `isStronglyWeaklyNilCleanRing_iff_isWUURing_and_isGWNCRing`

## Source correspondence

In `main.tex` (`arXiv:2407.10232v1`):

* `\label{proposition 2.19}`: `isWeaklyNilCleanRing_of_isGWNCRing_prod` (with the tacit nonzero
  factor assumption made explicit via `[Nontrivial]`).
* `\label{proposition 2.20}`: `isGWNCRing_of_isGWNCRing_pi`.
* `\label{proposition 2.21}`: `isGWNCRing_pi_iff`, `isGWNCRing_pi_fin_iff` (with `[Nontrivial]`).
* `\label{example 2.22}`: `isGWNCRing_zmod_three_prod`,
  `isGWNCRing_zmod_three_prod_and_not_isNilCleanRing`, `isWeaklyNilCleanRing_zmod_six`,
  `not_isGWNCRing_zmod_six_prod`, `isWeaklyNilCleanRing_zmod_six_and_not_isGWNCRing_prod`.
* `\label{corollary 2.23}`: `isNilCleanRing_of_isGWNCRing_pi_iso`, `isGWNCRing_pi_iso_tfae`
  (repaired with `[Finite ι]`).
* `\label{corollary 2.24}`: `isGWNCRing_fin_pi_tfae`.
* `\label{proposition 2.25}`: `isNilCleanRing_upperTriangular_tfae`.
* `\label{example 2.26}`: `isGWNCRing_upperTriangular_two_zmod_three`,
  `isGWNCRing_upperTriangular_two_zmod_three_and_not_isNilCleanRing`,
  `not_isGWNCRing_upperTriangular_two_zmod_six`.
* `\label{lemma 2.28}`: `isStronglyWeaklyNilCleanRing_iff_isWUURing_and_isGWNCRing`.
* `\label{lemma 2.29}`: `isStronglyNilCleanRing_iff_isGWNCRing_and_isUURing`.
* `\label{corollary 2.30}`: `isUURing_equivalences_tfae`.

## Formalization Notes

* In `\label{corollary 2.23}` of `arXiv:2407.10232v1`, the index set $I$ with $|I| \ge 3$ is not
  restricted to be finite. While the downward implication ($\prod_{i \in I} R_i$ GWNC implies $R$
  is nil-clean) holds for arbitrary $I$ with $|I| \ge 3$ (`isNilCleanRing_of_isGWNCRing_pi_iso`),
  the converse ($R$ nil-clean implies $\prod_{i \in I} R_i$ is GWNC) fails for infinite $I$ when
  nilpotent elements of $R$ have unbounded nilpotency indices. Over $I = \mathbb{N}$,
  `UnboundedNilCleanRing` ($\mathbb{Z}_2[X_0, X_1, \dots] / \langle X_k^{k+2} : k \in
  \mathbb{N} \rangle$) is a nontrivial commutative nil-clean ring
  (`nontrivial_unboundedNilCleanRing`, `isNilCleanRing_unboundedNilCleanRing`), yet
  `ℕ → UnboundedNilCleanRing` is not GWNC (`not_isGWNCRing_nat_pi_unboundedNilCleanRing`,
  `exists_nilCleanRing_not_isGWNCRing_infinite_pi`). Restricting to `[Finite ι]` with
  `3 ≤ Nat.card ι` restores the full equivalence (`isGWNCRing_pi_iso_tfae`).
-/

@[expose] public section

namespace Papers.arxiv_2407_10232

open PaperLib

/-! ### Direct Products and Concrete Witnesses -/

section DirectProducts

private theorem isNilpotent_prod_pair {R S : Type*} [Ring R] [Ring S] {a : R} {b : S}
    (ha : IsNilpotent a) (hb : IsNilpotent b) : IsNilpotent (a, b) := by
  obtain ⟨k₁, hk₁⟩ := ha
  obtain ⟨k₂, hk₂⟩ := hb
  refine ⟨max k₁ k₂, Prod.ext ?_ ?_⟩
  · exact pow_eq_zero_of_le (le_max_left k₁ k₂) hk₁
  · exact pow_eq_zero_of_le (le_max_right k₁ k₂) hk₂

/-- If `R` is nil-clean and `S` is weakly nil-clean, then `R × S` is weakly nil-clean. -/
theorem isWeaklyNilCleanRing_prod_of_isNilCleanRing_left {R S : Type*} [Ring R] [Ring S]
    [Ring.IsNilCleanRing R] [IsWeaklyNilCleanRing S] : IsWeaklyNilCleanRing (R × S) where
  isWeaklyNilCleanElem x := by
    obtain ⟨e₂, he₂, hsub | hadd⟩ := IsWeaklyNilCleanRing.isWeaklyNilCleanElem x.2
    · obtain ⟨e₁, n₁, he₁, hn₁, hx₁⟩ := Ring.IsNilCleanRing.isNilCleanElement x.1
      refine ⟨(e₁, e₂), Prod.ext he₁.eq he₂.eq, Or.inl ?_⟩
      exact isNilpotent_prod_pair ((sub_eq_of_eq_add' hx₁).symm ▸ hn₁) hsub
    · obtain ⟨e₁, n₁, he₁, hn₁, hnegx₁⟩ := Ring.IsNilCleanRing.isNilCleanElement (-x.1)
      refine ⟨(e₁, e₂), Prod.ext he₁.eq he₂.eq, Or.inr ?_⟩
      have hfst : x.1 + e₁ = -n₁ := by
        have h1 : -x.1 - e₁ = n₁ := sub_eq_of_eq_add' hnegx₁
        calc x.1 + e₁ = -(-x.1 - e₁) := by abel
          _ = -n₁ := by rw [h1]
      exact isNilpotent_prod_pair (hfst ▸ hn₁.neg) hadd

/-- If `R` is weakly nil-clean and `S` is nil-clean, then `R × S` is weakly nil-clean. -/
theorem isWeaklyNilCleanRing_prod_of_isNilCleanRing_right {R S : Type*} [Ring R] [Ring S]
    [IsWeaklyNilCleanRing R] [Ring.IsNilCleanRing S] : IsWeaklyNilCleanRing (R × S) :=
  (isWeaklyNilCleanRing_iff_of_ringEquiv
    (RingEquiv.prodComm : R × S ≃+* S × R)).mpr
    isWeaklyNilCleanRing_prod_of_isNilCleanRing_left

/-- A product `R × S` of nontrivial rings is weakly nil-clean if and only if both `R` and `S` are
weakly nil-clean and at least one of `R` or `S` is nil-clean. -/
theorem isWeaklyNilCleanRing_prod_iff {R S : Type*} [Ring R] [Ring S]
    [Nontrivial R] [Nontrivial S] :
    IsWeaklyNilCleanRing (R × S) ↔
      IsWeaklyNilCleanRing R ∧ IsWeaklyNilCleanRing S ∧
        (Ring.IsNilCleanRing R ∨ Ring.IsNilCleanRing S) := by
  refine ⟨fun hRS ↦ ?_, fun ⟨_, _, h⟩ ↦ ?_⟩
  · refine ⟨@IsWeaklyNilCleanRing.of_surjective (R × S) R _ _ hRS (RingHom.fst R S)
        Prod.fst_surjective,
      @IsWeaklyNilCleanRing.of_surjective (R × S) S _ _ hRS (RingHom.snd R S)
        Prod.snd_surjective, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hnotR, hnotS⟩ := hnot
    rw [Ring.isNilCleanRing_iff] at hnotR hnotS
    push Not at hnotR hnotS
    obtain ⟨a, ha⟩ := hnotR
    obtain ⟨b, hb⟩ := hnotS
    obtain ⟨e, he, ⟨k, hk⟩ | ⟨k, hk⟩⟩ :=
      @IsWeaklyNilCleanRing.isWeaklyNilCleanElem (R × S) _ hRS (a, -b)
    · exact ha ⟨e.1, a - e.1, congrArg Prod.fst he.eq,
        ⟨k, by simpa using congrArg Prod.fst hk⟩, (add_sub_cancel e.1 a).symm⟩
    · have hnil : IsNilpotent (b - e.2) := by
        have hneg : IsNilpotent (-b + e.2) := ⟨k, by simpa using congrArg Prod.snd hk⟩
        simpa [sub_eq_add_neg, neg_add_rev, add_comm] using hneg.neg
      exact hb ⟨e.2, b - e.2, congrArg Prod.snd he.eq, hnil, (add_sub_cancel e.2 b).symm⟩
  · rcases h with _ | _
    · exact isWeaklyNilCleanRing_prod_of_isNilCleanRing_left
    · exact isWeaklyNilCleanRing_prod_of_isNilCleanRing_right

/-- If the direct product `R × S` of two nontrivial rings is GWNC, then both `R` and `S` are
weakly nil-clean. -/
theorem isWeaklyNilCleanRing_of_isGWNCRing_prod {R S : Type*} [Ring R] [Ring S]
    [Nontrivial R] [Nontrivial S] [IsGWNCRing (R × S)] :
    IsWeaklyNilCleanRing R ∧ IsWeaklyNilCleanRing S := by
  refine ⟨⟨fun a ↦ ?_⟩, ⟨fun b ↦ ?_⟩⟩
  · have hnu : ¬ IsUnit (a, (0 : S)) := fun hu ↦
      not_isUnit_zero (hu.map (RingHom.snd R S))
    simpa using (IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit hnu).map (RingHom.fst R S)
  · have hnu : ¬ IsUnit ((0 : R), b) := fun hu ↦
      not_isUnit_zero (hu.map (RingHom.fst R S))
    simpa using (IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit hnu).map (RingHom.snd R S)

/-- Every coordinate factor of a GWNC indexed product `∀ i, R i` is GWNC. -/
theorem isGWNCRing_of_isGWNCRing_pi {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)]
    [IsGWNCRing (∀ i, R i)] (i : ι) : IsGWNCRing (R i) :=
  IsGWNCRing.of_surjective (Pi.evalRingHom R i) (Function.surjective_eval i)

private def piSplitOneEquiv {ι : Type*} [DecidableEq ι] (R : ι → Type*) [∀ i, Ring (R i)]
    (i₀ : ι) : (∀ i, R i) ≃+* R i₀ × (∀ j : {j : ι // j ≠ i₀}, R j.1) where
  toFun x := (x i₀, fun j ↦ x j.1)
  invFun p i := if h : i = i₀ then h ▸ p.1 else p.2 ⟨i, h⟩
  left_inv x := funext fun i ↦ by
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv p := Prod.ext (by simp) (funext fun j ↦ by
    dsimp only
    split_ifs with h
    · exact absurd h j.2
    · rfl)
  map_mul' _ _ := Prod.ext rfl rfl
  map_add' _ _ := Prod.ext rfl rfl

private def piSplitTwoEquiv {ι : Type*} [DecidableEq ι] (R : ι → Type*) [∀ i, Ring (R i)]
    (i₁ i₂ : ι) (hne : i₁ ≠ i₂) :
    (∀ i, R i) ≃+* (R i₁ × R i₂) × (∀ j : {j : ι // j ≠ i₁ ∧ j ≠ i₂}, R j.1) where
  toFun x := ((x i₁, x i₂), fun j ↦ x j.1)
  invFun p i :=
    if h1 : i = i₁ then h1 ▸ p.1.1
    else if h2 : i = i₂ then h2 ▸ p.1.2
    else p.2 ⟨i, h1, h2⟩
  left_inv x := funext fun i ↦ by
    by_cases h1 : i = i₁
    · subst h1; simp
    · by_cases h2 : i = i₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv p := Prod.ext (Prod.ext (by simp) (by simp [hne.symm])) (funext fun j ↦ by
    dsimp only
    split_ifs with h1 h2
    · exact absurd h1 j.2.1
    · exact absurd h2 j.2.2
    · rfl)
  map_mul' _ _ := Prod.ext (Prod.ext rfl rfl) rfl
  map_add' _ _ := Prod.ext (Prod.ext rfl rfl) rfl

private theorem exists_ne_of_two_le_card {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) : ∃ j : ι, j ≠ i₀ := by
  classical
  by_contra h
  push Not at h
  have hle : Fintype.card ι ≤ 1 := by
    calc Fintype.card ι = (Finset.univ : Finset ι).card := rfl
      _ ≤ ({i₀} : Finset ι).card := Finset.card_le_card fun x _ ↦
        Finset.mem_singleton.mpr (h x)
      _ = 1 := Finset.card_singleton i₀
  omega

private theorem exists_ne_two_of_three_le_card {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) (i₁ i₂ : ι) : ∃ i₃ : ι, i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset ι) ⊆ {i₁, i₂} := fun x _ ↦ by
    by_cases hx1 : x = i₁
    · simp [hx1]
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (h x hx1))
  have hle : Fintype.card ι ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

/-- A finite direct product `∀ i, R i` of at least `3` nontrivial rings is GWNC if and only if
every factor `R i` is weakly nil-clean and at most one factor fails to be nil-clean. -/
theorem isGWNCRing_pi_iff {ι : Type*} [Fintype ι] {R : ι → Type*} [∀ i, Ring (R i)]
    [∀ i, Nontrivial (R i)] (hcard : 3 ≤ Fintype.card ι) :
    IsGWNCRing (∀ i, R i) ↔
      (∀ i, IsWeaklyNilCleanRing (R i)) ∧ Subsingleton {i : ι // ¬ Ring.IsNilCleanRing (R i)} := by
  classical
  refine ⟨fun hpi ↦ ?_, fun ⟨hwnc, hsub⟩ ↦ ?_⟩
  · have hwnc : ∀ i, IsWeaklyNilCleanRing (R i) := fun i₀ ↦ by
      obtain ⟨j, hj⟩ := exists_ne_of_two_le_card (by omega) i₀
      have hnt : Nontrivial (∀ k : {k : ι // k ≠ i₀}, R k.1) :=
        ⟨⟨0, Pi.single ⟨j, hj⟩ 1, fun h ↦
          zero_ne_one (congrFun h ⟨j, hj⟩ |>.trans (Pi.single_eq_same _ _))⟩⟩
      have hprod : IsGWNCRing (R i₀ × ∀ k : {k : ι // k ≠ i₀}, R k.1) :=
        (isGWNCRing_iff_of_ringEquiv (piSplitOneEquiv R i₀)).mp hpi
      exact (@isWeaklyNilCleanRing_of_isGWNCRing_prod
        (R i₀) (∀ k : {k : ι // k ≠ i₀}, R k.1) _ _ _ hnt hprod).1
    refine ⟨hwnc, ⟨fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ↦ ?_⟩⟩
    by_contra hne
    have hne' : i₁ ≠ i₂ := fun heq ↦ hne (Subtype.ext heq)
    obtain ⟨i₃, hi31, hi32⟩ := exists_ne_two_of_three_le_card hcard i₁ i₂
    have hnt_rest : Nontrivial (∀ k : {k : ι // k ≠ i₁ ∧ k ≠ i₂}, R k.1) :=
      ⟨⟨0, Pi.single ⟨i₃, hi31, hi32⟩ 1, fun h ↦
        zero_ne_one (congrFun h ⟨i₃, hi31, hi32⟩ |>.trans (Pi.single_eq_same _ _))⟩⟩
    have hnt12 : Nontrivial (R i₁ × R i₂) :=
      ⟨⟨(0, 0), (1, 0), fun h ↦ zero_ne_one (congrArg Prod.fst h)⟩⟩
    have hprod : IsGWNCRing ((R i₁ × R i₂) × ∀ k : {k : ι // k ≠ i₁ ∧ k ≠ i₂}, R k.1) :=
      (isGWNCRing_iff_of_ringEquiv (piSplitTwoEquiv R i₁ i₂ hne')).mp hpi
    have hwnc12 : IsWeaklyNilCleanRing (R i₁ × R i₂) :=
      (@isWeaklyNilCleanRing_of_isGWNCRing_prod
        (R i₁ × R i₂) (∀ k : {k : ι // k ≠ i₁ ∧ k ≠ i₂}, R k.1) _ _ hnt12 hnt_rest hprod).1
    rcases ((@isWeaklyNilCleanRing_prod_iff (R i₁) (R i₂) _ _ _ _).mp hwnc12).2.2 with h1 | h2
    · exact hi₁ h1
    · exact hi₂ h2
  · suffices IsWeaklyNilCleanRing (∀ i, R i) from inferInstance
    by_cases hall : ∀ i, Ring.IsNilCleanRing (R i)
    · have : Ring.IsNilCleanRing (∀ i, R i) := Ring.instIsNilCleanRingPi
      exact inferInstance
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hrest : ∀ i, i ≠ i₀ → Ring.IsNilCleanRing (R i) := fun i hi ↦ by
        by_contra hnot
        exact hi (congrArg Subtype.val (Subsingleton.elim (⟨i, hnot⟩ :
          {j : ι // ¬ Ring.IsNilCleanRing (R j)}) ⟨i₀, hi₀⟩))
      have hlift : ∀ (y : ∀ i, R i) (e₀ : R i₀), IsIdempotentElem e₀ →
          IsNilpotent (y i₀ - e₀) → ∃ e : ∀ i, R i, IsIdempotentElem e ∧ IsNilpotent (y - e) :=
        fun y e₀ he₀ hy₀ ↦ by
          have hstep : ∀ i : ι, ∃ e : R i, IsIdempotentElem e ∧ IsNilpotent (y i - e) := fun i ↦ by
            by_cases hi : i = i₀
            · subst hi; exact ⟨e₀, he₀, hy₀⟩
            · obtain ⟨e, n, he, hn, hy⟩ := (hrest i hi).isNilCleanElement (y i)
              exact ⟨e, he, (sub_eq_of_eq_add' hy).symm ▸ hn⟩
          choose e he hnil using hstep
          choose m hm using hnil
          refine ⟨e, funext fun i ↦ (he i).eq, Finset.univ.sup m, funext fun i ↦ ?_⟩
          rw [Pi.pow_apply, Pi.sub_apply, Pi.zero_apply]
          exact pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ i)) (hm i)
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨e₀, he₀, hsub0 | hadd0⟩ := (hwnc i₀).isWeaklyNilCleanElem (x i₀)
      · obtain ⟨e, he, hnil⟩ := hlift x e₀ he₀ hsub0
        exact ⟨e, he, Or.inl hnil⟩
      · have hneg0 : IsNilpotent ((-x) i₀ - e₀) := by
          rw [show (-x) i₀ - e₀ = -(x i₀ + e₀) by rw [Pi.neg_apply]; abel]
          exact hadd0.neg
        obtain ⟨e, he, hnil⟩ := hlift (-x) e₀ he₀ hneg0
        exact ⟨e, he, Or.inr (by rw [show x + e = -((-x) - e) by abel]; exact hnil.neg)⟩

/-- Specialization of `isGWNCRing_pi_iff` to `Fin n` with `3 ≤ n`. -/
theorem isGWNCRing_pi_fin_iff {n : ℕ} (hn : 3 ≤ n) {R : Fin n → Type*} [∀ i, Ring (R i)]
    [∀ i, Nontrivial (R i)] :
    IsGWNCRing (∀ i, R i) ↔
      (∀ i, IsWeaklyNilCleanRing (R i)) ∧
        Subsingleton {i : Fin n // ¬ Ring.IsNilCleanRing (R i)} :=
  isGWNCRing_pi_iff (by simpa using hn)

/-- `ZMod 3 × ZMod 3` is a GWNC ring (while `ZMod 3` is not nil-clean). -/
theorem isGWNCRing_zmod_three_prod : IsGWNCRing (ZMod 3 × ZMod 3) where
  isWeaklyNilCleanElem_of_not_isUnit x hx := by
    rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · exact ⟨(0, 0), IsIdempotentElem.zero, Or.inl ⟨1, by decide⟩⟩
    · exact ⟨(0, 1), show ((0, 1) : ZMod 3 × ZMod 3) * (0, 1) = (0, 1) by decide,
        Or.inl ⟨1, by decide⟩⟩
    · exact ⟨(0, 1), show ((0, 1) : ZMod 3 × ZMod 3) * (0, 1) = (0, 1) by decide,
        Or.inr ⟨1, by decide⟩⟩
    · exact ⟨(1, 0), show ((1, 0) : ZMod 3 × ZMod 3) * (1, 0) = (1, 0) by decide,
        Or.inl ⟨1, by decide⟩⟩
    · exact absurd (by decide : IsUnit ((1 : ZMod 3), (1 : ZMod 3))) hx
    · exact absurd (by decide : IsUnit ((1 : ZMod 3), (2 : ZMod 3))) hx
    · exact ⟨(1, 0), show ((1, 0) : ZMod 3 × ZMod 3) * (1, 0) = (1, 0) by decide,
        Or.inr ⟨1, by decide⟩⟩
    · exact absurd (by decide : IsUnit ((2 : ZMod 3), (1 : ZMod 3))) hx
    · exact absurd (by decide : IsUnit ((2 : ZMod 3), (2 : ZMod 3))) hx

/-- Separation witness: `ZMod 3 × ZMod 3` is GWNC even though `ZMod 3` is not nil-clean. -/
theorem isGWNCRing_zmod_three_prod_and_not_isNilCleanRing :
    IsGWNCRing (ZMod 3 × ZMod 3) ∧ ¬ Ring.IsNilCleanRing (ZMod 3) :=
  ⟨isGWNCRing_zmod_three_prod, Ring.not_isNilCleanRing_zmod_three⟩

/-- `ZMod 6` is a weakly nil-clean ring. -/
theorem isWeaklyNilCleanRing_zmod_six : IsWeaklyNilCleanRing (ZMod 6) where
  isWeaklyNilCleanElem x := by
    fin_cases x
    · exact ⟨0, IsIdempotentElem.zero, Or.inl ⟨1, by decide⟩⟩
    · exact ⟨1, IsIdempotentElem.one, Or.inl ⟨1, by decide⟩⟩
    · exact ⟨4, show (4 : ZMod 6) * 4 = 4 by decide, Or.inr ⟨1, by decide⟩⟩
    · exact ⟨3, show (3 : ZMod 6) * 3 = 3 by decide, Or.inl ⟨1, by decide⟩⟩
    · exact ⟨4, show (4 : ZMod 6) * 4 = 4 by decide, Or.inl ⟨1, by decide⟩⟩
    · exact ⟨1, IsIdempotentElem.one, Or.inr ⟨1, by decide⟩⟩

private theorem eq_zero_of_isNilpotent_zmod_six {x : ZMod 6} (hx : IsNilpotent x) : x = 0 := by
  have hred : IsReduced (ZMod 6) :=
    (isReduced_iff_pow_one_lt 2 (by decide)).mpr fun y hy ↦ by
      fin_cases y <;> first | rfl | exact absurd hy (by decide)
  exact hred.eq_zero x hx

/-- `ZMod 6 × ZMod 6` is not a GWNC ring (witnessed by `(2, 4)`). -/
theorem not_isGWNCRing_zmod_six_prod : ¬ IsGWNCRing (ZMod 6 × ZMod 6) := by
  intro h
  have hnu : ¬ IsUnit ((2 : ZMod 6), (4 : ZMod 6)) := fun hu ↦
    (by decide : ¬ IsUnit (2 : ZMod 6)) (hu.map (RingHom.fst (ZMod 6) (ZMod 6)))
  obtain ⟨⟨e₁, e₂⟩, he, hsub | hadd⟩ :=
    IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit hnu
  · have h1 : e₁ = 2 := by
      have hnil : IsNilpotent (2 - e₁) := by
        obtain ⟨k, hk⟩ := hsub
        exact ⟨k, by simpa using congrArg Prod.fst hk⟩
      exact (sub_eq_zero.mp (eq_zero_of_isNilpotent_zmod_six hnil)).symm
    have he1 : e₁ * e₁ = e₁ := congrArg Prod.fst he.eq
    rw [h1] at he1
    exact absurd he1 (by decide)
  · have h2 : e₂ = 2 := by
      have hnil : IsNilpotent (4 + e₂) := by
        obtain ⟨k, hk⟩ := hadd
        exact ⟨k, by simpa using congrArg Prod.snd hk⟩
      have hsum : (4 : ZMod 6) + e₂ = 0 := eq_zero_of_isNilpotent_zmod_six hnil
      fin_cases e₂ <;> first | rfl | exact absurd hsum (by decide)
    have he2 : e₂ * e₂ = e₂ := congrArg Prod.snd he.eq
    rw [h2] at he2
    exact absurd he2 (by decide)

/-- Separation witness: `ZMod 6` is weakly nil-clean while `ZMod 6 × ZMod 6` is not GWNC. -/
theorem isWeaklyNilCleanRing_zmod_six_and_not_isGWNCRing_prod :
    IsWeaklyNilCleanRing (ZMod 6) ∧ ¬ IsGWNCRing (ZMod 6 × ZMod 6) :=
  ⟨isWeaklyNilCleanRing_zmod_six, not_isGWNCRing_zmod_six_prod⟩

/-- For an arbitrary (possibly infinite) index type `ι` with at least three distinct indices, if a
product `∀ i, Rᵢ i` of rings isomorphic to `R` is GWNC, then `R` is nil-clean. -/
theorem isNilCleanRing_of_isGWNCRing_pi_iso {ι : Type*}
    (h3 : ∃ i₁ i₂ i₃ : ι, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃)
    {R : Type*} [Ring R] {Rᵢ : ι → Type*} [∀ i, Ring (Rᵢ i)]
    (hiso : ∀ i, Nonempty (Rᵢ i ≃+* R)) [hpi : IsGWNCRing (∀ i, Rᵢ i)] :
    Ring.IsNilCleanRing R := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact ⟨fun x ↦ ⟨0, 0, IsIdempotentElem.zero, IsNilpotent.zero, Subsingleton.elim x _⟩⟩
  · obtain ⟨i₁, i₂, i₃, h12, h13, h23⟩ := h3
    obtain ⟨e₁⟩ := hiso i₁
    obtain ⟨e₂⟩ := hiso i₂
    obtain ⟨e₃⟩ := hiso i₃
    have _ : Nontrivial (Rᵢ i₁) := e₁.symm.injective.nontrivial
    have _ : Nontrivial (Rᵢ i₂) := e₂.symm.injective.nontrivial
    have _ : Nontrivial (Rᵢ i₃) := e₃.symm.injective.nontrivial
    have hnt_rest : Nontrivial (∀ j : {j : ι // j ≠ i₁ ∧ j ≠ i₂}, Rᵢ j.1) :=
      ⟨⟨0, Pi.single ⟨i₃, h13.symm, h23.symm⟩ 1, fun h ↦
        zero_ne_one (congrFun h ⟨i₃, h13.symm, h23.symm⟩ |>.trans (Pi.single_eq_same _ _))⟩⟩
    have hprod : IsGWNCRing ((Rᵢ i₁ × Rᵢ i₂) × ∀ j : {j : ι // j ≠ i₁ ∧ j ≠ i₂}, Rᵢ j.1) :=
      (isGWNCRing_iff_of_ringEquiv (piSplitTwoEquiv Rᵢ i₁ i₂ h12)).mp hpi
    have hwnc12 : IsWeaklyNilCleanRing (Rᵢ i₁ × Rᵢ i₂) :=
      (@isWeaklyNilCleanRing_of_isGWNCRing_prod _ _ _ _ inferInstance hnt_rest hprod).1
    rcases (isWeaklyNilCleanRing_prod_iff.mp hwnc12).2.2 with h1 | h2
    · exact @Ring.IsNilCleanRing.of_surjective (Rᵢ i₁) R _ _ h1 e₁.toRingHom e₁.surjective
    · exact @Ring.IsNilCleanRing.of_surjective (Rᵢ i₂) R _ _ h2 e₂.toRingHom e₂.surjective

/-- Over a finite index type `ι` with `3 ≤ Nat.card ι`, for any family `Rᵢ` of rings isomorphic
to `R`, `∀ i, Rᵢ i` being GWNC, being GNC, being nil-clean, and `R` being nil-clean are
equivalent. -/
theorem isGWNCRing_pi_iso_tfae {ι : Type*} [Finite ι] (hcard : 3 ≤ Nat.card ι)
    (R : Type*) [Ring R] {Rᵢ : ι → Type*} [∀ i, Ring (Rᵢ i)]
    (hiso : ∀ i, Nonempty (Rᵢ i ≃+* R)) :
    List.TFAE
      [IsGWNCRing (∀ i, Rᵢ i),
       IsGNCRing (∀ i, Rᵢ i),
       Ring.IsNilCleanRing (∀ i, Rᵢ i),
       Ring.IsNilCleanRing R] := by
  have := Fintype.ofFinite ι
  have hfcard : 3 ≤ Fintype.card ι := by simpa [Nat.card_eq_fintype_card] using hcard
  tfae_have 3 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 1 := fun _ ↦ inferInstance
  tfae_have 4 → 3 := fun hR ↦ by
    have hRi : ∀ i, Ring.IsNilCleanRing (Rᵢ i) := fun i ↦ by
      obtain ⟨e⟩ := hiso i
      exact @Ring.IsNilCleanRing.of_surjective R (Rᵢ i) _ _ hR
        e.symm.toRingHom e.symm.surjective
    exact Ring.instIsNilCleanRingPi
  tfae_have 1 → 4 := fun hpi ↦ by
    obtain ⟨i₁, i₂, h12⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
    obtain ⟨i₃, hi31, hi32⟩ := exists_ne_two_of_three_le_card hfcard i₁ i₂
    exact @isNilCleanRing_of_isGWNCRing_pi_iso ι ⟨i₁, i₂, i₃, h12, hi31.symm, hi32.symm⟩
      R _ Rᵢ _ hiso hpi
  tfae_finish

/-- A countable-variable quotient `\mathbb{F}_2[X_0, X_1, \dots] / \langle X_k^{k+2} \rangle`
providing a nontrivial commutative nil-clean ring with unbounded nilpotency indices. -/
abbrev UnboundedNilCleanRing : Type :=
  MvPolynomial ℕ (ZMod 2) ⧸
    Ideal.span (Set.range fun k : ℕ ↦ (MvPolynomial.X k : MvPolynomial ℕ (ZMod 2)) ^ (k + 2))

/-- Definitional unfolding of `UnboundedNilCleanRing`. -/
theorem unboundedNilCleanRing_def :
    UnboundedNilCleanRing =
      (MvPolynomial ℕ (ZMod 2) ⧸
        Ideal.span
          (Set.range fun k : ℕ ↦ (MvPolynomial.X k : MvPolynomial ℕ (ZMod 2)) ^ (k + 2))) :=
  rfl

private noncomputable abbrev unboundedIdeal : Ideal (MvPolynomial ℕ (ZMod 2)) :=
  Ideal.span (Set.range fun k : ℕ ↦ (MvPolynomial.X k : MvPolynomial ℕ (ZMod 2)) ^ (k + 2))

private noncomputable def unboundedConstantCoeffHom : UnboundedNilCleanRing →+* ZMod 2 :=
  Ideal.Quotient.lift unboundedIdeal MvPolynomial.constantCoeff fun p hp ↦
    (Ideal.span_le (I := RingHom.ker MvPolynomial.constantCoeff)).mpr
      (by rintro _ ⟨k, rfl⟩; simp [RingHom.mem_ker, MvPolynomial.constantCoeff_X]) hp

private theorem unboundedConstantCoeffHom_mk (p : MvPolynomial ℕ (ZMod 2)) :
    unboundedConstantCoeffHom (Ideal.Quotient.mk unboundedIdeal p) =
      MvPolynomial.constantCoeff p :=
  rfl

/-- `UnboundedNilCleanRing` is nontrivial (`0 ≠ 1`). -/
theorem nontrivial_unboundedNilCleanRing : Nontrivial UnboundedNilCleanRing :=
  ⟨⟨0, 1, fun h ↦
    zero_ne_one (α := ZMod 2) (by simpa using congrArg unboundedConstantCoeffHom h)⟩⟩

private theorem isNilpotent_mk_of_constantCoeff_eq_zero {p : MvPolynomial ℕ (ZMod 2)}
    (hp : MvPolynomial.constantCoeff p = 0) :
    IsNilpotent (Ideal.Quotient.mk unboundedIdeal p) := by
  classical
  have hsum : p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) := MvPolynomial.as_sum p
  rw [hsum, map_sum]
  refine Finset.sum_induction _ (fun x ↦ IsNilpotent x)
    (fun _ _ ha hb ↦ (Commute.all _ _).isNilpotent_add ha hb) IsNilpotent.zero fun s hs ↦ ?_
  have hs0 : s ≠ 0 := fun h0 ↦ by
    subst h0
    exact (MvPolynomial.mem_support_iff.mp hs) (by simpa [MvPolynomial.constantCoeff_eq] using hp)
  have hne : ∃ k : ℕ, s k ≠ 0 := by
    by_contra h
    push Not at h
    exact hs0 (Finsupp.ext h)
  obtain ⟨k, hk⟩ := hne
  have hks : k ∈ s.support := Finsupp.mem_support_iff.mpr hk
  have hmon : MvPolynomial.monomial s (p.coeff s) =
      MvPolynomial.X k * (MvPolynomial.C (p.coeff s) *
        (MvPolynomial.X k ^ (s k - 1) *
          ∏ i ∈ s.support.erase k, MvPolynomial.X i ^ s i)) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    have hprod : ∏ x ∈ s.support, (MvPolynomial.X x : MvPolynomial ℕ (ZMod 2)) ^ s x =
        MvPolynomial.X k ^ s k * ∏ i ∈ s.support.erase k, MvPolynomial.X i ^ s i :=
      (Finset.mul_prod_erase s.support
        (fun x ↦ (MvPolynomial.X x : MvPolynomial ℕ (ZMod 2)) ^ s x) hks).symm
    have hpow : (MvPolynomial.X k : MvPolynomial ℕ (ZMod 2)) ^ s k =
        MvPolynomial.X k * MvPolynomial.X k ^ (s k - 1) := by
      conv_lhs => rw [show s k = 1 + (s k - 1) by omega, pow_add, pow_one]
    rw [hprod, hpow]
    ring
  rw [hmon, map_mul]
  have hXnil : IsNilpotent (Ideal.Quotient.mk unboundedIdeal (MvPolynomial.X k)) :=
    ⟨k + 2, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨k, rfl⟩⟩
  exact (Commute.all _ _).isNilpotent_mul_right hXnil

/-- `UnboundedNilCleanRing` is a nil-clean ring. -/
theorem isNilCleanRing_unboundedNilCleanRing : Ring.IsNilCleanRing UnboundedNilCleanRing where
  isNilCleanElement x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    set c : ZMod 2 := MvPolynomial.constantCoeff p
    have hZ2_idem : ∀ v : ZMod 2, IsIdempotentElem v := fun v ↦ by
      fin_cases v <;> first | exact IsIdempotentElem.zero | exact IsIdempotentElem.one
    have hc_idem : IsIdempotentElem (Ideal.Quotient.mk unboundedIdeal (MvPolynomial.C c)) :=
      (hZ2_idem c).map ((Ideal.Quotient.mk unboundedIdeal).comp MvPolynomial.C)
    have hq0 : MvPolynomial.constantCoeff (p - MvPolynomial.C c) = 0 := by
      simp [c, map_sub, MvPolynomial.constantCoeff_C]
    refine ⟨Ideal.Quotient.mk unboundedIdeal (MvPolynomial.C c),
      Ideal.Quotient.mk unboundedIdeal (p - MvPolynomial.C c), hc_idem,
      isNilpotent_mk_of_constantCoeff_eq_zero hq0, ?_⟩
    rw [← map_add, add_sub_cancel]

private theorem not_pow_mem_unboundedIdeal (M : ℕ) :
    (MvPolynomial.X M : MvPolynomial ℕ (ZMod 2)) ^ M ∉ unboundedIdeal := by
  let K : Ideal (MvPolynomial ℕ (ZMod 2)) :=
    { carrier := {p | ∀ d : ℕ →₀ ℕ, (∀ k : ℕ, d k < k + 2) → p.coeff d = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun ha hb d hd ↦ by simp [ha d hd, hb d hd]
      smul_mem' := fun r {p} hp d hd ↦ by
        classical
        change (r * p).coeff d = 0
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxadd : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
        have hx2 : ∀ k : ℕ, x.2 k < k + 2 := fun k ↦ by
          have hle : x.2 k ≤ (x.1 + x.2) k := Nat.le_add_left (x.2 k) (x.1 k)
          rw [hxadd] at hle
          exact lt_of_le_of_lt hle (hd k)
        rw [hp x.2 hx2, mul_zero] }
  have hle : unboundedIdeal ≤ K := Ideal.span_le.mpr fun p hp ↦ by
    rcases hp with ⟨k, rfl⟩
    intro d hd
    classical
    rw [MvPolynomial.coeff_X_pow, ite_eq_right]
    intro heq
    have hlt := hd k
    rw [← heq, Finsupp.single_eq_same] at hlt
    omega
  intro hmem
  have hK := (hle hmem) (Finsupp.single M M) fun k ↦ by
    by_cases hk : k = M
    · subst hk; simp
    · rw [Finsupp.single_eq_of_ne hk]; omega
  classical
  rw [MvPolynomial.coeff_X_pow, ite_eq_left rfl] at hK
  exact one_ne_zero hK

/-- The countable product `ℕ → UnboundedNilCleanRing` is not GWNC, witnessing that the finiteness
hypothesis in the product-of-isomorphic-rings criterion cannot be dropped. -/
theorem not_isGWNCRing_nat_pi_unboundedNilCleanRing :
    ¬ IsGWNCRing (ℕ → UnboundedNilCleanRing) := by
  intro hgwnc
  let x : ℕ → UnboundedNilCleanRing := fun k ↦ Ideal.Quotient.mk unboundedIdeal (MvPolynomial.X k)
  have hnu : ¬ IsUnit x := fun hu ↦ by
    have hu0 : IsUnit (unboundedConstantCoeffHom (x 0)) :=
      (hu.map (Pi.evalRingHom _ 0)).map unboundedConstantCoeffHom
    have h0 : unboundedConstantCoeffHom (x 0) = 0 := by
      rw [show x 0 = Ideal.Quotient.mk unboundedIdeal (MvPolynomial.X 0) by rfl,
        unboundedConstantCoeffHom_mk, MvPolynomial.constantCoeff_X]
    exact not_isUnit_zero (h0 ▸ hu0)
  obtain ⟨e, he, hnil⟩ := IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit hnu
  have hchar2 : ∀ y : ℕ → UnboundedNilCleanRing, -y = y := fun y ↦ funext fun k ↦ by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (y k)
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    have hp2 : p + p = 0 := by
      calc p + p = MvPolynomial.C (1 + 1 : ZMod 2) * p := by rw [map_add, map_one]; ring
        _ = 0 := by rw [h2, MvPolynomial.C_0, zero_mul]
    rw [Pi.neg_apply, ← hp, neg_eq_iff_add_eq_zero, ← map_add, hp2, map_zero]
  have hsub_nil : IsNilpotent (x - e) := by
    rcases hnil with hsub | hadd
    · exact hsub
    · rwa [sub_eq_add_neg, hchar2 e]
  obtain ⟨M, hM⟩ := hsub_nil
  have hpowM : (x M - e M) ^ M = 0 := by simpa using congrFun hM M
  have heM_idem : IsIdempotentElem (e M) := congrFun he.eq M
  have hc_idem : IsIdempotentElem (unboundedConstantCoeffHom (e M)) :=
    heM_idem.map unboundedConstantCoeffHom
  have hc_pow : (unboundedConstantCoeffHom (e M)) ^ M = 0 := by
    have hxM : unboundedConstantCoeffHom (x M) = 0 := by
      rw [show x M = Ideal.Quotient.mk unboundedIdeal (MvPolynomial.X M) by rfl,
        unboundedConstantCoeffHom_mk, MvPolynomial.constantCoeff_X]
    have hmap := congrArg unboundedConstantCoeffHom hpowM
    rw [map_pow, map_sub, hxM, zero_sub, map_zero] at hmap
    have hneg2 : -(unboundedConstantCoeffHom (e M)) = unboundedConstantCoeffHom (e M) := by
      simpa only [Pi.neg_apply, map_neg] using
        congrArg (fun f : ℕ → UnboundedNilCleanRing ↦ unboundedConstantCoeffHom (f M))
          (hchar2 e)
    rwa [hneg2] at hmap
  have hc0 : unboundedConstantCoeffHom (e M) = 0 := by
    have hZ2 : ∀ v : ZMod 2, v * v = v → v = 0 ∨ v = 1 := fun v _ ↦ by
      fin_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases hZ2 _ hc_idem.eq with h0 | h1
    · exact h0
    · rw [h1, one_pow] at hc_pow
      exact absurd hc_pow one_ne_zero
  obtain ⟨pe, hpe⟩ := Ideal.Quotient.mk_surjective (e M)
  have hpe_c0 : MvPolynomial.constantCoeff pe = 0 := by
    rwa [← hpe, unboundedConstantCoeffHom_mk] at hc0
  have heM_nil : IsNilpotent (e M) :=
    hpe ▸ isNilpotent_mk_of_constantCoeff_eq_zero hpe_c0
  have heM0 : e M = 0 := heM_idem.eq_zero_of_isNilpotent heM_nil
  rw [heM0, sub_zero] at hpowM
  have hmem : (MvPolynomial.X M : MvPolynomial ℕ (ZMod 2)) ^ M ∈ unboundedIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact hpowM
  exact not_pow_mem_unboundedIdeal M hmem

/-- Existence of a nontrivial commutative nil-clean ring `R` such that `ℕ → R` is not GWNC. -/
theorem exists_nilCleanRing_not_isGWNCRing_infinite_pi :
    ∃ (R : Type) (_ : CommRing R), Nontrivial R ∧ Ring.IsNilCleanRing R ∧ ¬ IsGWNCRing (ℕ → R) :=
  ⟨UnboundedNilCleanRing, inferInstance, nontrivial_unboundedNilCleanRing,
    isNilCleanRing_unboundedNilCleanRing, not_isGWNCRing_nat_pi_unboundedNilCleanRing⟩

/-- For `n ≥ 3` and any ring `R`, `Fin n → R` is GWNC iff `Fin n → R` is GNC iff `R` is
nil-clean. -/
theorem isGWNCRing_fin_pi_tfae {n : ℕ} (hn : 3 ≤ n) (R : Type*) [Ring R] :
    List.TFAE [IsGWNCRing (Fin n → R), IsGNCRing (Fin n → R), Ring.IsNilCleanRing R] := by
  have h4 := isGWNCRing_pi_iso_tfae (ι := Fin n) (by simpa using hn) R
    (Rᵢ := fun _ ↦ R) (fun _ ↦ ⟨RingEquiv.refl R⟩)
  tfae_have 1 → 2 := fun h ↦ (h4.out 1 2).mp h
  tfae_have 2 → 3 := fun h ↦ (h4.out 2 4).mp h
  tfae_have 3 → 1 := fun h ↦ (h4.out 4 1).mp h
  tfae_finish

end DirectProducts

/-! ### Upper Triangular Matrix Rings -/

section UpperTriangular

private def upperTriangularDiagHom (n : ℕ) (R : Type*) [Ring R] :
    Matrix.upperTriangularSubring (Fin n) R →+* (Fin n → R) where
  toFun A i := A.1 i i
  map_one' := funext fun i ↦ Matrix.one_apply_eq i
  map_mul' A B := funext fun i ↦
    Matrix.mul_apply_diag_of_isUpperTriangular
      (Matrix.mem_upperTriangularSubring.mp A.2)
      (Matrix.mem_upperTriangularSubring.mp B.2) i
  map_zero' := funext fun _ ↦ rfl
  map_add' _ _ := funext fun _ ↦ rfl

private theorem upperTriangularDiagHom_surjective (n : ℕ) (R : Type*) [Ring R] :
    Function.Surjective (upperTriangularDiagHom n R) := fun d ↦
  ⟨⟨Matrix.diagonal d,
      Matrix.diagonalSubring_le_upperTriangularSubring (Matrix.diagonal_mem_diagonalSubring d)⟩,
    funext fun i ↦ by
      change (Matrix.diagonal d) i i = d i
      simp⟩

private instance instIsTwoSidedKerUpperTriangularDiagHom (n : ℕ) (R : Type*) [Ring R] :
    (RingHom.ker (upperTriangularDiagHom n R)).IsTwoSided where
  mul_mem_of_left {x} b hx := by
    rw [RingHom.mem_ker, map_mul, RingHom.mem_ker.mp hx, zero_mul]

private theorem ker_upperTriangularDiagHom_isNil (n : ℕ) (R : Type*) [Ring R] :
    ∀ A ∈ RingHom.ker (upperTriangularDiagHom n R), IsNilpotent A := fun A hA ↦ by
  have hdiag : ∀ i : Fin n, A.1 i i = 0 := fun i ↦ by
    simpa [upperTriangularDiagHom] using congrFun (RingHom.mem_ker.mp hA) i
  have hstrict : A.1.IsStrictlyUpperTriangular :=
    Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag.mpr
      ⟨Matrix.mem_upperTriangularSubring.mp A.2, hdiag⟩
  obtain ⟨k, hk⟩ := hstrict.isNilpotent
  refine ⟨k, Subtype.ext ?_⟩
  simpa using hk

/-- For any `n : ℕ` and ring `R`, `Matrix.upperTriangularSubring (Fin n) R` is weakly nil-clean
if and only if `Fin n → R` is weakly nil-clean. -/
theorem isWeaklyNilCleanRing_upperTriangular_iff (n : ℕ) (R : Type*) [Ring R] :
    IsWeaklyNilCleanRing (Matrix.upperTriangularSubring (Fin n) R) ↔
      IsWeaklyNilCleanRing (Fin n → R) := by
  have hsurj := upperTriangularDiagHom_surjective n R
  have hnil := ker_upperTriangularDiagHom_isNil n R
  calc IsWeaklyNilCleanRing (Matrix.upperTriangularSubring (Fin n) R)
      ↔ IsWeaklyNilCleanRing
          (Matrix.upperTriangularSubring (Fin n) R ⧸ RingHom.ker (upperTriangularDiagHom n R)) :=
        isWeaklyNilCleanRing_iff_quotient_of_isNil _ hnil
    _ ↔ IsWeaklyNilCleanRing (Fin n → R) :=
        isWeaklyNilCleanRing_iff_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)

/-- For any `n : ℕ` and ring `R`, `Matrix.upperTriangularSubring (Fin n) R` is GWNC if and only if
`Fin n → R` is GWNC. -/
theorem isGWNCRing_upperTriangular_iff (n : ℕ) (R : Type*) [Ring R] :
    IsGWNCRing (Matrix.upperTriangularSubring (Fin n) R) ↔ IsGWNCRing (Fin n → R) := by
  have hsurj := upperTriangularDiagHom_surjective n R
  have hnil := ker_upperTriangularDiagHom_isNil n R
  calc IsGWNCRing (Matrix.upperTriangularSubring (Fin n) R)
      ↔ IsGWNCRing
          (Matrix.upperTriangularSubring (Fin n) R ⧸ RingHom.ker (upperTriangularDiagHom n R)) :=
        isGWNCRing_iff_quotient_of_isNil _ hnil
    _ ↔ IsGWNCRing (Fin n → R) :=
        isGWNCRing_iff_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)

/-- A ring `R` is nil-clean iff `Matrix.upperTriangularSubring (Fin n) R` is weakly nil-clean for
all `n : ℕ`, iff it is weakly nil-clean for some `n ≥ 3`, iff it is GWNC for some `n ≥ 3`. -/
theorem isNilCleanRing_upperTriangular_tfae (R : Type*) [Ring R] :
    List.TFAE
      [Ring.IsNilCleanRing R,
       ∀ n : ℕ, IsWeaklyNilCleanRing (Matrix.upperTriangularSubring (Fin n) R),
       ∃ n : ℕ, 3 ≤ n ∧ IsWeaklyNilCleanRing (Matrix.upperTriangularSubring (Fin n) R),
       ∃ n : ℕ, 3 ≤ n ∧ IsGWNCRing (Matrix.upperTriangularSubring (Fin n) R)] := by
  tfae_have 1 → 2 := fun _ n ↦ by
    have : Ring.IsNilCleanRing (Fin n → R) := Ring.instIsNilCleanRingPi
    exact (isWeaklyNilCleanRing_upperTriangular_iff n R).mpr inferInstance
  tfae_have 2 → 3 := fun h2 ↦ ⟨3, le_rfl, h2 3⟩
  tfae_have 3 → 4 := fun ⟨n, hn, hwnc⟩ ↦ ⟨n, hn, inferInstance⟩
  tfae_have 4 → 1 := fun ⟨n, hn, hgwnc⟩ ↦ by
    have hpi : IsGWNCRing (Fin n → R) := (isGWNCRing_upperTriangular_iff n R).mp hgwnc
    exact ((isGWNCRing_fin_pi_tfae hn R).out 1 3).mp hpi
  tfae_finish

/-- `Matrix.upperTriangularSubring (Fin 2) (ZMod 3)` is a GWNC ring. -/
theorem isGWNCRing_upperTriangular_two_zmod_three :
    IsGWNCRing (Matrix.upperTriangularSubring (Fin 2) (ZMod 3)) := by
  rw [isGWNCRing_upperTriangular_iff]
  exact (isGWNCRing_iff_of_ringEquiv (RingEquiv.piFinTwo (fun _ ↦ ZMod 3))).mpr
    isGWNCRing_zmod_three_prod

/-- Separation witness: the `2 × 2` upper triangular matrix ring over `ZMod 3` is GWNC even though
`ZMod 3` is not nil-clean. -/
theorem isGWNCRing_upperTriangular_two_zmod_three_and_not_isNilCleanRing :
    IsGWNCRing (Matrix.upperTriangularSubring (Fin 2) (ZMod 3)) ∧ ¬ Ring.IsNilCleanRing (ZMod 3) :=
  ⟨isGWNCRing_upperTriangular_two_zmod_three, Ring.not_isNilCleanRing_zmod_three⟩

/-- `Matrix.upperTriangularSubring (Fin 2) (ZMod 6)` is not a GWNC ring. -/
theorem not_isGWNCRing_upperTriangular_two_zmod_six :
    ¬ IsGWNCRing (Matrix.upperTriangularSubring (Fin 2) (ZMod 6)) := by
  rw [isGWNCRing_upperTriangular_iff]
  intro h
  exact not_isGWNCRing_zmod_six_prod
    ((isGWNCRing_iff_of_ringEquiv (RingEquiv.piFinTwo (fun _ ↦ ZMod 6))).mp h)

end UpperTriangular

/-! ### UU Rings, Semipotency, and Strongly $\pi$-Regular Rings -/

section UURingsAndSemipotency

/-- In any UU ring `R`, every element of `Ring.jacobson R` is nilpotent. -/
theorem isNilpotent_of_mem_jacobson_of_isUURing {R : Type*} [Ring R] [IsUURing R] {j : R}
    (hj : j ∈ Ring.jacobson R) : IsNilpotent j := by
  have hu : IsUnit (1 + j) := by
    simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj 1
  obtain ⟨n, hn, h1j⟩ := IsUURing.isUnipotentElement_of_isUnit hu
  exact (add_left_cancel h1j).symm ▸ hn

/-- In any UU ring `R`, `2` is nilpotent and belongs to `Ring.jacobson R`. -/
theorem two_mem_jacobson_of_isUURing {R : Type*} [Ring R] [IsUURing R] :
    (2 : R) ∈ Ring.jacobson R := by
  obtain ⟨n, hn, h1n⟩ := IsUURing.isUnipotentElement_of_isUnit (isUnit_one.neg : IsUnit (-1 : R))
  have h2eq : (2 : R) = -n := by
    calc (2 : R) = 1 - (-1) := by rw [← one_add_one_eq_two]; noncomm_ring
      _ = 1 - (1 + n) := by rw [h1n]
      _ = -n := by abel
  refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ?_
  exact (Commute.ofNat_left 2 y).symm.isNilpotent_mul_left (h2eq ▸ hn.neg)

private theorem isUURing_quotient_jacobson {R : Type*} [Ring R] [IsUURing R] :
    IsUURing (R ⧸ Ring.jacobson R) where
  isUnipotentElement_of_isUnit u hu := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨n, hn, rfl⟩ :=
      IsUURing.isUnipotentElement_of_isUnit (Ring.isUnit_quotient_jacobson_iff.mp hu)
    exact ⟨Ideal.Quotient.mk (Ring.jacobson R) n, hn.map _, by simp⟩

private theorem isSemipotentRing_quotient_jacobson {R : Type*} [Ring R] [IsSemipotentRing R] :
    IsSemipotentRing (R ⧸ Ring.jacobson R) :=
  isSemipotentRing_iff_exists_mul_right.mpr fun abar habar ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
    have ha : a ∉ Ring.jacobson R := fun haJ ↦
      habar ((Ideal.Quotient.eq_zero_iff_mem.mpr haJ) ▸ (Ring.jacobson _).zero_mem)
    obtain ⟨r, hne, hidem⟩ := isSemipotentRing_iff_exists_mul_right.mp ‹_› a ha
    refine ⟨Ideal.Quotient.mk (Ring.jacobson R) r, ?_, by
      rw [← map_mul]; exact hidem.map _⟩
    rw [← map_mul]
    intro h0
    have hmem : a * r ∈ Ring.jacobson R := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hu : IsUnit (1 - a * r) := by
      simpa [sub_eq_add_neg] using
        TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem (-1)
    exact hne (sub_eq_self.mp ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp hidem.one_sub))

private theorem isReduced_of_jacobson_eq_bot_of_isUURing_of_isSemipotentRing
    {S : Type*} [Ring S] (hJ : Ring.jacobson S = ⊥) [IsUURing S] [IsSemipotentRing S] :
    IsReduced S := by
  refine (isReduced_iff_pow_one_lt 2 (by decide)).mpr fun x hx2 ↦ ?_
  by_contra hx0
  have hxJ : x ∉ Ring.jacobson S := by rwa [hJ, Ideal.mem_bot]
  obtain ⟨y, he0, he⟩ := isSemipotentRing_iff_exists_mul_left.mp ‹_› x hxJ
  let e : S := y * x
  change e ≠ 0 at he0
  change IsIdempotentElem e at he
  have hx_sq : x * x = 0 := sq x ▸ hx2
  have hex : e * x = 0 := by rw [show e = y * x by rfl, mul_assoc, hx_sq, mul_zero]
  let p : S := (1 - e) * x * e
  let q : S := e * y * (1 - e)
  let f : S := p * q
  have h1ex : (1 - e) * x = x := by rw [sub_mul, one_mul, hex, sub_zero]
  have hqp : q * p = e := by
    calc q * p = e * y * ((1 - e) * (1 - e)) * x * e := by simp only [p, q, mul_assoc]
      _ = e * y * ((1 - e) * x) * e := by rw [he.one_sub.eq]; simp only [mul_assoc]
      _ = e * (y * x) * e := by rw [h1ex]; simp only [mul_assoc]
      _ = e := by change e * e * e = e; rw [he.eq, he.eq]
  have hep : e * p = 0 := by simp only [p, ← mul_assoc, he.mul_one_sub_self, zero_mul]
  have hpe : p * e = p := by simp only [p, mul_assoc, he.eq]
  have heq : e * q = q := by simp only [q, ← mul_assoc, he.eq]
  have hqe : q * e = 0 := by simp only [q, mul_assoc, he.one_sub_mul_self, mul_zero]
  have hpp : p * p = 0 := by
    calc p * p = (1 - e) * x * (e * (1 - e)) * x * e := by simp only [p, mul_assoc]
      _ = 0 := by rw [he.mul_one_sub_self, mul_zero, zero_mul, zero_mul]
  have hqq : q * q = 0 := by
    calc q * q = e * y * ((1 - e) * e) * y * (1 - e) := by simp only [q, mul_assoc]
      _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]
  have hef : e * f = 0 := by rw [show f = p * q by rfl, ← mul_assoc, hep, zero_mul]
  have hfe : f * e = 0 := by rw [show f = p * q by rfl, mul_assoc, hqe, mul_zero]
  have hfp : f * p = p := by rw [show f = p * q by rfl, mul_assoc, hqp, hpe]
  have hpf : p * f = 0 := by rw [show f = p * q by rfl, ← mul_assoc, hpp, zero_mul]
  have hqf : q * f = q := by rw [show f = p * q by rfl, ← mul_assoc, hqp, heq]
  have hfq : f * q = 0 := by rw [show f = p * q by rfl, mul_assoc, hqq, mul_zero]
  have hff : f * f = f := by calc f * f = p * (q * p) * q := by simp only [f, mul_assoc]
    _ = f := by rw [hqp, hpe]
  let u : S := 1 - f + p - q
  let v : S := 1 - e - p + q
  have hpq : p * q = f := rfl
  have huv : u * v = 1 := by
    calc (1 - f + p - q) * (1 - e - p + q)
        = (1 - f + p - q) - (e - f * e + p * e - q * e) - (p - f * p + p * p - q * p) +
            (q - f * q + p * q - q * q) := by noncomm_ring
      _ = 1 := by rw [hfe, hpe, hqe, hfp, hpp, hqp, hfq, hqq, hpq]; abel
  have hvu : v * u = 1 := by
    calc (1 - e - p + q) * (1 - f + p - q)
        = (1 - e - p + q) - (f - e * f - p * f + q * f) + (p - e * p - p * p + q * p) -
            (q - e * q - p * q + q * q) := by noncomm_ring
      _ = 1 := by rw [hef, hpf, hqf, hep, hpp, hqp, heq, hqq, hpq]; abel
  obtain ⟨n, hn, hun⟩ := IsUURing.isUnipotentElement_of_isUnit (isUnit_iff_exists.mpr ⟨v, huv, hvu⟩)
  have hnil_u1 : IsNilpotent (u - 1) := (sub_eq_of_eq_add' hun).symm ▸ hn
  let w : S := -p + q - e
  have hu1 : u - 1 = -f + p - q := by simp only [u]; abel
  have huw : (u - 1) * w = f + e := by
    calc (u - 1) * w = (-f + p - q) * (-p + q - e) := by rw [hu1]
      _ = (f * p - p * p + q * p) - (f * q - p * q + q * q) +
            (f * e - p * e + q * e) := by noncomm_ring
      _ = f + e := by rw [hfp, hpp, hqp, hfq, hqq, hpq, hfe, hpe, hqe]; abel
  have hwu : w * (u - 1) = f + e := by
    calc w * (u - 1) = (-p + q - e) * (-f + p - q) := by rw [hu1]
      _ = (p * f - q * f + e * f) - (p * p - q * p + e * p) +
            (p * q - q * q + e * q) := by noncomm_ring
      _ = f + e := by rw [hpf, hqf, hef, hpp, hqp, hep, hqq, heq, hpq]; abel
  have hfe_nil : IsNilpotent (f + e) := by
    obtain ⟨k, hk⟩ := hnil_u1
    have hcomm : Commute (u - 1) w := huw.trans hwu.symm
    exact ⟨k, by rw [← huw, hcomm.mul_pow, hk, zero_mul]⟩
  have hfe_idem : IsIdempotentElem (f + e) := by
    rw [IsIdempotentElem, add_mul, mul_add, mul_add, hff, hfe, hef, he.eq, add_zero, zero_add]
  have hfe0 : f + e = 0 := hfe_idem.eq_zero_of_isNilpotent hfe_nil
  exact he0 (by calc e = f * e + e * e := by rw [hfe, he.eq, zero_add]
    _ = (f + e) * e := (add_mul f e e).symm
    _ = 0 := by rw [hfe0, zero_mul])

private theorem mul_eq_one_of_isReduced {S : Type*} [Ring S] [IsReduced S] {u v : S}
    (hvu : v * u = 1) : u * v = 1 := by
  let y : S := 1 - u * v
  have hyu : y * u = 0 := by
    calc (1 - u * v) * u = u - u * (v * u) := by noncomm_ring
      _ = 0 := by rw [hvu, mul_one, sub_self]
  have huy : u * y = 0 := IsReduced.eq_zero _ ⟨2, by
    calc (u * y) ^ 2 = u * (y * u) * y := by rw [sq]; simp only [mul_assoc]
      _ = 0 := by rw [hyu, mul_zero, zero_mul]⟩
  have hy0 : y = 0 := by
    calc y = (v * u) * y := by rw [hvu, one_mul]
      _ = v * (u * y) := mul_assoc v u y
      _ = 0 := by rw [huy, mul_zero]
  exact (sub_eq_zero.mp hy0).symm

private theorem sq_eq_self_of_jacobson_eq_bot_of_isUURing_of_isSemipotentRing
    {S : Type*} [Ring S] (hJ : Ring.jacobson S = ⊥) [IsUURing S] [IsSemipotentRing S]
    (a : S) : a ^ 2 = a := by
  have hred : IsReduced S := isReduced_of_jacobson_eq_bot_of_isUURing_of_isSemipotentRing hJ
  have hunit1 : ∀ u : S, IsUnit u → u = 1 := fun u hu ↦ by
    obtain ⟨n, hn, rfl⟩ := IsUURing.isUnipotentElement_of_isUnit hu
    rw [hred.eq_zero n hn, add_zero]
  by_contra ha
  have haJ : a ^ 2 - a ∉ Ring.jacobson S := by
    rw [hJ, Ideal.mem_bot]
    exact sub_ne_zero.mpr ha
  obtain ⟨r, he0, he⟩ := isSemipotentRing_iff_exists_mul_left.mp ‹_› (a ^ 2 - a) haJ
  let e : S := r * (a ^ 2 - a)
  change e ≠ 0 at he0
  change IsIdempotentElem e at he
  have hec : ∀ z : S, e * z = z * e := fun z ↦
    (Subring.mem_center_iff.mp (IsIdempotentElem.mem_center_of_isReduced he) z).symm
  let u₁ : S := (1 - e) + e * a
  let v₁ : S := (1 - e) + e * r * (a - 1)
  have hv₁u₁ : v₁ * u₁ = 1 := by
    have ht1 : (e * r * (a - 1)) * (1 - e) = 0 := by
      calc (e * r * (a - 1)) * (1 - e) = (r * (a - 1) * e) * (1 - e) := by
            rw [hec r, mul_assoc r e (a - 1), hec (a - 1), ← mul_assoc]
        _ = r * (a - 1) * (e * (1 - e)) := mul_assoc _ _ _
        _ = 0 := by rw [he.mul_one_sub_self, mul_zero]
    have ht2 : (1 - e) * (e * a) = 0 := by
      rw [← mul_assoc, he.one_sub_mul_self, zero_mul]
    have ht3 : (e * r * (a - 1)) * (e * a) = e := by
      calc (e * r * (a - 1)) * (e * a) = e * r * ((a - 1) * e * a) := by simp only [mul_assoc]
        _ = e * r * (e * (a - 1) * a) := by rw [← hec (a - 1)]
        _ = e * (r * (e * (a ^ 2 - a))) := by rw [sq]; noncomm_ring
        _ = e * (r * ((a ^ 2 - a) * e)) := by rw [hec (a ^ 2 - a)]
        _ = e * (e * e) := by simp only [e, mul_assoc]
        _ = e := by rw [he.eq, he.eq]
    calc ((1 - e) + e * r * (a - 1)) * ((1 - e) + e * a)
        = (1 - e) * (1 - e) + (1 - e) * (e * a) +
            (e * r * (a - 1)) * (1 - e) + (e * r * (a - 1)) * (e * a) := by noncomm_ring
      _ = 1 := by rw [he.one_sub.eq, ht2, ht1, ht3]; abel
  have hu₁ : u₁ = 1 := hunit1 u₁ (isUnit_iff_exists.mpr ⟨v₁, mul_eq_one_of_isReduced hv₁u₁, hv₁u₁⟩)
  have hea : e * a = e := by
    have hmul := congrArg (e * ·) hu₁
    rw [mul_one] at hmul
    calc e * a = (e * (1 - e)) + (e * e) * a := by rw [he.mul_one_sub_self, he.eq, zero_add]
      _ = e * u₁ := by simp only [u₁, mul_add, mul_assoc]
      _ = e := hmul
  have hea2 : e * (a ^ 2 - a) = 0 := by
    rw [mul_sub, sq, ← mul_assoc, hea, hea, sub_self]
  have he_sq0 : e * e = 0 := by
    calc e * e = e * (r * (a ^ 2 - a)) := rfl
      _ = r * (e * (a ^ 2 - a)) := by rw [← mul_assoc, hec r, mul_assoc]
      _ = 0 := by rw [hea2, mul_zero]
  exact he0 (he.eq ▸ he_sq0)

/-- Every semipotent UU ring is strongly nil-clean. -/
theorem isStronglyNilCleanRing_of_isUURing_of_isSemipotentRing {R : Type*} [Ring R]
    [IsUURing R] [IsSemipotentRing R] : Ring.IsStronglyNilCleanRing R := by
  have hJ_nil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := fun _ hx ↦
    isNilpotent_of_mem_jacobson_of_isUURing hx
  have _ : IsUURing (R ⧸ Ring.jacobson R) := isUURing_quotient_jacobson
  have _ : IsSemipotentRing (R ⧸ Ring.jacobson R) := isSemipotentRing_quotient_jacobson
  have hbool : ∀ a : R, a ^ 2 - a ∈ Ring.jacobson R := fun a ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow]
    exact sub_eq_zero.mpr
      (sq_eq_self_of_jacobson_eq_bot_of_isUURing_of_isSemipotentRing
        (Ring.jacobson_quotient_jacobson R) _)
  exact Ring.isStronglyNilCleanRing_of_sq_sub_self_mem_of_isNil (Ring.jacobson R) hJ_nil hbool

private theorem isSemipotentRing_of_isWeaklyExchangeRing_of_isUURing {R : Type*} [Ring R]
    [IsWeaklyExchangeRing R] [IsUURing R] : IsSemipotentRing R := by
  have h2J : (2 : R) ∈ Ring.jacobson R := two_mem_jacobson_of_isUURing
  refine isSemipotentRing_iff_exists_mul_right.mpr fun a ha ↦ ?_
  obtain ⟨y, hy⟩ := not_forall.mp
    ((TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right).not.mp ha)
  have hex : ∃ t : R, ∀ w : R, (1 - a * t) * w ≠ 1 := by
    by_contra hno
    push Not at hno
    obtain ⟨w, hw⟩ := hno (-y)
    have h1ayw : (1 + a * y) * w = 1 := by simpa [mul_neg, sub_neg_eq_add] using hw
    have hw_eq : w = 1 - a * (y * w) := by
      have hexp : 1 = w + a * (y * w) := by
        calc 1 = (1 + a * y) * w := h1ayw.symm
          _ = w + a * (y * w) := by noncomm_ring
      exact eq_sub_of_add_eq hexp.symm
    obtain ⟨w', hw'⟩ := hno (y * w)
    rw [← hw_eq] at hw'
    have hw'_eq : 1 + a * y = w' := by
      calc 1 + a * y = (1 + a * y) * (w * w') := by rw [hw', mul_one]
        _ = ((1 + a * y) * w) * w' := (mul_assoc _ _ _).symm
        _ = w' := by rw [h1ayw, one_mul]
    exact hy (isUnit_iff_exists.mpr ⟨w, h1ayw, hw'_eq.symm ▸ hw'⟩)
  obtain ⟨t, ht⟩ := hex
  obtain ⟨e, r, s, he, her, h1e⟩ := IsWeaklyExchangeRing.isWeaklyExchangeElem (a * t)
  refine ⟨t * r, ?_, by rwa [← mul_assoc, ← her]⟩
  rw [← mul_assoc, ← her]
  intro he0
  rcases h1e with hsub | hadd
  · rw [he0, sub_zero] at hsub
    exact ht s hsub.symm
  · rw [he0, sub_zero] at hadd
    have hprod_unit : IsUnit ((1 - a * t) * s) := by
      have heq : (1 - a * t) * s = 1 + (-(a * t * s)) * 2 := by
        calc (1 - a * t) * s = (1 + a * t) * s - 2 * (a * t * s) := by noncomm_ring
          _ = 1 - (a * t * s) * 2 := by rw [← hadd, (Commute.ofNat_left 2 _).eq]
          _ = 1 + (-(a * t * s)) * 2 := by rw [neg_mul, sub_eq_add_neg]
      rw [heq]
      exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h2J (-(a * t * s))
    obtain ⟨u, hu⟩ := hprod_unit
    exact ht (s * ↑u⁻¹) (by rw [← mul_assoc, ← hu, u.mul_inv])

/-- A ring `R` is strongly nil-clean if and only if `R` is both GWNC and UU. -/
theorem isStronglyNilCleanRing_iff_isGWNCRing_and_isUURing {R : Type*} [Ring R] :
    Ring.IsStronglyNilCleanRing R ↔ IsGWNCRing R ∧ IsUURing R := by
  refine ⟨fun h ↦ ⟨inferInstance, ⟨fun u hu ↦ ?_⟩⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · exact (Ring.isStronglyNilCleanElement_iff_isUnipotentElement_of_isUnit hu).mp
      (Ring.IsStronglyNilCleanRing.isStronglyNilCleanElement u)
  · have _ : IsWeaklyExchangeRing R := inferInstance
    have _ : IsSemipotentRing R := isSemipotentRing_of_isWeaklyExchangeRing_of_isUURing
    exact isStronglyNilCleanRing_of_isUURing_of_isSemipotentRing

/-- Every strongly nil-clean ring is strongly $\pi$-regular. -/
theorem isStronglyPiRegular_of_isStronglyNilCleanRing {R : Type*} [Ring R]
    [Ring.IsStronglyNilCleanRing R] : IsStronglyPiRegular R where
  exists_commute_pow_eq_mul_pow_succ a := by
    obtain ⟨e, q, he, hq, hceq, ha⟩ := Ring.IsStronglyNilCleanRing.isStronglyNilCleanElement a
    have ⟨m, hm⟩ := hq
    let n : ℕ := max m 1
    have hqn : q ^ n = 0 := pow_eq_zero_of_le (le_max_left m 1) hm
    have hcomm_ea : Commute e a := by
      rw [ha]; exact (Commute.refl e).add_right hceq
    have h1eq : (1 - e) * a = (1 - e) * q := by
      rw [ha, mul_add, he.one_sub_mul_self, zero_add]
    have h1e_pow : (1 - e) ^ n = 1 - e := by
      have : n = (n - 1) + 1 := by omega
      exact this ▸ he.one_sub.pow_succ_eq (n - 1)
    have hcomm_1ea : Commute (1 - e) a := (Commute.one_left a).sub_left hcomm_ea
    have hcomm_1eq : Commute (1 - e) q := (Commute.one_left q).sub_left hceq
    have han : a ^ n = e * a ^ n := by
      rw [← sub_eq_zero]
      calc a ^ n - e * a ^ n = (1 - e) ^ n * a ^ n := by rw [h1e_pow]; noncomm_ring
        _ = ((1 - e) * q) ^ n := by rw [← hcomm_1ea.mul_pow n, h1eq]
        _ = 0 := by rw [hcomm_1eq.mul_pow n, hqn, mul_zero]
    obtain ⟨u, hu⟩ := IsNilpotent.isUnit_one_add hq
    have hcomm_eu : Commute e (u : R) := by rw [hu]; exact (Commute.one_right e).add_right hceq
    have hcomm_au : Commute a (u : R) := by
      rw [ha, hu]
      exact ((Commute.one_right e).add_right hceq).add_left
        ((Commute.one_right q).add_right (Commute.refl q))
    refine ⟨n, le_max_right m 1, e * ↑u⁻¹,
      hcomm_ea.symm.mul_right hcomm_au.units_inv_right, ?_⟩
    have hea : e * a = e * (u : R) := by rw [ha, hu, mul_add, mul_add, he.eq, mul_one]
    have hcea : (e * ↑u⁻¹) * (e * a) = e := by
      calc (e * ↑u⁻¹) * (e * a)
          = e * ((↑u⁻¹ : R) * e) * (u : R) := by rw [hea]; simp only [mul_assoc]
        _ = (e * e) * ((↑u⁻¹ : R) * (u : R)) := by
            rw [← hcomm_eu.units_inv_right.eq]; simp only [mul_assoc]
        _ = e := by rw [he.eq, u.inv_mul, mul_one]
    calc a ^ n = ((e * ↑u⁻¹) * (e * a)) * a ^ n := by rw [hcea, ← han]
      _ = (e * ↑u⁻¹) * (a * (e * a ^ n)) := by
          rw [mul_assoc (e * ↑u⁻¹) (e * a) (a ^ n), mul_assoc e a (a ^ n),
            ← mul_assoc a e (a ^ n), ← hcomm_ea.eq]
          simp only [mul_assoc]
      _ = (e * ↑u⁻¹) * a ^ (n + 1) := by rw [← han, pow_succ']

/-- Every strongly $\pi$-regular ring is strongly clean. -/
theorem isStronglyCleanRing_of_isStronglyPiRegular {R : Type*} [Ring R]
    [IsStronglyPiRegular R] : Ring.IsStronglyCleanRing R where
  isStronglyCleanElem a := by
    obtain ⟨m, hm1, c, hac, ham⟩ := IsStronglyPiRegular.exists_commute_pow_eq_mul_pow_succ a
    have ham2 : a ^ m = c ^ m * a ^ (m + m) := pow_eq_pow_mul_pow_add ham m
    let e : R := c ^ m * a ^ m
    have he : IsIdempotentElem e := by
      rw [IsIdempotentElem]
      calc (c ^ m * a ^ m) * (c ^ m * a ^ m)
          = c ^ m * (a ^ m * c ^ m) * a ^ m := by simp only [mul_assoc]
        _ = c ^ m * (c ^ m * a ^ (m + m)) := by
            rw [((hac.pow_left m).pow_right m).eq, pow_add]; simp only [mul_assoc]
        _ = c ^ m * a ^ m := by rw [← ham2]
    have hae : Commute a e := (hac.pow_right m).mul_right ((Commute.refl a).pow_right m)
    have hce : Commute c e := ((Commute.refl c).pow_right m).mul_right (hac.symm.pow_right m)
    have hae_1e : Commute (1 - e) a := (Commute.one_left a).sub_left hae.symm
    have hae_1er : Commute a (1 - e) := hae_1e.symm
    have hce_1er : Commute c (1 - e) := (Commute.one_right c).sub_right hce
    have haem : a ^ m = e * a ^ m := by rw [mul_assoc, ← pow_add, ← ham2]
    let n : R := (1 - e) * a
    have h1e_pow : (1 - e) ^ m = 1 - e := by
      have : m = (m - 1) + 1 := by omega
      exact this ▸ he.one_sub.pow_succ_eq (m - 1)
    have hn : IsNilpotent n :=
      ⟨m, by rw [show n = (1 - e) * a by rfl, hae_1e.mul_pow m, h1e_pow,
        sub_mul, one_mul, ← haem, sub_self]⟩
    obtain ⟨w, hw⟩ := IsNilpotent.isUnit_one_sub hn
    have hcomm_1ew : Commute (1 - e) (w : R) := by
      rw [hw]
      have h1en : (1 - e) * n = n := by rw [show n = (1 - e) * a by rfl, ← mul_assoc, he.one_sub.eq]
      have hn1e : n * (1 - e) = n := by
        rw [show n = (1 - e) * a by rfl, mul_assoc (1 - e) a (1 - e), ← hae_1e.eq,
          ← mul_assoc (1 - e) (1 - e) a, he.one_sub.eq]
      exact (Commute.one_right (1 - e)).sub_right (h1en.trans hn1e.symm)
    have hcomm_1e_winv : Commute (1 - e) (↑w⁻¹ : R) := hcomm_1ew.units_inv_right
    have heac : (e * a) * (e * c) = e := by
      calc (e * a) * (e * c) = e * ((a * e) * c) := by
            rw [mul_assoc e a (e * c), ← mul_assoc a e c]
        _ = (e * e) * (a * c) := by
            rw [hae.eq, ← mul_assoc e (e * a) c, ← mul_assoc e e a, mul_assoc (e * e) a c]
        _ = c ^ m * (a ^ m * (c * a)) := by rw [he.eq, hac.eq]; simp only [e, mul_assoc]
        _ = c ^ m * (c * a ^ (m + 1)) := by
            rw [← mul_assoc (a ^ m) c a, (hac.pow_left m).eq, mul_assoc, pow_succ]
        _ = e := by rw [← ham]
    have heca : (e * c) * (e * a) = e := by
      calc (e * c) * (e * a) = e * ((c * e) * a) := by
            rw [mul_assoc e c (e * a), ← mul_assoc c e a]
        _ = (e * e) * (c * a) := by
            rw [hce.eq, ← mul_assoc e (e * c) a, ← mul_assoc e e c, mul_assoc (e * e) c a]
        _ = (e * e) * (a * c) := by rw [hac.eq]
        _ = (e * (e * a)) * c := by rw [← mul_assoc (e * e) a c, mul_assoc e e a]
        _ = (e * (a * e)) * c := by rw [← hae.eq]
        _ = (e * a) * (e * c) := by rw [← mul_assoc e a e, mul_assoc (e * a) e c]
        _ = e := heac
    let u : R := a - (1 - e)
    let v : R := e * c - (1 - e) * ↑w⁻¹
    have hu_decomp : u = e * a - (1 - e) * (w : R) := by
      rw [hw]
      have h1en : (1 - e) * n = n := by rw [show n = (1 - e) * a by rfl, ← mul_assoc, he.one_sub.eq]
      calc a - (1 - e) = e * a + n - (1 - e) := by simp only [n]; noncomm_ring
        _ = e * a - ((1 - e) - (1 - e) * n) := by rw [h1en]; abel
        _ = e * a - (1 - e) * (1 - n) := by rw [mul_sub, mul_one]
    have hcross_r : ∀ x y : R, Commute x (1 - e) → (e * x) * ((1 - e) * y) = 0 := fun x y hx ↦ by
      rw [mul_assoc e x ((1 - e) * y), ← mul_assoc x (1 - e) y, hx.eq, mul_assoc (1 - e) x y,
        ← mul_assoc e (1 - e) (x * y), he.mul_one_sub_self, zero_mul]
    have hcross_l : ∀ x y : R, Commute (1 - e) x → ((1 - e) * x) * (e * y) = 0 := fun x y hx ↦ by
      rw [hx.eq, mul_assoc x (1 - e) (e * y), ← mul_assoc (1 - e) e y,
        he.one_sub_mul_self, zero_mul, mul_zero]
    have hdiag1e : ∀ x y : R, Commute (1 - e) x → x * y = 1 →
        ((1 - e) * x) * ((1 - e) * y) = 1 - e := fun x y hx hxy ↦ by
      rw [mul_assoc (1 - e) x ((1 - e) * y), ← mul_assoc x (1 - e) y, ← hx.eq,
        mul_assoc (1 - e) x y, ← mul_assoc (1 - e) (1 - e) (x * y), he.one_sub.eq, hxy, mul_one]
    have huv : u * v = 1 := by
      rw [hu_decomp]
      calc (e * a - (1 - e) * (w : R)) * (e * c - (1 - e) * ↑w⁻¹)
          = (e * a) * (e * c) - (e * a) * ((1 - e) * ↑w⁻¹) -
              ((1 - e) * (w : R)) * (e * c) + ((1 - e) * (w : R)) * ((1 - e) * ↑w⁻¹) := by
            noncomm_ring
        _ = 1 := by
            rw [heac, hcross_r a ↑w⁻¹ hae_1er, hcross_l (w : R) c hcomm_1ew,
              hdiag1e (w : R) ↑w⁻¹ hcomm_1ew w.mul_inv]
            abel
    have hvu : v * u = 1 := by
      rw [hu_decomp]
      calc (e * c - (1 - e) * ↑w⁻¹) * (e * a - (1 - e) * (w : R))
          = (e * c) * (e * a) - (e * c) * ((1 - e) * (w : R)) -
              ((1 - e) * ↑w⁻¹) * (e * a) + ((1 - e) * ↑w⁻¹) * ((1 - e) * (w : R)) := by
            noncomm_ring
        _ = 1 := by
            rw [heca, hcross_r c (w : R) hce_1er, hcross_l ↑w⁻¹ a hcomm_1e_winv,
              hdiag1e ↑w⁻¹ (w : R) hcomm_1e_winv w.inv_mul]
            abel
    refine ⟨1 - e, u, he.one_sub, isUnit_iff_exists.mpr ⟨v, huv, hvu⟩, ?_,
      (add_sub_cancel (1 - e) a).symm⟩
    exact hae_1e.sub_right (Commute.refl (1 - e))

/-- Over any UU ring `R`, the following nine conditions are equivalent: strongly clean, strongly
nil-clean, GSNC, strongly $\pi$-regular, GNC, GWNC, semipotent, weakly clean, and weakly
exchange. -/
theorem isUURing_equivalences_tfae (R : Type*) [Ring R] [IsUURing R] :
    List.TFAE
      [Ring.IsStronglyCleanRing R,
       Ring.IsStronglyNilCleanRing R,
       IsGSNCRing R,
       IsStronglyPiRegular R,
       IsGNCRing R,
       IsGWNCRing R,
       IsSemipotentRing R,
       IsWeaklyCleanRing R,
       IsWeaklyExchangeRing R] := by
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 1 := fun _ ↦ inferInstance
  tfae_have 1 → 8 := fun _ ↦ inferInstance
  tfae_have 8 → 9 := fun _ ↦ inferInstance
  tfae_have 9 → 7 := fun _ ↦ isSemipotentRing_of_isWeaklyExchangeRing_of_isUURing
  tfae_have 7 → 2 := fun _ ↦ isStronglyNilCleanRing_of_isUURing_of_isSemipotentRing
  tfae_have 2 → 5 := fun _ ↦ inferInstance
  tfae_have 5 → 6 := fun _ ↦ inferInstance
  tfae_have 6 → 8 := fun _ ↦ inferInstance
  tfae_have 2 → 4 := fun _ ↦ isStronglyPiRegular_of_isStronglyNilCleanRing
  tfae_have 4 → 1 := fun _ ↦ isStronglyCleanRing_of_isStronglyPiRegular
  tfae_finish

end UURingsAndSemipotency

/-! ### WUU Rings and Strongly Weakly Nil-Clean Rings -/

section WUURingsAndStronglyWeaklyNilClean

private theorem isWUURing_quotient_jacobson {R : Type*} [Ring R] [IsWUURing R] :
    IsWUURing (R ⧸ Ring.jacobson R) where
  exists_isNilpotent_of_isUnit u hu := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨n, hn, rfl | rfl⟩ :=
      IsWUURing.exists_isNilpotent_of_isUnit (Ring.isUnit_quotient_jacobson_iff.mp hu)
    · exact ⟨Ideal.Quotient.mk (Ring.jacobson R) n, hn.map _, Or.inl (by simp)⟩
    · exact ⟨Ideal.Quotient.mk (Ring.jacobson R) n, hn.map _, Or.inr (by simp)⟩

private theorem eq_zero_of_commute_of_isNilpotent_of_jacobson_eq_bot {A : Type*} [Ring A]
    (hJ : Ring.jacobson A = ⊥) {c : A} (hc_nil : IsNilpotent c)
    (hc_comm : ∀ y : A, Commute c y) : c = 0 := by
  have hmem : c ∈ Ring.jacobson A :=
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
      (hc_comm y).symm.isNilpotent_mul_left hc_nil
  rwa [hJ, Ideal.mem_bot] at hmem

private theorem two_trichotomy_of_jacobson_eq_bot_of_isGWNCRing {A : Type*} [Ring A]
    (hJ : Ring.jacobson A = ⊥) [IsGWNCRing A] :
    IsUnit (2 : A) ∨ (2 : A) = 0 ∨ (6 : A) = 0 := by
  by_cases h2 : IsUnit (2 : A)
  · exact Or.inl h2
  · obtain ⟨e, he, hsub | hadd⟩ := IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit h2
    · have h1eu : IsUnit (1 - e) := by
        have h : 1 - e = (2 - e) - 1 := by rw [← one_add_one_eq_two]; noncomm_ring
        exact h ▸ hsub.isUnit_sub_one
      have he0 : e = 0 :=
        sub_eq_self.mp ((IsIdempotentElem.iff_eq_one_of_isUnit h1eu).mp he.one_sub)
      rw [he0, sub_zero] at hsub
      exact Or.inr (Or.inl (eq_zero_of_commute_of_isNilpotent_of_jacobson_eq_bot hJ hsub
        (Commute.ofNat_left 2)))
    · have hprod : (2 + e) * (3 - e) = (6 : A) := by
        calc (2 + e) * (3 - e) = 6 + e - e * e := by
              rw [← one_add_one_eq_two, show (3 : A) = 1 + 1 + 1 by norm_num,
                show (6 : A) = 1 + 1 + 1 + 1 + 1 + 1 by norm_num]
              noncomm_ring
          _ = 6 := by rw [he.eq, add_sub_cancel_right]
      have hcomm : Commute (2 + e) (3 - e) :=
        ((Commute.ofNat_left 2 3).sub_right (Commute.ofNat_left 2 e)).add_left
          ((Commute.ofNat_right e 3).sub_right (Commute.refl e))
      have h6nil : IsNilpotent (6 : A) := hprod ▸ hcomm.isNilpotent_mul_right hadd
      exact Or.inr (Or.inr (eq_zero_of_commute_of_isNilpotent_of_jacobson_eq_bot hJ h6nil
        (Commute.ofNat_left 6)))

private theorem sq_eq_self_or_neg_sq_eq_neg_self_of_isUnit_two {A : Type*} [Ring A]
    (hJ : Ring.jacobson A = ⊥) [IsGWNCRing A] [IsWUURing A] (h2 : IsUnit (2 : A)) (z : A) :
    z ^ 2 = z ∨ (-z) ^ 2 = -z := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact Or.inl (Subsingleton.elim _ _)
  · obtain ⟨n₂, hn₂, h2eq | h2eq⟩ := IsWUURing.exists_isNilpotent_of_isUnit h2
    · have h1nil : IsNilpotent (1 : A) := by
        have : n₂ = 1 := by
          calc n₂ = (n₂ + 1) - 1 := by abel
            _ = (2 : A) - 1 := by rw [← h2eq]
            _ = 1 := by norm_num
        exact this ▸ hn₂
      exact absurd IsIdempotentElem.one.eq_zero_of_isNilpotent (fun h ↦ zero_ne_one (h h1nil).symm)
    · have h3nil : IsNilpotent (3 : A) := by
        have : n₂ = 3 := by
          calc n₂ = (n₂ - 1) + 1 := by abel
            _ = (2 : A) + 1 := by rw [← h2eq]
            _ = 3 := by norm_num
        exact this ▸ hn₂
      have h3 : (3 : A) = 0 :=
        eq_zero_of_commute_of_isNilpotent_of_jacobson_eq_bot hJ h3nil (Commute.ofNat_left 3)
      have hidem : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1 := fun e he ↦ by
        have hsq : (2 * e - 1) * (2 * e - 1) = 1 := by
          calc (2 * e - 1) * (2 * e - 1) = 4 * (e * e) - 4 * e + 1 := by noncomm_ring
            _ = 1 := by rw [he.eq]; noncomm_ring
        obtain ⟨n, hn, hneq | hneq⟩ :=
          IsWUURing.exists_isNilpotent_of_isUnit (isUnit_iff_exists.mpr ⟨2 * e - 1, hsq, hsq⟩)
        · have h1e : 1 - e = n := by
            calc 1 - e = 3 * (e - 1) + (1 - e) := by rw [h3, zero_mul, zero_add]
              _ = (2 * e - 1) - 1 := by
                  rw [show (3 : A) = 1 + 1 + 1 by norm_num, ← one_add_one_eq_two]; noncomm_ring
              _ = n := by rw [hneq]; abel
          exact Or.inr (sub_eq_zero.mp (he.one_sub.eq_zero_of_isNilpotent (h1e.symm ▸ hn))).symm
        · have heneg : -e = n := by
            calc -e = 3 * e - e := by rw [h3, zero_mul, zero_sub]
              _ = (2 * e - 1) + 1 := by
                  rw [show (3 : A) = 1 + 1 + 1 by norm_num, ← one_add_one_eq_two]; noncomm_ring
              _ = n := by rw [hneq]; abel
          have hnil : IsNilpotent e := by
            have := hn.neg
            rwa [← heneg, neg_neg] at this
          exact Or.inl (he.eq_zero_of_isNilpotent hnil)
      have hloc : IsLocalRing A :=
        ((isGWNCRing_iff_isLocalRing_of_idempotent_eq_zero_or_one hidem).mp inferInstance).1
      have hnz_unit : ∀ y : A, y ≠ 0 → IsUnit y := fun y hy ↦ by
        have hyJ : y ∉ Ring.jacobson A := by rwa [hJ, Ideal.mem_bot]
        by_contra hnu
        exact hyJ (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hnu)
      have hred : ∀ n : A, IsNilpotent n → n = 0 := fun n hn ↦ by
        by_contra hn0
        obtain ⟨k, hk⟩ := hn
        have hu : IsUnit (n ^ k) := (hnz_unit n hn0).pow k
        rw [hk] at hu
        exact not_isUnit_zero hu
      by_cases hz : z = 0
      · exact Or.inl (by simp [hz])
      · obtain ⟨n, hn, hzeq | hzeq⟩ := IsWUURing.exists_isNilpotent_of_isUnit (hnz_unit z hz)
        · rw [hred n hn, zero_add] at hzeq; exact Or.inl (by simp [hzeq])
        · rw [hred n hn, zero_sub] at hzeq; exact Or.inr (by simp [hzeq])

private theorem sq_eq_self_of_two_eq_zero {A : Type*} [Ring A] (hJ : Ring.jacobson A = ⊥)
    [IsGWNCRing A] [IsWUURing A] (h2 : (2 : A) = 0) (z : A) : z ^ 2 = z := by
  have hm1 : (-1 : A) = 1 := neg_eq_iff_add_eq_zero.mpr (by simpa [one_add_one_eq_two] using h2)
  have _ : IsUURing A := ⟨fun u hu ↦ by
    obtain ⟨n, hn, rfl | rfl⟩ := IsWUURing.exists_isNilpotent_of_isUnit hu
    · exact ⟨n, hn, add_comm n 1⟩
    · exact ⟨n, hn, by rw [sub_eq_add_neg, hm1, add_comm]⟩⟩
  have _ : IsWeaklyExchangeRing A := inferInstance
  have _ : IsSemipotentRing A := isSemipotentRing_of_isWeaklyExchangeRing_of_isUURing
  exact sq_eq_self_of_jacobson_eq_bot_of_isUURing_of_isSemipotentRing hJ z

private def cornerProdRingEquiv {A : Type*} [Ring A] {e : A} (he : IsIdempotentElem e)
    (hce : ∀ x : A, Commute e x) : A ≃+* he.Corner × he.one_sub.Corner where
  toFun a := (he.compress a, he.one_sub.compress a)
  invFun p := p.1.1 + p.2.1
  left_inv a := by
    simp only [IsIdempotentElem.val_compress]
    have hc1 : ∀ x : A, Commute (1 - e) x := fun x ↦ (Commute.one_left x).sub_left (hce x)
    have h1 : e * a * e = (e * e) * a := by rw [mul_assoc, ← (hce a).eq, mul_assoc]
    have h2 : (1 - e) * a * (1 - e) = ((1 - e) * (1 - e)) * a := by
      rw [mul_assoc (1 - e) a (1 - e), ← (hc1 a).eq, mul_assoc]
    rw [h1, h2, he.eq, he.one_sub.eq, ← add_mul, add_sub_cancel, one_mul]
  right_inv p := Prod.ext (Subtype.ext <| by
    simp only [IsIdempotentElem.val_compress]
    rw [mul_add, add_mul, he.mul_corner_val, he.corner_val_mul]
    have h0 : e * p.2.1 * e = 0 := by
      rw [← he.one_sub.mul_corner_val p.2, ← mul_assoc e (1 - e), he.mul_one_sub_self,
        zero_mul, zero_mul]
    rw [h0, add_zero]) (Subtype.ext <| by
    simp only [IsIdempotentElem.val_compress]
    rw [mul_add, add_mul, he.one_sub.mul_corner_val, he.one_sub.corner_val_mul]
    have h0 : (1 - e) * p.1.1 * (1 - e) = 0 := by
      rw [← he.mul_corner_val p.1, ← mul_assoc (1 - e) e, he.one_sub_mul_self,
        zero_mul, zero_mul]
    rw [h0, zero_add])
  map_mul' a b := Prod.ext (Subtype.ext <| by
    rw [Prod.fst_mul, IsIdempotentElem.Corner.val_mul, he.val_compress, he.val_compress,
      he.val_compress]
    have hc : ∀ x : A, e * x * e = e * x := fun x ↦ by
      rw [mul_assoc, ← (hce x).eq, ← mul_assoc, he.eq]
    rw [hc, hc, hc, mul_assoc e a (e * b), ← mul_assoc a e b, ← (hce a).eq,
      ← mul_assoc e (e * a) b, ← mul_assoc e e a, he.eq, mul_assoc]) (Subtype.ext <| by
    rw [Prod.snd_mul, IsIdempotentElem.Corner.val_mul, he.one_sub.val_compress,
      he.one_sub.val_compress, he.one_sub.val_compress]
    have hc1 : ∀ x : A, Commute (1 - e) x := fun x ↦ (Commute.one_left x).sub_left (hce x)
    have hc : ∀ x : A, (1 - e) * x * (1 - e) = (1 - e) * x := fun x ↦ by
      rw [mul_assoc, ← (hc1 x).eq, ← mul_assoc, he.one_sub.eq]
    rw [hc, hc, hc, mul_assoc (1 - e) a ((1 - e) * b), ← mul_assoc a (1 - e) b,
      ← (hc1 a).eq, ← mul_assoc (1 - e) ((1 - e) * a) b, ← mul_assoc (1 - e) (1 - e) a,
      he.one_sub.eq, mul_assoc])
  map_add' a b := Prod.ext (he.compress_add a b) (he.one_sub.compress_add a b)

private theorem forall_sq_eq_self_or_neg_sq_eq_neg_self_of_jacobson_eq_bot {A : Type*} [Ring A]
    (hJ : Ring.jacobson A = ⊥) [IsGWNCRing A] [IsWUURing A] :
    ∀ z : A, z ^ 2 = z ∨ (-z) ^ 2 = -z := by
  rcases two_trichotomy_of_jacobson_eq_bot_of_isGWNCRing hJ with h2u | h20 | h60
  · exact sq_eq_self_or_neg_sq_eq_neg_self_of_isUnit_two hJ h2u
  · exact fun z ↦ Or.inl (sq_eq_self_of_two_eq_zero hJ h20 z)
  · let e : A := 3
    have he : IsIdempotentElem e := by
      rw [IsIdempotentElem]
      calc (3 : A) * 3 = 6 + 3 := by norm_num
        _ = 3 := by rw [h60, zero_add]
    have hce : ∀ x : A, Commute e x := Commute.ofNat_left 3
    let eqv := cornerProdRingEquiv he hce
    let A₁ := he.Corner
    let A₂ := he.one_sub.Corner
    have hJ₁ : Ring.jacobson A₁ = ⊥ := by
      ext x; rw [IsIdempotentElem.mem_jacobson_corner_iff, hJ, Ideal.mem_bot, Ideal.mem_bot]
      exact ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
    have hJ₂ : Ring.jacobson A₂ = ⊥ := by
      ext x; rw [IsIdempotentElem.mem_jacobson_corner_iff, hJ, Ideal.mem_bot, Ideal.mem_bot]
      exact ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
    have hprod_gwnc : IsGWNCRing (A₁ × A₂) := (isGWNCRing_iff_of_ringEquiv eqv).mp inferInstance
    have hgwnc₁ : IsGWNCRing A₁ :=
      @IsGWNCRing.of_surjective (A₁ × A₂) A₁ _ _ hprod_gwnc (RingHom.fst A₁ A₂) Prod.fst_surjective
    have hgwnc₂ : IsGWNCRing A₂ :=
      @IsGWNCRing.of_surjective (A₁ × A₂) A₂ _ _ hprod_gwnc (RingHom.snd A₁ A₂) Prod.snd_surjective
    have hwuu₁ : IsWUURing A₁ := ⟨fun u hu ↦ by
      obtain ⟨n, hn, hneq | hneq⟩ := IsWUURing.exists_isNilpotent_of_isUnit
        ((Prod.isUnit_iff (x := (u, (1 : A₂))).mpr ⟨hu, isUnit_one⟩).map eqv.symm.toRingHom)
      · exact ⟨(eqv n).1, (hn.map eqv.toRingHom).map (RingHom.fst A₁ A₂),
          Or.inl (by simpa [map_add] using congrArg (fun p : A₁ × A₂ ↦ p.1) (congrArg eqv hneq))⟩
      · exact ⟨(eqv n).1, (hn.map eqv.toRingHom).map (RingHom.fst A₁ A₂),
          Or.inr (by simpa [map_sub] using congrArg (fun p : A₁ × A₂ ↦ p.1) (congrArg eqv hneq))⟩⟩
    have hwuu₂ : IsWUURing A₂ := ⟨fun u hu ↦ by
      obtain ⟨n, hn, hneq | hneq⟩ := IsWUURing.exists_isNilpotent_of_isUnit
        ((Prod.isUnit_iff (x := ((1 : A₁), u)).mpr ⟨isUnit_one, hu⟩).map eqv.symm.toRingHom)
      · exact ⟨(eqv n).2, (hn.map eqv.toRingHom).map (RingHom.snd A₁ A₂),
          Or.inl (by simpa [map_add] using congrArg (fun p : A₁ × A₂ ↦ p.2) (congrArg eqv hneq))⟩
      · exact ⟨(eqv n).2, (hn.map eqv.toRingHom).map (RingHom.snd A₁ A₂),
          Or.inr (by simpa [map_sub] using congrArg (fun p : A₁ × A₂ ↦ p.2) (congrArg eqv hneq))⟩⟩
    have h2_A1 : (2 : A₁) = 0 := Subtype.ext <| by
      rw [← one_add_one_eq_two, IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_one]
      calc e + e = 6 := by simp only [e]; norm_num
        _ = 0 := h60
    have h3_A2 : (3 : A₂) = 0 := Subtype.ext <| by
      rw [show (3 : A₂) = 1 + 1 + 1 by norm_num, IsIdempotentElem.Corner.val_add,
        IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_one]
      calc (1 - e) + (1 - e) + (1 - e) = -6 := by
            simp only [e]; rw [show (3 : A) = 1 + 1 + 1 by norm_num,
              show (6 : A) = 1 + 1 + 1 + 1 + 1 + 1 by norm_num]; noncomm_ring
        _ = 0 := by rw [h60, neg_zero]
    have h2u_A2 : IsUnit (2 : A₂) := by
      have h22 : (2 : A₂) * 2 = 1 := by
        calc (2 : A₂) * 2 = 3 + 1 := by norm_num
          _ = 1 := by rw [h3_A2, zero_add]
      exact isUnit_iff_exists.mpr ⟨2, h22, h22⟩
    intro z
    have hz1 : (eqv z).1 ^ 2 = (eqv z).1 :=
      @sq_eq_self_of_two_eq_zero A₁ _ hJ₁ hgwnc₁ hwuu₁ h2_A1 (eqv z).1
    have hneg_x1 : (-(eqv z).1) = (eqv z).1 := by
      rw [neg_eq_iff_add_eq_zero]
      calc (eqv z).1 + (eqv z).1 = (2 : A₁) * (eqv z).1 := (two_mul _).symm
        _ = 0 := by rw [h2_A1, zero_mul]
    rcases @sq_eq_self_or_neg_sq_eq_neg_self_of_isUnit_two A₂ _ hJ₂ hgwnc₂ hwuu₂ h2u_A2
        (eqv z).2 with hz2 | hz2
    · refine Or.inl (eqv.injective ?_)
      rw [map_pow]
      exact Prod.ext hz1 hz2
    · refine Or.inr (eqv.injective ?_)
      rw [map_pow, map_neg]
      exact Prod.ext
        (by change (-eqv z).1 ^ 2 = (-eqv z).1; rw [Prod.fst_neg, hneg_x1, hz1]) hz2

/-- A ring `R` is strongly weakly nil-clean if and only if `R` is both WUU and GWNC. -/
theorem isStronglyWeaklyNilCleanRing_iff_isWUURing_and_isGWNCRing {R : Type*} [Ring R] :
    IsStronglyWeaklyNilCleanRing R ↔ IsWUURing R ∧ IsGWNCRing R := by
  refine ⟨fun _ ↦ ⟨⟨fun u hu ↦ ?_⟩, inferInstance⟩, fun ⟨hwuu, hgwnc⟩ ↦ ⟨fun a ↦ ?_⟩⟩
  · rcases IsStronglyWeaklyNilCleanRing.isStronglyNilCleanElement_or_neg u with hpos | hneg
    · obtain ⟨n, hn, rfl⟩ :=
        (Ring.isStronglyNilCleanElement_iff_isUnipotentElement_of_isUnit hu).mp hpos
      exact ⟨n, hn, Or.inl (add_comm 1 n)⟩
    · obtain ⟨n, hn, hnegu⟩ :=
        (Ring.isStronglyNilCleanElement_iff_isUnipotentElement_of_isUnit hu.neg).mp hneg
      have hu_eq : u = -n - 1 := by
        calc u = -(-u) := (neg_neg u).symm
          _ = -(1 + n) := by rw [hnegu]
          _ = -n - 1 := by abel
      exact ⟨-n, hn.neg, Or.inr hu_eq⟩
  · have hJ_nil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := fun _ hx ↦
      isNilpotent_of_mem_jacobson_of_isGWNCRing hx
    have hlift : ∀ x : R,
        (Ideal.Quotient.mk (Ring.jacobson R) x) ^ 2 = Ideal.Quotient.mk (Ring.jacobson R) x →
          Ring.IsStronglyNilCleanElement x := fun x hx ↦ by
      have hxJ : x ^ 2 - x ∈ Ring.jacobson R := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow]
        exact sub_eq_zero.mpr hx
      obtain ⟨e, he, hcomm_ex, he_mod⟩ :=
        Ring.exists_isIdempotentElem_sub_mem_of_isNil (Ring.jacobson R) hJ_nil hxJ
      have hxe_mem : x - e ∈ Ring.jacobson R := by
        have h := (Ring.jacobson R).neg_mem he_mod
        rwa [neg_sub] at h
      exact ⟨e, x - e, he, hJ_nil _ hxe_mem,
        hcomm_ex.sub_right (Commute.refl e), (add_sub_cancel e x).symm⟩
    have hgwnc_q : IsGWNCRing (R ⧸ Ring.jacobson R) :=
      IsGWNCRing.of_surjective _ Ideal.Quotient.mk_surjective
    have hwuu_q : IsWUURing (R ⧸ Ring.jacobson R) := isWUURing_quotient_jacobson
    rcases @forall_sq_eq_self_or_neg_sq_eq_neg_self_of_jacobson_eq_bot (R ⧸ Ring.jacobson R) _
        (Ring.jacobson_quotient_jacobson R) hgwnc_q hwuu_q
        (Ideal.Quotient.mk (Ring.jacobson R) a) with hpos | hneg
    · exact Or.inl (hlift a hpos)
    · exact Or.inr (hlift (-a) (by simpa [map_neg] using hneg))

end WUURingsAndStronglyWeaklyNilClean

end Papers.arxiv_2407_10232

end
