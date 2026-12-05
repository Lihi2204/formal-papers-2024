module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Todd, "Theorem Discovery Amongst
   Cyclic Polygons", arXiv:2401.13002, https://arxiv.org/abs/2401.13002, DOI:
   https://doi.org/10.4204/EPTCS.398.18. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorics of Conforming Side Pairings and Dihedral Symmetry Classes

This module formalizes Section 3.1 (`main.tex:271-286`) of Philip Todd, *Theorem Discovery
Amongst Cyclic Polygons* (`arXiv:2401.13002`).

## Main definitions

* `Papers.arxiv_2401_13002.ParityMatching`: a conforming unordered side-pairing of a $2n$-gon
  represented as a parity-reversing involution on `ZMod (2 * n)` (`main.tex:279-283`).
* `Papers.arxiv_2401_13002.ConformingPairSet`: the unordered `Finset` of $n$ ordered pairs
  $(a_i, b_i)$ in `Fin (2 * n)` with $a_i < b_i$, $b_i - a_i$ odd, covering all $2n$ sides.
* `Papers.arxiv_2401_13002.Involution`: involutive permutations of `Fin n`.

## Main results

* `Papers.arxiv_2401_13002.parityMatchingEquivPerm`: bijection between conforming side
  pairings of a $2n$-gon and bijections between odd and even sides (`Equiv.Perm (Fin n)`).
* `Papers.arxiv_2401_13002.parityMatchingEquivPairSet`: bijection between `ParityMatching n`
  and `ConformingPairSet n`.
* `Papers.arxiv_2401_13002.card_parityMatching`, `card_conformingPairSet`: there are $n!$
  conforming sets of side pairs for a $2n$-gon (`main.tex:285`).
* `Papers.arxiv_2401_13002.card_sidePairing_orbits_two` through
  `card_sidePairing_orbits_seven`: under the dihedral group $D_{2n}$ acting on the $2n$ sides,
  the numbers of non-isomorphic conforming side-pair patterns for $n = 2, 3, 4, 5, 6, 7$ are
  `1, 3, 5, 17, 53, 260` (`main.tex:285`), proved via Burnside's lemma.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2401_13002

/-! ### Parity homomorphism on `ZMod (2 * n)` -/

/-- Canonical parity ring homomorphism `ZMod (2 * n) →+* ZMod 2`. -/
def sideParity (n : ℕ) : ZMod (2 * n) →+* ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)

/-- In `ZMod 2`, `a ≠ b` iff `a = b + 1`. -/
theorem sideParity_ne_iff_add_one {n : ℕ} (a b : ZMod (2 * n)) :
    sideParity n a ≠ sideParity n b ↔ sideParity n a = sideParity n b + 1 := by
  have h : ∀ xa xb : ZMod 2, xa ≠ xb ↔ xa = xb + 1 := by decide
  exact h _ _

/-- Parity of `x : ZMod (2 * n)` equals `(x.val : ZMod 2)`. -/
theorem sideParity_val {n : ℕ} [NeZero n] (x : ZMod (2 * n)) :
    sideParity n x = ((x.val : ℕ) : ZMod 2) := by
  have hx : ((x.val : ℕ) : ZMod (2 * n)) = x := ZMod.natCast_zmod_val x
  conv_lhs => rw [← hx]
  simp [sideParity]

/-- `sideParity n x = 0` iff `x.val` is even. -/
theorem sideParity_eq_zero_iff {n : ℕ} [NeZero n] (x : ZMod (2 * n)) :
    sideParity n x = 0 ↔ x.val % 2 = 0 := by
  rw [sideParity_val, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- `sideParity n x = 1` iff `x.val` is odd. -/
theorem sideParity_eq_one_iff {n : ℕ} [NeZero n] (x : ZMod (2 * n)) :
    sideParity n x = 1 ↔ x.val % 2 = 1 := by
  rw [sideParity_val]
  have hlt := Nat.mod_lt x.val (by decide : 0 < 2)
  have hcast : ((x.val : ℕ) : ZMod 2) = ((x.val % 2 : ℕ) : ZMod 2) := by
    rw [← ZMod.natCast_mod]
  rw [hcast]
  interval_cases (x.val % 2) <;> decide

/-- Parity of a natural-number cast into `ZMod (2 * n)` is its cast into `ZMod 2`. -/
theorem sideParity_natCast (n k : ℕ) : sideParity n (k : ZMod (2 * n)) = (k : ZMod 2) := by
  simp [sideParity]

/-- Parity of an even cast `2 * k` is `0`. -/
theorem sideParity_two_mul (n k : ℕ) : sideParity n ((2 * k : ℕ) : ZMod (2 * n)) = 0 := by
  rw [sideParity_natCast]
  push_cast
  have : (2 : ZMod 2) = 0 := rfl
  simp [this]

/-- Parity of an odd cast `2 * k + 1` is `1`. -/
theorem sideParity_two_mul_add_one (n k : ℕ) :
    sideParity n ((2 * k + 1 : ℕ) : ZMod (2 * n)) = 1 := by
  rw [sideParity_natCast]
  push_cast
  have : (2 : ZMod 2) = 0 := rfl
  simp [this]

/-! ### Parity matchings and conforming side-pair sets (`main.tex:279-285`) -/

/-- A conforming unordered side pairing of a $2n$-gon, represented as a parity-reversing
involution on the $2n$ sides `ZMod (2 * n)`. -/
@[ext]
structure ParityMatching (n : ℕ) where
  /-- Partner side matched to each side. -/
  mate : ZMod (2 * n) → ZMod (2 * n)
  /-- Matching is symmetric (`mate (mate x) = x`). -/
  involutive : Function.Involutive mate
  /-- Each matched pair contains one odd and one even side. -/
  parity_flip : ∀ x : ZMod (2 * n), sideParity n (mate x) ≠ sideParity n x

namespace ParityMatching

theorem parity_mate {n : ℕ} (M : ParityMatching n) (x : ZMod (2 * n)) :
    sideParity n (M.mate x) = sideParity n x + 1 :=
  (sideParity_ne_iff_add_one _ _).mp (M.parity_flip x)

theorem mate_injective {n : ℕ} (M : ParityMatching n) : Function.Injective M.mate :=
  M.involutive.injective

/-- Bijection between `ParityMatching n` and `Equiv.Perm (Fin n)`, sending a side pairing to the
1-to-1 correspondence between odd-indexed sides and even-indexed sides (`main.tex:283`). -/
def equivPerm (n : ℕ) [NeZero n] : ParityMatching n ≃ Equiv.Perm (Fin n) where
  toFun M :=
    { toFun := fun i =>
        ⟨((M.mate ((2 * i.val : ℕ) : ZMod (2 * n))).val) / 2, by
          have hlt := ZMod.val_lt (M.mate ((2 * i.val : ℕ) : ZMod (2 * n)))
          omega⟩
      invFun := fun j =>
        ⟨((M.mate ((2 * j.val + 1 : ℕ) : ZMod (2 * n))).val) / 2, by
          have hlt := ZMod.val_lt (M.mate ((2 * j.val + 1 : ℕ) : ZMod (2 * n)))
          omega⟩
      left_inv := fun i => by
        have hpar : sideParity n (M.mate ((2 * i.val : ℕ) : ZMod (2 * n))) = 1 := by
          rw [M.parity_mate, sideParity_two_mul, zero_add]
        have hmod : (M.mate ((2 * i.val : ℕ) : ZMod (2 * n))).val % 2 = 1 :=
          (sideParity_eq_one_iff _).mp hpar
        have hrec :
            ((2 * ((M.mate ((2 * i.val : ℕ) : ZMod (2 * n))).val / 2) + 1 : ℕ) : ZMod (2 * n)) =
            M.mate ((2 * i.val : ℕ) : ZMod (2 * n)) := by
          have hnat :
              2 * ((M.mate ((2 * i.val : ℕ) : ZMod (2 * n))).val / 2) + 1 =
              (M.mate ((2 * i.val : ℕ) : ZMod (2 * n))).val := by omega
          rw [hnat, ZMod.natCast_zmod_val]
        ext
        dsimp only
        rw [hrec, M.involutive, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : 2 * i.val < 2 * n)]
        omega
      right_inv := fun j => by
        have hpar : sideParity n (M.mate ((2 * j.val + 1 : ℕ) : ZMod (2 * n))) = 0 := by
          rw [M.parity_mate, sideParity_two_mul_add_one]
          decide
        have hmod : (M.mate ((2 * j.val + 1 : ℕ) : ZMod (2 * n))).val % 2 = 0 :=
          (sideParity_eq_zero_iff _).mp hpar
        have hrec :
            ((2 * ((M.mate ((2 * j.val + 1 : ℕ) : ZMod (2 * n))).val / 2) : ℕ) : ZMod (2 * n)) =
            M.mate ((2 * j.val + 1 : ℕ) : ZMod (2 * n)) := by
          have hnat :
              2 * ((M.mate ((2 * j.val + 1 : ℕ) : ZMod (2 * n))).val / 2) =
              (M.mate ((2 * j.val + 1 : ℕ) : ZMod (2 * n))).val := by omega
          rw [hnat, ZMod.natCast_zmod_val]
        ext
        dsimp only
        rw [hrec, M.involutive, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : 2 * j.val + 1 < 2 * n)]
        omega }
  invFun σ :=
    { mate := fun x =>
        if x.val % 2 = 0 then
          ((2 * (σ ⟨x.val / 2, by have := ZMod.val_lt x; omega⟩).val + 1 : ℕ) : ZMod (2 * n))
        else
          ((2 * (σ.symm ⟨x.val / 2, by have := ZMod.val_lt x; omega⟩).val : ℕ) : ZMod (2 * n))
      involutive := fun x => by
        dsimp only
        have hxlt := ZMod.val_lt x
        by_cases hpar : x.val % 2 = 0
        · simp only [hpar, ↓reduceIte]
          set j := σ ⟨x.val / 2, by omega⟩
          have hval : (((2 * j.val + 1 : ℕ) : ZMod (2 * n))).val = 2 * j.val + 1 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hodd : ¬(((2 * j.val + 1 : ℕ) : ZMod (2 * n))).val % 2 = 0 := by
            rw [hval]; omega
          simp only [hodd, ↓reduceIte]
          have hdiv : (((2 * j.val + 1 : ℕ) : ZMod (2 * n))).val / 2 = j.val := by
            rw [hval]; omega
          have hfin : (⟨(((2 * j.val + 1 : ℕ) : ZMod (2 * n))).val / 2,
              by have := ZMod.val_lt ((2 * j.val + 1 : ℕ) : ZMod (2 * n)); omega⟩ : Fin n) = j :=
            Fin.ext hdiv
          rw [hfin, Equiv.symm_apply_apply]
          have hnat : 2 * (x.val / 2) = x.val := by omega
          simp only [hnat, ZMod.natCast_zmod_val]
        · simp only [hpar, ↓reduceIte]
          set i := σ.symm ⟨x.val / 2, by omega⟩
          have hval : (((2 * i.val : ℕ) : ZMod (2 * n))).val = 2 * i.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have heven : (((2 * i.val : ℕ) : ZMod (2 * n))).val % 2 = 0 := by
            rw [hval]; omega
          simp only [heven, ↓reduceIte]
          have hdiv : (((2 * i.val : ℕ) : ZMod (2 * n))).val / 2 = i.val := by
            rw [hval]; omega
          have hfin : (⟨(((2 * i.val : ℕ) : ZMod (2 * n))).val / 2,
              by have := ZMod.val_lt ((2 * i.val : ℕ) : ZMod (2 * n)); omega⟩ : Fin n) = i :=
            Fin.ext hdiv
          rw [hfin, Equiv.apply_symm_apply]
          have hnat : 2 * (x.val / 2) + 1 = x.val := by omega
          simp only [hnat, ZMod.natCast_zmod_val]
      parity_flip := fun x => by
        by_cases hpar : x.val % 2 = 0
        · simp only [hpar, ↓reduceIte]
          rw [(sideParity_eq_zero_iff x).mpr hpar, sideParity_two_mul_add_one]
          decide
        · simp only [hpar, ↓reduceIte]
          rw [(sideParity_eq_one_iff x).mpr (by omega), sideParity_two_mul]
          decide }
  left_inv M := by
    ext x
    have hxlt := ZMod.val_lt x
    dsimp only
    by_cases hpar : x.val % 2 = 0
    · simp only [hpar, ↓reduceIte, Equiv.coe_fn_mk]
      have hxrec : ((2 * (x.val / 2) : ℕ) : ZMod (2 * n)) = x := by
        have : 2 * (x.val / 2) = x.val := by omega
        rw [this, ZMod.natCast_zmod_val]
      rw [hxrec]
      have hmp : (M.mate x).val % 2 = 1 := by
        apply (sideParity_eq_one_iff _).mp
        rw [M.parity_mate, (sideParity_eq_zero_iff x).mpr hpar, zero_add]
      have hnat : 2 * ((M.mate x).val / 2) + 1 = (M.mate x).val := by omega
      rw [hnat, ZMod.natCast_zmod_val]
    · simp only [hpar, ↓reduceIte, Equiv.coe_fn_symm_mk]
      have hxrec : ((2 * (x.val / 2) + 1 : ℕ) : ZMod (2 * n)) = x := by
        have : 2 * (x.val / 2) + 1 = x.val := by omega
        rw [this, ZMod.natCast_zmod_val]
      rw [hxrec]
      have hmp : (M.mate x).val % 2 = 0 := by
        apply (sideParity_eq_zero_iff _).mp
        rw [M.parity_mate, (sideParity_eq_one_iff x).mpr (by omega)]
        decide
      have hnat : 2 * ((M.mate x).val / 2) = (M.mate x).val := by omega
      rw [hnat, ZMod.natCast_zmod_val]
  right_inv σ := by
    ext i
    dsimp only [Equiv.coe_fn_mk]
    have hval : (((2 * i.val : ℕ) : ZMod (2 * n))).val = 2 * i.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have heven : (((2 * i.val : ℕ) : ZMod (2 * n))).val % 2 = 0 := by rw [hval]; omega
    simp only [heven, ↓reduceIte]
    have hdiv : (((2 * i.val : ℕ) : ZMod (2 * n))).val / 2 = i.val := by rw [hval]; omega
    have hfin : (⟨(((2 * i.val : ℕ) : ZMod (2 * n))).val / 2,
        by have := ZMod.val_lt ((2 * i.val : ℕ) : ZMod (2 * n)); omega⟩ : Fin n) = i :=
      Fin.ext hdiv
    rw [hfin, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 * (σ i).val + 1 < 2 * n)]
    omega

noncomputable instance instFintype (n : ℕ) [NeZero n] : Fintype (ParityMatching n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n)) (equivPerm n).symm

instance instDecidableEq (n : ℕ) [NeZero n] : DecidableEq (ParityMatching n) :=
  (equivPerm n).decidableEq

/-- Section 3.1 (`main.tex:285`): the number of conforming side pairings of a $2n$-gon is $n!$. -/
theorem card_parityMatching (n : ℕ) [NeZero n] :
    Fintype.card (ParityMatching n) = Nat.factorial n := by
  rw [Fintype.card_congr (equivPerm n), Fintype.card_perm, Fintype.card_fin]

end ParityMatching

/-- An unordered conforming set of $n$ ordered side pairs $(a_i, b_i)$ with $a_i < b_i$,
$b_i - a_i$ odd, and $\bigcup_i \{a_i, b_i\} = \{0, \dots, 2n - 1\}$ (`main.tex:279-283`). -/
@[ext]
structure ConformingPairSet (n : ℕ) where
  /-- The set of $n$ ordered pairs $(a_i, b_i)$. -/
  pairs : Finset (Fin (2 * n) × Fin (2 * n))
  /-- Exactly $n$ pairs. -/
  card_eq : pairs.card = n
  /-- Each pair satisfies $a_i < b_i$ and $b_i - a_i$ odd. -/
  valid : ∀ p ∈ pairs, p.1 < p.2 ∧ Odd ((p.2 : ℕ) - (p.1 : ℕ))
  /-- The endpoints of the pairs cover all $2n$ sides. -/
  cover : pairs.biUnion (fun p => ({p.1, p.2} : Finset (Fin (2 * n)))) = Finset.univ

private lemma conformingPairSet_disjoint {n : ℕ} (S : ConformingPairSet n)
    {p q : Fin (2 * n) × Fin (2 * n)} (hp : p ∈ S.pairs) (hq : q ∈ S.pairs) (hpq : p ≠ q) :
    Disjoint ({p.1, p.2} : Finset (Fin (2 * n))) {q.1, q.2} := by
  classical
  by_contra hndisj
  have hpair_card : ∀ r ∈ S.pairs, ({r.1, r.2} : Finset (Fin (2 * n))).card = 2 := fun r hr =>
    Finset.card_pair (S.valid r hr).1.ne
  have hsplit : S.pairs = insert p (insert q ((S.pairs.erase p).erase q)) := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩), Finset.insert_erase hp]
  have hrest_card : ((S.pairs.erase p).erase q).card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩),
      Finset.card_erase_of_mem hp, S.card_eq]
    omega
  have h2le : 2 ≤ n := by
    have hsub : ({p, q} : Finset _) ⊆ S.pairs := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hpq, S.card_eq] at this
    exact this
  let sp : Finset (Fin (2 * n)) := {p.1, p.2}
  let sq : Finset (Fin (2 * n)) := {q.1, q.2}
  have hunion_lt : (sp ∪ sq).card < 4 := by
    have hpos : 0 < (sp ∩ sq).card :=
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hndisj)
    have hadd := Finset.card_union_add_card_inter sp sq
    rw [hpair_card p hp, hpair_card q hq] at hadd
    omega
  have hcard_lt :
      (S.pairs.biUnion (fun r => ({r.1, r.2} : Finset (Fin (2 * n))))).card < 2 * n := by
    calc (S.pairs.biUnion (fun r => ({r.1, r.2} : Finset (Fin (2 * n))))).card
        = ((sp ∪ sq) ∪ ((S.pairs.erase p).erase q).biUnion
            (fun r => ({r.1, r.2} : Finset (Fin (2 * n))))).card := by
          conv_lhs => rw [hsplit]
          simp only [Finset.biUnion_insert, sp, sq, ← Finset.union_assoc]
      _ ≤ (sp ∪ sq).card + (((S.pairs.erase p).erase q).biUnion
            (fun r => ({r.1, r.2} : Finset (Fin (2 * n))))).card :=
          Finset.card_union_le _ _
      _ ≤ (sp ∪ sq).card +
            ∑ r ∈ (S.pairs.erase p).erase q, ({r.1, r.2} : Finset (Fin (2 * n))).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ = (sp ∪ sq).card + 2 * (n - 2) := by
          congr 1
          have hsum :
              ∑ r ∈ (S.pairs.erase p).erase q, ({r.1, r.2} : Finset (Fin (2 * n))).card =
              ∑ _r ∈ (S.pairs.erase p).erase q, 2 :=
            Finset.sum_congr rfl fun r hr =>
              hpair_card r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
          rw [hsum, Finset.sum_const, smul_eq_mul, hrest_card, mul_comm]
      _ < 2 * n := by omega
  rw [S.cover, Finset.card_univ, Fintype.card_fin] at hcard_lt
  exact lt_irrefl _ hcard_lt

private def finToZModEquiv (n : ℕ) [NeZero n] : Fin (2 * n) ≃ ZMod (2 * n) where
  toFun k := (k.val : ZMod (2 * n))
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv k := by
    ext
    dsimp only
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
  right_inv x := ZMod.natCast_zmod_val x

private lemma finToZModEquiv_val {n : ℕ} [NeZero n] (k : Fin (2 * n)) :
    (finToZModEquiv n k).val = k.val := by
  simp only [finToZModEquiv, Equiv.coe_fn_mk, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]

/-- Bijection between `ParityMatching n` and `ConformingPairSet n` (`main.tex:282-283`). -/
noncomputable def parityMatchingEquivPairSet (n : ℕ) [NeZero n] :
    ParityMatching n ≃ ConformingPairSet n := by
  classical
  let zEquiv : Fin (2 * n) ≃ ZMod (2 * n) := finToZModEquiv n
  have hzval : ∀ k : Fin (2 * n), (zEquiv k).val = k.val := finToZModEquiv_val
  refine
    { toFun := fun M =>
        { pairs := Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) =>
            p.1 < p.2 ∧ M.mate (zEquiv p.1) = zEquiv p.2)
          card_eq := by
            let f : Fin n → Fin (2 * n) × Fin (2 * n) := fun i =>
              let x : Fin (2 * n) := ⟨2 * i.val, by omega⟩
              let y : Fin (2 * n) := zEquiv.symm (M.mate (zEquiv x))
              if x < y then (x, y) else (y, x)
            have hmem : ∀ i : Fin n,
                f i ∈ Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) =>
                  p.1 < p.2 ∧ M.mate (zEquiv p.1) = zEquiv p.2) := by
              intro i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [f]
              set x : Fin (2 * n) := ⟨2 * i.val, by omega⟩
              set y : Fin (2 * n) := zEquiv.symm (M.mate (zEquiv x))
              have hxy_ne : x ≠ y := by
                intro h
                have hzx : zEquiv x = M.mate (zEquiv x) := by
                  calc zEquiv x = zEquiv y := by rw [h]
                    _ = M.mate (zEquiv x) := zEquiv.apply_symm_apply _
                exact M.parity_flip (zEquiv x) (by rw [← hzx])
              by_cases hlt : x < y
              · simp only [hlt, ↓reduceIte, true_and]
                exact (zEquiv.apply_symm_apply _).symm
              · simp only [hlt, ↓reduceIte]
                have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy_ne.symm
                refine ⟨hgt, ?_⟩
                rw [zEquiv.apply_symm_apply, M.involutive]
            have hbij : Finset.univ.image f =
                Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) =>
                  p.1 < p.2 ∧ M.mate (zEquiv p.1) = zEquiv p.2) := by
              ext p
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
              constructor
              · rintro ⟨i, rfl⟩
                have := hmem i
                simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
              · rintro ⟨hlt, hmate⟩
                have hpar_ne : sideParity n (zEquiv p.1) ≠ sideParity n (zEquiv p.2) := by
                  rw [← hmate]; exact (M.parity_flip _).symm
                by_cases hp1 : p.1.val % 2 = 0
                · refine ⟨⟨p.1.val / 2, by omega⟩, ?_⟩
                  have hx : (⟨2 * (p.1.val / 2), by omega⟩ : Fin (2 * n)) = p.1 :=
                    Fin.ext (by dsimp; omega)
                  simp only [f, hx, hmate, zEquiv.symm_apply_apply, hlt, ↓reduceIte]
                · have hp2 : p.2.val % 2 = 0 := by
                    have h1 : sideParity n (zEquiv p.1) = 1 := by
                      rw [sideParity_eq_one_iff, hzval]; omega
                    have h2 : sideParity n (zEquiv p.2) = 0 := by
                      have := (sideParity_ne_iff_add_one _ _).mp hpar_ne.symm
                      rw [h1] at this; exact this.trans (by decide)
                    rw [← hzval]
                    exact (sideParity_eq_zero_iff _).mp h2
                  refine ⟨⟨p.2.val / 2, by omega⟩, ?_⟩
                  have hx : (⟨2 * (p.2.val / 2), by omega⟩ : Fin (2 * n)) = p.2 :=
                    Fin.ext (by dsimp; omega)
                  have hy : zEquiv.symm (M.mate (zEquiv p.2)) = p.1 := by
                    rw [← hmate, M.involutive, zEquiv.symm_apply_apply]
                  have hnot : ¬p.2 < p.1 := not_lt.mpr hlt.le
                  simp only [f, hx, hy, hnot, ↓reduceIte]
            have hinj : Function.Injective f := by
              intro i j hij
              have hval_even : ∀ k : Fin n,
                  let p := f k
                  (p.1.val % 2 = 0 → p.1.val = 2 * k.val) ∧
                  (p.1.val % 2 ≠ 0 → p.2.val = 2 * k.val) := by
                intro k
                dsimp only [f]
                set x : Fin (2 * n) := ⟨2 * k.val, by omega⟩
                set y : Fin (2 * n) := zEquiv.symm (M.mate (zEquiv x))
                have hzx : (zEquiv x).val = 2 * k.val := hzval x
                have hzy : (zEquiv y).val = y.val := hzval y
                have hyodd : y.val % 2 = 1 := by
                  rw [← hzy]
                  apply (sideParity_eq_one_iff _).mp
                  rw [zEquiv.apply_symm_apply, M.parity_mate,
                    (sideParity_eq_zero_iff _).mpr (by rw [hzx]; omega), zero_add]
                by_cases hlt : x < y
                · simp only [hlt, ↓reduceIte]
                  exact ⟨fun _ => rfl, fun h => absurd (by simp [x]) h⟩
                · simp only [hlt, ↓reduceIte]
                  exact ⟨fun h => absurd hyodd (by omega), fun _ => rfl⟩
              have hi := hval_even i
              have hj := hval_even j
              rw [hij] at hi
              ext
              by_cases hp : (f j).1.val % 2 = 0
              · have := (hi.1 hp).symm.trans (hj.1 hp); omega
              · have := (hi.2 hp).symm.trans (hj.2 hp); omega
            rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          valid := fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨hp.1, ?_⟩
            have hpar : sideParity n (zEquiv p.2) ≠ sideParity n (zEquiv p.1) := by
              rw [← hp.2]; exact M.parity_flip _
            rw [Nat.odd_iff]
            have hlt : p.1.val ≤ p.2.val := hp.1.le
            by_cases h1 : p.1.val % 2 = 0
            · have h2 : p.2.val % 2 = 1 := by
                have hs1 : sideParity n (zEquiv p.1) = 0 := by
                  rw [sideParity_eq_zero_iff, hzval]; exact h1
                have hs2 : sideParity n (zEquiv p.2) = 1 := by
                  have := (sideParity_ne_iff_add_one _ _).mp hpar
                  rw [hs1] at this; exact this.trans (by decide)
                rw [← hzval]; exact (sideParity_eq_one_iff _).mp hs2
              omega
            · have h2 : p.2.val % 2 = 0 := by
                have hs1 : sideParity n (zEquiv p.1) = 1 := by
                  rw [sideParity_eq_one_iff, hzval]; omega
                have hs2 : sideParity n (zEquiv p.2) = 0 := by
                  have := (sideParity_ne_iff_add_one _ _).mp hpar
                  rw [hs1] at this; exact this.trans (by decide)
                rw [← hzval]; exact (sideParity_eq_zero_iff _).mp hs2
              omega
          cover := by
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, iff_true]
            set y : Fin (2 * n) := zEquiv.symm (M.mate (zEquiv x))
            have hxy_ne : x ≠ y := by
              intro h
              have hzx : zEquiv x = M.mate (zEquiv x) := by
                calc zEquiv x = zEquiv y := by rw [h]
                  _ = M.mate (zEquiv x) := zEquiv.apply_symm_apply _
              exact M.parity_flip (zEquiv x) (by rw [← hzx])
            rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
            · exact ⟨(x, y), ⟨hlt, (zEquiv.apply_symm_apply _).symm⟩, Or.inl rfl⟩
            · exact ⟨(y, x), ⟨hgt, by rw [zEquiv.apply_symm_apply, M.involutive]⟩, Or.inr rfl⟩ }
      invFun S :=
        { mate := fun zx =>
            let x := zEquiv.symm zx
            match S.pairs.toList.find? (fun p => p.1 = x ∨ p.2 = x) with
            | some p => if p.1 = x then zEquiv p.2 else zEquiv p.1
            | none => zx
          involutive := by
            have huniq : ∀ x : Fin (2 * n), ∃! p ∈ S.pairs, p.1 = x ∨ p.2 = x := by
              intro x
              have hx : x ∈ S.pairs.biUnion (fun r => ({r.1, r.2} : Finset (Fin (2 * n)))) := by
                rw [S.cover]; exact Finset.mem_univ x
              rw [Finset.mem_biUnion] at hx
              rcases hx with ⟨p, hp, hxp⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
              refine ⟨p, ⟨hp, hxp.imp Eq.symm Eq.symm⟩, ?_⟩
              rintro q ⟨hq, hxq⟩
              by_contra hne
              have hd := conformingPairSet_disjoint S hq hp hne
              have hx1 : x ∈ ({q.1, q.2} : Finset (Fin (2 * n))) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                exact hxq.imp Eq.symm Eq.symm
              have hx2 : x ∈ ({p.1, p.2} : Finset (Fin (2 * n))) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]; exact hxp
              exact Finset.disjoint_left.mp hd hx1 hx2
            have hfind_eq : ∀ p ∈ S.pairs, ∀ x : Fin (2 * n), (p.1 = x ∨ p.2 = x) →
                S.pairs.toList.find? (fun q => q.1 = x ∨ q.2 = x) = some p := by
              intro p hp x hpx
              rcases huniq x with ⟨p₀, ⟨hp₀, hpx₀⟩, hup⟩
              have hp_eq : p = p₀ := hup p ⟨hp, hpx⟩
              subst hp_eq
              cases hf : S.pairs.toList.find? (fun q => q.1 = x ∨ q.2 = x) with
              | none =>
                have hnone := List.find?_eq_none.mp hf p (Finset.mem_toList.mpr hp)
                simp [hpx] at hnone
              | some q =>
                have hqmem : q ∈ S.pairs := Finset.mem_toList.mp (List.mem_of_find?_eq_some hf)
                have hqpred : q.1 = x ∨ q.2 = x := by
                  simpa using List.find?_some hf
                exact congrArg some (hup q ⟨hqmem, hqpred⟩)
            intro zx
            dsimp only
            set x := zEquiv.symm zx
            rcases huniq x with ⟨p, ⟨hp, hpx⟩, _⟩
            rw [hfind_eq p hp x hpx]
            dsimp only
            rcases hpx with h1 | h2
            · simp only [h1, ↓reduceIte, zEquiv.symm_apply_apply]
              rw [hfind_eq p hp p.2 (Or.inr rfl)]
              dsimp only
              have hne : p.1 ≠ p.2 := (S.valid p hp).1.ne
              simp only [hne, ↓reduceIte]
              rw [h1, zEquiv.apply_symm_apply]
            · have hne : p.1 ≠ x := by rw [← h2]; exact (S.valid p hp).1.ne
              simp only [hne, ↓reduceIte, zEquiv.symm_apply_apply]
              rw [hfind_eq p hp p.1 (Or.inl rfl)]
              dsimp only
              simp only [↓reduceIte]
              rw [h2, zEquiv.apply_symm_apply]
          parity_flip := by
            have hmem_of_find : ∀ x : Fin (2 * n), ∃ p ∈ S.pairs,
                S.pairs.toList.find? (fun q => q.1 = x ∨ q.2 = x) = some p ∧
                (p.1 = x ∨ p.2 = x) := by
              intro x
              cases hf : S.pairs.toList.find? (fun q => q.1 = x ∨ q.2 = x) with
              | none =>
                have hx : x ∈ S.pairs.biUnion (fun r => ({r.1, r.2} : Finset (Fin (2 * n)))) := by
                  rw [S.cover]; exact Finset.mem_univ x
                rw [Finset.mem_biUnion] at hx
                rcases hx with ⟨p, hp, hxp⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
                have hnone := List.find?_eq_none.mp hf p (Finset.mem_toList.mpr hp)
                have hpx : p.1 = x ∨ p.2 = x := hxp.imp Eq.symm Eq.symm
                simp [hpx] at hnone
              | some p =>
                exact ⟨p, Finset.mem_toList.mp (List.mem_of_find?_eq_some hf), rfl,
                  by simpa using List.find?_some hf⟩
            intro zx
            dsimp only
            set x := zEquiv.symm zx
            rcases hmem_of_find x with ⟨p, hp, hfind, hpx⟩
            rw [hfind]
            have hodd := (S.valid p hp).2
            have hlt := (S.valid p hp).1
            have hpdiff : sideParity n (zEquiv p.1) ≠ sideParity n (zEquiv p.2) := by
              rw [sideParity_val, sideParity_val, hzval, hzval]
              rcases hodd with ⟨k, hk⟩
              have hnat : p.2.val = p.1.val + (2 * k + 1) := by omega
              rw [hnat]
              push_cast
              intro h
              have h2 : (2 : ZMod 2) = 0 := rfl
              simp only [h2, zero_mul, zero_add] at h
              have h01 : (0 : ZMod 2) = 1 := by
                have := congrArg (fun t => t - (p.1.val : ZMod 2)) h
                simp at this
              exact zero_ne_one h01
            have hzx : zx = zEquiv x := (zEquiv.apply_symm_apply zx).symm
            rcases hpx with h1 | h2
            · simp only [h1, ↓reduceIte]
              rw [hzx, ← h1]; exact hpdiff.symm
            · have hne : p.1 ≠ x := by rw [← h2]; exact hlt.ne
              simp only [hne, ↓reduceIte]
              rw [hzx, ← h2]; exact hpdiff }
      left_inv := fun M => by
        ext zx
        dsimp only
        set x := zEquiv.symm zx
        set y := zEquiv.symm (M.mate zx)
        have hzx : zEquiv x = zx := zEquiv.apply_symm_apply zx
        have hzy : zEquiv y = M.mate zx := zEquiv.apply_symm_apply _
        have hxy_ne : x ≠ y := by
          intro h
          have heq : M.mate zx = zx := by rw [← hzy, ← h, hzx]
          exact M.parity_flip zx (congrArg (sideParity n) heq)
        cases hf :
            (Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) =>
              p.1 < p.2 ∧ M.mate (zEquiv p.1) = zEquiv p.2)).toList.find?
              (fun p => p.1 = x ∨ p.2 = x) with
        | none =>
          exfalso
          rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
          · have hmem : (x, y) ∈ Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) =>
                p.1 < p.2 ∧ M.mate (zEquiv p.1) = zEquiv p.2) := by
              simp [hlt, hzx, hzy]
            have hnone := List.find?_eq_none.mp hf (x, y) (Finset.mem_toList.mpr hmem)
            simp at hnone
          · have hmem : (y, x) ∈ Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) =>
                p.1 < p.2 ∧ M.mate (zEquiv p.1) = zEquiv p.2) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgt, hzx, hzy]
              exact M.involutive zx
            have hnone := List.find?_eq_none.mp hf (y, x) (Finset.mem_toList.mpr hmem)
            simp at hnone
        | some p =>
          have hpmem : p.1 < p.2 ∧ M.mate (zEquiv p.1) = zEquiv p.2 := by
            have := Finset.mem_toList.mp (List.mem_of_find?_eq_some hf)
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
          have hpx : p.1 = x ∨ p.2 = x := by simpa using List.find?_some hf
          dsimp only
          rcases hpx with h1 | h2
          · simp only [h1, ↓reduceIte]
            rw [← hpmem.2, h1, hzx]
          · have hne : p.1 ≠ x := by rw [← h2]; exact hpmem.1.ne
            simp only [hne, ↓reduceIte]
            rw [← M.involutive (zEquiv p.1), hpmem.2, h2, hzx]
      right_inv := fun S => by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hmate⟩
          simp only [zEquiv.symm_apply_apply] at hmate
          cases hf : S.pairs.toList.find? (fun q => q.1 = p.1 ∨ q.2 = p.1) with
          | none =>
            rw [hf] at hmate
            have := zEquiv.injective hmate
            exact absurd this hlt.ne
          | some q =>
            rw [hf] at hmate
            have hqmem : q ∈ S.pairs := Finset.mem_toList.mp (List.mem_of_find?_eq_some hf)
            have hqp1 : q.1 = p.1 ∨ q.2 = p.1 := by simpa using List.find?_some hf
            by_cases hq1 : q.1 = p.1
            · simp only [hq1, ↓reduceIte] at hmate
              have hq2 : q.2 = p.2 := zEquiv.injective hmate
              have : p = q := Prod.ext hq1.symm hq2.symm
              rw [this]; exact hqmem
            · simp only [hq1, ↓reduceIte] at hmate
              have hq2 : q.2 = p.1 := hqp1.resolve_left hq1
              have hq1' : q.1 = p.2 := zEquiv.injective hmate
              have hqlt := (S.valid q hqmem).1
              rw [hq1', hq2] at hqlt
              exact absurd hlt (not_lt.mpr hqlt.le)
        · intro hp
          refine ⟨(S.valid p hp).1, ?_⟩
          simp only [zEquiv.symm_apply_apply]
          cases hf : S.pairs.toList.find? (fun q => q.1 = p.1 ∨ q.2 = p.1) with
          | none =>
            have hnone := List.find?_eq_none.mp hf p (Finset.mem_toList.mpr hp)
            simp at hnone
          | some q =>
            have hqmem : q ∈ S.pairs := Finset.mem_toList.mp (List.mem_of_find?_eq_some hf)
            have hqp1 : q.1 = p.1 ∨ q.2 = p.1 := by simpa using List.find?_some hf
            have hqp : q = p := by
              by_contra hne
              have hd := conformingPairSet_disjoint S hqmem hp hne
              have hx1 : p.1 ∈ ({q.1, q.2} : Finset (Fin (2 * n))) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                exact hqp1.imp Eq.symm Eq.symm
              have hx2 : p.1 ∈ ({p.1, p.2} : Finset (Fin (2 * n))) := by simp
              exact Finset.disjoint_left.mp hd hx1 hx2
            simp only [hqp, ↓reduceIte] }

/-- Section 3.1 (`main.tex:285`): there are $n!$ conforming unordered sets of side pairs for a
$2n$-gon. -/
theorem card_conformingPairSet (n : ℕ) [NeZero n] [Fintype (ConformingPairSet n)] :
    Fintype.card (ConformingPairSet n) = Nat.factorial n := by
  rw [← Fintype.card_congr (parityMatchingEquivPairSet n), ParityMatching.card_parityMatching]

/-! ### Dihedral group action on `ParityMatching n` (`main.tex:285`) -/

/-- Left action of `DihedralGroup (2 * n)` on the $2n$ sides `ZMod (2 * n)`:
`r k` acts by $x \mapsto x - k$ and `sr k` acts by $x \mapsto k - x$. -/
def dihedralActSide {n : ℕ} (g : DihedralGroup (2 * n)) (x : ZMod (2 * n)) : ZMod (2 * n) :=
  match g with
  | DihedralGroup.r k => x - k
  | DihedralGroup.sr k => k - x

private lemma dihedralActSide_one {n : ℕ} (x : ZMod (2 * n)) :
    dihedralActSide (1 : DihedralGroup (2 * n)) x = x := by
  change x - 0 = x
  simp

private lemma dihedralActSide_mul {n : ℕ} (g h : DihedralGroup (2 * n)) (x : ZMod (2 * n)) :
    dihedralActSide (g * h) x = dihedralActSide g (dihedralActSide h x) := by
  cases g with
  | r i =>
    cases h with
    | r j => simp only [DihedralGroup.r_mul_r, dihedralActSide]; ring
    | sr j => simp only [DihedralGroup.r_mul_sr, dihedralActSide]; ring
  | sr i =>
    cases h with
    | r j => simp only [DihedralGroup.sr_mul_r, dihedralActSide]; ring
    | sr j => simp only [DihedralGroup.sr_mul_sr, dihedralActSide]; ring

private lemma dihedralActSide_inv_left {n : ℕ} (g : DihedralGroup (2 * n)) (x : ZMod (2 * n)) :
    dihedralActSide g⁻¹ (dihedralActSide g x) = x := by
  rw [← dihedralActSide_mul, inv_mul_cancel, dihedralActSide_one]

private lemma dihedralActSide_inv_right {n : ℕ} (g : DihedralGroup (2 * n)) (x : ZMod (2 * n)) :
    dihedralActSide g (dihedralActSide g⁻¹ x) = x := by
  rw [← dihedralActSide_mul, mul_inv_cancel, dihedralActSide_one]

private lemma sideParity_dihedralActSide_ne {n : ℕ} (g : DihedralGroup (2 * n))
    (x y : ZMod (2 * n)) :
    sideParity n (dihedralActSide g x) ≠ sideParity n (dihedralActSide g y) ↔
      sideParity n x ≠ sideParity n y := by
  cases g with
  | r k =>
    simp only [dihedralActSide, map_sub, ne_eq, sub_left_inj]
  | sr k =>
    simp only [dihedralActSide, map_sub, ne_eq, sub_right_inj]

/-- Conjugate a `ParityMatching n` by an element of `DihedralGroup (2 * n)`. -/
def dihedralActMatching {n : ℕ} (g : DihedralGroup (2 * n)) (M : ParityMatching n) :
    ParityMatching n where
  mate x := dihedralActSide g (M.mate (dihedralActSide g⁻¹ x))
  involutive x := by
    dsimp only
    rw [dihedralActSide_inv_left, M.involutive, dihedralActSide_inv_right]
  parity_flip x := by
    have h1 := M.parity_flip (dihedralActSide g⁻¹ x)
    have h2 := (sideParity_dihedralActSide_ne g (M.mate (dihedralActSide g⁻¹ x))
      (dihedralActSide g⁻¹ x)).mpr h1
    simpa [dihedralActSide_inv_right] using h2

/-- The natural `MulAction` of `DihedralGroup (2 * n)` on `ParityMatching n` (`main.tex:285`). -/
instance instMulActionDihedral (n : ℕ) : MulAction (DihedralGroup (2 * n)) (ParityMatching n) where
  smul := dihedralActMatching
  one_smul M := by
    ext x
    change dihedralActSide 1 (M.mate (dihedralActSide (1⁻¹) x)) = M.mate x
    rw [inv_one, dihedralActSide_one, dihedralActSide_one]
  mul_smul g h M := by
    ext x
    change dihedralActSide (g * h) (M.mate (dihedralActSide (g * h)⁻¹ x)) =
      dihedralActSide g (dihedralActSide h (M.mate (dihedralActSide h⁻¹ (dihedralActSide g⁻¹ x))))
    rw [mul_inv_rev, dihedralActSide_mul, dihedralActSide_mul]

/-- A parity matching is fixed by rotation `r k` iff it commutes with `+ k`. -/
theorem mem_fixedBy_r_iff {n : ℕ} (k : ZMod (2 * n)) (M : ParityMatching n) :
    M ∈ MulAction.fixedBy (ParityMatching n) (DihedralGroup.r k) ↔
      ∀ x : ZMod (2 * n), M.mate (x + k) = M.mate x + k := by
  constructor
  · intro h x
    have hx := congrFun (congrArg ParityMatching.mate h) (x + k)
    change (M.mate (x + k - (-k))) - k = M.mate (x + k) at hx
    -- Note: (r k)⁻¹ = r (-k), so dihedralActSide (r k)⁻¹ y = y - (-k) = y + k
    have hx' := congrFun (congrArg ParityMatching.mate h) x
    change M.mate (x - (-k)) - k = M.mate x at hx'
    rw [sub_neg_eq_add] at hx'
    exact eq_add_of_sub_eq hx'
  · intro h
    ext x
    change M.mate (x - (-k)) - k = M.mate x
    rw [sub_neg_eq_add, h x, add_sub_cancel_right]

/-- A parity matching is fixed by reflection `sr k` iff it commutes with `k - ·`. -/
theorem mem_fixedBy_sr_iff {n : ℕ} (k : ZMod (2 * n)) (M : ParityMatching n) :
    M ∈ MulAction.fixedBy (ParityMatching n) (DihedralGroup.sr k) ↔
      ∀ x : ZMod (2 * n), M.mate (k - x) = k - M.mate x := by
  constructor
  · intro h x
    have hx := congrFun (congrArg ParityMatching.mate h) x
    change k - M.mate (k - x) = M.mate x at hx
    exact eq_sub_of_add_eq (by rw [add_comm]; exact (eq_add_of_sub_eq hx).symm)
  · intro h
    ext x
    change k - M.mate (k - x) = M.mate x
    rw [h x, sub_sub_cancel]

/-! ### Involutions on `Fin n` and their exact counts -/

/-- An involutive permutation of `Fin n`. -/
@[ext]
structure Involution (n : ℕ) where
  /-- Underlying permutation of `Fin n`. -/
  toPerm : Equiv.Perm (Fin n)
  /-- Involution property (`toPerm (toPerm x) = x`). -/
  involutive : Function.Involutive toPerm

/-- Computable `Fintype` instance on `Involution n`. -/
instance instFintypeInvolution (n : ℕ) : Fintype (Involution n) :=
  let : DecidablePred (fun σ : Equiv.Perm (Fin n) => Function.Involutive σ) :=
    fun _ => Fintype.decidableForallFintype
  Fintype.ofEquiv { σ : Equiv.Perm (Fin n) // Function.Involutive σ }
    { toFun := fun s => ⟨s.1, s.2⟩
      invFun := fun s => ⟨s.1, s.2⟩
      left_inv := fun s => by cases s; rfl
      right_inv := fun s => by cases s; rfl }

/-- Exact number of involutions on `n` elements (`1, 1, 2, 4, 10, 26, 76, 232, ...`). -/
def involutionCount : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => involutionCount (n + 1) + (n + 1) * involutionCount n

@[simp]
theorem involutionCount_zero : involutionCount 0 = 1 := by rfl

@[simp]
theorem involutionCount_one : involutionCount 1 = 1 := by rfl

@[simp]
theorem involutionCount_add_two (n : ℕ) :
    involutionCount (n + 2) = involutionCount (n + 1) + (n + 1) * involutionCount n := by rfl

/-- Explicit value `involutionCount 2 = 2`. -/
theorem involutionCount_two : involutionCount 2 = 2 := by rfl

/-- Explicit value `involutionCount 3 = 4`. -/
theorem involutionCount_three : involutionCount 3 = 4 := by rfl

/-- Explicit value `involutionCount 4 = 10`. -/
theorem involutionCount_four : involutionCount 4 = 10 := by rfl

/-- Explicit value `involutionCount 5 = 26`. -/
theorem involutionCount_five : involutionCount 5 = 26 := by rfl

/-- Explicit value `involutionCount 6 = 76`. -/
theorem involutionCount_six : involutionCount 6 = 76 := by rfl

/-- Explicit value `involutionCount 7 = 232`. -/
theorem involutionCount_seven : involutionCount 7 = 232 := by rfl

private def restrictInvolution {n : ℕ} (σ : Involution (n + 1))
    (hfix : σ.toPerm (Fin.last n) = Fin.last n) : Involution n :=
  let f : Fin n → Fin n := fun i =>
    ⟨(σ.toPerm i.castSucc).val, by
      have hne : σ.toPerm i.castSucc ≠ Fin.last n := fun h =>
        Fin.castSucc_ne_last i (σ.toPerm.injective (h.trans hfix.symm))
      have hlt := (σ.toPerm i.castSucc).isLt
      have hval : (σ.toPerm i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
      omega⟩
  have hcast : ∀ i : Fin n, (f i).castSucc = σ.toPerm i.castSucc := fun _ => Fin.ext rfl
  have hinv : Function.Involutive f := fun i => by
    have h1 := hcast (f i)
    rw [hcast i, σ.involutive] at h1
    exact Fin.castSucc_injective n h1
  ⟨⟨f, f, hinv, hinv⟩, hinv⟩

private def extendInvolution {n : ℕ} (τ : Involution n) : Involution (n + 1) :=
  let f : Fin (n + 1) → Fin (n + 1) := fun x =>
    if hx : x = Fin.last n then Fin.last n
    else (τ.toPerm ⟨x.val, by
      have hlt := x.isLt
      have hval : x.val ≠ n := fun hv => hx (Fin.ext hv)
      omega⟩).castSucc
  have hinv : Function.Involutive f := fun x => by
    dsimp only [f]
    by_cases hx : x = Fin.last n
    · simp only [hx, ↓reduceDIte]
    · simp only [hx, ↓reduceDIte, Fin.castSucc_ne_last]
      have hxlt : x.val < n := by
        have hlt := x.isLt
        have hval : x.val ≠ n := fun hv => hx (Fin.ext hv)
        omega
      have hfin : (⟨((τ.toPerm ⟨x.val, hxlt⟩).castSucc).val,
          by simp [(τ.toPerm ⟨x.val, hxlt⟩).isLt]⟩ : Fin n) = τ.toPerm ⟨x.val, hxlt⟩ := Fin.ext rfl
      rw [hfin, τ.involutive]
      exact Fin.ext rfl
  ⟨⟨f, f, hinv, hinv⟩, hinv⟩

private lemma extendInvolution_last {n : ℕ} (τ : Involution n) :
    (extendInvolution τ).toPerm (Fin.last n) = Fin.last n := by
  simp [extendInvolution]

private lemma extendInvolution_castSucc {n : ℕ} (τ : Involution n) (i : Fin n) :
    (extendInvolution τ).toPerm i.castSucc = (τ.toPerm i).castSucc := by
  simp [extendInvolution, Fin.castSucc_ne_last]

private def swapLastInvolution {n : ℕ} (τ : Involution n) : Involution (n + 2) :=
  let p1 : Fin (n + 2) := (Fin.last n).castSucc
  let p2 : Fin (n + 2) := Fin.last (n + 1)
  let f : Fin (n + 2) → Fin (n + 2) := fun x =>
    if hx : x.val < n then (τ.toPerm ⟨x.val, hx⟩).castSucc.castSucc
    else if x = p1 then p2 else p1
  have hne12 : p1 ≠ p2 := Fin.castSucc_ne_last _
  have hinv : Function.Involutive f := fun x => by
    dsimp only [f]
    by_cases hx : x.val < n
    · simp only [hx, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt]
      have hfin : (⟨(τ.toPerm ⟨x.val, hx⟩).val, (τ.toPerm ⟨x.val, hx⟩).isLt⟩ : Fin n) =
          τ.toPerm ⟨x.val, hx⟩ := Fin.ext rfl
      rw [hfin, τ.involutive]
      exact Fin.ext rfl
    · simp only [hx, ↓reduceDIte]
      by_cases h1 : x = p1
      · simp only [h1, ↓reduceIte]
        have hp2_not : ¬p2.val < n := by simp [p2]
        simp only [hp2_not, ↓reduceDIte, hne12.symm, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        have hp1_not : ¬p1.val < n := by simp [p1]
        simp only [hp1_not, ↓reduceDIte]
        ext
        have hxlt := x.isLt
        have hxne1 : x.val ≠ n := fun hv => h1 (Fin.ext hv)
        simp only [p2, Fin.val_last]
        omega
  ⟨⟨f, f, hinv, hinv⟩, hinv⟩

private def conjBySwap {n : ℕ} (j : Fin (n + 1)) (σ : Involution (n + 2)) :
    Involution (n + 2) :=
  let sw : Equiv.Perm (Fin (n + 2)) := Equiv.swap j.castSucc (Fin.last n).castSucc
  ⟨sw * σ.toPerm * sw, fun x => by
    have hsw : ∀ y, sw (sw y) = y := Equiv.swap_apply_self _ _
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hsw]
    rw [σ.involutive, hsw]⟩

private lemma conjBySwap_conjBySwap {n : ℕ} (j : Fin (n + 1)) (σ : Involution (n + 2)) :
    conjBySwap j (conjBySwap j σ) = σ := by
  ext x
  have hsw : ∀ y, Equiv.swap j.castSucc (Fin.last n).castSucc
      (Equiv.swap j.castSucc (Fin.last n).castSucc y) = y := Equiv.swap_apply_self _ _
  simp [conjBySwap, hsw]

private def restrictDoubleInvolution {n : ℕ} (σ : Involution (n + 2))
    (hswap : σ.toPerm (Fin.last (n + 1)) = (Fin.last n).castSucc) : Involution n :=
  let p1 : Fin (n + 2) := (Fin.last n).castSucc
  let p2 : Fin (n + 2) := Fin.last (n + 1)
  let f : Fin n → Fin n := fun i =>
    ⟨(σ.toPerm i.castSucc.castSucc).val, by
      have hne1 : σ.toPerm i.castSucc.castSucc ≠ p1 := fun h =>
        Fin.castSucc_ne_last _ (σ.toPerm.injective (h.trans hswap.symm))
      have hne2 : σ.toPerm i.castSucc.castSucc ≠ p2 := fun h => by
        have h1 : σ.toPerm p1 = p2 := by
          simp only [p1, p2]; rw [← hswap, σ.involutive]
        have heq := σ.toPerm.injective (h.trans h1.symm)
        have hval := congrArg Fin.val heq
        simp only [p1, Fin.val_castSucc, Fin.val_last] at hval
        omega
      have hlt := (σ.toPerm i.castSucc.castSucc).isLt
      have hv1 : (σ.toPerm i.castSucc.castSucc).val ≠ n := fun hv => hne1 (Fin.ext hv)
      have hv2 : (σ.toPerm i.castSucc.castSucc).val ≠ n + 1 := fun hv => hne2 (Fin.ext hv)
      omega⟩
  have hcast : ∀ i : Fin n, (f i).castSucc.castSucc = σ.toPerm i.castSucc.castSucc :=
    fun _ => Fin.ext rfl
  have hinv : Function.Involutive f := fun i => by
    have h1 := hcast (f i)
    rw [hcast i, σ.involutive] at h1
    exact Fin.castSucc_injective n (Fin.castSucc_injective (n + 1) h1)
  ⟨⟨f, f, hinv, hinv⟩, hinv⟩

/-- Recurrence `Fintype.card (Involution n) = involutionCount n`. -/
theorem card_involution_eq (n : ℕ) :
    Fintype.card (Involution n) = involutionCount n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [involutionCount_zero, Fintype.card_eq_one_iff]
      refine ⟨⟨1, fun x => Fin.elim0 x⟩, ?_⟩
      intro σ; ext x; exact Fin.elim0 x
    | 1 =>
      rw [involutionCount_one, Fintype.card_eq_one_iff]
      refine ⟨⟨1, fun _ => rfl⟩, ?_⟩
      intro σ; ext x; fin_cases x; simp
    | n + 2 =>
      let last : Fin (n + 2) := Fin.last (n + 1)
      let e : Involution (n + 2) ≃ Involution (n + 1) ⊕ (Fin (n + 1) × Involution n) :=
        { toFun := fun σ =>
            if hfix : σ.toPerm last = last then
              Sum.inl (restrictInvolution σ hfix)
            else
              let j : Fin (n + 1) := ⟨(σ.toPerm last).val, by
                have hlt := (σ.toPerm last).isLt
                have hne : (σ.toPerm last).val ≠ n + 1 := fun hv => hfix (Fin.ext hv)
                omega⟩
              have hj : j.castSucc = σ.toPerm last := Fin.ext rfl
              have hswap : (conjBySwap j σ).toPerm last = (Fin.last n).castSucc := by
                simp only [conjBySwap, Equiv.Perm.coe_mul, Function.comp_apply]
                have h1 : Equiv.swap j.castSucc (Fin.last n).castSucc last = last :=
                  Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
                    (Fin.castSucc_ne_last _).symm
                rw [h1, ← hj, Equiv.swap_apply_left]
              Sum.inr (j, restrictDoubleInvolution (conjBySwap j σ) hswap)
          invFun := fun s =>
            match s with
            | Sum.inl τ => extendInvolution τ
            | Sum.inr (j, τ) => conjBySwap j (swapLastInvolution τ)
          left_inv := fun σ => by
            dsimp only
            by_cases hfix : σ.toPerm last = last
            · simp only [hfix, ↓reduceDIte]
              ext x
              by_cases hx : x = last
              · rw [hx, extendInvolution_last, hfix]
              · have hxlt : x.val < n + 1 := by
                  have := x.isLt; have : x.val ≠ n + 1 := fun hv => hx (Fin.ext hv); omega
                have hxcast : (⟨x.val, hxlt⟩ : Fin (n + 1)).castSucc = x := Fin.ext rfl
                rw [← hxcast, extendInvolution_castSucc]
                rfl
            · simp only [hfix, ↓reduceDIte]
              set j : Fin (n + 1) := ⟨(σ.toPerm last).val, by
                have hlt := (σ.toPerm last).isLt
                have hne : (σ.toPerm last).val ≠ n + 1 := fun hv => hfix (Fin.ext hv)
                omega⟩
              have hj : j.castSucc = σ.toPerm last := Fin.ext rfl
              have hswap : (conjBySwap j σ).toPerm last = (Fin.last n).castSucc := by
                simp only [conjBySwap, Equiv.Perm.coe_mul, Function.comp_apply]
                have h1 : Equiv.swap j.castSucc (Fin.last n).castSucc last = last :=
                  Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
                    (Fin.castSucc_ne_last _).symm
                rw [h1, ← hj, Equiv.swap_apply_left]
              have hinner : swapLastInvolution (restrictDoubleInvolution (conjBySwap j σ) hswap) =
                  conjBySwap j σ := by
                ext x
                simp only [swapLastInvolution, restrictDoubleInvolution, Equiv.coe_fn_mk]
                by_cases hx : x.val < n
                · simp only [hx, ↓reduceDIte, Fin.val_castSucc]
                  have hxcast : (⟨x.val, hx⟩ : Fin n).castSucc.castSucc = x := Fin.ext rfl
                  rw [hxcast]
                · simp only [hx, ↓reduceDIte]
                  by_cases h1 : x = (Fin.last n).castSucc
                  · simp only [h1, ↓reduceIte]
                    rw [← hswap, (conjBySwap j σ).involutive]
                  · simp only [h1, ↓reduceIte]
                    have hxlast : x = last := by
                      ext
                      have hlt := x.isLt
                      have hv1 : x.val ≠ n := fun hv => h1 (Fin.ext hv)
                      simp only [last, Fin.val_last]; omega
                    rw [hxlast, hswap]
              rw [hinner, conjBySwap_conjBySwap]
          right_inv := fun s => by
            dsimp only
            rcases s with τ | ⟨j, τ⟩
            · simp only [last, extendInvolution_last, ↓reduceDIte]
              congr 1
              ext i
              simp [restrictInvolution, extendInvolution_castSucc]
            · have hlast_img : (conjBySwap j (swapLastInvolution τ)).toPerm last = j.castSucc := by
                simp only [conjBySwap, Equiv.Perm.coe_mul, Function.comp_apply]
                have h1 : Equiv.swap j.castSucc (Fin.last n).castSucc last = last :=
                  Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
                    (Fin.castSucc_ne_last _).symm
                have h2 : (swapLastInvolution τ).toPerm last = (Fin.last n).castSucc := by
                  simp [swapLastInvolution, last, (Fin.castSucc_ne_last (Fin.last n)).symm]
                rw [h1, h2, Equiv.swap_apply_right]
              have hne_last : (conjBySwap j (swapLastInvolution τ)).toPerm last ≠ last := by
                rw [hlast_img]; exact Fin.castSucc_ne_last j
              simp only [hne_last, ↓reduceDIte]
              congr 1
              apply Prod.ext
              · ext; simp [hlast_img]
              · ext i
                have hj_eq : (⟨((conjBySwap j (swapLastInvolution τ)).toPerm last).val,
                    by rw [hlast_img]; exact j.isLt⟩ : Fin (n + 1)) = j :=
                  Fin.ext (by simp [hlast_img])
                simp only [restrictDoubleInvolution, Equiv.coe_fn_mk, hj_eq,
                  conjBySwap_conjBySwap]
                simp [swapLastInvolution] }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        ih (n + 1) (by omega), ih n (by omega), involutionCount_add_two]

end Papers.arxiv_2401_13002
