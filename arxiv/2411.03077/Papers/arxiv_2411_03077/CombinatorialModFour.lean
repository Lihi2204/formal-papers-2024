module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Carlson, Brian Hopkins, James A.
   Sellers, "Enumeration modulo 4 of overpartitions wherein only even parts can be overlined",
   arXiv:2411.03077, https://arxiv.org/abs/2411.03077, DOI:
   https://doi.org/10.47443/dml.2024.130. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03077.Defs
public import Papers.arxiv_2411_03077.Franklin
public import Papers.arxiv_2411_03077.GlaisherSylvester
public import Papers.arxiv_2411_03077.VanLeeuwen

import PaperLib.GroupTheory.GroupAction.InvolutiveOrbit.Basic
import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Combinatorial Enumeration Modulo 4 for Even-Part Overpartitions

This module formalizes the completely combinatorial proofs of the parity and difference identities
for the length-parity refinements $d_2^e(n)$ and $d_2^o(n)$ of even-part overpartitions $D_2(n)$,
together with the resulting combinatorial proof of the modulo-$4$ characterization of $d_2(n)$,
proved under standard Lean axioms.

1. **Parity of $d_2^e(n)$ and $d_2^o(n)$ (`mostlyEvenMap`, `d2eCount_mod_two`,
   `d2oCount_mod_two`)**:
   On $D_2(n)$, `mostlyEvenMap` toggles whether the largest even part is overlined when at least
   one even part is present, and otherwise conjugates Franklin's involution on `distincts n` by
   Glaisher's bijection `glaisherEquiv n`. This preserves length parity, acts as a total
   involution on `evenOverpartitions n`, has unique fixed points at odd-part Glaisher preimages of
   `franklinExceptional m` when `n = omega m`, and proves that $d_2^e(n)$ is odd iff $n =
   \omega_{4k}$ or $\omega_{4k+1}$ while $d_2^o(n)$ is odd iff $n = \omega_{4k+2}$ or
   $\omega_{4k+3}$.
2. **Signed difference $d_2^e(n) - d_2^o(n)$ (`mostlyEqualMap`, `d2eCount_sub_d2oCount`)**:
   Writing an overpartition in $D_2(n)$ via `evenOverpartitionsEquiv n` as a bipartition `(μ, ν)`
   of nonoverlined and overlined even parts, `mostlyEqualMap` applies `vanLeeuwenMap` to `μ` when
   `μ ∈ nonOddDistincts`, and otherwise applies `franklinMap` to the underlying distinct-part
   partition and overlines all even parts. Away from its unique fixed points at
   `franklinExceptional m` (with all even parts overlined), it reverses length parity, yielding
   $d_2^e(n) - d_2^o(n) = (-1)^m$ when $n = \omega_m$ and $0$ otherwise.
3. **Combinatorial characterization modulo $4$ (`evenOverpartitionCount_mod_four`)**:
   Combining $d_2(n) = d_2^e(n) + d_2^o(n)$ with the two combinatorial theorems across all
   generalized pentagonal residue classes yields $d_2(n) \equiv 1, 3, 0 \pmod{4}$ cleanly without
   generating functions.

## Main declarations

- `Papers.arxiv_2411_03077.mostlyEvenMap`, `mostlyEvenMap_involutive`,
  `mostlyEvenMap_mem_evenOverpartitions`, `mostlyEvenMap_mem_evenLenEvenOverpartitions`,
  `mostlyEvenMap_mem_oddLenEvenOverpartitions`, `mostlyEvenMap_eq_self_iff`:
  explicit length-parity-preserving near-involution on $D_2(n)$ and its fixed points.
- `Papers.arxiv_2411_03077.d2eCount_mod_two`, `Papers.arxiv_2411_03077.d2oCount_mod_two`:
  parity characterizations of $d_2^e(n)$ and $d_2^o(n)$.
- `Papers.arxiv_2411_03077.mostlyEqualMap`, `mostlyEqualMap_involutive`,
  `mostlyEqualMap_mem_evenOverpartitions`, `mostlyEqualMap_eq_self_iff`,
  `even_card_parts_mostlyEqualMap_iff_of_ne`:
  explicit length-parity-reversing near-involution on $D_2(n)$ combining van Leeuwen and
  Franklin.
- `Papers.arxiv_2411_03077.d2eCount_sub_d2oCount_omega`,
  `d2eCount_sub_d2oCount_of_not_omega`, `d2eCount_sub_d2oCount`:
  exact difference formula for $d_2^e(n) - d_2^o(n)$.
- `Papers.arxiv_2411_03077.evenOverpartitionCount_mod_four`,
  `evenOverpartitionCount_modEq_four_zero_of_not_omega`,
  `evenOverpartitionCount_omega_four_mul_modEq_four`,
  `evenOverpartitionCount_omega_four_mul_add_one_modEq_four`,
  `evenOverpartitionCount_omega_four_mul_add_two_modEq_four`,
  `evenOverpartitionCount_omega_four_mul_add_three_modEq_four`:
  combinatorial proof of the modulo-$4$ characterization of $d_2(n)$.
- Worked checks ($n = 1, \dots, 8$): `d2eCount_d2oCount_one_through_six`,
  `d2eCount_d2oCount_seven`, `d2eCount_d2oCount_eight`, `mostlyEvenMap_seven_example`,
  `mostlyEvenMap_four_two_one_example`, `mostlyEvenMap_three_ones_fixed_example`,
  `mostlyEqualMap_six_bar_two_example`, `mostlyEqualMap_six_bar_two_bar_example`,
  `mostlyEqualMap_four_two_bar_ones_erratum`, `mostlyEqualMap_two_bar_twos_erratum`.

## Source correspondence

Source file: `main.tex` (arXiv:2411.03077v1):

- §4, Table 6 `\label{d2eo}` (lines 413–453): `d2eCount_d2oCount_one_through_six`,
  `d2eCount_d2oCount_seven`, `d2eCount_d2oCount_eight` ($n = 1, \dots, 8$).
- §4, Theorem 4 `\label{mostlyeven}` (lines 455–475): `mostlyEvenMap`, `mostlyEvenMap_involutive`,
  `mostlyEvenMap_mem_evenLenEvenOverpartitions`, `mostlyEvenMap_mem_oddLenEvenOverpartitions`,
  `mostlyEvenMap_eq_self_iff`, `d2eCount_mod_two`, `d2oCount_mod_two`.
- §4, Table 7 `\label{mostlyevenex}` (lines 479–491): `d2eCount_d2oCount_seven`,
  `mostlyEvenMap_seven_example`, `mostlyEvenMap_four_two_one_example`,
  `mostlyEvenMap_three_ones_fixed_example`.
- §4, Theorem 5 `\label{mostlyequal}` (lines 493–507): `mostlyEqualMap`,
  `mostlyEqualMap_involutive`, `mostlyEqualMap_eq_self_iff`,
  `even_card_parts_mostlyEqualMap_iff_of_ne`, `d2eCount_sub_d2oCount_omega`,
  `d2eCount_sub_d2oCount_of_not_omega`, `d2eCount_sub_d2oCount`.
- §4, Table 8 `\label{mostlyequalex}` (lines 511–529): `d2eCount_d2oCount_eight`,
  `mostlyEqualMap_six_bar_two_example`, `mostlyEqualMap_six_bar_two_bar_example`.
- §1, Theorem 2 `\label{d2mod4}` (lines 151–159) and §4, Second proof of Theorem 2
  (lines 531–549): `evenOverpartitionCount_mod_four` and `ModEq 4` specializations.

## Formalization Notes

1. In `main.tex` (arXiv:2411.03077v1), §4, lines 472–474, the
   inline endpoint formulas for Franklin's exceptional partitions at $\omega_{4k + r}$ have index
   shifts and sign omissions on negative $k$; see
   `franklin_exceptional_interval_discrepancy_at_zero` and `parts_franklinExceptional_four_mul_*` in
   `Franklin.lean`.
2. In `main.tex` (arXiv:2411.03077v1), §4, Table 8, lines 519 and 522 list the pairs
   `(4, \overline{2}, 1, 1) \leftrightarrow (4, \overline{2}, 2)` and
   `(\overline{2}, 2, 2, 2) \leftrightarrow (\overline{2}, 2, 2, 1, 1)`. Under van Leeuwen's rule on
   the nonoverlined parts (maximal exponent `k` for minimal active odd core `m`), `(4, 1, 1)` has
   `m = 1, k = 2` (unique `4`), splitting `4` to `(2, 2, 1, 1)`, whereas `(2, 2, 2)` has
   `m = 1, k = 1` (repeated `2`), merging `{2, 2}` to `(4, 2)`. Thus `mostlyEqualMap` pairs
   `(4, \overline{2}, 1, 1)` with `(\overline{2}, 2, 2, 1, 1)` and `(\overline{2}, 2, 2, 2)` with
   `(4, \overline{2}, 2)`, as witnessed by `mostlyEqualMap_four_two_bar_ones_erratum` and
   `mostlyEqualMap_two_bar_twos_erratum`. Theorem 5 and $d_2^e(8) = d_2^o(8) = 22$ are unaffected.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2411_03077

/-! ### Private Partition, Involutive-Parity, and Enumeration Helpers -/

private theorem mem_odds_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.odds n ↔ ∀ a ∈ p.parts, ¬ Even a := by
  simp [Nat.Partition.odds, Nat.Partition.restricted]

private theorem mem_distincts_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.distincts n ↔ p.parts.Nodup := by
  simp [Nat.Partition.distincts]

private theorem mem_oddDistincts_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.oddDistincts n ↔ (∀ a ∈ p.parts, ¬ Even a) ∧ p.parts.Nodup := by
  simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
    Nat.Partition.distincts]

private theorem parts_ofSums_eq {n : ℕ} {l : Multiset ℕ} (hl : l.sum = n)
    (hpos : ∀ a ∈ l, a ≠ 0) :
    (Nat.Partition.ofSums n l hl).parts = l := by
  simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr hpos]

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem card_mod_two_eq_zero_of_involutive {α : Type*}
    (S : Finset α) (f : α → α) (hf_inv : Function.Involutive f)
    (hf_mem : ∀ x ∈ S, f x ∈ S) (hf_ne : ∀ x ∈ S, f x ≠ x) : S.card % 2 = 0 := by
  classical
  let τ : {x // x ∈ S} → {x // x ∈ S} := fun u ↦ ⟨f u.1, hf_mem u.1 u.2⟩
  have hτ : Function.Involutive τ := fun u ↦ Subtype.ext (hf_inv u.1)
  have hdecomp := hτ.card_eq_achiralCount_add_two_mul_chiralOrbitCount
  rw [hτ.achiralCount_def] at hdecomp
  have hEmpty : IsEmpty {u : {x // x ∈ S} // Function.IsAchiral τ u} :=
    ⟨fun u ↦ hf_ne u.1.1 u.1.2 (congrArg Subtype.val (Function.isAchiral_iff.mp u.2))⟩
  rw [@Nat.card_of_isEmpty _ hEmpty, zero_add, Nat.card_eq_fintype_card,
    Fintype.card_coe] at hdecomp
  omega

private theorem card_mod_two_eq_one_of_involutive {α : Type*}
    (S : Finset α) (f : α → α) (hf_inv : Function.Involutive f)
    (hf_mem : ∀ x ∈ S, f x ∈ S) (a : α) (ha : a ∈ S)
    (huniq : ∀ x ∈ S, f x = x ↔ x = a) : S.card % 2 = 1 := by
  classical
  let τ : {x // x ∈ S} → {x // x ∈ S} := fun u ↦ ⟨f u.1, hf_mem u.1 u.2⟩
  have hτ : Function.Involutive τ := fun u ↦ Subtype.ext (hf_inv u.1)
  have hdecomp := hτ.card_eq_achiralCount_add_two_mul_chiralOrbitCount
  rw [hτ.achiralCount_def] at hdecomp
  have hfix : Nat.card {u : {x // x ∈ S} // Function.IsAchiral τ u} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⟨a, ha⟩, Function.isAchiral_iff.mpr (Subtype.ext ((huniq a ha).mpr rfl))⟩, ?_⟩
    rintro ⟨⟨x, hx⟩, hax⟩
    exact Subtype.ext (Subtype.ext ((huniq x hx).mp
      (congrArg Subtype.val (Function.isAchiral_iff.mp hax))))
  rw [hfix, Nat.card_eq_fintype_card, Fintype.card_coe] at hdecomp; omega

private theorem exists_omega_iff_zero_three_or_one_two_aux (n : ℕ) :
    (∃ m : ℤ, n = omega m) ↔
      (∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 3)) ∨
        (∃ k : ℤ, n = omega (4 * k + 1) ∨ n = omega (4 * k + 2)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, rfl⟩
    have hdiv : m = 4 * (m / 4) + m % 4 := (Int.mul_ediv_add_emod m 4).symm
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · exact Or.inl ⟨m / 4, Or.inl (congrArg omega (by omega))⟩
    · exact Or.inr ⟨m / 4, Or.inl (congrArg omega (by omega))⟩
    · exact Or.inr ⟨m / 4, Or.inr (congrArg omega (by omega))⟩
    · exact Or.inl ⟨m / 4, Or.inr (congrArg omega (by omega))⟩
  · rintro (⟨k, rfl | rfl⟩ | ⟨k, rfl | rfl⟩) <;> exact ⟨_, rfl⟩

private theorem exists_omega_zero_one_iff (n : ℕ) :
    (∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 1)) ↔
      ∃ m : ℤ, n = omega m ∧ (m % 4 = 0 ∨ m % 4 = 1) := by
  refine ⟨?_, fun ⟨m, h, hm⟩ ↦ ?_⟩
  · rintro ⟨k, rfl | rfl⟩ <;> [exact ⟨4 * k, rfl, Or.inl (by omega)⟩;
      exact ⟨4 * k + 1, rfl, Or.inr (by omega)⟩]
  · subst h; have hdiv : m = 4 * (m / 4) + m % 4 := (Int.mul_ediv_add_emod m 4).symm
    rcases hm with h0 | h1 <;> [exact ⟨m / 4, Or.inl (congrArg omega (by omega))⟩;
      exact ⟨m / 4, Or.inr (congrArg omega (by omega))⟩]

private theorem exists_omega_two_three_iff (n : ℕ) :
    (∃ k : ℤ, n = omega (4 * k + 2) ∨ n = omega (4 * k + 3)) ↔
      ∃ m : ℤ, n = omega m ∧ (m % 4 = 2 ∨ m % 4 = 3) := by
  refine ⟨?_, fun ⟨m, h, hm⟩ ↦ ?_⟩
  · rintro ⟨k, rfl | rfl⟩ <;> [exact ⟨4 * k + 2, rfl, Or.inl (by omega)⟩;
      exact ⟨4 * k + 3, rfl, Or.inr (by omega)⟩]
  · subst h; have hdiv : m = 4 * (m / 4) + m % 4 := (Int.mul_ediv_add_emod m 4).symm
    rcases hm with h2 | h3 <;> [exact ⟨m / 4, Or.inl (congrArg omega (by omega))⟩;
      exact ⟨m / 4, Or.inr (congrArg omega (by omega))⟩]

private def sortedPartsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | _ + 1, _ + 1, 0 => []
  | fuel + 1, n + 1, b + 1 =>
    sortedPartsFuel fuel (n + 1) b ++
      if b + 1 ≤ n + 1 then (sortedPartsFuel fuel (n - b) (b + 1)).map ((b + 1) :: ·) else []

private theorem mem_sortedPartsFuel {fuel n b : ℕ} (hf : n + b ≤ fuel) {l : List ℕ} :
    l ∈ sortedPartsFuel fuel n b ↔
      l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x ∧ x ≤ b) ∧ l.sum = n := by
  induction fuel generalizing n b l with
  | zero =>
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ b = 0 := by omega
    simp only [sortedPartsFuel, List.mem_singleton]
    refine ⟨fun h ↦ h ▸ by simp, fun ⟨_, hpos, _⟩ ↦ ?_⟩
    cases l with | nil => rfl | cons a _ => obtain ⟨ha, hb⟩ := hpos a List.mem_cons_self; omega
  | succ fuel ih =>
    cases n with
    | zero =>
      simp only [sortedPartsFuel, List.mem_singleton]
      refine ⟨fun h ↦ h ▸ by simp, fun ⟨_, hpos, hsum⟩ ↦ ?_⟩
      cases l with
      | nil => rfl
      | cons a _ => have ha := (hpos a List.mem_cons_self).1; simp at hsum; omega
    | succ n =>
      cases b with
      | zero =>
        simp only [sortedPartsFuel, List.not_mem_nil, false_iff]
        rintro ⟨_, hpos, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons a _ => obtain ⟨ha, hb⟩ := hpos a List.mem_cons_self; omega
      | succ b =>
        rw [sortedPartsFuel, List.mem_append]
        have hf1 : (n + 1) + b ≤ fuel := by omega
        constructor
        · rintro (h1 | h2)
          · obtain ⟨hpw, hpos, hsum⟩ := (ih hf1).mp h1
            exact ⟨hpw, fun x hx ↦ ⟨(hpos x hx).1, Nat.le_succ_of_le (hpos x hx).2⟩, hsum⟩
          · split_ifs at h2 with hle
            · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
              obtain ⟨hpw, hpos, hsum⟩ := (ih (by omega : (n - b) + (b + 1) ≤ fuel)).mp ht
              refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ (hpos x hx).2, hpw⟩, fun x hx ↦ ?_, ?_⟩
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨Nat.succ_pos b, le_rfl⟩
                · exact hpos x hx
              · simp only [List.sum_cons, hsum]; omega
            · simp at h2
        · rintro ⟨hpw, hpos, hsum⟩
          cases l with
          | nil => simp at hsum
          | cons a t =>
            obtain ⟨ha0, hab⟩ := hpos a List.mem_cons_self
            obtain ⟨ha_ge, htpw⟩ := List.pairwise_cons.mp hpw
            rcases Nat.lt_or_eq_of_le hab with hlt | rfl
            · left
              refine (ih hf1).mpr ⟨hpw, fun x hx ↦ ?_, hsum⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨ha0, Nat.le_of_lt_succ hlt⟩
              · exact ⟨(hpos x (List.mem_cons_of_mem a hx)).1,
                  le_trans (ha_ge x hx) (Nat.le_of_lt_succ hlt)⟩
            · right
              simp only [List.sum_cons] at hsum
              have hle : b + 1 ≤ n + 1 := by omega
              split_ifs
              rw [List.mem_map]
              exact ⟨t, (ih (by omega : (n - b) + (b + 1) ≤ fuel)).mpr
                ⟨htpw, fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx), by omega⟩, rfl⟩

private theorem image_sort_parts_univ (n : ℕ) :
    (Finset.univ : Finset (Nat.Partition n)).image (fun μ ↦ μ.parts.sort (· ≥ ·)) =
      (sortedPartsFuel (n + n) n n).toFinset := by
  ext l
  simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
    mem_sortedPartsFuel le_rfl]
  refine ⟨?_, ?_⟩
  · rintro ⟨μ, rfl⟩
    refine ⟨Multiset.pairwise_sort μ.parts (· ≥ ·), fun x hx ↦ ?_, Nat.Partition.sum_sort_parts μ⟩
    have hxm : x ∈ μ.parts := (Multiset.mem_sort (· ≥ ·)).mp hx
    exact ⟨μ.parts_pos hxm, Nat.Partition.le_of_mem_parts hxm⟩
  · rintro ⟨hpw, hpos, hsum⟩
    let p : Nat.Partition n :=
      ⟨Multiset.ofList l, fun hx ↦ (hpos _ (Multiset.mem_coe.mp hx)).1, by simpa using hsum⟩
    exact ⟨p, List.Perm.eq_of_pairwise' (Multiset.pairwise_sort p.parts (· ≥ ·)) hpw
      (Multiset.coe_eq_coe.mp (Multiset.sort_eq p.parts (· ≥ ·)))⟩

private theorem card_filter_evenOverpartitions_eq_sum_sortedParts (n : ℕ)
    (P : Multiset ℕ → Prop) [DecidablePred P] (Q : List ℕ → Prop) [DecidablePred Q]
    (hPQ : ∀ p : Nat.Partition n, P p.parts ↔ Q (p.parts.sort (· ≥ ·))) :
    ((evenOverpartitions n).filter fun x ↦ P x.1.parts).card =
      ∑ w ∈ (sortedPartsFuel (n + n) n n).toFinset.filter Q,
        2 ^ (w.toFinset.filter Even).card := by
  let S : Finset (Nat.Partition n) := Finset.univ.filter fun p ↦ P p.parts
  have hcard : ((evenOverpartitions n).filter fun x ↦ P x.1.parts).card =
      (S.sigma fun p ↦ (p.parts.toFinset.filter Even).powerset).card := by
    refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩) ?_ ?_ ?_
    · intro ⟨p, T⟩ hx
      rw [Finset.mem_filter, mem_evenOverpartitions, isEvenOverpartition_iff] at hx
      simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powerset, Finset.subset_iff]
      exact ⟨hx.2, fun a ha ↦ ⟨hx.1.1 ha, hx.1.2 a ha⟩⟩
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
    · intro ⟨p, T⟩ hmem
      simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powerset, Finset.subset_iff] at hmem
      exact ⟨(p, T), Finset.mem_filter.mpr
        ⟨mem_evenOverpartitions.mpr ⟨fun a ha ↦ (hmem.2 ha).1, fun a ha ↦ (hmem.2 ha).2⟩,
          hmem.1⟩, rfl⟩
  have hsum : ((evenOverpartitions n).filter fun x ↦ P x.1.parts).card =
      ∑ p ∈ S, 2 ^ (p.parts.toFinset.filter Even).card := by
    rw [hcard, Finset.card_sigma]; exact Finset.sum_congr rfl fun p _ ↦ Finset.card_powerset _
  have himg : S.image (fun p ↦ p.parts.sort (· ≥ ·)) =
      (sortedPartsFuel (n + n) n n).toFinset.filter Q := by
    rw [← image_sort_parts_univ n, Finset.filter_image]
    congr 1; exact Finset.filter_congr fun p _ ↦ hPQ p
  rw [hsum, ← himg, Finset.sum_image fun a _ b _ h ↦ Nat.Partition.sort_parts_injective h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfin : p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by
    ext a; simp [Multiset.mem_sort]
  rw [hfin]

private theorem d2eCount_eq_sum_sortedParts (n : ℕ) :
    d2eCount n =
      ∑ w ∈ (sortedPartsFuel (n + n) n n).toFinset.filter (fun w ↦ Even w.length),
        2 ^ (w.toFinset.filter Even).card := by
  rw [d2eCount_def, evenLenEvenOverpartitions_def]
  exact card_filter_evenOverpartitions_eq_sum_sortedParts n
    (fun s ↦ Even s.card) (fun l ↦ Even l.length)
    (fun p ↦ by rw [Multiset.length_sort])

private theorem d2oCount_eq_sum_sortedParts (n : ℕ) :
    d2oCount n =
      ∑ w ∈ (sortedPartsFuel (n + n) n n).toFinset.filter (fun w ↦ Odd w.length),
        2 ^ (w.toFinset.filter Even).card := by
  rw [d2oCount_def, oddLenEvenOverpartitions_def]
  exact card_filter_evenOverpartitions_eq_sum_sortedParts n
    (fun s ↦ Odd s.card) (fun l ↦ Odd l.length)
    (fun p ↦ by rw [Multiset.length_sort])

/-! ### Parity-Preserving Near-Involution and Parity of $d_2^e(n)$ and $d_2^o(n)$ -/

private theorem mem_odds_of_not_nonempty_filter_even {n : ℕ} {p : Nat.Partition n}
    (h : ¬ (p.parts.toFinset.filter Even).Nonempty) : p ∈ Nat.Partition.odds n := by
  rw [mem_odds_iff]
  intro a ha hae
  exact h ⟨a, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha, hae⟩⟩

private theorem not_nonempty_filter_even_of_mem_odds {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.odds n) : ¬ (p.parts.toFinset.filter Even).Nonempty := by
  rintro ⟨a, ha⟩
  rw [Finset.mem_filter, Multiset.mem_toFinset] at ha
  exact (mem_odds_iff.mp hp a ha.1) ha.2

private theorem snd_eq_empty_of_not_nonempty_filter_even {n : ℕ}
    {x : Nat.Partition n × Finset ℕ} (hx : x ∈ evenOverpartitions n)
    (h : ¬ (x.1.parts.toFinset.filter Even).Nonempty) : x.2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have hx' := isEvenOverpartition_iff.mp (mem_evenOverpartitions.mp hx)
  exact h ⟨a, Finset.mem_filter.mpr ⟨hx'.1 ha, hx'.2 a ha⟩⟩

/-- Explicit near-involution on `evenOverpartitions n` that preserves underlying partition length
parity: when `x.1` contains an even part it toggles whether the largest even part belongs to
`x.2`, and when all parts of `x.1` are odd (so `x.2 = ∅`) it conjugates Franklin's involution on
distinct-part partitions by Glaisher's bijection `glaisherEquiv n`. Outside `evenOverpartitions n`,
it acts as the identity. -/
def mostlyEvenMap {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Nat.Partition n × Finset ℕ :=
  if x ∈ evenOverpartitions n then
    if hne : (x.1.parts.toFinset.filter Even).Nonempty then
      let e := (x.1.parts.toFinset.filter Even).max' hne
      (x.1, if e ∈ x.2 then x.2.erase e else insert e x.2)
    else
      let hodd : x.1 ∈ Nat.Partition.odds n := by
        exact mem_odds_of_not_nonempty_filter_even hne
      let q := glaisherEquiv n ⟨x.1, hodd⟩
      (((glaisherEquiv n).symm ⟨franklinMap q.1, franklinMap_mem_distincts q.2⟩).1, ∅)
  else x

/-- Definitional unfolding of `mostlyEvenMap`. -/
theorem mostlyEvenMap_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    mostlyEvenMap x =
      if x ∈ evenOverpartitions n then
        if hne : (x.1.parts.toFinset.filter Even).Nonempty then
          let e := (x.1.parts.toFinset.filter Even).max' hne
          (x.1, if e ∈ x.2 then x.2.erase e else insert e x.2)
        else
          let hodd : x.1 ∈ Nat.Partition.odds n := by
            exact mem_odds_of_not_nonempty_filter_even hne
          let q := glaisherEquiv n ⟨x.1, hodd⟩
          (((glaisherEquiv n).symm ⟨franklinMap q.1, franklinMap_mem_distincts q.2⟩).1, ∅)
      else x := rfl

/-- Outside `evenOverpartitions n`, `mostlyEvenMap` acts as the identity. -/
theorem mostlyEvenMap_of_notMem {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∉ evenOverpartitions n) : mostlyEvenMap x = x := by
  simp only [mostlyEvenMap_def, hx, ↓reduceIte]

/-- Evaluation of `mostlyEvenMap` on an even-part overpartition having at least one even part. -/
theorem mostlyEvenMap_of_nonempty_filter_even {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n) (hne : (x.1.parts.toFinset.filter Even).Nonempty) :
    mostlyEvenMap x =
      (x.1,
        let e := (x.1.parts.toFinset.filter Even).max' hne
        if e ∈ x.2 then x.2.erase e else insert e x.2) := by
  simp only [mostlyEvenMap_def, hx, ↓reduceIte, hne, dite_true]

/-- Evaluation of `mostlyEvenMap` on an even-part overpartition whose underlying parts are all
odd. -/
theorem mostlyEvenMap_of_mem_odds {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n) (hodd : x.1 ∈ Nat.Partition.odds n) :
    mostlyEvenMap x =
      (((glaisherEquiv n).symm
        ⟨franklinMap (glaisherEquiv n ⟨x.1, hodd⟩).1,
          franklinMap_mem_distincts (glaisherEquiv n ⟨x.1, hodd⟩).2⟩).1, ∅) := by
  have hnot := not_nonempty_filter_even_of_mem_odds hodd
  simp only [mostlyEvenMap_def, hx, ↓reduceIte, hnot, dite_false]

/-- `mostlyEvenMap` preserves membership in `evenOverpartitions n`. -/
theorem mostlyEvenMap_mem_evenOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n) : mostlyEvenMap x ∈ evenOverpartitions n := by
  by_cases hne : (x.1.parts.toFinset.filter Even).Nonempty
  · rw [mostlyEvenMap_of_nonempty_filter_even hx hne, mem_evenOverpartitions,
      isEvenOverpartition_iff]
    dsimp only
    set e := (x.1.parts.toFinset.filter Even).max' hne
    have he_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    have hx' := isEvenOverpartition_iff.mp (mem_evenOverpartitions.mp hx)
    split_ifs
    · exact ⟨fun _ ha ↦ hx'.1 (Finset.erase_subset _ _ ha),
        fun _ ha ↦ hx'.2 _ (Finset.erase_subset _ _ ha)⟩
    · exact ⟨Finset.insert_subset_iff.mpr ⟨he_mem.1, hx'.1⟩,
        fun _ ha ↦ (Finset.mem_insert.mp ha).elim (· ▸ he_mem.2) (hx'.2 _)⟩
  · rw [mostlyEvenMap_of_mem_odds hx (mem_odds_of_not_nonempty_filter_even hne),
      mem_evenOverpartitions, isEvenOverpartition_iff]
    exact ⟨Finset.empty_subset _, fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩

/-- `mostlyEvenMap` is an involution on `Nat.Partition n × Finset ℕ`. -/
theorem mostlyEvenMap_involutive (n : ℕ) :
    Function.Involutive (mostlyEvenMap (n := n)) := by
  intro x
  by_cases hx : x ∈ evenOverpartitions n
  · by_cases hne : (x.1.parts.toFinset.filter Even).Nonempty
    · have hy := mostlyEvenMap_mem_evenOverpartitions hx
      rw [mostlyEvenMap_of_nonempty_filter_even hx hne] at hy ⊢
      dsimp only at hy ⊢
      rw [mostlyEvenMap_of_nonempty_filter_even hy hne]
      dsimp only
      set e := (x.1.parts.toFinset.filter Even).max' hne
      by_cases he : e ∈ x.2
      · simp only [he, ↓reduceIte, Finset.notMem_erase, Finset.insert_erase he]
      · simp only [he, ↓reduceIte, Finset.mem_insert, true_or, Finset.erase_insert he]
    · have hodd := mem_odds_of_not_nonempty_filter_even hne
      have hsnd := snd_eq_empty_of_not_nonempty_filter_even hx hne
      have hy := mostlyEvenMap_mem_evenOverpartitions hx
      rw [mostlyEvenMap_of_mem_odds hx hodd] at hy ⊢
      let q := glaisherEquiv n ⟨x.1, hodd⟩
      let q' : {p // p ∈ Nat.Partition.distincts n} :=
        ⟨franklinMap q.1, franklinMap_mem_distincts q.2⟩
      let p' := (glaisherEquiv n).symm q'
      change mostlyEvenMap (p'.1, ∅) = x
      rw [mostlyEvenMap_of_mem_odds hy p'.2]
      have hfr :
          (⟨franklinMap (glaisherEquiv n ⟨p'.1, p'.2⟩).1,
            franklinMap_mem_distincts (glaisherEquiv n ⟨p'.1, p'.2⟩).2⟩ :
            {p // p ∈ Nat.Partition.distincts n}) = q := by
        apply Subtype.ext; change franklinMap (glaisherEquiv n ⟨p'.1, p'.2⟩).1 = q.1
        rw [(glaisherEquiv n).apply_symm_apply q']; exact franklinMap_franklinMap q.1
      rw [hfr]
      exact Prod.ext (congrArg Subtype.val ((glaisherEquiv n).symm_apply_apply ⟨x.1, hodd⟩))
        hsnd.symm
  · rw [mostlyEvenMap_of_notMem hx, mostlyEvenMap_of_notMem hx]

/-- Applying `mostlyEvenMap` twice returns the original pair. -/
@[simp]
theorem mostlyEvenMap_mostlyEvenMap {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    mostlyEvenMap (mostlyEvenMap x) = x :=
  mostlyEvenMap_involutive n x

/-- `mostlyEvenMap` preserves the length parity of the underlying partition on
`evenOverpartitions n`. -/
theorem even_card_parts_mostlyEvenMap_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n) :
    Even (mostlyEvenMap x).1.parts.card ↔ Even x.1.parts.card := by
  by_cases hne : (x.1.parts.toFinset.filter Even).Nonempty
  · rw [mostlyEvenMap_of_nonempty_filter_even hx hne]
  · have hodd := mem_odds_of_not_nonempty_filter_even hne
    rw [mostlyEvenMap_of_mem_odds hx hodd]
    dsimp only
    rw [even_card_parts_iff_of_mem_odds (Subtype.prop _), even_card_parts_iff_of_mem_odds hodd]

/-- Odd length-parity preservation under `mostlyEvenMap` on `evenOverpartitions n`. -/
theorem odd_card_parts_mostlyEvenMap_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n) :
    Odd (mostlyEvenMap x).1.parts.card ↔ Odd x.1.parts.card := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, even_card_parts_mostlyEvenMap_iff hx]

/-- `mostlyEvenMap` maps `evenLenEvenOverpartitions n` into `evenLenEvenOverpartitions n`. -/
theorem mostlyEvenMap_mem_evenLenEvenOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenLenEvenOverpartitions n) :
    mostlyEvenMap x ∈ evenLenEvenOverpartitions n := by
  rw [mem_evenLenEvenOverpartitions] at hx ⊢
  exact ⟨mostlyEvenMap_mem_evenOverpartitions hx.1,
    (even_card_parts_mostlyEvenMap_iff hx.1).mpr hx.2⟩

/-- `mostlyEvenMap` maps `oddLenEvenOverpartitions n` into `oddLenEvenOverpartitions n`. -/
theorem mostlyEvenMap_mem_oddLenEvenOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ oddLenEvenOverpartitions n) :
    mostlyEvenMap x ∈ oddLenEvenOverpartitions n := by
  rw [mem_oddLenEvenOverpartitions] at hx ⊢
  exact ⟨mostlyEvenMap_mem_evenOverpartitions hx.1,
    (odd_card_parts_mostlyEvenMap_iff hx.1).mpr hx.2⟩

/-- Characterization of the fixed points of `mostlyEvenMap` inside `evenOverpartitions n`:
`mostlyEvenMap x = x` holds if and only if `n = omega m` for some integer `m` and `x` is the
nonoverlined odd-part Glaisher preimage of Franklin's exceptional partition `franklinExceptional m`.
-/
theorem mostlyEvenMap_eq_self_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n) :
    mostlyEvenMap x = x ↔
      ∃ m : ℤ, ∃ h : omega m = n,
        x =
          (((glaisherEquiv n).symm
            ⟨h ▸ franklinExceptional m,
              by cases h; exact franklinExceptional_mem_distincts m⟩).1, ∅) := by
  constructor
  · intro heq
    by_cases hne : (x.1.parts.toFinset.filter Even).Nonempty
    · rw [mostlyEvenMap_of_nonempty_filter_even hx hne] at heq
      have hsnd := congrArg Prod.snd heq
      dsimp only at hsnd
      split_ifs at hsnd with he
      · exact absurd he (hsnd ▸ Finset.notMem_erase _ _)
      · exact absurd (hsnd ▸ Finset.mem_insert_self _ _) he
    · have hodd := mem_odds_of_not_nonempty_filter_even hne
      have hsnd := snd_eq_empty_of_not_nonempty_filter_even hx hne
      rw [mostlyEvenMap_of_mem_odds hx hodd] at heq
      have happ :
          (⟨franklinMap (glaisherEquiv n ⟨x.1, hodd⟩).1,
            franklinMap_mem_distincts (glaisherEquiv n ⟨x.1, hodd⟩).2⟩ :
            {p // p ∈ Nat.Partition.distincts n}) = glaisherEquiv n ⟨x.1, hodd⟩ :=
        ((glaisherEquiv n).symm_apply_eq).mp (Subtype.ext (congrArg Prod.fst heq))
      obtain ⟨m, hm, hq⟩ := (franklinMap_eq_self_iff (glaisherEquiv n ⟨x.1, hodd⟩).2).mp
        (congrArg Subtype.val happ)
      refine ⟨m, hm, ?_⟩
      have hxsub :
          ⟨x.1, hodd⟩ =
            (glaisherEquiv n).symm
              ⟨hm ▸ franklinExceptional m,
                by cases hm; exact franklinExceptional_mem_distincts m⟩ :=
        ((glaisherEquiv n).eq_symm_apply).mpr (Subtype.ext hq)
      exact Prod.ext (congrArg Subtype.val hxsub) hsnd
  · rintro ⟨m, rfl, hxeq⟩
    rw [hxeq] at hx ⊢
    rw [mostlyEvenMap_of_mem_odds hx (Subtype.prop _)]
    refine Prod.ext (congrArg (fun q ↦ ((glaisherEquiv (omega m)).symm q).1) ?_) rfl
    apply Subtype.ext; dsimp only
    rw [(glaisherEquiv (omega m)).apply_symm_apply]
    exact franklinMap_franklinExceptional m

private noncomputable def mostlyEvenFixedPt (m : ℤ) : Nat.Partition (omega m) × Finset ℕ :=
  (((glaisherEquiv (omega m)).symm
    ⟨franklinExceptional m, franklinExceptional_mem_distincts m⟩).1, ∅)

private theorem mostlyEvenFixedPt_mem_evenOverpartitions (m : ℤ) :
    mostlyEvenFixedPt m ∈ evenOverpartitions (omega m) := by
  rw [mostlyEvenFixedPt, mem_evenOverpartitions, isEvenOverpartition_iff]
  exact ⟨Finset.empty_subset _, fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩

private theorem mostlyEvenMap_eq_self_iff_mostlyEvenFixedPt (m : ℤ)
    {x : Nat.Partition (omega m) × Finset ℕ} (hx : x ∈ evenOverpartitions (omega m)) :
    mostlyEvenMap x = x ↔ x = mostlyEvenFixedPt m := by
  rw [mostlyEvenMap_eq_self_iff hx]
  exact ⟨fun ⟨m', hm', hx'⟩ ↦ by obtain rfl := omega_injective hm'; exact hx',
    fun h ↦ ⟨m, rfl, h⟩⟩

private theorem even_card_parts_mostlyEvenFixedPt_iff (m : ℤ) :
    Even (mostlyEvenFixedPt m).1.parts.card ↔ m % 4 = 0 ∨ m % 4 = 1 := by
  have hodd : (mostlyEvenFixedPt m).1 ∈ Nat.Partition.odds (omega m) := Subtype.prop _
  rw [even_card_parts_iff_of_mem_odds hodd, even_omega_iff]

private theorem odd_card_parts_mostlyEvenFixedPt_iff (m : ℤ) :
    Odd (mostlyEvenFixedPt m).1.parts.card ↔ m % 4 = 2 ∨ m % 4 = 3 := by
  have hodd : (mostlyEvenFixedPt m).1 ∈ Nat.Partition.odds (omega m) := Subtype.prop _
  rw [odd_card_parts_iff_of_mem_odds hodd, odd_omega_iff]

/-- Parity of $d_2^e(n)$: `d2eCount n % 2 = 1` if and only if `n = omega (4 * k)` or
`n = omega (4 * k + 1)` for some `k : ℤ`, and `0` otherwise. -/
theorem d2eCount_mod_two (n : ℕ) :
    d2eCount n % 2 =
      if ∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 1) then 1 else 0 := by
  rw [d2eCount_def]
  split_ifs with h01
  · obtain ⟨m, rfl, hm⟩ := (exists_omega_zero_one_iff n).mp h01
    refine card_mod_two_eq_one_of_involutive _ mostlyEvenMap (mostlyEvenMap_involutive (omega m))
      (fun _ ↦ mostlyEvenMap_mem_evenLenEvenOverpartitions) (mostlyEvenFixedPt m)
      (mem_evenLenEvenOverpartitions.mpr ⟨mostlyEvenFixedPt_mem_evenOverpartitions m,
        (even_card_parts_mostlyEvenFixedPt_iff m).mpr hm⟩)
      fun _ hx ↦ mostlyEvenMap_eq_self_iff_mostlyEvenFixedPt m
        (mem_evenLenEvenOverpartitions.mp hx).1
  · refine card_mod_two_eq_zero_of_involutive _ mostlyEvenMap (mostlyEvenMap_involutive n)
      (fun _ ↦ mostlyEvenMap_mem_evenLenEvenOverpartitions) fun x hx heq ↦ ?_
    rw [mem_evenLenEvenOverpartitions] at hx
    obtain ⟨m, rfl, hxeq⟩ := (mostlyEvenMap_eq_self_iff hx.1).mp heq
    have hfix : x = mostlyEvenFixedPt m := hxeq
    exact h01 ((exists_omega_zero_one_iff (omega m)).mpr
      ⟨m, rfl, (even_card_parts_mostlyEvenFixedPt_iff m).mp (hfix ▸ hx.2)⟩)

/-- Parity of $d_2^o(n)$: `d2oCount n % 2 = 1` if and only if `n = omega (4 * k + 2)` or
`n = omega (4 * k + 3)` for some `k : ℤ`, and `0` otherwise. -/
theorem d2oCount_mod_two (n : ℕ) :
    d2oCount n % 2 =
      if ∃ k : ℤ, n = omega (4 * k + 2) ∨ n = omega (4 * k + 3) then 1 else 0 := by
  rw [d2oCount_def]
  split_ifs with h23
  · obtain ⟨m, rfl, hm⟩ := (exists_omega_two_three_iff n).mp h23
    refine card_mod_two_eq_one_of_involutive _ mostlyEvenMap (mostlyEvenMap_involutive (omega m))
      (fun _ ↦ mostlyEvenMap_mem_oddLenEvenOverpartitions) (mostlyEvenFixedPt m)
      (mem_oddLenEvenOverpartitions.mpr ⟨mostlyEvenFixedPt_mem_evenOverpartitions m,
        (odd_card_parts_mostlyEvenFixedPt_iff m).mpr hm⟩)
      fun _ hx ↦ mostlyEvenMap_eq_self_iff_mostlyEvenFixedPt m
        (mem_oddLenEvenOverpartitions.mp hx).1
  · refine card_mod_two_eq_zero_of_involutive _ mostlyEvenMap (mostlyEvenMap_involutive n)
      (fun _ ↦ mostlyEvenMap_mem_oddLenEvenOverpartitions) fun x hx heq ↦ ?_
    rw [mem_oddLenEvenOverpartitions] at hx
    obtain ⟨m, rfl, hxeq⟩ := (mostlyEvenMap_eq_self_iff hx.1).mp heq
    have hfix : x = mostlyEvenFixedPt m := hxeq
    exact h23 ((exists_omega_two_three_iff (omega m)).mpr
      ⟨m, rfl, (odd_card_parts_mostlyEvenFixedPt_iff m).mp (hfix ▸ hx.2)⟩)

/-! ### Parity-Reversing Near-Involution and Difference $d_2^e(n) - d_2^o(n)$ -/

private theorem parts_and_snd_of_evenOverpartitionsEquiv {n : ℕ}
    {x : Nat.Partition n × Finset ℕ} (hx : x ∈ evenOverpartitions n) :
    x.1.parts = (evenOverpartitionsEquiv n ⟨x, hx⟩).2.1.parts +
        (evenOverpartitionsEquiv n ⟨x, hx⟩).2.2.1.parts ∧
      x.2 = (evenOverpartitionsEquiv n ⟨x, hx⟩).2.2.1.parts.toFinset := by
  have hsymm : ((evenOverpartitionsEquiv n).symm (evenOverpartitionsEquiv n ⟨x, hx⟩)).1 = x :=
    congrArg Subtype.val ((evenOverpartitionsEquiv n).symm_apply_apply ⟨x, hx⟩)
  exact ⟨by conv_lhs => rw [← hsymm]; exact evenOverpartitionsEquiv_symm_apply_fst_parts n _,
    by conv_lhs => rw [← hsymm]; exact evenOverpartitionsEquiv_symm_apply_snd n _⟩

private theorem mem_distincts_and_snd_eq_filter_even_of_notMem_nonOddDistincts {n : ℕ}
    {x : Nat.Partition n × Finset ℕ} (hx : x ∈ evenOverpartitions n)
    (h : (evenOverpartitionsEquiv n ⟨x, hx⟩).2.1 ∉
      nonOddDistincts (evenOverpartitionsEquiv n ⟨x, hx⟩).1.1) :
    x.1 ∈ Nat.Partition.distincts n ∧ x.2 = x.1.parts.toFinset.filter Even := by
  set y := evenOverpartitionsEquiv n ⟨x, hx⟩
  rw [mem_nonOddDistincts, not_not, mem_oddDistincts_iff] at h
  have hnu : y.2.2.1 ∈ evenDistincts (n - y.1.1) := y.2.2.2
  rw [mem_evenDistincts] at hnu
  obtain ⟨hparts, hsnd⟩ := parts_and_snd_of_evenOverpartitionsEquiv hx
  have hdisj : Disjoint y.2.1.parts y.2.2.1.parts :=
    Multiset.disjoint_left.mpr fun {a} ha₁ ha₂ ↦ (h.1 a ha₁) (hnu.1 a ha₂)
  refine ⟨mem_distincts_iff.mpr (by rw [hparts]; exact Multiset.nodup_add.mpr ⟨h.2, hnu.2, hdisj⟩),
    ?_⟩
  ext a
  rw [hsnd, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_toFinset, hparts,
    Multiset.mem_add]
  exact ⟨fun ha ↦ ⟨Or.inr ha, hnu.1 a ha⟩,
    fun ⟨ha, hae⟩ ↦ ha.elim (fun h1 ↦ absurd hae (h.1 a h1)) id⟩

private theorem notMem_nonOddDistincts_of_mem_distincts {n : ℕ}
    {x : Nat.Partition n × Finset ℕ} (hx : x ∈ evenOverpartitions n)
    (hd : x.1 ∈ Nat.Partition.distincts n) (hsnd : x.2 = x.1.parts.toFinset.filter Even) :
    (evenOverpartitionsEquiv n ⟨x, hx⟩).2.1 ∉
      nonOddDistincts (evenOverpartitionsEquiv n ⟨x, hx⟩).1.1 := by
  rw [mem_nonOddDistincts, not_not, mem_oddDistincts_iff]
  have hparts := evenOverpartitionsEquiv_apply_snd_fst_parts n ⟨x, hx⟩
  have hnodup := mem_distincts_iff.mp hd
  rw [hparts]
  refine ⟨fun a ha hae ↦ ?_, Multiset.nodup_of_le (Multiset.sub_le_self _ _) hnodup⟩
  have ha_mem : a ∈ x.1.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) ha
  have ha_x2 : a ∈ x.2 := by
    rw [hsnd, Finset.mem_filter, Multiset.mem_toFinset]; exact ⟨ha_mem, hae⟩
  have hcnt1 : x.1.parts.count a = 1 :=
    Nat.le_antisymm (Multiset.nodup_iff_count_le_one.mp hnodup a) (Multiset.count_pos.mpr ha_mem)
  have hcnt2 : 1 ≤ x.2.val.count a := Multiset.count_pos.mpr ha_x2
  have hpos := Multiset.count_pos.mpr ha
  dsimp only at hpos
  rw [Multiset.count_sub] at hpos; omega

/-- Explicit near-involution on `evenOverpartitions n` combining van Leeuwen's involution on the
nonoverlined subpartition `μ` (when `μ ∉ Q_o`) and Franklin's involution on the merged distinct-part
partition (when `μ ∈ Q_o`, preserving the rule that all even parts are overlined). Outside
`evenOverpartitions n`, it acts as the identity. -/
def mostlyEqualMap {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Nat.Partition n × Finset ℕ :=
  if hx : x ∈ evenOverpartitions n then
    let y := evenOverpartitionsEquiv n ⟨x, hx⟩
    if y.2.1 ∈ nonOddDistincts y.1.1 then
      ((evenOverpartitionsEquiv n).symm ⟨y.1, vanLeeuwenMap y.2.1, y.2.2⟩).1
    else (franklinMap x.1, (franklinMap x.1).parts.toFinset.filter Even)
  else x

/-- Definitional unfolding of `mostlyEqualMap`. -/
theorem mostlyEqualMap_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    mostlyEqualMap x =
      if hx : x ∈ evenOverpartitions n then
        let y := evenOverpartitionsEquiv n ⟨x, hx⟩
        if y.2.1 ∈ nonOddDistincts y.1.1 then
          ((evenOverpartitionsEquiv n).symm ⟨y.1, vanLeeuwenMap y.2.1, y.2.2⟩).1
        else (franklinMap x.1, (franklinMap x.1).parts.toFinset.filter Even)
      else x := rfl

/-- Outside `evenOverpartitions n`, `mostlyEqualMap` acts as the identity. -/
theorem mostlyEqualMap_of_notMem {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∉ evenOverpartitions n) : mostlyEqualMap x = x := by
  simp only [mostlyEqualMap_def, hx, dite_false]

/-- Evaluation of `mostlyEqualMap` in the van Leeuwen branch (`μ ∈ nonOddDistincts`). -/
theorem mostlyEqualMap_of_mem_nonOddDistincts {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n)
    (h : (evenOverpartitionsEquiv n ⟨x, hx⟩).2.1 ∈
      nonOddDistincts (evenOverpartitionsEquiv n ⟨x, hx⟩).1.1) :
    mostlyEqualMap x =
      ((evenOverpartitionsEquiv n).symm
        ⟨(evenOverpartitionsEquiv n ⟨x, hx⟩).1,
          vanLeeuwenMap (evenOverpartitionsEquiv n ⟨x, hx⟩).2.1,
          (evenOverpartitionsEquiv n ⟨x, hx⟩).2.2⟩).1 := by
  simp only [mostlyEqualMap_def, hx, dite_true, h, ↓reduceIte]

/-- Evaluation of `mostlyEqualMap` in the Franklin branch (`μ ∉ nonOddDistincts`). -/
theorem mostlyEqualMap_of_notMem_nonOddDistincts {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n)
    (h : (evenOverpartitionsEquiv n ⟨x, hx⟩).2.1 ∉
      nonOddDistincts (evenOverpartitionsEquiv n ⟨x, hx⟩).1.1) :
    mostlyEqualMap x = (franklinMap x.1, (franklinMap x.1).parts.toFinset.filter Even) := by
  simp only [mostlyEqualMap_def, hx, dite_true, h, ↓reduceIte]

/-- `mostlyEqualMap` preserves membership in `evenOverpartitions n`. -/
theorem mostlyEqualMap_mem_evenOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n) : mostlyEqualMap x ∈ evenOverpartitions n := by
  by_cases h : (evenOverpartitionsEquiv n ⟨x, hx⟩).2.1 ∈
      nonOddDistincts (evenOverpartitionsEquiv n ⟨x, hx⟩).1.1
  · rw [mostlyEqualMap_of_mem_nonOddDistincts hx h]
    exact Subtype.prop _
  · rw [mostlyEqualMap_of_notMem_nonOddDistincts hx h, mem_evenOverpartitions,
      isEvenOverpartition_iff]
    exact ⟨Finset.filter_subset _ _, fun _ ha ↦ (Finset.mem_filter.mp ha).2⟩

/-- `mostlyEqualMap` is an involution on `Nat.Partition n × Finset ℕ`. -/
theorem mostlyEqualMap_involutive (n : ℕ) :
    Function.Involutive (mostlyEqualMap (n := n)) := by
  intro x
  by_cases hx : x ∈ evenOverpartitions n
  · by_cases h : (evenOverpartitionsEquiv n ⟨x, hx⟩).2.1 ∈
        nonOddDistincts (evenOverpartitionsEquiv n ⟨x, hx⟩).1.1
    · set y := evenOverpartitionsEquiv n ⟨x, hx⟩
      have hx' := mostlyEqualMap_mem_evenOverpartitions hx
      rw [mostlyEqualMap_of_mem_nonOddDistincts hx h] at hx' ⊢
      let z : {p // p ∈ evenOverpartitions n} :=
        (evenOverpartitionsEquiv n).symm ⟨y.1, vanLeeuwenMap y.2.1, y.2.2⟩
      change mostlyEqualMap z.1 = x
      have hz_eq := (evenOverpartitionsEquiv n).apply_symm_apply ⟨y.1, vanLeeuwenMap y.2.1, y.2.2⟩
      have hz_mem : (evenOverpartitionsEquiv n ⟨z.1, hx'⟩).2.1 ∈
          nonOddDistincts (evenOverpartitionsEquiv n ⟨z.1, hx'⟩).1.1 :=
        hz_eq ▸ vanLeeuwenMap_mem_nonOddDistincts h
      rw [mostlyEqualMap_of_mem_nonOddDistincts hx' hz_mem]
      have harg :
          (⟨(evenOverpartitionsEquiv n ⟨z.1, hx'⟩).1,
            vanLeeuwenMap (evenOverpartitionsEquiv n ⟨z.1, hx'⟩).2.1,
            (evenOverpartitionsEquiv n ⟨z.1, hx'⟩).2.2⟩ :
            Σ m : Fin (n + 1), Nat.Partition m.1 × {ν // ν ∈ evenDistincts (n - m.1)}) = y := by
        rw [hz_eq, vanLeeuwenMap_vanLeeuwenMap]
      rw [harg]
      exact congrArg Subtype.val ((evenOverpartitionsEquiv n).symm_apply_apply ⟨x, hx⟩)
    · obtain ⟨hd, hsnd⟩ := mem_distincts_and_snd_eq_filter_even_of_notMem_nonOddDistincts hx h
      have hz := mostlyEqualMap_mem_evenOverpartitions hx
      rw [mostlyEqualMap_of_notMem_nonOddDistincts hx h] at hz ⊢
      have hnot := notMem_nonOddDistincts_of_mem_distincts hz (franklinMap_mem_distincts hd) rfl
      rw [mostlyEqualMap_of_notMem_nonOddDistincts hz hnot]
      dsimp only; rw [franklinMap_franklinMap]
      exact Prod.ext rfl hsnd.symm
  · rw [mostlyEqualMap_of_notMem hx, mostlyEqualMap_of_notMem hx]

/-- Applying `mostlyEqualMap` twice returns the original pair. -/
@[simp]
theorem mostlyEqualMap_mostlyEqualMap {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    mostlyEqualMap (mostlyEqualMap x) = x :=
  mostlyEqualMap_involutive n x

/-- Characterization of the fixed points of `mostlyEqualMap` inside `evenOverpartitions n`:
`mostlyEqualMap x = x` holds if and only if `n = omega m` for some integer `m` and `x` is
Franklin's exceptional partition `franklinExceptional m` with all even parts overlined. -/
theorem mostlyEqualMap_eq_self_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n) :
    mostlyEqualMap x = x ↔
      ∃ m : ℤ, ∃ h : omega m = n,
        x = (h ▸ franklinExceptional m,
          (h ▸ franklinExceptional m).parts.toFinset.filter Even) := by
  constructor
  · intro heq
    by_cases h : (evenOverpartitionsEquiv n ⟨x, hx⟩).2.1 ∈
        nonOddDistincts (evenOverpartitionsEquiv n ⟨x, hx⟩).1.1
    · rw [mostlyEqualMap_of_mem_nonOddDistincts hx h] at heq
      have hsub :
          (evenOverpartitionsEquiv n).symm
            ⟨(evenOverpartitionsEquiv n ⟨x, hx⟩).1,
              vanLeeuwenMap (evenOverpartitionsEquiv n ⟨x, hx⟩).2.1,
              (evenOverpartitionsEquiv n ⟨x, hx⟩).2.2⟩ = ⟨x, hx⟩ :=
        Subtype.ext heq
      have happ := ((evenOverpartitionsEquiv n).symm_apply_eq).mp hsub
      exact absurd (Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp happ).2)).1
        (vanLeeuwenMap_ne_self h)
    · obtain ⟨hd, hsnd⟩ := mem_distincts_and_snd_eq_filter_even_of_notMem_nonOddDistincts hx h
      rw [mostlyEqualMap_of_notMem_nonOddDistincts hx h] at heq
      obtain ⟨m, hm, hxp⟩ := (franklinMap_eq_self_iff hd).mp (congrArg Prod.fst heq)
      exact ⟨m, hm, Prod.ext hxp (by rw [hsnd, hxp])⟩
  · rintro ⟨m, rfl, hxeq⟩
    rw [hxeq] at hx ⊢
    have hnot :=
      notMem_nonOddDistincts_of_mem_distincts hx (franklinExceptional_mem_distincts m) rfl
    rw [mostlyEqualMap_of_notMem_nonOddDistincts hx hnot]
    dsimp only; rw [franklinMap_franklinExceptional m]

/-- Away from fixed points in `evenOverpartitions n`, `mostlyEqualMap` changes the length of the
underlying partition by `±1`. -/
theorem card_parts_mostlyEqualMap_of_ne {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n) (hne : mostlyEqualMap x ≠ x) :
    (mostlyEqualMap x).1.parts.card = x.1.parts.card + 1 ∨
      x.1.parts.card = (mostlyEqualMap x).1.parts.card + 1 := by
  by_cases h : (evenOverpartitionsEquiv n ⟨x, hx⟩).2.1 ∈
      nonOddDistincts (evenOverpartitionsEquiv n ⟨x, hx⟩).1.1
  · let y := evenOverpartitionsEquiv n ⟨x, hx⟩
    have hy_mem : y.2.1 ∈ nonOddDistincts y.1.1 := h
    rw [mostlyEqualMap_of_mem_nonOddDistincts hx h]
    let z : {p // p ∈ evenOverpartitions n} :=
      (evenOverpartitionsEquiv n).symm ⟨y.1, vanLeeuwenMap y.2.1, y.2.2⟩
    change z.1.1.parts.card = x.1.parts.card + 1 ∨ x.1.parts.card = z.1.1.parts.card + 1
    have hcard_x : x.1.parts.card = y.2.1.parts.card + y.2.2.1.parts.card :=
      card_parts_eq_add_of_evenOverpartitionsEquiv ⟨x, hx⟩
    have hcard_z := card_parts_eq_add_of_evenOverpartitionsEquiv z
    rw [(evenOverpartitionsEquiv n).apply_symm_apply _] at hcard_z
    dsimp only at hcard_z
    rcases card_parts_vanLeeuwenMap hy_mem with hinc | hdec <;> [left; right] <;> omega
  · obtain ⟨hd, hsnd⟩ := mem_distincts_and_snd_eq_filter_even_of_notMem_nonOddDistincts hx h
    rw [mostlyEqualMap_of_notMem_nonOddDistincts hx h] at hne ⊢
    exact card_parts_franklinMap_of_ne hd fun hfr ↦ hne (Prod.ext hfr (by rw [hfr, hsnd]))

/-- Away from fixed points in `evenOverpartitions n`, `mostlyEqualMap` reverses the length parity
of the underlying partition. -/
theorem even_card_parts_mostlyEqualMap_iff_of_ne {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n) (hne : mostlyEqualMap x ≠ x) :
    Even (mostlyEqualMap x).1.parts.card ↔ Odd x.1.parts.card := by
  rcases card_parts_mostlyEqualMap_of_ne hx hne with h1 | h2
  · rw [h1, Nat.even_add_one, Nat.not_even_iff_odd]
  · rw [h2, Nat.odd_add_one, Nat.not_odd_iff_even]

/-- Odd length-parity reversal under `mostlyEqualMap` away from fixed points. -/
theorem odd_card_parts_mostlyEqualMap_iff_of_ne {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ evenOverpartitions n) (hne : mostlyEqualMap x ≠ x) :
    Odd (mostlyEqualMap x).1.parts.card ↔ Even x.1.parts.card := by
  rw [← Nat.not_even_iff_odd, even_card_parts_mostlyEqualMap_iff_of_ne hx hne,
    Nat.not_odd_iff_even]

private def mostlyEqualFixedPt (m : ℤ) : Nat.Partition (omega m) × Finset ℕ :=
  (franklinExceptional m, (franklinExceptional m).parts.toFinset.filter Even)

private theorem mostlyEqualFixedPt_mem_evenOverpartitions (m : ℤ) :
    mostlyEqualFixedPt m ∈ evenOverpartitions (omega m) := by
  rw [mostlyEqualFixedPt, mem_evenOverpartitions, isEvenOverpartition_iff]
  exact ⟨Finset.filter_subset _ _, fun _ ha ↦ (Finset.mem_filter.mp ha).2⟩

private theorem mostlyEqualMap_mostlyEqualFixedPt (m : ℤ) :
    mostlyEqualMap (mostlyEqualFixedPt m) = mostlyEqualFixedPt m :=
  (mostlyEqualMap_eq_self_iff (mostlyEqualFixedPt_mem_evenOverpartitions m)).mpr ⟨m, rfl, rfl⟩

private theorem mostlyEqualMap_eq_self_iff_mostlyEqualFixedPt (m : ℤ)
    {x : Nat.Partition (omega m) × Finset ℕ} (hx : x ∈ evenOverpartitions (omega m)) :
    mostlyEqualMap x = x ↔ x = mostlyEqualFixedPt m := by
  rw [mostlyEqualMap_eq_self_iff hx]
  exact ⟨fun ⟨m', hm', hx'⟩ ↦ by obtain rfl := omega_injective hm'; exact hx',
    fun h ↦ h ▸ ⟨m, rfl, rfl⟩⟩

private theorem card_erase_evenLen_eq_oddLen (m : ℤ) :
    ((evenLenEvenOverpartitions (omega m)).erase (mostlyEqualFixedPt m)).card =
      ((oddLenEvenOverpartitions (omega m)).erase (mostlyEqualFixedPt m)).card := by
  refine Finset.card_bij (fun x _ ↦ mostlyEqualMap x) ?_
    (fun _ _ _ _ h ↦ (mostlyEqualMap_involutive (omega m)).injective h) ?_
  · intro x hx
    rw [Finset.mem_erase, mem_evenLenEvenOverpartitions] at hx
    have hne := mt (mostlyEqualMap_eq_self_iff_mostlyEqualFixedPt m hx.2.1).mp hx.1
    refine Finset.mem_erase.mpr ⟨fun himg ↦ hx.1 (by
        simpa [mostlyEqualMap_mostlyEqualFixedPt] using congrArg mostlyEqualMap himg),
      mem_oddLenEvenOverpartitions.mpr ⟨mostlyEqualMap_mem_evenOverpartitions hx.2.1,
        (odd_card_parts_mostlyEqualMap_iff_of_ne hx.2.1 hne).mpr hx.2.2⟩⟩
  · intro y hy
    rw [Finset.mem_erase, mem_oddLenEvenOverpartitions] at hy
    have hne := mt (mostlyEqualMap_eq_self_iff_mostlyEqualFixedPt m hy.2.1).mp hy.1
    exact ⟨mostlyEqualMap y, Finset.mem_erase.mpr ⟨fun himg ↦ hy.1 (by
        simpa [mostlyEqualMap_mostlyEqualFixedPt] using congrArg mostlyEqualMap himg),
      mem_evenLenEvenOverpartitions.mpr ⟨mostlyEqualMap_mem_evenOverpartitions hy.2.1,
        (even_card_parts_mostlyEqualMap_iff_of_ne hy.2.1 hne).mpr hy.2.2⟩⟩,
      mostlyEqualMap_mostlyEqualMap y⟩

/-- Difference $d_2^e(\omega_m) - d_2^o(\omega_m) = (-1)^m$ at a generalized pentagonal number. -/
theorem d2eCount_sub_d2oCount_omega (m : ℤ) :
    (d2eCount (omega m) : ℤ) - d2oCount (omega m) = (m.negOnePow : ℤ) := by
  rw [d2eCount_def, d2oCount_def, ← neg_one_pow_card_parts_franklinExceptional]
  have herase := card_erase_evenLen_eq_oddLen m
  have hmem := mostlyEqualFixedPt_mem_evenOverpartitions m
  have hcard_eq : (mostlyEqualFixedPt m).1.parts.card = (franklinExceptional m).parts.card := rfl
  rcases Nat.even_or_odd (mostlyEqualFixedPt m).1.parts.card with hev | hodd
  · have := Finset.card_erase_add_one (mem_evenLenEvenOverpartitions.mpr ⟨hmem, hev⟩)
    have hnot : mostlyEqualFixedPt m ∉ oddLenEvenOverpartitions (omega m) := by
      rw [mem_oddLenEvenOverpartitions, not_and, Nat.not_odd_iff_even]; exact fun _ ↦ hev
    rw [Finset.erase_eq_of_notMem hnot] at herase
    rw [← hcard_eq, hev.neg_one_pow]; omega
  · have := Finset.card_erase_add_one (mem_oddLenEvenOverpartitions.mpr ⟨hmem, hodd⟩)
    have hnot : mostlyEqualFixedPt m ∉ evenLenEvenOverpartitions (omega m) := by
      rw [mem_evenLenEvenOverpartitions, not_and, Nat.not_even_iff_odd]; exact fun _ ↦ hodd
    rw [Finset.erase_eq_of_notMem hnot] at herase
    rw [← hcard_eq, hodd.neg_one_pow]; omega

/-- Away from generalized pentagonal numbers, $d_2^e(n) - d_2^o(n) = 0$. -/
theorem d2eCount_sub_d2oCount_of_not_omega {n : ℕ} (hn : ¬ ∃ m : ℤ, n = omega m) :
    (d2eCount n : ℤ) - d2oCount n = 0 := by
  suffices hcard : d2eCount n = d2oCount n by omega
  rw [d2eCount_def, d2oCount_def]
  have hne : ∀ {x : Nat.Partition n × Finset ℕ}, x ∈ evenOverpartitions n → mostlyEqualMap x ≠ x :=
    fun hx heq ↦ let ⟨m, hm, _⟩ := (mostlyEqualMap_eq_self_iff hx).mp heq; hn ⟨m, hm.symm⟩
  refine Finset.card_bij (fun x _ ↦ mostlyEqualMap x) ?_
    (fun _ _ _ _ h ↦ (mostlyEqualMap_involutive n).injective h) ?_
  · intro x hx
    rw [mem_evenLenEvenOverpartitions] at hx
    exact mem_oddLenEvenOverpartitions.mpr ⟨mostlyEqualMap_mem_evenOverpartitions hx.1,
      (odd_card_parts_mostlyEqualMap_iff_of_ne hx.1 (hne hx.1)).mpr hx.2⟩
  · intro y hy
    rw [mem_oddLenEvenOverpartitions] at hy
    exact ⟨mostlyEqualMap y, mem_evenLenEvenOverpartitions.mpr
      ⟨mostlyEqualMap_mem_evenOverpartitions hy.1,
        (even_card_parts_mostlyEqualMap_iff_of_ne hy.1 (hne hy.1)).mpr hy.2⟩,
      mostlyEqualMap_mostlyEqualMap y⟩

/-- Full combinatorial identity for $d_2^e(n) - d_2^o(n)$ for all `n : ℕ`: it equals `(-1)^m`
when `n = omega m` and `0` otherwise. -/
theorem d2eCount_sub_d2oCount (n : ℕ) :
    (d2eCount n : ℤ) - d2oCount n =
      if h : ∃ m : ℤ, n = omega m then (h.choose.negOnePow : ℤ) else 0 := by
  split_ifs with h
  · have hm := d2eCount_sub_d2oCount_omega h.choose; rwa [← h.choose_spec] at hm
  · exact d2eCount_sub_d2oCount_of_not_omega h

/-! ### Combinatorial Proof of Enumeration Modulo 4 -/

private theorem d2oCount_mod_two_eq_zero_of_not_two_three (n : ℕ)
    (h : ¬ ∃ k : ℤ, n = omega (4 * k + 2) ∨ n = omega (4 * k + 3)) :
    d2oCount n % 2 = 0 := by
  rw [d2oCount_mod_two]
  split_ifs
  rfl

private theorem d2eCount_mod_two_eq_zero_of_not_zero_one (n : ℕ)
    (h : ¬ ∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 1)) :
    d2eCount n % 2 = 0 := by
  rw [d2eCount_mod_two]
  split_ifs
  rfl

/-- When `n` is not a generalized pentagonal number, $d_2(n) \equiv 0 \pmod{4}$. -/
theorem evenOverpartitionCount_modEq_four_zero_of_not_omega {n : ℕ}
    (hn : ¬ ∃ m : ℤ, n = omega m) :
    evenOverpartitionCount n ≡ 0 [MOD 4] := by
  have hsum := evenOverpartitionCount_eq_d2eCount_add_d2oCount n
  have hsub := d2eCount_sub_d2oCount_of_not_omega hn
  have hmod := d2eCount_mod_two_eq_zero_of_not_zero_one n
    (fun ⟨k, hk⟩ ↦ hk.elim (fun h ↦ hn ⟨_, h⟩) (fun h ↦ hn ⟨_, h⟩))
  change evenOverpartitionCount n % 4 = 0 % 4
  omega

/-- At generalized pentagonal numbers of index `4 * k`, $d_2(\omega_{4k}) \equiv 1 \pmod{4}$. -/
theorem evenOverpartitionCount_omega_four_mul_modEq_four (k : ℤ) :
    evenOverpartitionCount (omega (4 * k)) ≡ 1 [MOD 4] := by
  have hsum := evenOverpartitionCount_eq_d2eCount_add_d2oCount (omega (4 * k))
  have hsub := d2eCount_sub_d2oCount_omega (4 * k)
  rw [Int.negOnePow_even (4 * k) ⟨2 * k, by ring⟩, Units.val_one] at hsub
  have hmod := d2oCount_mod_two_eq_zero_of_not_two_three (omega (4 * k))
    (fun ⟨k', hk⟩ ↦ by rcases hk with h | h <;> have := omega_injective h <;> omega)
  change evenOverpartitionCount (omega (4 * k)) % 4 = 1 % 4
  omega

/-- At generalized pentagonal numbers of index `4 * k + 1`,
$d_2(\omega_{4k + 1}) \equiv 3 \pmod{4}$. -/
theorem evenOverpartitionCount_omega_four_mul_add_one_modEq_four (k : ℤ) :
    evenOverpartitionCount (omega (4 * k + 1)) ≡ 3 [MOD 4] := by
  have hsum := evenOverpartitionCount_eq_d2eCount_add_d2oCount (omega (4 * k + 1))
  have hsub := d2eCount_sub_d2oCount_omega (4 * k + 1)
  rw [Int.negOnePow_odd (4 * k + 1) ⟨2 * k, by ring⟩, Units.val_neg, Units.val_one] at hsub
  have hmod := d2oCount_mod_two_eq_zero_of_not_two_three (omega (4 * k + 1))
    (fun ⟨k', hk⟩ ↦ by rcases hk with h | h <;> have := omega_injective h <;> omega)
  change evenOverpartitionCount (omega (4 * k + 1)) % 4 = 3 % 4
  omega

/-- At generalized pentagonal numbers of index `4 * k + 2`,
$d_2(\omega_{4k + 2}) \equiv 3 \pmod{4}$. -/
theorem evenOverpartitionCount_omega_four_mul_add_two_modEq_four (k : ℤ) :
    evenOverpartitionCount (omega (4 * k + 2)) ≡ 3 [MOD 4] := by
  have hsum := evenOverpartitionCount_eq_d2eCount_add_d2oCount (omega (4 * k + 2))
  have hsub := d2eCount_sub_d2oCount_omega (4 * k + 2)
  rw [Int.negOnePow_even (4 * k + 2) ⟨2 * k + 1, by ring⟩, Units.val_one] at hsub
  have hmod := d2eCount_mod_two_eq_zero_of_not_zero_one (omega (4 * k + 2))
    (fun ⟨k', hk⟩ ↦ by rcases hk with h | h <;> have := omega_injective h <;> omega)
  change evenOverpartitionCount (omega (4 * k + 2)) % 4 = 3 % 4
  omega

/-- At generalized pentagonal numbers of index `4 * k + 3`,
$d_2(\omega_{4k + 3}) \equiv 1 \pmod{4}$. -/
theorem evenOverpartitionCount_omega_four_mul_add_three_modEq_four (k : ℤ) :
    evenOverpartitionCount (omega (4 * k + 3)) ≡ 1 [MOD 4] := by
  have hsum := evenOverpartitionCount_eq_d2eCount_add_d2oCount (omega (4 * k + 3))
  have hsub := d2eCount_sub_d2oCount_omega (4 * k + 3)
  rw [Int.negOnePow_odd (4 * k + 3) ⟨2 * k + 1, by ring⟩, Units.val_neg, Units.val_one] at hsub
  have hmod := d2eCount_mod_two_eq_zero_of_not_zero_one (omega (4 * k + 3))
    (fun ⟨k', hk⟩ ↦ by rcases hk with h | h <;> have := omega_injective h <;> omega)
  change evenOverpartitionCount (omega (4 * k + 3)) % 4 = 1 % 4
  omega

/-- Complete modulo-$4$ characterization of `evenOverpartitionCount n` proved combinatorially:
`d_2(n) % 4` equals `1` if `n = \omega_{4k}` or `n = \omega_{4k + 3}`, `3` if
`n = \omega_{4k + 1}` or `n = \omega_{4k + 2}`, and `0` otherwise. -/
theorem evenOverpartitionCount_mod_four (n : ℕ) :
    evenOverpartitionCount n % 4 =
      if ∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 3) then 1
      else if ∃ k : ℤ, n = omega (4 * k + 1) ∨ n = omega (4 * k + 2) then 3
      else 0 := by
  split_ifs with h03 h12
  · obtain ⟨k, rfl | rfl⟩ := h03
    · exact evenOverpartitionCount_omega_four_mul_modEq_four k
    · exact evenOverpartitionCount_omega_four_mul_add_three_modEq_four k
  · obtain ⟨k, rfl | rfl⟩ := h12
    · exact evenOverpartitionCount_omega_four_mul_add_one_modEq_four k
    · exact evenOverpartitionCount_omega_four_mul_add_two_modEq_four k
  · refine evenOverpartitionCount_modEq_four_zero_of_not_omega fun hm ↦ ?_
    exact (exists_omega_iff_zero_three_or_one_two_aux n).mp hm |>.elim h03 h12

/-! ### Worked Numerical Checks for Small $n$ and Involution Examples -/

/-- Exact evaluations $(d_2^e(n), d_2^o(n))$ for $n = 1, \dots, 6$. -/
theorem d2eCount_d2oCount_one_through_six :
    (d2eCount 1 = 0 ∧ d2oCount 1 = 1) ∧ (d2eCount 2 = 1 ∧ d2oCount 2 = 2) ∧
    (d2eCount 3 = 2 ∧ d2oCount 3 = 2) ∧ (d2eCount 4 = 4 ∧ d2oCount 4 = 4) ∧
    (d2eCount 5 = 6 ∧ d2oCount 5 = 5) ∧ (d2eCount 6 = 10 ∧ d2oCount 6 = 10) := by
  simp only [d2eCount_eq_sum_sortedParts, d2oCount_eq_sum_sortedParts]
  decide

/-- Exact evaluation $d_2^e(7) = 14$ and $d_2^o(7) = 13$. -/
theorem d2eCount_d2oCount_seven : d2eCount 7 = 14 ∧ d2oCount 7 = 13 := by
  rw [d2eCount_eq_sum_sortedParts, d2oCount_eq_sum_sortedParts]
  decide

/-- Exact evaluation $d_2^e(8) = 22$ and $d_2^o(8) = 22$. -/
theorem d2eCount_d2oCount_eight : d2eCount 8 = 22 ∧ d2oCount 8 = 22 := by
  rw [d2eCount_eq_sum_sortedParts, d2oCount_eq_sum_sortedParts]
  decide

private theorem franklinSlope_eq_one_of_sort {n : ℕ} {p : Nat.Partition n} {l : List ℕ}
    (hsort : p.parts.sort (· ≥ ·) = l)
    (hl : ∀ _ : 2 ≤ l.length, l[1]'(by omega) + 1 ≠ l[0]'(by omega))
    (hne : l ≠ []) :
    franklinSlope p = 1 := by
  have hs1 : 1 ≤ franklinSlope p := by
    rw [le_franklinSlope_iff]
    refine ⟨by rw [hsort]; exact List.length_pos_of_ne_nil hne, fun i _ hi ↦ ?_⟩
    have hi0 : i.1 = 0 := by omega
    simp [hi0]
  have hs2 : ¬ 2 ≤ franklinSlope p := by
    rw [le_franklinSlope_iff]
    rintro ⟨hlen, hdiag⟩
    have hlen' : 2 ≤ l.length := by rwa [← hsort]
    have h1 := hdiag ⟨1, hlen⟩ (by omega) (by simp)
    simp only [Fin.getElem_fin] at h1
    have hget1 : (p.parts.sort (· ≥ ·))[1]'(by omega) = l[1]'(by omega) := by simp [hsort]
    have hget0 : (p.parts.sort (· ≥ ·))[0]'(by omega) = l[0]'(by omega) := by simp [hsort]
    rw [hget1, hget0] at h1
    exact hl hlen' h1
  omega

private theorem isEvenOverpartition_empty {n : ℕ} (p : Nat.Partition n) :
    IsEvenOverpartition p ∅ :=
  isEvenOverpartition_iff.mpr ⟨Finset.empty_subset _, fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩

private theorem mostlyEvenMap_eval_of_odds_distinct {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    {r q : Nat.Partition n} (hx : IsEvenOverpartition x.1 x.2)
    (hodd : ∀ a ∈ x.1.parts, ¬ Even a) (hdist : x.1.parts.Nodup)
    (hr_dist : r.parts.Nodup) (hfr : franklinMap x.1 = r)
    (hgl : glaisherSplit r.parts = q.parts) :
    mostlyEvenMap x = (q, ∅) := by
  have hx_mem := mem_evenOverpartitions.mpr hx
  have hx_odd := mem_odds_iff.mpr hodd
  have hx_od : x.1 ∈ Nat.Partition.oddDistincts n :=
    Finset.mem_inter.mpr ⟨hx_odd, mem_distincts_iff.mpr hdist⟩
  rw [mostlyEvenMap_of_mem_odds hx_mem hx_odd]
  have hgl_x : (glaisherEquiv n ⟨x.1, hx_odd⟩).1 = x.1 :=
    (glaisherEquiv_eq_self_iff ⟨x.1, hx_odd⟩).mpr hx_od
  have hsub :
      (⟨franklinMap (glaisherEquiv n ⟨x.1, hx_odd⟩).1,
        franklinMap_mem_distincts (glaisherEquiv n ⟨x.1, hx_odd⟩).2⟩ :
        {t // t ∈ Nat.Partition.distincts n}) = ⟨r, mem_distincts_iff.mpr hr_dist⟩ := by
    apply Subtype.ext; dsimp only; rw [hgl_x, hfr]
  rw [hsub]
  have hq_odd : q ∈ Nat.Partition.odds n := by
    rw [mem_odds_iff, ← hgl]
    exact fun a ha ↦ Nat.not_even_iff_odd.mpr (odd_of_mem_glaisherSplit ha)
  have hsymm : (glaisherEquiv n).symm ⟨r, mem_distincts_iff.mpr hr_dist⟩ = ⟨q, hq_odd⟩ := by
    rw [(glaisherEquiv n).symm_apply_eq, eq_comm, glaisherEquiv_eq_iff_glaisherSplit_eq]
    exact hgl
  exact Prod.ext (congrArg Subtype.val hsymm) rfl

private theorem mostlyEvenMap_eval_toggle_empty {n : ℕ} {p : Nat.Partition n} (e : ℕ)
    (hfilt : p.parts.toFinset.filter Even = {e} ∨
      ∃ a, a < e ∧ p.parts.toFinset.filter Even = {e, a}) :
    mostlyEvenMap (p, (∅ : Finset ℕ)) = (p, {e}) := by
  have hx : (p, (∅ : Finset ℕ)) ∈ evenOverpartitions n :=
    mem_evenOverpartitions.mpr (isEvenOverpartition_empty p)
  have hne : (p.parts.toFinset.filter Even).Nonempty := by
    rcases hfilt with h | ⟨a, _, h⟩ <;> rw [h] <;> simp
  have hmax : (p.parts.toFinset.filter Even).max' hne = e := by
    rcases hfilt with h | ⟨a, ha, h⟩
    · simp [h]
    · exact le_antisymm
        (Finset.max'_le _ _ _ fun y hy ↦ by
          rw [h, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> omega)
        (Finset.le_max' _ _ (by rw [h]; simp))
  rw [mostlyEvenMap_of_nonempty_filter_even hx hne]
  dsimp only
  rw [hmax]
  simp

private theorem mostlyEvenMap_eval_fixed_glaisher {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (m : ℤ) (hm : omega m = n) (hx : IsEvenOverpartition x.1 x.2)
    (hgl : glaisherSplit (hm ▸ franklinExceptional m).parts = x.1.parts) (hsnd : x.2 = ∅) :
    mostlyEvenMap x = x := by
  rw [(mostlyEvenMap_eq_self_iff (mem_evenOverpartitions.mpr hx)).mpr ?_]
  refine ⟨m, hm, Prod.ext ?_ hsnd⟩
  have hodd : x.1 ∈ Nat.Partition.odds n := by
    rw [mem_odds_iff, ← hgl]
    exact fun a ha ↦ Nat.not_even_iff_odd.mpr (odd_of_mem_glaisherSplit ha)
  have hsymm :
      (⟨x.1, hodd⟩ : {t // t ∈ Nat.Partition.odds n}) =
        (glaisherEquiv n).symm
          ⟨hm ▸ franklinExceptional m,
            by cases hm; exact franklinExceptional_mem_distincts m⟩ := by
    rw [(glaisherEquiv n).eq_symm_apply, glaisherEquiv_eq_iff_glaisherSplit_eq]
    exact hgl
  exact congrArg Subtype.val hsymm

/-- Concrete pairing of `mostlyEvenMap` on `oddLenEvenOverpartitions 7`: `((7), ∅)` maps to
`((3, 3, 1), ∅)`. -/
theorem mostlyEvenMap_seven_example :
    (Nat.Partition.ofSums 7 {7} (by decide), (∅ : Finset ℕ)) ∈ oddLenEvenOverpartitions 7 ∧
      mostlyEvenMap (Nat.Partition.ofSums 7 {7} (by decide), (∅ : Finset ℕ)) =
        (Nat.Partition.ofSums 7 {3, 3, 1} (by decide), ∅) := by
  have hp_parts : (Nat.Partition.ofSums 7 {7} (by decide)).parts = ({7} : Multiset ℕ) :=
    parts_ofSums_eq _ (by decide)
  constructor
  · rw [mem_oddLenEvenOverpartitions, mem_evenOverpartitions, isEvenOverpartition_iff, hp_parts]
    decide
  let r := Nat.Partition.ofSums 7 {6, 1} (by decide)
  have hr_parts : r.parts = ({6, 1} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  have hq_parts :
      (Nat.Partition.ofSums 7 {3, 3, 1} (by decide)).parts = ({3, 3, 1} : Multiset ℕ) :=
    parts_ofSums_eq _ (by decide)
  have hp_sort : (Nat.Partition.ofSums 7 {7} (by decide)).parts.sort (· ≥ ·) = [7] := by
    rw [hp_parts]; exact sort_coe_of_pairwise (by decide)
  have hsl : franklinSlope (Nat.Partition.ofSums 7 {7} (by decide)) = 1 :=
    franklinSlope_eq_one_of_sort hp_sort (fun h ↦ by simp at h) (by decide)
  have hfr : franklinMap (Nat.Partition.ofSums 7 {7} (by decide)) = r := by
    apply Nat.Partition.ext
    rw [parts_franklinMap_of_mem_distincts (mem_distincts_iff.mpr (by rw [hp_parts]; decide)),
      hp_sort, hsl, hr_parts]
    decide
  refine mostlyEvenMap_eval_of_odds_distinct (isEvenOverpartition_empty _)
    (by rw [hp_parts]; decide) (by rw [hp_parts]; decide) (by rw [hr_parts]; decide) hfr ?_
  have h6 : glaisherSplitPart 6 = {3, 3} :=
    glaisherSplitPart_two_pow_mul_of_odd (m := 3) (k := 1) ⟨1, rfl⟩
  have h1 : glaisherSplitPart 1 = {1} := glaisherSplitPart_of_odd ⟨0, rfl⟩
  rw [hr_parts, hq_parts]
  change glaisherSplit (6 ::ₘ {1}) = 3 ::ₘ 3 ::ₘ {1}
  rw [glaisherSplit_cons, glaisherSplit_singleton, h6, h1]
  decide

/-- Concrete overline-toggle pairing of `mostlyEvenMap` on `oddLenEvenOverpartitions 7`:
`((4, 2, 1), ∅)` maps to `((4, 2, 1), {4})`. -/
theorem mostlyEvenMap_four_two_one_example :
    (Nat.Partition.ofSums 7 {4, 2, 1} (by decide), (∅ : Finset ℕ)) ∈
        oddLenEvenOverpartitions 7 ∧
      mostlyEvenMap (Nat.Partition.ofSums 7 {4, 2, 1} (by decide), (∅ : Finset ℕ)) =
        (Nat.Partition.ofSums 7 {4, 2, 1} (by decide), {4}) := by
  constructor
  · rw [mem_oddLenEvenOverpartitions, mem_evenOverpartitions, isEvenOverpartition_iff,
      parts_ofSums_eq _ (by decide)]
    decide
  refine mostlyEvenMap_eval_toggle_empty 4 (Or.inr ⟨2, by omega, ?_⟩)
  rw [parts_ofSums_eq _ (by decide)]; ext a
  simp only [Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
    Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Nat.even_iff]
  omega

/-- Unique fixed point of `mostlyEvenMap` in `oddLenEvenOverpartitions 7`: `((3, 1^4), ∅)`. -/
theorem mostlyEvenMap_three_ones_fixed_example :
    (Nat.Partition.ofSums 7 {3, 1, 1, 1, 1} (by decide), (∅ : Finset ℕ)) ∈
        oddLenEvenOverpartitions 7 ∧
      mostlyEvenMap (Nat.Partition.ofSums 7 {3, 1, 1, 1, 1} (by decide), (∅ : Finset ℕ)) =
        (Nat.Partition.ofSums 7 {3, 1, 1, 1, 1} (by decide), ∅) := by
  constructor
  · rw [mem_oddLenEvenOverpartitions, mem_evenOverpartitions, isEvenOverpartition_iff,
      parts_ofSums_eq _ (by decide)]
    decide
  refine mostlyEvenMap_eval_fixed_glaisher 2 omega_two (isEvenOverpartition_empty _) ?_ rfl
  have hfe : (omega_two ▸ franklinExceptional 2).parts = ({4, 3} : Multiset ℕ) := by
    have hs : (omega_two ▸ franklinExceptional 2).parts.sort (· ≥ ·) = [4, 3] := by
      cases omega_two; exact sort_parts_franklinExceptional_two
    have hs2 :
        (((omega_two ▸ franklinExceptional 2).parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) =
          ({4, 3} : Multiset ℕ) := by
      rw [hs]; rfl
    rwa [Multiset.sort_eq] at hs2
  rw [hfe, parts_ofSums_eq _ (by decide)]
  have h4 : glaisherSplitPart 4 = {1, 1, 1, 1} :=
    glaisherSplitPart_two_pow_mul_of_odd (m := 1) (k := 2) ⟨0, rfl⟩
  have h3 : glaisherSplitPart 3 = {3} := glaisherSplitPart_of_odd ⟨1, rfl⟩
  change glaisherSplit (4 ::ₘ {3}) = 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ {1}
  rw [glaisherSplit_cons, glaisherSplit_singleton, h4, h3]
  decide

private theorem eval_vanLeeuwenMap_params_aux {n : ℕ} {p : Nat.Partition n} {k : ℕ}
    (hfib_ne : vanLeeuwenFiber p 1 ≠ 0) (hfib_ns : vanLeeuwenFiber p 1 ≠ {1})
    (hmem : 2 ^ k * 1 ∈ p.parts) (hmax : ∀ j, 2 ^ j ∈ p.parts → j ≤ k) :
    p ∈ nonOddDistincts n ∧ vanLeeuwenOddParam p = 1 ∧ vanLeeuwenExpParam p = k := by
  have hp : p ∈ nonOddDistincts n :=
    mem_nonOddDistincts_iff_exists_vanLeeuwenFiber.mpr ⟨1, ⟨0, rfl⟩, hfib_ne, hfib_ns⟩
  have hm_eq : vanLeeuwenOddParam p = 1 := by
    apply le_antisymm (vanLeeuwenOddParam_le hp ⟨0, rfl⟩ hfib_ne hfib_ns)
    obtain ⟨t, ht⟩ := vanLeeuwenOddParam_odd hp
    omega
  have hk_eq : vanLeeuwenExpParam p = k := le_antisymm
    (hmax _ (by simpa [hm_eq] using two_pow_vanLeeuwenExpParam_mul_mem hp))
    (le_vanLeeuwenExpParam_of_mem hp (hm_eq.symm ▸ hmem))
  exact ⟨hp, hm_eq, hk_eq⟩

private theorem eval_vanLeeuwenMap_split_one_aux {n : ℕ} {p q : Nat.Partition n} (k : ℕ)
    (hk : 1 ≤ k) (hcnt : p.parts.count (2 ^ k) = 1)
    (hmax : ∀ j, 2 ^ j ∈ p.parts → j ≤ k)
    (hq : q.parts = p.parts.erase (2 ^ k) + {2 ^ (k - 1), 2 ^ (k - 1)}) :
    vanLeeuwenMap p = q := by
  have hx_mem : 2 ^ k * 1 ∈ p.parts := by simpa using Multiset.count_pos.mp (by omega)
  have hfib_mem : 2 ^ k * 1 ∈ vanLeeuwenFiber p 1 := mem_vanLeeuwenFiber.mpr ⟨hx_mem, k, rfl⟩
  have hfib_ne : vanLeeuwenFiber p 1 ≠ 0 :=
    Multiset.ne_zero_iff_exists_mem.mpr ⟨2 ^ k * 1, hfib_mem⟩
  have hfib_ns : vanLeeuwenFiber p 1 ≠ {1} := fun hs ↦ by
    have heq : 2 ^ k * 1 = 1 := Multiset.mem_singleton.mp (hs ▸ hfib_mem)
    have hgt : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
    omega
  obtain ⟨hp, hm_eq, hk_eq⟩ := eval_vanLeeuwenMap_params_aux hfib_ne hfib_ns hx_mem hmax
  apply Nat.Partition.ext
  have h1 : p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) = 1 := by
    simpa [hm_eq, hk_eq] using hcnt
  rw [parts_vanLeeuwenMap_of_count_eq_one hp h1, hm_eq, hk_eq]
  simpa using hq.symm

private theorem eval_vanLeeuwenMap_merge_one_aux {n : ℕ} {p q : Nat.Partition n} (k : ℕ)
    (hcnt : 2 ≤ p.parts.count (2 ^ k)) (hmax : ∀ j, 2 ^ j ∈ p.parts → j ≤ k)
    (hq : q.parts = (p.parts.erase (2 ^ k)).erase (2 ^ k) + {2 ^ (k + 1)}) :
    vanLeeuwenMap p = q := by
  have hx_mem : 2 ^ k * 1 ∈ p.parts := by simpa using Multiset.count_pos.mp (by omega)
  have hfib_cnt : 2 ≤ (vanLeeuwenFiber p 1).count (2 ^ k * 1) := by
    rw [vanLeeuwenFiber_def, Multiset.count_filter]
    split_ifs with h
    · rw [mul_one]; exact hcnt
    · exact absurd ⟨k, by rw [mul_one]; exact k.lt_two_pow_self.le, rfl⟩ h
  have hfib_ne : vanLeeuwenFiber p 1 ≠ 0 :=
    Multiset.ne_zero_iff_exists_mem.mpr ⟨2 ^ k * 1, Multiset.count_pos.mp (by omega)⟩
  have hfib_ns : vanLeeuwenFiber p 1 ≠ {1} := fun hs ↦ by
    rw [hs, Multiset.count_singleton] at hfib_cnt
    split_ifs at hfib_cnt <;> omega
  obtain ⟨hp, hm_eq, hk_eq⟩ := eval_vanLeeuwenMap_params_aux hfib_ne hfib_ns hx_mem hmax
  apply Nat.Partition.ext
  have h2 : 2 ≤ p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) := by
    simpa [hm_eq, hk_eq] using hcnt
  rw [parts_vanLeeuwenMap_of_two_le_count hp h2, hm_eq, hk_eq]
  simpa using hq.symm

private theorem mem_nonOddDistincts_cast {a b : ℕ} (h : b = a) {μ : Nat.Partition b}
    {ν : Nat.Partition a} (hμ : μ.parts = ν.parts) (hν : ν ∈ nonOddDistincts a) :
    μ ∈ nonOddDistincts b := by
  cases h; rwa [Nat.Partition.ext hμ]

private theorem parts_vanLeeuwenMap_cast {a b : ℕ} (h : b = a) {μ : Nat.Partition b}
    {ν : Nat.Partition a} (hμ : μ.parts = ν.parts) :
    (vanLeeuwenMap μ).parts = (vanLeeuwenMap ν).parts := by
  cases h; rw [Nat.Partition.ext hμ]

private theorem mostlyEqualMap_vanLeeuwen_eval_of_eq {n a : ℕ}
    {x y : Nat.Partition n × Finset ℕ} {μ ν : Nat.Partition a}
    (hx : IsEvenOverpartition x.1 x.2) (hsub : x.1.parts - x.2.val = μ.parts)
    (hμ_mem : μ ∈ nonOddDistincts a) (hvl : vanLeeuwenMap μ = ν)
    (hy_parts : y.1.parts = ν.parts + x.2.val) (hy_snd : y.2 = x.2) :
    mostlyEqualMap x = y := by
  have hx_mem := mem_evenOverpartitions.mpr hx
  have hm : (evenOverpartitionsEquiv n ⟨x, hx_mem⟩).1.1 = a := by
    rw [evenOverpartitionsEquiv_apply_fst_val, hsub, μ.parts_sum]
  have hμ : (evenOverpartitionsEquiv n ⟨x, hx_mem⟩).2.1.parts = μ.parts := by
    rw [evenOverpartitionsEquiv_apply_snd_fst_parts, hsub]
  have heqv_mem := mem_nonOddDistincts_cast hm hμ hμ_mem
  rw [mostlyEqualMap_of_mem_nonOddDistincts hx_mem heqv_mem]
  refine Prod.ext (Nat.Partition.ext ?_) ?_
  · rw [evenOverpartitionsEquiv_symm_apply_fst_parts, hy_parts,
      evenOverpartitionsEquiv_apply_snd_snd_parts]
    dsimp only
    rw [parts_vanLeeuwenMap_cast hm hμ, hvl]
  · rw [evenOverpartitionsEquiv_symm_apply_snd, evenOverpartitionsEquiv_apply_snd_snd_parts,
      Finset.val_toFinset, hy_snd]

private theorem mostlyEqualMap_franklin_eval_of_eq {n : ℕ} {x y : Nat.Partition n × Finset ℕ}
    (hx : IsEvenOverpartition x.1 x.2) (hd : x.1.parts.Nodup)
    (hsnd : x.2 = x.1.parts.toFinset.filter Even)
    (hfr : franklinMap x.1 = y.1) (hy_snd : y.2 = y.1.parts.toFinset.filter Even) :
    mostlyEqualMap x = y := by
  have hx_mem := mem_evenOverpartitions.mpr hx
  have hnot := notMem_nonOddDistincts_of_mem_distincts hx_mem (mem_distincts_iff.mpr hd) hsnd
  rw [mostlyEqualMap_of_notMem_nonOddDistincts hx_mem hnot]
  exact Prod.ext hfr (by rw [hfr, hy_snd])

/-- Concrete van Leeuwen branch pairing of `mostlyEqualMap` at `n = 8`:
`(\overline{6}, 2) \mapsto (\overline{6}, 1, 1)`. -/
theorem mostlyEqualMap_six_bar_two_example :
    (Nat.Partition.ofSums 8 {6, 2} (by decide), ({6} : Finset ℕ)) ∈
        evenLenEvenOverpartitions 8 ∧
      mostlyEqualMap (Nat.Partition.ofSums 8 {6, 2} (by decide), ({6} : Finset ℕ)) =
        (Nat.Partition.ofSums 8 {6, 1, 1} (by decide), ({6} : Finset ℕ)) := by
  constructor
  · rw [mem_evenLenEvenOverpartitions, mem_evenOverpartitions, isEvenOverpartition_iff,
      parts_ofSums_eq _ (by decide)]
    decide
  let μ := Nat.Partition.ofSums 2 {2} (by decide)
  let ν := Nat.Partition.ofSums 2 {1, 1} (by decide)
  have hμ_parts : μ.parts = ({2} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  have hν_parts : ν.parts = ({1, 1} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  have hvl : vanLeeuwenMap μ = ν := by
    refine eval_vanLeeuwenMap_split_one_aux 1 le_rfl (by rw [hμ_parts]; decide) (fun j hj ↦ ?_)
      (by rw [hμ_parts, hν_parts]; decide)
    rw [hμ_parts, Multiset.mem_singleton] at hj
    by_contra! hgt
    have hpow : 4 ≤ 2 ^ j := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hgt)
    omega
  refine mostlyEqualMap_vanLeeuwen_eval_of_eq
    (isEvenOverpartition_iff.mpr (by rw [parts_ofSums_eq _ (by decide)]; decide)) ?_
    (by rw [mem_nonOddDistincts, mem_oddDistincts_iff, hμ_parts]; decide) hvl ?_ rfl
  · rw [parts_ofSums_eq _ (by decide), hμ_parts, Finset.singleton_val]
    simp [Multiset.insert_eq_cons]
  · rw [parts_ofSums_eq _ (by decide), hν_parts, Finset.singleton_val]; decide

/-- Concrete Franklin branch pairing of `mostlyEqualMap` at `n = 8`:
`(\overline{6}, \overline{2}) \mapsto (5, \overline{2}, 1)`. -/
theorem mostlyEqualMap_six_bar_two_bar_example :
    (Nat.Partition.ofSums 8 {6, 2} (by decide), ({6, 2} : Finset ℕ)) ∈
        evenLenEvenOverpartitions 8 ∧
      mostlyEqualMap (Nat.Partition.ofSums 8 {6, 2} (by decide), ({6, 2} : Finset ℕ)) =
        (Nat.Partition.ofSums 8 {5, 2, 1} (by decide), ({2} : Finset ℕ)) := by
  have hp_parts : (Nat.Partition.ofSums 8 {6, 2} (by decide)).parts = ({6, 2} : Multiset ℕ) :=
    parts_ofSums_eq _ (by decide)
  have hq_parts : (Nat.Partition.ofSums 8 {5, 2, 1} (by decide)).parts = ({5, 2, 1} : Multiset ℕ) :=
    parts_ofSums_eq _ (by decide)
  constructor
  · rw [mem_evenLenEvenOverpartitions, mem_evenOverpartitions, isEvenOverpartition_iff, hp_parts]
    decide
  have hp_sort : (Nat.Partition.ofSums 8 {6, 2} (by decide)).parts.sort (· ≥ ·) = [6, 2] := by
    rw [hp_parts]; exact sort_coe_of_pairwise (by decide)
  have hsl : franklinSlope (Nat.Partition.ofSums 8 {6, 2} (by decide)) = 1 :=
    franklinSlope_eq_one_of_sort hp_sort (fun _ ↦ by simp) (by decide)
  have hfr : franklinMap (Nat.Partition.ofSums 8 {6, 2} (by decide)) =
      Nat.Partition.ofSums 8 {5, 2, 1} (by decide) := by
    apply Nat.Partition.ext
    rw [parts_franklinMap_of_mem_distincts (mem_distincts_iff.mpr (by rw [hp_parts]; decide)),
      hp_sort, hsl, hq_parts]
    decide
  refine mostlyEqualMap_franklin_eval_of_eq
    (isEvenOverpartition_iff.mpr (by rw [hp_parts]; decide)) (by rw [hp_parts]; decide) ?_ hfr ?_
  · rw [hp_parts]; ext a
    simp only [Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
      Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Nat.even_iff]; omega
  · rw [hq_parts]; ext a
    simp only [Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
      Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Nat.even_iff]; omega

/-- Source erratum witness for `(4, \overline{2}, 1, 1)` at `n = 8`: `mostlyEqualMap` maps it to
`(\overline{2}, 2, 2, 1, 1)` rather than `(4, \overline{2}, 2)`. -/
theorem mostlyEqualMap_four_two_bar_ones_erratum :
    (Nat.Partition.ofSums 8 {4, 2, 1, 1} (by decide), ({2} : Finset ℕ)) ∈
        evenLenEvenOverpartitions 8 ∧
      mostlyEqualMap (Nat.Partition.ofSums 8 {4, 2, 1, 1} (by decide), ({2} : Finset ℕ)) =
        (Nat.Partition.ofSums 8 {2, 2, 2, 1, 1} (by decide), ({2} : Finset ℕ)) ∧
      mostlyEqualMap (Nat.Partition.ofSums 8 {4, 2, 1, 1} (by decide), ({2} : Finset ℕ)) ≠
        (Nat.Partition.ofSums 8 {4, 2, 2} (by decide), ({2} : Finset ℕ)) := by
  have hp_parts : (Nat.Partition.ofSums 8 {4, 2, 1, 1} (by decide)).parts =
      ({4, 2, 1, 1} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  have hq_parts : (Nat.Partition.ofSums 8 {2, 2, 2, 1, 1} (by decide)).parts =
      ({2, 2, 2, 1, 1} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  have hr_parts : (Nat.Partition.ofSums 8 {4, 2, 2} (by decide)).parts =
      ({4, 2, 2} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  let μ := Nat.Partition.ofSums 6 {4, 1, 1} (by decide)
  let ν := Nat.Partition.ofSums 6 {2, 2, 1, 1} (by decide)
  have hμ_parts : μ.parts = ({4, 1, 1} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  have hν_parts : ν.parts = ({2, 2, 1, 1} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  have hvl : vanLeeuwenMap μ = ν := by
    refine eval_vanLeeuwenMap_split_one_aux 2 (by decide) (by rw [hμ_parts]; decide)
      (fun j hj ↦ ?_) (by rw [hμ_parts, hν_parts]; decide)
    rw [hμ_parts] at hj
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hj
    by_contra! hgt
    have hpow : 8 ≤ 2 ^ j := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hgt)
    rcases hj with hj | hj | hj <;> omega
  have heval :
      mostlyEqualMap (Nat.Partition.ofSums 8 {4, 2, 1, 1} (by decide), ({2} : Finset ℕ)) =
        (Nat.Partition.ofSums 8 {2, 2, 2, 1, 1} (by decide), ({2} : Finset ℕ)) := by
    refine mostlyEqualMap_vanLeeuwen_eval_of_eq
      (isEvenOverpartition_iff.mpr (by rw [hp_parts]; decide)) ?_
      (by rw [mem_nonOddDistincts, mem_oddDistincts_iff, hμ_parts]; decide) hvl ?_ rfl
    · rw [hp_parts, hμ_parts, Finset.singleton_val]
      simp [Multiset.insert_eq_cons, Multiset.cons_swap]
    · rw [hq_parts, hν_parts, Finset.singleton_val]; decide
  refine ⟨?_, heval, ?_⟩
  · rw [mem_evenLenEvenOverpartitions, mem_evenOverpartitions, isEvenOverpartition_iff, hp_parts]
    decide
  · rw [heval]; intro heq
    have hc := congrArg (fun z : Nat.Partition 8 × Finset ℕ ↦ z.1.parts.card) heq
    rw [hq_parts, hr_parts] at hc; simp at hc

/-- Source erratum witness for `(\overline{2}, 2, 2, 2)` at `n = 8`: `mostlyEqualMap` maps it to
`(4, \overline{2}, 2)` rather than `(\overline{2}, 2, 2, 1, 1)`. -/
theorem mostlyEqualMap_two_bar_twos_erratum :
    (Nat.Partition.ofSums 8 {2, 2, 2, 2} (by decide), ({2} : Finset ℕ)) ∈
        evenLenEvenOverpartitions 8 ∧
      mostlyEqualMap (Nat.Partition.ofSums 8 {2, 2, 2, 2} (by decide), ({2} : Finset ℕ)) =
        (Nat.Partition.ofSums 8 {4, 2, 2} (by decide), ({2} : Finset ℕ)) ∧
      mostlyEqualMap (Nat.Partition.ofSums 8 {2, 2, 2, 2} (by decide), ({2} : Finset ℕ)) ≠
        (Nat.Partition.ofSums 8 {2, 2, 2, 1, 1} (by decide), ({2} : Finset ℕ)) := by
  have hp_parts : (Nat.Partition.ofSums 8 {2, 2, 2, 2} (by decide)).parts =
      ({2, 2, 2, 2} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  have hq_parts : (Nat.Partition.ofSums 8 {4, 2, 2} (by decide)).parts =
      ({4, 2, 2} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  have hr_parts : (Nat.Partition.ofSums 8 {2, 2, 2, 1, 1} (by decide)).parts =
      ({2, 2, 2, 1, 1} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  let μ := Nat.Partition.ofSums 6 {2, 2, 2} (by decide)
  let ν := Nat.Partition.ofSums 6 {4, 2} (by decide)
  have hμ_parts : μ.parts = ({2, 2, 2} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  have hν_parts : ν.parts = ({4, 2} : Multiset ℕ) := parts_ofSums_eq _ (by decide)
  have hvl : vanLeeuwenMap μ = ν := by
    refine eval_vanLeeuwenMap_merge_one_aux 1 (by rw [hμ_parts]; decide) (fun j hj ↦ ?_)
      (by rw [hμ_parts, hν_parts]; decide)
    rw [hμ_parts] at hj
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hj
    by_contra! hgt
    have hpow : 4 ≤ 2 ^ j := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hgt)
    rcases hj with hj | hj | hj <;> omega
  have heval :
      mostlyEqualMap (Nat.Partition.ofSums 8 {2, 2, 2, 2} (by decide), ({2} : Finset ℕ)) =
        (Nat.Partition.ofSums 8 {4, 2, 2} (by decide), ({2} : Finset ℕ)) := by
    refine mostlyEqualMap_vanLeeuwen_eval_of_eq
      (isEvenOverpartition_iff.mpr (by rw [hp_parts]; decide)) ?_
      (by rw [mem_nonOddDistincts, mem_oddDistincts_iff, hμ_parts]; decide) hvl ?_ rfl
    · rw [hp_parts, hμ_parts, Finset.singleton_val]; simp [Multiset.insert_eq_cons]
    · rw [hq_parts, hν_parts, Finset.singleton_val]; decide
  refine ⟨?_, heval, ?_⟩
  · rw [mem_evenLenEvenOverpartitions, mem_evenOverpartitions, isEvenOverpartition_iff, hp_parts]
    decide
  · rw [heval]; intro heq
    have hc := congrArg (fun z : Nat.Partition 8 × Finset ℕ ↦ z.1.parts.card) heq
    rw [hq_parts, hr_parts] at hc; simp at hc

end Papers.arxiv_2411_03077
