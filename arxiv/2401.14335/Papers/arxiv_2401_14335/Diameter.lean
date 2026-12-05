module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Bračič, Bojan Kuzma, "On the diameter
   of a super-order-commuting graph", arXiv:2401.14335, https://arxiv.org/abs/2401.14335v1, DOI:
   https://doi.org/10.1016/j.disc.2024.114385. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.SymmSuperCommuting
public import Papers.arxiv_2401_14335.PrimesModFour
import Mathlib.Tactic.NormNum.Prime

/-!
# Exact Diameter of the Reduced Order-Super-Commuting Graph of the Symmetric Group

This module formalizes the introductory graph-theoretic criteria (Section 1) and the finite
residue-class prime decomposition tables and main diameter-`3` theorem (Subsection 2.2) of
Janko Bračič and Bojan Kuzma, *"On the diameter of a super-order-commuting graph"*
(`arXiv:2401.14335v1`), proved under standard Lean axioms.

## Main declarations

- `isUniversal_orderSuperCommutingGraph_perm_iff`,
  `connected_reducedOrderSuperCommutingGraph_perm_iff`,
  `diam_reducedOrderSuperCommutingGraph_perm_le_three`,
  `diam_reducedOrderSuperCommutingGraph_perm_eq_three_iff`: universal (dominant) vertex
  characterization on $\Delta^o(\mathrm{S}_n)$, connectedness criterion, upper bound
  $\mathrm{diam} \le 3$, and exact prime-power partition criterion for
  $\mathrm{diam}\,\Delta^o(\mathrm{S}_n)^\ast = 3$.
- `diam_eq_three_of_disjoint_prime_sums`, `diam_eq_three_of_disjoint_odd_prime_sums`,
  `diam_eq_three_of_sum_two_prime_pows`, `diam_eq_three_of_prime_pow`: sufficient arithmetic
  conditions for diameter `3` from disjoint prime decompositions, sums of two prime powers with
  distinct primes at least `5`, and nontrivial prime powers.
- `table2Decomps`, `table2ExcludedSet`,
  `exists_primes_mod_four_one_and_three_sum_of_notMem_table2Excluded`: the `66` simultaneous
  $\mathscr{P}(4, 1)$ and $\mathscr{P}(4, 3)$ decompositions up to `121` and the resulting
  representation theorem for all positive integers outside `table2ExcludedSet`.
- `table3Decomps`, `disjointOddPrimeSumExceptions`,
  `exists_disjoint_odd_prime_finsets_sum`, `exists_disjoint_prime_finsets_sum`: the `36`
  mixed-residue disjoint odd-prime decompositions and the characterization of positive integers
  outside `{1, …, 15, 17, 21, 25, 27}` as sums of two disjoint nonempty sets of odd primes.
- `diam_reducedOrderSuperCommutingGraph_perm_eq_three`,
  `ediam_reducedOrderSuperCommutingGraph_perm_eq_three`: for every `n ≥ 4` such that neither `n`
  nor `n - 1` is prime, $\Delta^o(\mathrm{S}_n)^\ast$ has diameter `3`.

## Source correspondence

`main.tex` (Section 1, lines 89–130; Subsection 2.2, lines
337–415):
- Lines 104–108: `isUniversal_orderSuperCommutingGraph_perm_iff`,
  `connected_reducedOrderSuperCommutingGraph_perm_iff`,
  `diam_reducedOrderSuperCommutingGraph_perm_le_three`.
- `\label{prop}` (Proposition 1.1, lines 112–119):
  `diam_reducedOrderSuperCommutingGraph_perm_eq_three_iff`.
- Lines 121–125, 412–413: `diam_eq_three_of_prime_pow`, `diam_eq_three_of_sum_two_prime_pows`,
  `diam_eq_three_of_disjoint_prime_sums`, `diam_eq_three_of_disjoint_odd_prime_sums`.
- `\label{Tab:2}` (lines 337–372): `table2Decomps`, `table2ExcludedSet`,
  `exists_primes_mod_four_one_and_three_sum_of_notMem_table2Excluded`.
- `\label{Tab:3}` (lines 374–401): `table3Decomps`, `disjointOddPrimeSumExceptions`,
  `exists_disjoint_odd_prime_finsets_sum`, `exists_disjoint_prime_finsets_sum`.
- `\label{cor02}` (Corollary 2.7, lines 403–415):
  `diam_reducedOrderSuperCommutingGraph_perm_nine`,
  `diam_reducedOrderSuperCommutingGraph_perm_ten`,
  `diam_reducedOrderSuperCommutingGraph_perm_fifteen`,
  `diam_reducedOrderSuperCommutingGraph_perm_twenty_one`,
  `diam_reducedOrderSuperCommutingGraph_perm_twenty_five`,
  `diam_reducedOrderSuperCommutingGraph_perm_twenty_seven`,
  `diam_reducedOrderSuperCommutingGraph_perm_eq_three`,
  `ediam_reducedOrderSuperCommutingGraph_perm_eq_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14335

open Finset

/-! ### 1. Super-Order-Commuting Graph Criteria on `Equiv.Perm (Fin n)` -/

/-- For `n ≥ 4`, the identity permutation is the unique universal vertex (called a dominant vertex
in the paper) of the order-super-commuting graph on `Equiv.Perm (Fin n)`, formalized via
`SimpleGraph.IsUniversal`. -/
theorem isUniversal_orderSuperCommutingGraph_perm_iff {n : ℕ} (hn : 4 ≤ n)
    {x : Equiv.Perm (Fin n)} :
    (Group.orderSuperCommutingGraph (Equiv.Perm (Fin n))).IsUniversal x ↔ x = 1 :=
  Equiv.Perm.isUniversal_orderSuperCommutingGraph_iff (by omega)

/-- For `n ≥ 4`, the reduced order-super-commuting graph on `Equiv.Perm (Fin n)` is connected if
and only if neither `n` nor `n - 1` is prime. -/
theorem connected_reducedOrderSuperCommutingGraph_perm_iff {n : ℕ} (hn : 4 ≤ n) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).Connected ↔
      ¬ n.Prime ∧ ¬ (n - 1).Prime :=
  Equiv.Perm.connected_reducedOrderSuperCommutingGraph_iff hn

/-- For `n ≥ 4` with neither `n` nor `n - 1` prime, the reduced order-super-commuting graph on
`Equiv.Perm (Fin n)` has diameter at most `3`. -/
theorem diam_reducedOrderSuperCommutingGraph_perm_le_three {n : ℕ} (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).diam ≤ 3 :=
  Equiv.Perm.diam_reducedOrderSuperCommutingGraph_le_three hn hnp hn1p

/-- Necessary and sufficient prime-power partition criterion for the reduced
order-super-commuting graph on `Equiv.Perm (Fin n)` (`n ≥ 4`, `n` and `n - 1` nonprime) to have
diameter `3`. -/
theorem diam_reducedOrderSuperCommutingGraph_perm_eq_three_iff {n : ℕ} (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).diam = 3 ↔
      ∃ T₁ T₂ : Finset ℕ, T₁.Nonempty ∧ T₂.Nonempty ∧ Disjoint T₁ T₂ ∧
        (∀ p ∈ T₁, p.Prime ∧ p ≤ n) ∧ (∀ q ∈ T₂, q.Prime ∧ q ≤ n) ∧
        ∃ α β : ℕ → ℕ, (∀ p ∈ T₁, 0 < α p) ∧ (∀ q ∈ T₂, 0 < β q) ∧
          (∑ p ∈ T₁, p ^ α p = n - 1 ∨ ∑ p ∈ T₁, p ^ α p = n) ∧
          ∑ q ∈ T₂, q ^ β q ≤ n ∧
          ∀ p ∈ T₁, n < p + ∑ q ∈ T₂, q ^ β q :=
  Equiv.Perm.diam_reducedOrderSuperCommutingGraph_eq_three_iff hn hnp hn1p

/-- Disjoint nonempty finite sets of primes summing into `{n - 1, n}` force the reduced
order-super-commuting graph on `Equiv.Perm (Fin n)` to have diameter `3`. -/
theorem diam_eq_three_of_disjoint_prime_sums {n : ℕ} (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime) {T₁ T₂ : Finset ℕ}
    (hT₁_ne : T₁.Nonempty) (hT₂_ne : T₂.Nonempty) (hdisj : Disjoint T₁ T₂)
    (hT₁ : ∀ p ∈ T₁, p.Prime) (hT₂ : ∀ q ∈ T₂, q.Prime)
    (hsum₁ : ∑ p ∈ T₁, p = n - 1 ∨ ∑ p ∈ T₁, p = n)
    (hsum₂_ge : n - 1 ≤ ∑ q ∈ T₂, q) (hsum₂_le : ∑ q ∈ T₂, q ≤ n) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).diam = 3 := by
  refine (diam_reducedOrderSuperCommutingGraph_perm_eq_three_iff hn hnp hn1p).mpr
    ⟨T₁, T₂, hT₁_ne, hT₂_ne, hdisj, ?_, ?_, fun _ ↦ 1, fun _ ↦ 1, by simp, by simp,
      by simpa using hsum₁, by simpa using hsum₂_le, ?_⟩
  · intro p hp
    have hle : p ≤ ∑ r ∈ T₁, r := single_le_sum (f := fun r ↦ r) (fun _ _ ↦ Nat.zero_le _) hp
    exact ⟨hT₁ p hp, by omega⟩
  · intro q hq
    have hle : q ≤ ∑ r ∈ T₂, r := single_le_sum (f := fun r ↦ r) (fun _ _ ↦ Nat.zero_le _) hq
    exact ⟨hT₂ q hq, hle.trans hsum₂_le⟩
  · intro p hp
    have hp2 : 2 ≤ p := (hT₁ p hp).two_le
    simp only [pow_one]; omega

/-- When `2 ∉ T₁`, every prime in `T₁` is at least `3`, so `n - 2 ≤ ∑ q ∈ T₂, q ≤ n` suffices for
diameter `3`. -/
theorem diam_eq_three_of_disjoint_odd_prime_sums {n : ℕ} (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime) {T₁ T₂ : Finset ℕ}
    (hT₁_ne : T₁.Nonempty) (hT₂_ne : T₂.Nonempty) (hdisj : Disjoint T₁ T₂)
    (h2₁ : 2 ∉ T₁) (hT₁ : ∀ p ∈ T₁, p.Prime) (hT₂ : ∀ q ∈ T₂, q.Prime)
    (hsum₁ : ∑ p ∈ T₁, p = n - 1 ∨ ∑ p ∈ T₁, p = n)
    (hsum₂_ge : n - 2 ≤ ∑ q ∈ T₂, q) (hsum₂_le : ∑ q ∈ T₂, q ≤ n) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).diam = 3 := by
  refine (diam_reducedOrderSuperCommutingGraph_perm_eq_three_iff hn hnp hn1p).mpr
    ⟨T₁, T₂, hT₁_ne, hT₂_ne, hdisj, ?_, ?_, fun _ ↦ 1, fun _ ↦ 1, by simp, by simp,
      by simpa using hsum₁, by simpa using hsum₂_le, ?_⟩
  · intro p hp
    have hle : p ≤ ∑ r ∈ T₁, r := single_le_sum (f := fun r ↦ r) (fun _ _ ↦ Nat.zero_le _) hp
    exact ⟨hT₁ p hp, by omega⟩
  · intro q hq
    have hle : q ≤ ∑ r ∈ T₂, r := single_le_sum (f := fun r ↦ r) (fun _ _ ↦ Nat.zero_le _) hq
    exact ⟨hT₂ q hq, hle.trans hsum₂_le⟩
  · intro p hp
    have hp2 : 2 ≤ p := (hT₁ p hp).two_le
    have hp_ne2 : p ≠ 2 := fun h ↦ h2₁ (h ▸ hp)
    simp only [pow_one]; omega

private lemma exists_two_pow_in_half :
    ∀ {n : ℕ}, 2 ≤ n → ∃ k : ℕ, 0 < k ∧ n / 2 < 2 ^ k ∧ 2 ^ k ≤ n
  | 2, _ | 3, _ => ⟨1, by omega, by omega, by omega⟩
  | n + 4, _ => by
    obtain ⟨k, hk0, hk1, hk2⟩ := exists_two_pow_in_half (n := (n + 4) / 2) (by omega)
    refine ⟨k + 1, by omega, ?_, ?_⟩ <;> rw [pow_succ] <;> omega

private lemma sum_insert_ite_pow {S : Finset ℕ} {β : ℕ → ℕ} {q₀ b₀ : ℕ} (hq₀ : q₀ ∉ S) :
    ∑ q ∈ insert q₀ S, q ^ (if q = q₀ then b₀ else β q) = q₀ ^ b₀ + ∑ q ∈ S, q ^ β q := by
  rw [sum_insert hq₀]
  simp only [↓reduceIte]
  refine congrArg (q₀ ^ b₀ + ·) (sum_congr rfl fun q hq ↦ ?_)
  have hne : q ≠ q₀ := fun heq ↦ hq₀ (heq ▸ hq)
  simp [hne]

private lemma exists_odd_prime_pow_sum_within_four (r : ℕ) :
    ∃ S : Finset ℕ, ∃ β : ℕ → ℕ,
      (∀ q ∈ S, q.Prime ∧ 3 ≤ q ∧ q ≤ r ∧ 0 < β q) ∧
      ∑ q ∈ S, q ^ β q ≤ r ∧ r ≤ 4 + ∑ q ∈ S, q ^ β q := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases (by omega :
        r ≤ 4 ∨ (5 ≤ r ∧ r ≤ 7) ∨ r = 8 ∨ (9 ≤ r ∧ r ≤ 13) ∨ r = 14 ∨ 15 ≤ r) with
      h4 | ⟨h5, h7⟩ | rfl | ⟨h9, h13⟩ | rfl | hr15
    · exact ⟨∅, fun _ ↦ 1, by simp, by simp, by simp; omega⟩
    · exact ⟨{3}, fun _ ↦ 1, fun q hq ↦ by rw [mem_singleton.mp hq]; norm_num; omega,
        by simp; omega, by simp; omega⟩
    · exact ⟨{5}, fun _ ↦ 1, fun q hq ↦ by rw [mem_singleton.mp hq]; norm_num,
        by norm_num, by norm_num⟩
    · exact ⟨{3}, fun _ ↦ 2, fun q hq ↦ by rw [mem_singleton.mp hq]; norm_num; omega,
        by simp; omega, by simp; omega⟩
    · refine ⟨{3, 7}, fun _ ↦ 1, fun q hq ↦ ?_, by decide, by decide⟩
      rcases mem_insert.mp hq with rfl | hq7
      · norm_num
      · rw [mem_singleton.mp hq7]; norm_num
    · obtain ⟨q₀, ⟨hq₀_p, hq₀_m⟩, hq₀_gt, hq₀_le2⟩ :=
        (exists_prime_mod_four_nat_in_Ioc (n := r / 2) (by omega)).2
      obtain ⟨S', β', hS', hle', hge'⟩ := ih (r - q₀) (by omega)
      have hq₀_not : q₀ ∉ S' := fun hm ↦ by have := (hS' q₀ hm).2.2.1; omega
      have hsum := sum_insert_ite_pow (β := β') (b₀ := 1) hq₀_not
      refine ⟨insert q₀ S', fun q ↦ if q = q₀ then 1 else β' q, fun q hq ↦ ?_,
        by rw [hsum, pow_one]; omega, by rw [hsum, pow_one]; omega⟩
      rcases mem_insert.mp hq with rfl | hq'
      · exact ⟨hq₀_p, by omega, by omega, by simp⟩
      · obtain ⟨hp, h3, hle_s, hb⟩ := hS' q hq'
        exact ⟨hp, h3, by omega, by simp [show q ≠ q₀ from fun e ↦ hq₀_not (e ▸ hq'), hb]⟩

private lemma exists_prime_pow_sum_within_four_avoiding {p₁ p₂ : ℕ} (hp₁ : 5 ≤ p₁)
    (hp₂ : 5 ≤ p₂) (n : ℕ) (hn5 : 5 ≤ n) :
    ∃ T₂ : Finset ℕ, ∃ β : ℕ → ℕ,
      T₂.Nonempty ∧ p₁ ∉ T₂ ∧ p₂ ∉ T₂ ∧ (∀ q ∈ T₂, q.Prime ∧ q ≤ n ∧ 0 < β q) ∧
      ∑ q ∈ T₂, q ^ β q ≤ n ∧ n ≤ 4 + ∑ q ∈ T₂, q ^ β q := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega :
        n ≤ 6 ∨ n = 7 ∨ n = 8 ∨ (9 ≤ n ∧ n ≤ 13) ∨ n = 14 ∨ 15 ≤ n) with
      h6 | rfl | rfl | ⟨h9, h13⟩ | rfl | hn15
    · exact ⟨{2}, fun _ ↦ 1, singleton_nonempty 2, by simp; omega, by simp; omega,
        fun q hq ↦ by rw [mem_singleton.mp hq]; exact ⟨Nat.prime_two, by omega, by simp⟩,
        by simp; omega, by simp; omega⟩
    · exact ⟨{3}, fun _ ↦ 1, singleton_nonempty 3, by simp; omega, by simp; omega,
        fun q hq ↦ by rw [mem_singleton.mp hq]; norm_num, by norm_num, by norm_num⟩
    · exact ⟨{2}, fun _ ↦ 2, singleton_nonempty 2, by simp; omega, by simp; omega,
        fun q hq ↦ by rw [mem_singleton.mp hq]; norm_num, by norm_num, by norm_num⟩
    · exact ⟨{3}, fun _ ↦ 2, singleton_nonempty 3, by simp; omega, by simp; omega,
        fun q hq ↦ by rw [mem_singleton.mp hq]; norm_num; omega, by simp; omega, by simp; omega⟩
    · refine ⟨{2, 3}, fun q ↦ if q = 2 then 1 else 2, ⟨2, by simp⟩,
        by simp; omega, by simp; omega, fun q hq ↦ ?_, by decide, by decide⟩
      rcases mem_insert.mp hq with rfl | hq3
      · norm_num
      · rw [mem_singleton.mp hq3]; norm_num
    · obtain ⟨⟨q₁, ⟨hq₁_p, hq₁_m⟩, hq₁_gt, hq₁_le⟩, ⟨q₃, ⟨hq₃_p, hq₃_m⟩, hq₃_gt, hq₃_le⟩⟩ :=
        exists_prime_mod_four_nat_in_Ioc (n := n / 2) (by omega)
      by_cases hcand : (q₁ ≠ p₁ ∧ q₁ ≠ p₂) ∨ (q₃ ≠ p₁ ∧ q₃ ≠ p₂)
      · obtain ⟨q₀, hq₀_p, hq₀_gt, hq₀_le_n, hq₀_ne₁, hq₀_ne₂⟩ :
            ∃ q₀ : ℕ, q₀.Prime ∧ n / 2 < q₀ ∧ q₀ ≤ n ∧ q₀ ≠ p₁ ∧ q₀ ≠ p₂ :=
          hcand.elim (fun ⟨h1, h2⟩ ↦ ⟨q₁, hq₁_p, hq₁_gt, by omega, h1, h2⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨q₃, hq₃_p, hq₃_gt, by omega, h1, h2⟩)
        by_cases hrem : n - q₀ ≤ 4
        · exact ⟨{q₀}, fun _ ↦ 1, singleton_nonempty q₀,
            by simp [hq₀_ne₁.symm], by simp [hq₀_ne₂.symm],
            fun q hq ↦ by rw [mem_singleton.mp hq]; exact ⟨hq₀_p, hq₀_le_n, by simp⟩,
            by simp [hq₀_le_n], by simp; omega⟩
        · obtain ⟨T', β', _, hp₁_not, hp₂_not, hT', hle', hge'⟩ :=
            ih (n - q₀) (by omega) (by omega)
          have hq₀_not : q₀ ∉ T' := fun hm ↦ by have := (hT' q₀ hm).2.1; omega
          have hsum := sum_insert_ite_pow (β := β') (b₀ := 1) hq₀_not
          refine ⟨insert q₀ T', fun q ↦ if q = q₀ then 1 else β' q, insert_nonempty q₀ T',
            by simp [hq₀_ne₁.symm, hp₁_not], by simp [hq₀_ne₂.symm, hp₂_not], fun q hq ↦ ?_,
            by rw [hsum, pow_one]; omega, by rw [hsum, pow_one]; omega⟩
          rcases mem_insert.mp hq with rfl | hq'
          · exact ⟨hq₀_p, hq₀_le_n, by simp⟩
          · obtain ⟨hp, hle_s, hb⟩ := hT' q hq'
            exact ⟨hp, by omega, by simp [show q ≠ q₀ from fun e ↦ hq₀_not (e ▸ hq'), hb]⟩
      · push Not at hcand
        obtain ⟨k, hk_pos, hk_gt, hk_le⟩ := exists_two_pow_in_half (n := n) (by omega)
        obtain ⟨S, β', hS, hle', hge'⟩ := exists_odd_prime_pow_sum_within_four (n - 2 ^ k)
        have h2_not : 2 ∉ S := fun hm ↦ by have := (hS 2 hm).2.1; omega
        have hp₁_not : p₁ ∉ S := fun hm ↦ by have := (hS p₁ hm).2.2.1; omega
        have hp₂_not : p₂ ∉ S := fun hm ↦ by have := (hS p₂ hm).2.2.1; omega
        have hsum := sum_insert_ite_pow (β := β') (b₀ := k) h2_not
        refine ⟨insert 2 S, fun q ↦ if q = 2 then k else β' q, insert_nonempty 2 S,
          by simp [show p₁ ≠ 2 by omega, hp₁_not], by simp [show p₂ ≠ 2 by omega, hp₂_not],
          fun q hq ↦ ?_, by rw [hsum]; omega, by rw [hsum]; omega⟩
        rcases mem_insert.mp hq with rfl | hq'
        · exact ⟨Nat.prime_two, by omega, by simp [hk_pos]⟩
        · obtain ⟨hp, h3, _, hb⟩ := hS q hq'
          exact ⟨hp, by omega, by simp [show q ≠ 2 by omega, hb]⟩

/-- If `n` or `n - 1` is a sum of two prime powers `p₁ ^ a₁ + p₂ ^ a₂` with distinct primes
`p₁, p₂ ≥ 5`, then the reduced order-super-commuting graph on `Equiv.Perm (Fin n)` has diameter
`3`. -/
theorem diam_eq_three_of_sum_two_prime_pows {n p₁ p₂ a₁ a₂ : ℕ} (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime) (hne : p₁ ≠ p₂)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁5 : 5 ≤ p₁) (hp₂5 : 5 ≤ p₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hsum : p₁ ^ a₁ + p₂ ^ a₂ = n - 1 ∨ p₁ ^ a₁ + p₂ ^ a₂ = n) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).diam = 3 := by
  have hp₁_le : p₁ ≤ p₁ ^ a₁ := Nat.le_self_pow (by omega) p₁
  have hp₂_le : p₂ ≤ p₂ ^ a₂ := Nat.le_self_pow (by omega) p₂
  obtain ⟨T₂, β, hT₂_ne, hp₁_not, hp₂_not, hT₂, hle, hge⟩ :=
    exists_prime_pow_sum_within_four_avoiding hp₁5 hp₂5 n (by omega)
  let α : ℕ → ℕ := fun p ↦ if p = p₁ then a₁ else a₂
  have hsum₁_eq : ∑ p ∈ ({p₁, p₂} : Finset ℕ), p ^ α p = p₁ ^ a₁ + p₂ ^ a₂ := by
    rw [sum_pair hne]; simp [α, hne.symm]
  refine (diam_reducedOrderSuperCommutingGraph_perm_eq_three_iff hn hnp hn1p).mpr
    ⟨{p₁, p₂}, T₂, ⟨p₁, by simp⟩, hT₂_ne, ?_, ?_, fun q hq ↦ ⟨(hT₂ q hq).1, (hT₂ q hq).2.1⟩,
      α, β, ?_, fun q hq ↦ (hT₂ q hq).2.2, hsum₁_eq ▸ hsum, hle, ?_⟩
  · rw [disjoint_left]
    rintro x hx hxT
    rcases mem_insert.mp hx with rfl | hx₂
    · exact hp₁_not hxT
    · exact hp₂_not (mem_singleton.mp hx₂ ▸ hxT)
  · rintro p hp
    rcases mem_insert.mp hp with rfl | hp'
    · exact ⟨hp₁, by omega⟩
    · rw [mem_singleton.mp hp']; exact ⟨hp₂, by omega⟩
  · rintro p hp
    rcases mem_insert.mp hp with rfl | hp'
    · simp [α, ha₁]
    · rw [mem_singleton.mp hp']; simp [α, hne.symm, ha₂]
  · rintro p hp
    rcases mem_insert.mp hp with rfl | hp' <;> [omega; (rw [mem_singleton.mp hp']; omega)]

/-! ### 2. Residue-Class Prime Decomposition Tables up to `121` -/

/-- The `66` simultaneous decompositions `(m, ps, qs)` for `1 ≤ m ≤ 121` into distinct primes
`ps` congruent to `1` modulo `4` and distinct primes `qs` congruent to `3` modulo `4`. -/
def table2Decomps : List (ℕ × List ℕ × List ℕ) := [
  (18, [5, 13], [7, 11]), (22, [5, 17], [3, 19]), (29, [29], [3, 7, 19]),
  (30, [13, 17], [7, 23]), (34, [5, 29], [3, 31]), (37, [37], [3, 11, 23]),
  (41, [41], [3, 7, 31]), (42, [5, 37], [11, 31]), (46, [5, 41], [3, 43]),
  (47, [5, 13, 29], [47]), (50, [13, 37], [3, 47]), (53, [53], [3, 7, 43]),
  (54, [13, 41], [7, 47]), (58, [5, 53], [11, 47]), (59, [5, 13, 41], [59]),
  (61, [61], [3, 11, 47]), (63, [5, 17, 41], [3, 7, 11, 19, 23]),
  (64, [5, 13, 17, 29], [3, 7, 11, 43]), (66, [5, 61], [7, 59]), (67, [13, 17, 37], [67]),
  (70, [17, 53], [3, 67]), (71, [5, 13, 53], [71]), (72, [5, 13, 17, 37], [3, 7, 19, 43]),
  (73, [73], [3, 11, 59]), (74, [13, 61], [3, 71]), (75, [5, 17, 53], [3, 7, 11, 23, 31]),
  (76, [5, 13, 17, 41], [3, 7, 19, 47]), (78, [5, 73], [7, 71]), (79, [5, 13, 61], [79]),
  (82, [29, 53], [3, 79]), (83, [5, 17, 61], [83]), (84, [5, 13, 29, 37], [3, 7, 31, 43]),
  (86, [13, 73], [3, 83]), (87, [5, 29, 53], [3, 7, 11, 19, 47]),
  (88, [5, 13, 17, 53], [3, 7, 11, 67]), (89, [89], [3, 7, 79]), (90, [17, 73], [7, 83]),
  (91, [5, 13, 73], [3, 7, 11, 23, 47]), (92, [5, 17, 29, 41], [3, 7, 11, 71]),
  (94, [5, 89], [11, 83]), (95, [5, 17, 73], [3, 7, 11, 31, 43]),
  (96, [5, 13, 17, 61], [3, 7, 19, 67]), (97, [97], [3, 11, 83]), (98, [37, 61], [19, 79]),
  (99, [5, 41, 53], [3, 7, 11, 19, 59]), (100, [5, 13, 29, 53], [3, 7, 11, 79]),
  (101, [101], [3, 19, 79]), (102, [5, 97], [19, 83]), (103, [5, 37, 61], [3, 7, 11, 23, 59]),
  (104, [5, 17, 29, 53], [3, 7, 11, 83]), (105, [5, 13, 17, 29, 41], [3, 19, 83]),
  (106, [5, 101], [23, 83]), (107, [5, 13, 89], [3, 7, 11, 19, 67]),
  (108, [5, 13, 17, 73], [3, 7, 19, 79]), (109, [109], [3, 23, 83]), (110, [13, 97], [31, 79]),
  (111, [5, 17, 89], [3, 7, 11, 19, 71]), (112, [5, 13, 41, 53], [3, 7, 19, 83]),
  (113, [113], [3, 31, 79]), (114, [5, 109], [31, 83]), (115, [5, 13, 97], [3, 7, 11, 23, 71]),
  (116, [5, 13, 37, 61], [3, 7, 23, 83]), (117, [5, 13, 17, 29, 53], [3, 31, 83]),
  (118, [5, 113], [47, 71]), (119, [5, 13, 101], [3, 7, 11, 19, 79]),
  (120, [5, 13, 29, 73], [3, 7, 31, 79])]

/-- The finite set of positive integers `≤ 121` that cannot be represented simultaneously as a sum
of distinct primes in `primesMod 4 1` and as a sum of distinct primes in `primesMod 4 3`. -/
def table2ExcludedSet : Finset ℕ :=
  Icc 1 17 ∪ Icc 19 21 ∪ Icc 23 28 ∪ Icc 31 33 ∪ Icc 35 36 ∪
    Icc 38 40 ∪ Icc 43 45 ∪ Icc 48 49 ∪ Icc 51 52 ∪ Icc 55 57 ∪
    {60, 62, 65, 68, 69, 77, 80, 81, 85, 93, 121}

/-- Definitional equality for `table2ExcludedSet`. -/
theorem table2ExcludedSet_def :
    table2ExcludedSet =
      Icc 1 17 ∪ Icc 19 21 ∪ Icc 23 28 ∪ Icc 31 33 ∪ Icc 35 36 ∪
        Icc 38 40 ∪ Icc 43 45 ∪ Icc 48 49 ∪ Icc 51 52 ∪ Icc 55 57 ∪
        {60, 62, 65, 68, 69, 77, 80, 81, 85, 93, 121} :=
  rfl

@[simp, grind =]
theorem mem_table2ExcludedSet_iff {m : ℕ} :
    m ∈ table2ExcludedSet ↔
      (1 ≤ m ∧ m ≤ 17) ∨ (19 ≤ m ∧ m ≤ 21) ∨ (23 ≤ m ∧ m ≤ 28) ∨ (31 ≤ m ∧ m ≤ 33) ∨
        (35 ≤ m ∧ m ≤ 36) ∨ (38 ≤ m ∧ m ≤ 40) ∨ (43 ≤ m ∧ m ≤ 45) ∨ (48 ≤ m ∧ m ≤ 49) ∨
        (51 ≤ m ∧ m ≤ 52) ∨ (55 ≤ m ∧ m ≤ 57) ∨ m = 60 ∨ m = 62 ∨ m = 65 ∨ m = 68 ∨
        m = 69 ∨ m = 77 ∨ m = 80 ∨ m = 81 ∨ m = 85 ∨ m = 93 ∨ m = 121 := by
  simp only [table2ExcludedSet, mem_union, mem_Icc, mem_insert, mem_singleton]
  omega

/-- The `36` additional decompositions `(m, ps, qs)` into two disjoint nonempty sets of distinct
odd primes using mixed residue classes modulo `4`. -/
def table3Decomps : List (ℕ × List ℕ × List ℕ) := [
  (16, [3, 13], [5, 11]), (19, [19], [3, 5, 11]), (20, [3, 17], [7, 13]),
  (23, [23], [3, 7, 13]), (24, [5, 19], [7, 17]), (26, [3, 23], [7, 19]),
  (28, [5, 23], [11, 17]), (31, [31], [3, 5, 23]), (32, [3, 29], [13, 19]),
  (33, [3, 7, 23], [5, 11, 17]), (35, [3, 13, 19], [5, 7, 23]), (36, [5, 31], [7, 29]),
  (38, [7, 31], [3, 5, 11, 19]), (39, [3, 5, 31], [7, 13, 19]), (40, [3, 37], [11, 29]),
  (43, [43], [3, 11, 29]), (44, [3, 41], [7, 37]), (45, [3, 11, 31], [5, 17, 23]),
  (48, [5, 43], [7, 41]), (49, [3, 5, 41], [7, 11, 31]), (51, [3, 5, 43], [7, 13, 31]),
  (52, [5, 47], [11, 41]), (55, [3, 5, 47], [7, 11, 37]), (56, [13, 43], [19, 37]),
  (57, [3, 7, 47], [5, 11, 41]), (60, [13, 47], [17, 43]), (62, [19, 43], [3, 5, 7, 47]),
  (65, [3, 19, 43], [5, 13, 47]), (68, [31, 37], [3, 5, 13, 47]),
  (69, [3, 19, 47], [5, 23, 41]), (77, [3, 31, 43], [7, 23, 47]),
  (80, [37, 43], [3, 5, 31, 41]), (81, [3, 31, 47], [11, 29, 41]),
  (85, [5, 37, 43], [7, 31, 47]), (93, [3, 43, 47], [23, 29, 41]),
  (121, [31, 43, 47], [3, 11, 29, 37, 41])]

/-- The `19` positive integers that do not admit two disjoint nonempty representations as sums of
distinct odd primes. -/
def disjointOddPrimeSumExceptions : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 21, 25, 27}

/-- Definitional equality for `disjointOddPrimeSumExceptions`. -/
theorem disjointOddPrimeSumExceptions_def :
    disjointOddPrimeSumExceptions =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 21, 25, 27} :=
  rfl

@[simp, grind =]
theorem mem_disjointOddPrimeSumExceptions_iff {m : ℕ} :
    m ∈ disjointOddPrimeSumExceptions ↔
      (1 ≤ m ∧ m ≤ 15) ∨ m = 17 ∨ m = 21 ∨ m = 25 ∨ m = 27 := by
  simp only [disjointOddPrimeSumExceptions, mem_insert, mem_singleton]
  omega

/-- Fast kernel-friendly trial-division primality test certifying primes strictly below `150`. -/
private def isPrimeLt150 (k : ℕ) : Bool :=
  Nat.ble 2 k && Nat.blt k 150 &&
    (Nat.beq k 2 || !Nat.beq (k % 2) 0) &&
    (Nat.beq k 3 || !Nat.beq (k % 3) 0) &&
    (Nat.beq k 5 || !Nat.beq (k % 5) 0) &&
    (Nat.beq k 7 || !Nat.beq (k % 7) 0) &&
    (Nat.beq k 11 || !Nat.beq (k % 11) 0)

/-- Kernel-friendly natural-number list sum avoiding typeclass projection chains in `rfl`. -/
private def natListSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + natListSum xs

/-- Computable strict-monotonicity test on `List ℕ`. -/
private def isStrictSorted : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictSorted (b :: rest)

/-- Fast boolean membership test for `table2ExcludedSet`. -/
private def isTable2Excluded (m : ℕ) : Bool :=
  (Nat.ble 1 m && Nat.ble m 17) || (Nat.ble 19 m && Nat.ble m 21) ||
    (Nat.ble 23 m && Nat.ble m 28) || (Nat.ble 31 m && Nat.ble m 33) ||
    (Nat.ble 35 m && Nat.ble m 36) || (Nat.ble 38 m && Nat.ble m 40) ||
    (Nat.ble 43 m && Nat.ble m 45) || (Nat.ble 48 m && Nat.ble m 49) ||
    (Nat.ble 51 m && Nat.ble m 52) || (Nat.ble 55 m && Nat.ble m 57) ||
    Nat.beq m 60 || Nat.beq m 62 || Nat.beq m 65 || Nat.beq m 68 || Nat.beq m 69 ||
    Nat.beq m 77 || Nat.beq m 80 || Nat.beq m 81 || Nat.beq m 85 || Nat.beq m 93 ||
    Nat.beq m 121

/-- Fast boolean membership test for `disjointOddPrimeSumExceptions`. -/
private def isDisjointOddPrimeSumException (m : ℕ) : Bool :=
  (Nat.ble 1 m && Nat.ble m 15) ||
    Nat.beq m 17 || Nat.beq m 21 || Nat.beq m 25 || Nat.beq m 27

/-- Bitmask encoding the set of first projections `m` present in a decomposition table. -/
private def tableMask : List (ℕ × List ℕ × List ℕ) → ℕ
  | [] => 0
  | e :: rest => (1 <<< e.1) ||| tableMask rest

/-- Bitmask encoding `{m ∈ [lo, lo + cnt) | pred m = true}` with recursion depth `cnt`. -/
private def rangeMask (lo : ℕ) : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, pred => (if pred lo then 1 <<< lo else 0) ||| rangeMask (lo + 1) k pred

/-- Computable boolean validator for an entry `(m, ps, qs)` of `table2Decomps`. -/
private def checkTable2Entry (entry : ℕ × List ℕ × List ℕ) : Bool :=
  let (m, ps, qs) := entry
  !ps.isEmpty && !qs.isEmpty &&
    isStrictSorted ps && isStrictSorted qs &&
    Nat.beq (natListSum ps) m && Nat.beq (natListSum qs) m &&
    ps.all (fun p ↦ isPrimeLt150 p && Nat.beq (p % 4) 1) &&
    qs.all (fun q ↦ isPrimeLt150 q && Nat.beq (q % 4) 3)

/-- Computable boolean verifier certifying all `66` entries of `table2Decomps` and their exact
coverage of `{1, …, 121} \ table2ExcludedSet`. -/
private def checkTable2 : Bool :=
  Nat.beq table2Decomps.length 66 &&
    table2Decomps.all checkTable2Entry &&
    Nat.beq (tableMask table2Decomps)
      (rangeMask 1 60 (fun m ↦ !isTable2Excluded m) |||
        rangeMask 61 61 (fun m ↦ !isTable2Excluded m))

/-- Kernel-certified verification of `table2Decomps` and its coverage up to `121`. -/
private theorem checkTable2_eq_true : checkTable2 = true := rfl

/-- Computable boolean validator for an entry `(m, ps, qs)` of `table3Decomps`. -/
private def checkTable3Entry (entry : ℕ × List ℕ × List ℕ) : Bool :=
  let (m, ps, qs) := entry
  !ps.isEmpty && !qs.isEmpty &&
    isStrictSorted ps && isStrictSorted qs &&
    ps.all (fun p ↦ qs.all fun q ↦ !Nat.beq p q) &&
    Nat.beq (natListSum ps) m && Nat.beq (natListSum qs) m &&
    ps.all (fun p ↦ isPrimeLt150 p && Nat.ble 3 p) &&
    qs.all (fun q ↦ isPrimeLt150 q && Nat.ble 3 q)

/-- Computable boolean verifier certifying all `36` entries of `table3Decomps` and the combined
coverage of `{1, …, 121} \ disjointOddPrimeSumExceptions` by `table2Decomps` and
`table3Decomps`. -/
private def checkTable3 : Bool :=
  Nat.beq table3Decomps.length 36 &&
    table3Decomps.all checkTable3Entry &&
    Nat.beq (tableMask table2Decomps ||| tableMask table3Decomps)
      (rangeMask 1 60 (fun m ↦ !isDisjointOddPrimeSumException m) |||
        rangeMask 61 61 (fun m ↦ !isDisjointOddPrimeSumException m))

/-- Kernel-certified verification of `table3Decomps` and combined coverage up to `121`. -/
private theorem checkTable3_eq_true : checkTable3 = true := rfl

private lemma natListSum_eq_sum : ∀ l : List ℕ, natListSum l = l.sum
  | [] => rfl
  | x :: xs => by rw [natListSum, List.sum_cons, natListSum_eq_sum xs]

private lemma nat_beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

private lemma prime_of_isPrimeLt150 {k : ℕ} (h : isPrimeLt150 k = true) : k.Prime := by
  unfold isPrimeLt150 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, nat_beq_false] at h
  obtain ⟨⟨⟨⟨⟨⟨hk2, hk150⟩, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩ := h
  by_contra hnp
  have hm_prime : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_sq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt13 : k.minFac < 13 := by
    by_contra hge
    have : 13 ^ 2 ≤ k.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hm_ne : k.minFac ≠ k := fun heq ↦ hnp (heq ▸ hm_prime)
  have hm_mod : k % k.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k)
  have hm_ge2 : 2 ≤ k.minFac := hm_prime.two_le
  generalize k.minFac = q at hm_prime hm_lt13 hm_ge2 hm_ne hm_mod
  interval_cases q <;> omega

private lemma pairwise_lt_of_isStrictSorted :
    ∀ {l : List ℕ}, isStrictSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictSorted, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := pairwise_lt_of_isStrictSorted h.2
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hx')

private lemma sum_toFinset_of_nodup :
    ∀ {l : List ℕ}, l.Nodup → ∑ x ∈ l.toFinset, x = l.sum
  | [], _ => rfl
  | a :: rest, h => by
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp h.1),
      sum_toFinset_of_nodup h.2, List.sum_cons]

private lemma nonempty_toFinset_of_isEmpty_false {l : List ℕ} (h : l.isEmpty = false) :
    l.toFinset.Nonempty := by
  cases l with
  | nil => simp at h
  | cons a _ => exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩

private lemma testBit_tableMask_iff :
    ∀ (es : List (ℕ × List ℕ × List ℕ)) (m : ℕ),
      (tableMask es).testBit m = true ↔ ∃ e ∈ es, e.1 = m
  | [], m => by simp [tableMask]
  | e :: rest, m => by
    rw [tableMask, Nat.testBit_or, Bool.or_eq_true, testBit_tableMask_iff rest m,
      Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [List.mem_cons, eq_comm]

private lemma testBit_rangeMask (lo : ℕ) :
    ∀ (cnt : ℕ) (pred : ℕ → Bool) (m : ℕ),
      (rangeMask lo cnt pred).testBit m = true ↔ lo ≤ m ∧ m < lo + cnt ∧ pred m = true
  | 0, _, m => by simp [rangeMask]; omega
  | k + 1, pred, m => by
    rw [rangeMask, Nat.testBit_or, Bool.or_eq_true, testBit_rangeMask (lo + 1) k pred m]
    by_cases hlo : m = lo
    · subst hlo
      by_cases hp : pred m = true
      · simp [hp, Nat.one_shiftLeft]
      · simp [hp]
    · have hbit : (if pred lo then 1 <<< lo else 0).testBit m = false := by
        split_ifs
        · rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp [Ne.symm hlo]
        · simp
      rw [hbit]
      simp only [Bool.false_eq_true, false_or]
      exact ⟨fun ⟨h1, h2, hp⟩ ↦ ⟨by omega, by omega, hp⟩,
        fun ⟨h1, h2, hp⟩ ↦ ⟨by omega, by omega, hp⟩⟩

private lemma mem_table2ExcludedSet_iff_bool {m : ℕ} :
    m ∈ table2ExcludedSet ↔ isTable2Excluded m = true := by
  simp only [table2ExcludedSet, isTable2Excluded, mem_union, mem_Icc, mem_insert, mem_singleton,
    Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  omega

private lemma mem_disjointOddPrimeSumExceptions_iff_bool {m : ℕ} :
    m ∈ disjointOddPrimeSumExceptions ↔ isDisjointOddPrimeSumException m = true := by
  rw [mem_disjointOddPrimeSumExceptions_iff]
  simp only [isDisjointOddPrimeSumException, Bool.or_eq_true, Bool.and_eq_true,
    Nat.ble_eq, Nat.beq_eq]
  omega

private lemma sound_of_checkTable2Entry {m : ℕ} {ps qs : List ℕ}
    (h : checkTable2Entry (m, ps, qs) = true) :
    (∃ P : Finset ℕ, P.Nonempty ∧ (∀ p ∈ P, p.Prime ∧ p % 4 = 1) ∧ ∑ p ∈ P, p = m) ∧
      (∃ Q : Finset ℕ, Q.Nonempty ∧ (∀ q ∈ Q, q.Prime ∧ q % 4 = 3) ∧ ∑ q ∈ Q, q = m) := by
  unfold checkTable2Entry at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, natListSum_eq_sum,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hne_p, hne_q⟩, hsort_p⟩, hsort_q⟩, hsum_p⟩, hsum_q⟩, hall_p⟩, hall_q⟩ := h
  have hnodup_p : ps.Nodup := (pairwise_lt_of_isStrictSorted hsort_p).imp ne_of_lt
  have hnodup_q : qs.Nodup := (pairwise_lt_of_isStrictSorted hsort_q).imp ne_of_lt
  refine ⟨⟨ps.toFinset, nonempty_toFinset_of_isEmpty_false hne_p, fun p hp ↦ ?_,
      (sum_toFinset_of_nodup hnodup_p).trans hsum_p⟩,
    ⟨qs.toFinset, nonempty_toFinset_of_isEmpty_false hne_q, fun q hq ↦ ?_,
      (sum_toFinset_of_nodup hnodup_q).trans hsum_q⟩⟩
  · obtain ⟨hp150, hmod⟩ := hall_p p (List.mem_toFinset.mp hp)
    exact ⟨prime_of_isPrimeLt150 hp150, hmod⟩
  · obtain ⟨hq150, hmod⟩ := hall_q q (List.mem_toFinset.mp hq)
    exact ⟨prime_of_isPrimeLt150 hq150, hmod⟩

private lemma sound_of_checkTable3Entry {m : ℕ} {ps qs : List ℕ}
    (h : checkTable3Entry (m, ps, qs) = true) :
    ∃ P Q : Finset ℕ, P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧
      2 ∉ P ∧ 2 ∉ Q ∧ (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
      ∑ p ∈ P, p = m ∧ ∑ q ∈ Q, q = m := by
  unfold checkTable3Entry at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, nat_beq_false,
    Nat.ble_eq, natListSum_eq_sum, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hne_p, hne_q⟩, hsort_p⟩, hsort_q⟩, hdisj⟩, hsum_p⟩, hsum_q⟩, hall_p⟩,
    hall_q⟩ := h
  have hnodup_p : ps.Nodup := (pairwise_lt_of_isStrictSorted hsort_p).imp ne_of_lt
  have hnodup_q : qs.Nodup := (pairwise_lt_of_isStrictSorted hsort_q).imp ne_of_lt
  refine ⟨ps.toFinset, qs.toFinset, nonempty_toFinset_of_isEmpty_false hne_p,
    nonempty_toFinset_of_isEmpty_false hne_q, disjoint_left.mpr fun x hxp hxq ↦
      hdisj x (List.mem_toFinset.mp hxp) x (List.mem_toFinset.mp hxq) rfl,
    fun h2 ↦ by have := (hall_p 2 (List.mem_toFinset.mp h2)).2; omega,
    fun h2 ↦ by have := (hall_q 2 (List.mem_toFinset.mp h2)).2; omega,
    fun p hp ↦ prime_of_isPrimeLt150 (hall_p p (List.mem_toFinset.mp hp)).1,
    fun q hq ↦ prime_of_isPrimeLt150 (hall_q q (List.mem_toFinset.mp hq)).1,
    (sum_toFinset_of_nodup hnodup_p).trans hsum_p,
    (sum_toFinset_of_nodup hnodup_q).trans hsum_q⟩

/-- Every positive integer `m ≥ 1` outside `table2ExcludedSet` is simultaneously a sum of a
nonempty finite set of distinct primes congruent to `1` modulo `4` and a sum of a nonempty finite
set of distinct primes congruent to `3` modulo `4`. -/
theorem exists_primes_mod_four_one_and_three_sum_of_notMem_table2Excluded {m : ℕ} (hm : 1 ≤ m)
    (hnot : m ∉ table2ExcludedSet) :
    (∃ P : Finset ℕ, P.Nonempty ∧ (∀ p ∈ P, p.Prime ∧ p % 4 = 1) ∧ ∑ p ∈ P, p = m) ∧
      (∃ Q : Finset ℕ, Q.Nonempty ∧ (∀ q ∈ Q, q.Prime ∧ q % 4 = 3) ∧ ∑ q ∈ Q, q = m) := by
  by_cases hm122 : 122 ≤ m
  · exact exists_primes_mod_four_one_and_three_sum hm122
  · have hchk := checkTable2_eq_true
    unfold checkTable2 at hchk
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hchk
    obtain ⟨⟨_, hall_entries⟩, hmask⟩ := hchk
    have hfalse : (!isTable2Excluded m) = true := by
      simp [Bool.eq_false_iff.mpr (mt mem_table2ExcludedSet_iff_bool.mpr hnot)]
    have hbit : (tableMask table2Decomps).testBit m = true := by
      rw [hmask, Nat.testBit_or, Bool.or_eq_true, testBit_rangeMask, testBit_rangeMask]
      by_cases h61 : m < 61
      · exact Or.inl ⟨hm, h61, hfalse⟩
      · exact Or.inr ⟨by omega, by omega, hfalse⟩
    obtain ⟨⟨m', ps, qs⟩, hmem, rfl⟩ := (testBit_tableMask_iff _ _).mp hbit
    exact sound_of_checkTable2Entry (hall_entries _ hmem)

/-- Every positive integer `m ≥ 1` outside `disjointOddPrimeSumExceptions` can be written as a sum
of distinct odd primes in at least two ways with disjoint nonempty prime sets. -/
theorem exists_disjoint_odd_prime_finsets_sum {m : ℕ} (hm : 1 ≤ m)
    (hnot : m ∉ disjointOddPrimeSumExceptions) :
    ∃ T₁ T₂ : Finset ℕ, T₁.Nonempty ∧ T₂.Nonempty ∧ Disjoint T₁ T₂ ∧
      2 ∉ T₁ ∧ 2 ∉ T₂ ∧ (∀ p ∈ T₁, p.Prime) ∧ (∀ q ∈ T₂, q.Prime) ∧
      ∑ p ∈ T₁, p = m ∧ ∑ q ∈ T₂, q = m := by
  by_cases hm122 : 122 ≤ m
  · exact exists_disjoint_odd_prime_finsets_sum_of_ge_122 hm122
  · have hchk2 := checkTable2_eq_true
    unfold checkTable2 at hchk2
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hchk2
    obtain ⟨⟨_, hall2⟩, _⟩ := hchk2
    have hchk3 := checkTable3_eq_true
    unfold checkTable3 at hchk3
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hchk3
    obtain ⟨⟨_, hall3⟩, hmask⟩ := hchk3
    have hfalse : (!isDisjointOddPrimeSumException m) = true := by
      simp [Bool.eq_false_iff.mpr (mt mem_disjointOddPrimeSumExceptions_iff_bool.mpr hnot)]
    have hbit : ((tableMask table2Decomps ||| tableMask table3Decomps)).testBit m = true := by
      rw [hmask, Nat.testBit_or, Bool.or_eq_true, testBit_rangeMask, testBit_rangeMask]
      by_cases h61 : m < 61
      · exact Or.inl ⟨hm, h61, hfalse⟩
      · exact Or.inr ⟨by omega, by omega, hfalse⟩
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_tableMask_iff, testBit_tableMask_iff] at hbit
    rcases hbit with ⟨⟨m', ps, qs⟩, hmem, rfl⟩ | ⟨⟨m', ps, qs⟩, hmem, rfl⟩
    · obtain ⟨⟨P, hPne, hP, hPsum⟩, ⟨Q, hQne, hQ, hQsum⟩⟩ :=
        sound_of_checkTable2Entry (hall2 _ hmem)
      refine ⟨P, Q, hPne, hQne, disjoint_left.mpr fun x hxp hxq ↦ ?_,
        fun h2 ↦ by have := (hP 2 h2).2; omega, fun h2 ↦ by have := (hQ 2 h2).2; omega,
        fun p hp ↦ (hP p hp).1, fun q hq ↦ (hQ q hq).1, hPsum, hQsum⟩
      have := (hP x hxp).2; have := (hQ x hxq).2; omega
    · exact sound_of_checkTable3Entry (hall3 _ hmem)

/-- Every positive integer `m ≥ 1` outside `disjointOddPrimeSumExceptions` admits two disjoint
nonempty finite sets of primes summing to `m`. -/
theorem exists_disjoint_prime_finsets_sum {m : ℕ} (hm : 1 ≤ m)
    (hnot : m ∉ disjointOddPrimeSumExceptions) :
    ∃ T₁ T₂ : Finset ℕ, T₁.Nonempty ∧ T₂.Nonempty ∧ Disjoint T₁ T₂ ∧
      (∀ p ∈ T₁, p.Prime) ∧ (∀ q ∈ T₂, q.Prime) ∧
      ∑ p ∈ T₁, p = m ∧ ∑ q ∈ T₂, q = m := by
  obtain ⟨T₁, T₂, hne₁, hne₂, hdisj, _, _, hT₁, hT₂, hsum₁, hsum₂⟩ :=
    exists_disjoint_odd_prime_finsets_sum hm hnot
  exact ⟨T₁, T₂, hne₁, hne₂, hdisj, hT₁, hT₂, hsum₁, hsum₂⟩

/-! ### 3. Prime-Power Criterion, Small Composite Cases, and Main Diameter-`3` Theorem -/

/-- If `n` or `n - 1` is a nontrivial prime power `p ^ a` (`a ≥ 2`), and neither `n` nor `n - 1`
is prime (`n ≥ 4`), then the reduced order-super-commuting graph on `Equiv.Perm (Fin n)` has
diameter `3`. -/
theorem diam_eq_three_of_prime_pow {n p a : ℕ} (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime) (hp : p.Prime) (ha : 2 ≤ a)
    (hpa : p ^ a = n - 1 ∨ p ^ a = n) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).diam = 3 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpa_le : p ^ a ≤ n := by omega
  have hp_sq_le : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hp_le_n : p ≤ n := by nlinarith
  by_cases hlarge : 16 ≤ n ∧ n ≠ 21 ∧ n ≠ 25 ∧ n ≠ 27
  · have hn_not_exc : n ∉ disjointOddPrimeSumExceptions := by
      rw [mem_disjointOddPrimeSumExceptions_iff]
      rintro (h15 | rfl | rfl | rfl | rfl) <;>
        [omega; exact hnp (by norm_num); exact hlarge.2.1 rfl;
         exact hlarge.2.2.1 rfl; exact hlarge.2.2.2 rfl]
    obtain ⟨P, Q, hPne, hQne, hdisj, _, _, hP, hQ, hPsum, hQsum⟩ :=
      exists_disjoint_odd_prime_finsets_sum (by omega) hn_not_exc
    obtain ⟨T₂, hT₂_ne, hp_not, hT₂_p, hT₂_sum⟩ :
        ∃ T₂ : Finset ℕ, T₂.Nonempty ∧ p ∉ T₂ ∧ (∀ q ∈ T₂, q.Prime) ∧ ∑ q ∈ T₂, q = n :=
      if hpP : p ∈ P then ⟨Q, hQne, disjoint_left.mp hdisj hpP, hQ, hQsum⟩
      else ⟨P, hPne, hpP, hP, hPsum⟩
    refine (diam_reducedOrderSuperCommutingGraph_perm_eq_three_iff hn hnp hn1p).mpr
      ⟨{p}, T₂, singleton_nonempty p, hT₂_ne, disjoint_singleton_left.mpr hp_not,
        fun r hr ↦ by rw [mem_singleton.mp hr]; exact ⟨hp, hp_le_n⟩,
        fun q hq ↦ ⟨hT₂_p q hq,
          (single_le_sum (f := fun r ↦ r) (fun _ _ ↦ Nat.zero_le _) hq).trans hT₂_sum.le⟩,
        fun _ ↦ a, fun _ ↦ 1, by simp; omega, by simp,
        by simpa using hpa, by simpa using hT₂_sum.le,
        fun r hr ↦ by rw [mem_singleton.mp hr]; simp [hT₂_sum]; omega⟩
  · have hn_le27 : n ≤ 27 := by push Not at hlarge; omega
    have hp_le5 : p ≤ 5 := by nlinarith
    have ha_le4 : a ≤ 4 := by
      by_contra ha5
      have h1 : 2 ^ 5 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp2 a
      omega
    have hwit (q b : ℕ) (hq : q.Prime) (hq_le : q ^ b ≤ n) (hb : 0 < b) (hpq : p ≠ q)
        (hgt : n < p + q ^ b) :
        (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).diam = 3 :=
      (diam_reducedOrderSuperCommutingGraph_perm_eq_three_iff hn hnp hn1p).mpr
        ⟨{p}, {q}, singleton_nonempty p, singleton_nonempty q, by simp [hpq],
          fun r hr ↦ by rw [mem_singleton.mp hr]; exact ⟨hp, hp_le_n⟩,
          fun r hr ↦ by
            rw [mem_singleton.mp hr]
            exact ⟨hq, (Nat.le_self_pow (by omega) q).trans hq_le⟩,
          fun _ ↦ a, fun _ ↦ b, by simp; omega, by simp [hb], by simpa using hpa,
          by simpa using hq_le, fun r hr ↦ by rw [mem_singleton.mp hr]; simpa using hgt⟩
    interval_cases p <;> interval_cases a
    · rcases hpa with h3 | h4 <;>
        [exact absurd (by omega : n - 1 = 3 ∨ n = 5) (by
          rintro (h | rfl); · exact hn1p (h ▸ by norm_num)
          · exact hnp (by norm_num));
         exact absurd (by omega : n - 1 = 3) (fun h ↦ hn1p (h ▸ by norm_num))]
    · rcases hpa with h8 | h8
      · have hn9 : n = 9 := by omega
        subst hn9; exact hwit 3 2 (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
      · exact absurd (by omega : n - 1 = 7) (fun h ↦ hn1p (h ▸ by norm_num))
    · exfalso; push Not at hlarge; rcases hpa with h16 | h16
      · have h17 : n = 17 := by omega
        exact hnp (h17 ▸ by norm_num)
      · omega
    · rcases hpa with h9 | h9
      · have hn10 : n = 10 := by omega
        subst hn10; exact hwit 2 3 Nat.prime_two (by norm_num) (by omega) (by omega) (by norm_num)
      · have hn9 : n = 9 := by omega
        subst hn9; exact hwit 7 1 (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · rcases hpa with h27 | h27
      · omega
      · have hn27 : n = 27 := by omega
        subst hn27; exact hwit 5 2 (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exfalso; omega
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · rcases hpa with h25 | h25
      · exfalso; push Not at hlarge; omega
      · have hn25 : n = 25 := by omega
        subst hn25
        exact hwit 23 1 (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    · exfalso; omega
    · exfalso; omega

/-- Diameter `3` for `Equiv.Perm (Fin 9)` via `3 ^ 2 = 9`. -/
theorem diam_reducedOrderSuperCommutingGraph_perm_nine :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 9))).diam = 3 :=
  diam_eq_three_of_prime_pow (p := 3) (a := 2) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by omega) (Or.inr (by norm_num))

/-- Diameter `3` for `Equiv.Perm (Fin 10)` via `3 ^ 2 = 10 - 1`. -/
theorem diam_reducedOrderSuperCommutingGraph_perm_ten :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 10))).diam = 3 :=
  diam_eq_three_of_prime_pow (p := 3) (a := 2) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by omega) (Or.inl (by norm_num))

/-- Diameter `3` for `Equiv.Perm (Fin 15)` via `T₁ = {3, 11}` (`3 + 11 = 14`) and `T₂ = {13}`. -/
theorem diam_reducedOrderSuperCommutingGraph_perm_fifteen :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 15))).diam = 3 := by
  refine diam_eq_three_of_disjoint_odd_prime_sums (T₁ := {3, 11}) (T₂ := {13})
    (by omega) (by norm_num) (by norm_num) ⟨3, by simp⟩ (singleton_nonempty 13) (by decide)
    (by decide) ?_ ?_ (Or.inl (by decide)) (by decide) (by decide)
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp11 <;> [norm_num; (rw [mem_singleton.mp hp11]; norm_num)]
  · intro q hq; rw [mem_singleton.mp hq]; norm_num

/-- Diameter `3` for `Equiv.Perm (Fin 21)` via the predecessor decomposition
`20 = 3 + 17 = 7 + 13`. -/
theorem diam_reducedOrderSuperCommutingGraph_perm_twenty_one :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 21))).diam = 3 := by
  refine diam_eq_three_of_disjoint_prime_sums (T₁ := {3, 17}) (T₂ := {7, 13})
    (by omega) (by norm_num) (by norm_num) ⟨3, by simp⟩ ⟨7, by simp⟩ (by decide) ?_ ?_
    (Or.inl (by decide)) (by decide) (by decide)
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp17 <;> [norm_num; (rw [mem_singleton.mp hp17]; norm_num)]
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq13 <;> [norm_num; (rw [mem_singleton.mp hq13]; norm_num)]

/-- Diameter `3` for `Equiv.Perm (Fin 25)` via `5 ^ 2 = 25`. -/
theorem diam_reducedOrderSuperCommutingGraph_perm_twenty_five :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 25))).diam = 3 :=
  diam_eq_three_of_prime_pow (p := 5) (a := 2) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by omega) (Or.inr (by norm_num))

/-- Diameter `3` for `Equiv.Perm (Fin 27)` via `3 ^ 3 = 27`. -/
theorem diam_reducedOrderSuperCommutingGraph_perm_twenty_seven :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 27))).diam = 3 :=
  diam_eq_three_of_prime_pow (p := 3) (a := 3) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by omega) (Or.inr (by norm_num))

/-- For every `n ≥ 4` such that neither `n` nor `n - 1` is a prime number, the reduced
order-super-commuting graph on `Equiv.Perm (Fin n)` has diameter `3`. -/
theorem diam_reducedOrderSuperCommutingGraph_perm_eq_three {n : ℕ} (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).diam = 3 := by
  by_cases hexc : n ∈ ({21, 25, 27} : Finset ℕ)
  · simp only [mem_insert, mem_singleton] at hexc
    rcases hexc with rfl | rfl | rfl
    · exact diam_reducedOrderSuperCommutingGraph_perm_twenty_one
    · exact diam_reducedOrderSuperCommutingGraph_perm_twenty_five
    · exact diam_reducedOrderSuperCommutingGraph_perm_twenty_seven
  · by_cases hn16 : 16 ≤ n
    · have hn_not_exc : n ∉ disjointOddPrimeSumExceptions := by
        rw [mem_disjointOddPrimeSumExceptions_iff]
        rintro (h15 | rfl | rfl | rfl | rfl) <;>
          [omega; exact hnp (by norm_num); exact hexc (by simp);
           exact hexc (by simp); exact hexc (by simp)]
      obtain ⟨T₁, T₂, hne₁, hne₂, hdisj, h2₁, _, hT₁, hT₂, hsum₁, hsum₂⟩ :=
        exists_disjoint_odd_prime_finsets_sum (by omega) hn_not_exc
      exact diam_eq_three_of_disjoint_odd_prime_sums hn hnp hn1p hne₁ hne₂ hdisj h2₁ hT₁ hT₂
        (Or.inr hsum₁) (by omega) hsum₂.le
    · interval_cases n <;>
        solve
        | exact diam_reducedOrderSuperCommutingGraph_perm_nine
        | exact diam_reducedOrderSuperCommutingGraph_perm_ten
        | exact diam_reducedOrderSuperCommutingGraph_perm_fifteen
        | (exfalso; norm_num at hnp)
        | (exfalso; norm_num at hn1p)

/-- Extended-diameter (`ℕ∞`) formulation: for every `n ≥ 4` with neither `n` nor `n - 1` prime,
the reduced order-super-commuting graph on `Equiv.Perm (Fin n)` has extended diameter `3`. -/
theorem ediam_reducedOrderSuperCommutingGraph_perm_eq_three {n : ℕ} (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hn1p : ¬ (n - 1).Prime) :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).ediam = 3 := by
  have hed_le := Equiv.Perm.ediam_reducedOrderSuperCommutingGraph_le_three hn hnp hn1p
  have hed_ne_top :
      (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin n))).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) hed_le
  rw [← SimpleGraph.natCast_diam_eq_ediam_iff.mpr hed_ne_top,
    diam_reducedOrderSuperCommutingGraph_perm_eq_three hn hnp hn1p]
  rfl

/-- Concrete intended-domain witness at `n = 16` (`16 = 2 ^ 4`, `15 = 3 * 5`): the reduced
order-super-commuting graph on `Equiv.Perm (Fin 16)` is connected and has diameter `3`. -/
theorem connected_and_diam_eq_three_perm_sixteen :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 16))).Connected ∧
      (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 16))).diam = 3 ∧
      (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 16))).ediam = 3 :=
  ⟨(connected_reducedOrderSuperCommutingGraph_perm_iff (by omega)).mpr
      ⟨by norm_num, by norm_num⟩,
    diam_reducedOrderSuperCommutingGraph_perm_eq_three (by omega) (by norm_num) (by norm_num),
    ediam_reducedOrderSuperCommutingGraph_perm_eq_three (by omega) (by norm_num) (by norm_num)⟩

/-- Concrete intended-domain witness at `n = 21` (`21 = 3 * 7`, `20 = 4 * 5`): the reduced
order-super-commuting graph on `Equiv.Perm (Fin 21)` is connected and has diameter `3`. -/
theorem connected_and_diam_eq_three_perm_twenty_one :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 21))).Connected ∧
      (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 21))).diam = 3 ∧
      (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 21))).ediam = 3 :=
  ⟨(connected_reducedOrderSuperCommutingGraph_perm_iff (by omega)).mpr
      ⟨by norm_num, by norm_num⟩,
    diam_reducedOrderSuperCommutingGraph_perm_eq_three (by omega) (by norm_num) (by norm_num),
    ediam_reducedOrderSuperCommutingGraph_perm_eq_three (by omega) (by norm_num) (by norm_num)⟩

/-- Concrete intended-domain witness at `n = 122` (`122 = 2 * 61`, `121 = 11 ^ 2`) in the
asymptotic generating-polynomial regime `m ≥ 122`: the reduced order-super-commuting graph on
`Equiv.Perm (Fin 122)` is connected and has diameter `3`. -/
theorem connected_and_diam_eq_three_perm_one_hundred_twenty_two :
    (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 122))).Connected ∧
      (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 122))).diam = 3 ∧
      (Group.reducedOrderSuperCommutingGraph (Equiv.Perm (Fin 122))).ediam = 3 :=
  ⟨(connected_reducedOrderSuperCommutingGraph_perm_iff (by omega)).mpr
      ⟨by norm_num, by norm_num⟩,
    diam_reducedOrderSuperCommutingGraph_perm_eq_three (by omega) (by norm_num) (by norm_num),
    ediam_reducedOrderSuperCommutingGraph_perm_eq_three (by omega) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2401_14335
