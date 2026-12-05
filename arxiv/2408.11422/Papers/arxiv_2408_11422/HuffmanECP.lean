module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyros Angelopoulos, Christoph Dürr, Alex
   Elenter, Georgii Melidi, "Scenario-Based Robust Optimization of Tree Structures",
   arXiv:2408.11422, https://arxiv.org/abs/2408.11422. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Partition
public import Papers.arxiv_2408_11422.RobustHuffman

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases

/-!
# Equal-Cardinality Partition and Counterexample to the `u_j` Exchange Step (Section 3.2)

This module formalizes the `EqualCardinalityPartition` problem invoked in the proof of
Theorem 6 (`\label{thm:ht.nphard}`, `main.tex:353-462`) of Angelopoulos, Dürr, Elenter, and
Melidi, *"Scenario-Based Robust Optimization of Tree Structures"* (`arXiv:2408.11422`), proves
its `NP`-hardness (`equalCardinalityPartition_npHard`), and establishes the explicit compiling
witness `ecp_paper_exchange_counterexample` showing that the exchange claim for keys `u_j` in
`main.tex:451` fails on the ECP NO-instance `a = [1, 1, 1, 3]` (because `F²(u_j) = M ≥ M - a_i`).
The airtight `NP`-hardness proof of Theorem 6 itself is completed in
`Papers.arxiv_2408_11422.RobustHuffmanHardness`.

## Main definitions

* `EqualCardinalityPartition`: balanced partition language (`main.tex:353-354`).
* `partitionToECP`: polynomial-time padding reduction from `Partition`.

## Main results

* `equalCardinalityPartition_npHard`: `EqualCardinalityPartition` is `NP`-hard.
* `ecp_paper_exchange_counterexample`: explicit witness on `a = [1, 1, 1, 3]`.
-/

public section

namespace Papers.arxiv_2408_11422

open Finset
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- `EqualCardinalityPartition` (`main.tex:353-354`): lists `a` of even length `2n` admitting a
binary vector `b ∈ {0, 1}^{2n}` with `∑ b_i = n` and `2 * ∑ b_i a_i = ∑ a_i`. -/
def EqualCardinalityPartition : Set (List ℕ) :=
  {xs | ∃ n, xs.length = 2 * n ∧
    ∃ b : Fin xs.length → Bool,
      (∑ i : Fin xs.length, if b i then (1 : ℕ) else 0) = n ∧
      2 * (∑ i : Fin xs.length, if b i then xs[i.1]'i.2 else 0) = xs.sum}

/-- Padding reduction `xs ↦ xs ++ replicate xs.length 0` from `Partition` to
`EqualCardinalityPartition`. -/
@[expose] def partitionToECP (xs : List ℕ) : List ℕ :=
  xs ++ List.replicate xs.length 0

/-- Extract a boolean indicator mask on `Fin l.length` matching any sublist `s` of `l`. -/
theorem exists_mask_of_sublist {l s : List ℕ} (hs : List.Sublist s l) :
    ∃ mask : Fin l.length → Bool,
      (∑ i : Fin l.length, if mask i then l[i.1]'i.2 else 0) = s.sum := by
  induction hs with
  | slnil => exact ⟨fun i => i.elim0, by simp⟩
  | @cons l1 l2 a _ ih =>
    obtain ⟨mask, hmask⟩ := ih
    refine ⟨Fin.cases false mask, ?_⟩
    rw [← hmask]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
      Bool.false_eq_true, ↓reduceIte, zero_add]
    rfl
  | @cons_cons l1 l2 a _ ih =>
    obtain ⟨mask, hmask⟩ := ih
    refine ⟨Fin.cases true mask, ?_⟩
    rw [List.sum_cons, ← hmask]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
      ↓reduceIte, Fin.val_zero, List.getElem_cons_zero]
    rfl

/-- Extract a sublist `s` of `l` matching any boolean indicator mask `f : Fin l.length → Bool`. -/
theorem exists_sublist_of_mask (l : List ℕ) (f : Fin l.length → Bool) :
    ∃ s, List.Sublist s l ∧
      s.sum = ∑ i : Fin l.length, if f i then l[i.1]'i.2 else 0 := by
  induction l with
  | nil => exact ⟨[], .slnil, by simp⟩
  | cons a t ih =>
    obtain ⟨s, hs, hsum⟩ := ih (fun i => f i.succ)
    cases hf0 : f 0
    · refine ⟨s, hs.cons a, ?_⟩
      simpa [Fin.sum_univ_succ, hf0] using hsum
    · refine ⟨a :: s, hs.cons_cons a, ?_⟩
      simpa [Fin.sum_univ_succ, hf0] using hsum

/-- `EqualCardinalityPartition` is `NP`-hard (`main.tex:353-354`). -/
theorem equalCardinalityPartition_npHard :
    NPHard (encList encNat) EqualCardinalityPartition := by
  refine Partition_npHard.trans ⟨partitionToECP, ?_, fun xs => ?_⟩
  · unfold partitionToECP
    have hlen : ComputableInPolyTime (List.length (α := ℕ)) (encList encNat) encUnary := by
      fun_prop
    exact (listAppend encNat).comp (id'.prod (replicate hlen (const 0)))
  · dsimp only [EqualCardinalityPartition, Set.mem_ofPred_eq]
    have hlen_p : (partitionToECP xs).length = 2 * xs.length := by
      simp [partitionToECP]; omega
    have hsum_p : (partitionToECP xs).sum = xs.sum := by simp [partitionToECP]
    constructor
    · intro hp
      rw [mem_Partition_iff_sublist] at hp
      obtain ⟨sub, hsub, hsum⟩ := hp
      obtain ⟨mask, hmask⟩ := exists_mask_of_sublist hsub
      let c := ∑ i : Fin xs.length, if mask i then (1 : ℕ) else 0
      have hc_le : c ≤ xs.length := by
        calc c ≤ ∑ _i : Fin xs.length, (1 : ℕ) :=
              Finset.sum_le_sum fun i _ => by cases mask i <;> simp
          _ = xs.length := by simp
      let b : Fin (partitionToECP xs).length → Bool := fun i =>
        if h : i.1 < xs.length then mask ⟨i.1, h⟩ else decide (i.1 < xs.length + (xs.length - c))
      refine ⟨xs.length, hlen_p, b, ?_, ?_⟩
      · have hsplit :
            (∑ i : Fin (partitionToECP xs).length, if b i then (1 : ℕ) else 0) =
            (∑ i ∈ univ.filter (fun i : Fin (partitionToECP xs).length => i.1 < xs.length),
              if b i then (1 : ℕ) else 0) +
            (∑ i ∈ univ.filter (fun i : Fin (partitionToECP xs).length => ¬ i.1 < xs.length),
              if b i then (1 : ℕ) else 0) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit]
        have h1 : (∑ i ∈ univ.filter (fun i : Fin (partitionToECP xs).length => i.1 < xs.length),
            if b i then (1 : ℕ) else 0) = c := by
          refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i _ => ⟨⟨i.1, by omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
            (fun i hi => by simp [b, dite_eq_left (mem_filter.1 hi).2])
        have h2 : (∑ i ∈ univ.filter (fun i : Fin (partitionToECP xs).length => ¬ i.1 < xs.length),
            if b i then (1 : ℕ) else 0) = xs.length - c := by
          have hbij :
              (∑ i ∈ univ.filter (fun i : Fin (partitionToECP xs).length => ¬ i.1 < xs.length),
                if b i then (1 : ℕ) else 0) =
              ∑ j : Fin xs.length, if j.1 < xs.length - c then (1 : ℕ) else 0 := by
            refine Finset.sum_bij (fun i hi => ⟨i.1 - xs.length, by
                have := (mem_filter.1 hi).2; omega⟩)
              (fun _ _ => mem_univ _)
              (fun a ha b' hb heq => by
                have ha' := (mem_filter.1 ha).2
                have hb' := (mem_filter.1 hb).2
                have hval : a.1 - xs.length = b'.1 - xs.length := by
                  simpa using congrArg Fin.val heq
                exact Fin.ext (by omega))
              (fun j _ => ⟨⟨xs.length + j.1, by omega⟩,
                mem_filter.2 ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
              (fun i hi => by
                have hge := (mem_filter.1 hi).2
                simp only [b, dite_eq_right hge, decide_eq_true_eq]
                have hiff : i.1 < xs.length + (xs.length - c) ↔
                    i.1 - xs.length < xs.length - c := by
                  omega
                by_cases h : i.1 < xs.length + (xs.length - c)
                · simp [h, hiff.mp h]
                · simp [h, show ¬ i.1 - xs.length < xs.length - c by omega])
          rw [hbij, ← Finset.sum_filter]
          have hcard : (univ.filter fun j : Fin xs.length => j.1 < xs.length - c).card =
              xs.length - c := by
            have hbij2 : (univ.filter fun j : Fin xs.length => j.1 < xs.length - c).card =
                (range (xs.length - c)).card := by
              refine Finset.card_bij (fun j _ => j.1)
                (fun j hj => mem_range.2 (mem_filter.1 hj).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun k hk => ⟨⟨k, by rw [mem_range] at hk; omega⟩,
                  mem_filter.2 ⟨mem_univ _, mem_range.1 hk⟩, rfl⟩)
            rw [hbij2, card_range]
          simp [hcard]
        rw [h1, h2]; omega
      · rw [hsum_p]
        have hsum_eq : (∑ i : Fin (partitionToECP xs).length,
            if b i then (partitionToECP xs)[i.1]'i.2 else 0) =
            ∑ i : Fin xs.length, if mask i then xs[i.1]'i.2 else 0 := by
          rw [← Finset.sum_subset (subset_univ
              (univ.filter fun i : Fin (partitionToECP xs).length => i.1 < xs.length))
            (fun i _ hi => by
              simp only [mem_filter, mem_univ, true_and, not_lt] at hi
              split_ifs
              · simp [partitionToECP, List.getElem_append_right hi]
              · rfl)]
          refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i _ => ⟨⟨i.1, by omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
            (fun i hi => by
              have hlt := (mem_filter.1 hi).2
              simp only [b, dite_eq_left hlt]
              split_ifs
              · simp [partitionToECP, List.getElem_append_left hlt]
              · rfl)
        rw [hsum_eq, hmask, hsum]
    · rintro ⟨n, _, b, _, hsum⟩
      rw [mem_Partition_iff_sublist]
      obtain ⟨s, hs, hssum⟩ := exists_sublist_of_mask xs (fun i => b ⟨i.1, by omega⟩)
      refine ⟨s, hs, ?_⟩
      have heq : (∑ i : Fin xs.length, if b ⟨i.1, by omega⟩ then xs[i.1]'i.2 else 0) =
          ∑ i : Fin (partitionToECP xs).length,
            if b i then (partitionToECP xs)[i.1]'i.2 else 0 := by
        symm
        rw [← Finset.sum_subset (subset_univ
            (univ.filter fun i : Fin (partitionToECP xs).length => i.1 < xs.length))
          (fun i _ hi => by
            simp only [mem_filter, mem_univ, true_and, not_lt] at hi
            split_ifs
            · simp [partitionToECP, List.getElem_append_right hi]
            · rfl)]
        refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, by omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
          (fun i hi => by
            have hlt := (mem_filter.1 hi).2
            split_ifs
            · simp [partitionToECP, List.getElem_append_left hlt]
            · rfl)
      omega

/-- Explicit witness documenting the exchange-argument issue in `main.tex:451`:
on the ECP NO-instance `a = [1, 1, 1, 3]` (`n = 2, m = 1, D = 3, z = 22`), placing `u_1` and `v_4`
at level `m + 2 = 3` and `{v_1, v_2, v_3, u_2}` at level `m + 3 = 4` (with `u'` at level `1`)
gives a valid Huffman tree whose cost equals `V = C_1 + 22 M + 21` in **both** scenarios for
every `M ≥ 4` and `C_1 ∈ ℕ` (`C_2 = C_1 + 42`). -/
theorem ecp_paper_exchange_counterexample (M C1 : ℕ) (hM : 4 ≤ M) :
    ([1, 1, 1, 3] : List ℕ) ∉ EqualCardinalityPartition ∧
    let L : Fin 7 → ℕ := ![4, 4, 4, 3, 3, 4, 1]
    let F1 : Fin 7 → ℕ := ![M + 1, M + 1, M + 1, M + 3, M, M, C1]
    let F2 : Fin 7 → ℕ := ![M - 1, M - 1, M - 1, M - 3, M, M, C1 + 42]
    let V : ℕ := C1 + 22 * M + 21
    IsValidHTLevelVector L ∧ htCostNat L F1 = V ∧ htCostNat L F2 = V := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨n, hlen, b, hcnt, hsum⟩
    have hn : n = 2 := by simp at hlen; omega
    subst hn
    have hsum' : 2 * ((if b 0 then 1 else 0) + (if b 1 then 1 else 0) +
        (if b 2 then 1 else 0) + (if b 3 then 3 else 0)) = 6 := by
      change 2 * ∑ i : Fin 4, (if b i then [1, 1, 1, 3][i.1] else 0) = 6 at hsum
      rw [Fin.sum_univ_four] at hsum
      exact hsum
    have hcnt' : (if b 0 then 1 else 0) + (if b 1 then 1 else 0) +
        (if b 2 then 1 else 0) + (if b 3 then 1 else 0) = 2 := by
      change ∑ i : Fin 4, (if b i then 1 else 0) = 2 at hcnt
      rw [Fin.sum_univ_four] at hcnt
      exact hcnt
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
      simp [h0, h1, h2, h3] at hsum' hcnt'
  · rw [isValidHTLevelVector_iff_kraft_nat (D := 4) (fun i => by fin_cases i <;> decide)]
    decide
  · simp only [htCostNat_eq_sum, Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    omega
  · simp only [htCostNat_eq_sum, Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    omega

end Papers.arxiv_2408_11422
